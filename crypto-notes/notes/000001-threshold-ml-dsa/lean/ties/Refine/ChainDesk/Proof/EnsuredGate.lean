import Refine.ChainDesk.Proof.EnsuredGood
import Refine.Seed.Proof.Log
/-! # Signatures on roots -/
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open Common (Bytes)
open Refine.ChainBoard.Spec (Fits Fields)
open Refine.Seed.Log (frame Short entriesFrom within accept firstOf)

/-- The step of a head that fits is its fifth byte. -/
theorem fits_step {st step size d} {b : List ℕ} (h : Fits st ⟨step, size, d⟩ b) : b.getD 4 0 = step := by
  obtain ⟨-, count, rest, sig, ⟨-, e⟩, -⟩ := h
  simp [e, frame]

/-- A head that fits and is listed bears the signature of its party. -/
theorem signed_of_listed {H st step j size d} {signed : Bytes} (hj : j < 256) (f : Fits st ⟨step, size, d⟩ (nums signed))
    (h : Listed H st step j signed) : Signed H st step j signed := by
  obtain ⟨-, count, rest, sig, hf, -⟩ := f
  obtain ⟨-, -, l, hl, len⟩ := h
  refine ⟨count :: rest, sig, hf, ?_⟩
  generalize hb : j % 256 :: (nums signed ++ frame []) = b at hl
  have small : ∀ x ∈ b, x < 256 := by
    intro x hx
    rw [← hb] at hx
    simp only [nums, frame, List.mem_cons, List.mem_append, List.mem_map] at hx
    rcases hx with rfl | ⟨y, -, rfl⟩ | hx
    · omega
    · exact y.isLt
    · simp at hx; omega
  have items := (Refine.Seed.Log.Proof.entries_mean b [(j, step :: count :: rest, sig, [])] small).2 ⟨by
    rw [← hb, hf.2]; simp [Refine.Seed.Log.itemBytes], by
    simp only [List.mem_singleton, forall_eq]
    exact ⟨hj, hf.1 _ (by simp), hf.1 _ (by simp), by simp [Short]⟩⟩
  obtain ⟨es, he, hm⟩ := Option.map_eq_some_iff.1 items
  obtain ⟨e, rfl, hm⟩ := List.map_eq_singleton_iff.1 hm
  obtain ⟨h1, h2, h3, -⟩ : e.sender = j ∧ within b e.head = step :: count :: rest ∧ within b e.sig = sig ∧ within b e.part = [] := by
    simpa using hm
  rw [Refine.Seed.Log.posts, he, Option.map_some, Option.mem_def, Option.some.injEq] at hl
  by_contra no
  have : accept H st.n.val st.keys (Refine.Seed.dig st.sid) step j b e = none := by
    unfold accept
    dsimp only
    rw [if_neg]
    rw [h1, h2, h3, Nat.mod_eq_of_lt hj]
    exact fun z => no z.2.2
  have nil : l = [] := by
    rw [← hl, List.filterMap_cons_none this]
    exact List.filterMap_eq_nil_iff.2 fun _ _ => rfl
  simp [nil] at len

theorem signatures : Signatures := by
  intro P _ g hr
  refine ⟨fun H c p signed now => ?_, fun step own t l hl => ?_⟩
  · have same : ∀ k, ∀ b ∈ look g.vouches k, look g.vouches k = some b := fun _ _ h => h
    dsimp only
    unfold Gate.vouch
    split
    · rename_i st s j e1 e2
      dsimp only
      split_ifs with c1 c2
      · refine ⟨hr.put .., fun k b hb => ?_, fun x hx => ?_, fun h => absurd h c1.2.2.1, fun _ _ _ _ _ _ _ _ => .inl rfl⟩
        · have : k ≠ toLex ((nums signed).getD 4 0, j) := by rintro rfl; rw [c1.2.1] at hb; cases hb
          simp only [Gate.own]
          rw [look_put, if_neg this]; exact hb
        · rcases mem_put.1 hx with rfl | ⟨hx, -⟩
          · exact .inr ⟨_, e1, e2, rfl, c1.1, fun hn =>
              signed_of_listed (by have := (place_bounds e2).2; show j < 256; omega) c1.2.2.2 c2⟩
          · exact .inl hx
      · exact ⟨hr, same, fun _ h => .inl h, fun h => absurd h c1.2.2.1,
          fun _ _ _ _ _ _ _ _ => .inr (by simp [Gate.Spent, Gate.spend, look_put])⟩
      · refine ⟨hr, same, fun _ h => .inl h, fun _ => rfl, fun y hy i hi step v o f => .inr ?_⟩
        rw [Option.mem_def, e1] at hy
        rw [Option.mem_def, e2] at hi
        cases hy; cases hi
        by_contra no
        rw [fits_step f] at c1
        exact c1 ⟨v, o, no, f⟩
    · rename_i no
      exact ⟨hr, same, fun _ h => .inl h, fun _ => rfl, fun y hy i hi _ _ _ _ => absurd hi (no y.1 y.2 i hy)⟩
  · unfold Gate.quorum at hl
    dsimp only at hl
    split_ifs at hl with c
    · cases hl
    · cases hl
      refine ⟨by simpa using c, ?_, fun x hx => ?_⟩
      · rw [List.map_map, List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {a b} ha hb lt => ?_) (List.Pairwise.filter _ hr)
        have ea : (ofLex a.1).1 = step := (of_decide_eq_true (List.mem_filter.1 ha).2).1
        have eb : (ofLex b.1).1 = step := (of_decide_eq_true (List.mem_filter.1 hb).2).1
        rcases Prod.Lex.lt_iff.1 lt with h | h
        · omega
        · exact h.2
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        have q := of_decide_eq_true (List.mem_filter.1 ha).2
        exact ⟨q.1 ▸ look_of_mem hr (k := a.1) (List.mem_filter.1 ha).1, q.2⟩

theorem kept : Kept := by
  intro P _ H st g AllSigned hr all
  refine ⟨fun c p b now hn hs x hx => ?_, fun step j b hb x hx => ?_, fun s p e now => ?_, fun step own t l hl x hx => ?_⟩
  · rcases ((signatures P g hr).1 H c p b now).2.2.1 x hx with h | ⟨y, hy, -, e, -, h⟩
    · exact all x h
    · rw [e, ← hs y hy]; exact h hn
  · rcases mem_put.1 hx with rfl | ⟨hx, -⟩
    exacts [hb, all x hx]
  · unfold Gate.judge
    split_ifs <;> exact all
  · exact all (toLex (step, x.1), x.2.1) (mem_of_look (((signatures P g hr).2 step own t l hl).2.2 x hx).1)

theorem entries : Entries := by
  rintro P _ g c pool p e now ⟨y, hy, h1, h2, h3⟩ x hx
  cases Option.mem_unique hy hx
  refine ⟨h1, h2, ?_⟩
  unfold Gate.judge
  cases o : e.place with
  | none =>
    rw [if_pos rfl]
    refine ⟨fun z => (by cases z), fun _ pool' e' he ⟨_, _, _, _, z⟩ => ?_⟩
    have he : e'.place = none := by simpa using he
    rw [he] at z
    exact z.2 (by simp [Gate.Spent, Gate.spend, look_put])
  | some v =>
    rw [o] at h3
    rw [if_neg (by simp)]
    split_ifs with q
    · exact ⟨fun _ => ⟨q, v, rfl, h3.1, h3.2.1⟩, fun z => absurd rfl z⟩
    · refine ⟨fun z => (by cases z), fun _ pool' e' he ⟨_, _, _, _, z⟩ => ?_⟩
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 he
      rw [hw] at z
      exact z.2.2 (by simp [Gate.Spent, Gate.spend, look_put])

end Refine.ChainDesk.Spec
