import Refine.Frazil.Statement.Ready
import Refine.Frazil.Proof.Honest.Commit
import Refine.Frazil.Proof.Garble.Send
/-! # Commit at all holders -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk Holder
open Refine.SeedEngine.Batch.Proof
open Common (Bytes Vec)

namespace Gather
theorem fold_parts {α σ : Type} (f : α → ℕ → σ → Option (Bytes × σ)) : ∀ (l : List α) (k : ℕ) (s r : Bytes × σ),
    (l.zipIdx k).foldlM (fun s x => (f x.1 x.2 s.2).map fun r => (s.1 ++ r.1, r.2)) s = some r →
    ∃ (m : ℕ → Bytes) (h : ℕ → σ), h 0 = s.2 ∧ (∀ a, ∀ x ∈ l[a]?, f x (k + a) (h a) = some (m a, h (a + 1))) ∧
      r.1 = s.1 ++ ((List.range l.length).map m).flatten
  | [], _, s, r, e => by cases e; exact ⟨fun _ => [], fun _ => s.2, rfl, by simp, by simp⟩
  | x :: l, k, s, r, e => by
    rw [List.zipIdx_cons, List.foldlM_cons] at e
    obtain ⟨_, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨m, h, h0, hm, hr⟩ := fold_parts f l _ _ _ e
    refine ⟨fun a => a.casesOn z.1 m, fun a => a.casesOn s.2 h, rfl, fun a y hy => ?_, ?_⟩
    · rcases a with _ | a
      · cases Option.some.inj hy
        show f x k s.2 = some (z.1, h 0)
        rw [h0]; exact e2
      · have := hm a y (by simpa using hy)
        rwa [Nat.add_right_comm, Nat.add_assoc] at this
    · rw [hr, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons, List.append_assoc]; rfl
theorem flat_length {m : ℕ → Bytes} {len : ℕ → ℕ} : ∀ A, (∀ a < A, (m a).length = len a) →
    ((List.range A).map m).flatten.length = ∑ i ∈ Finset.range A, len i
  | 0, _ => rfl
  | A + 1, h => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, flat_length A fun a ha => h a (by omega), Finset.sum_range_succ]
    simp [h A]
theorem flat_cut {m : ℕ → Bytes} {len : ℕ → ℕ} {a : ℕ} : ∀ A rest, (∀ a < A, (m a).length = len a) → a < A →
    ((((List.range A).map m).flatten ++ rest).drop (∑ i ∈ Finset.range a, len i)).take (len a) = m a
  | A + 1, rest, h, ha => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.append_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with c | rfl
    · exact flat_cut A _ (fun a ha => h a (by omega)) c
    · rw [List.drop_left' (flat_length a fun i hi => h i (by omega))]
      simp [← h a ha]
theorem mapM_ok {β ε : Type} (f : ℕ → Except ε β) (g : ℕ → β) : ∀ {l : List ℕ}, (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_ok f g fun x hx => h x (by simp [hx])]; rfl
theorem mapM_some {f : ℕ → Option Bytes} : ∀ {l : List ℕ} {r}, l.mapM f = some r → r = l.map (fun a => (f a).getD []) ∧ ∀ a ∈ l, f a = some ((f a).getD [])
  | [], _, e => by cases e; exact ⟨rfl, nofun⟩
  | x :: l, _, e => by
    rw [List.mapM_cons] at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, e1, r', e2, rfl⟩ := e
    obtain ⟨a, c⟩ := mapM_some e2
    exact ⟨by simp [e1, a], fun z hz => (List.mem_cons.1 hz).elim (fun k => by simp [k, e1]) (c z)⟩
theorem attempt_length {sh : key.Share} (hp : Listed sh.group.profile) {t x a seed h y} (e : attemptMessage sh t x a seed h = some y) :
    y.1.length = commitBytes sh.group.profile a sh.me.val := by
  obtain ⟨u, eu, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨v, ev, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [if_neg (hp.bare.pulls 3), List.length_append, Codes.pack_length, Codes.pack_length, List.length_map, (Commit.part_facts _ _ _ _ _ _ _ _ hp eu).length,
    (Commit.part_facts _ _ _ _ _ _ _ _ hp ev).length, commitBytes, wideBytes, if_neg (hp.bare.pulls 3)]
  rfl
theorem cut_all {n : ℕ} (y u : ℕ → Bytes) (f : ℕ → Bytes → Bytes) (h : ∀ j < n, f j (y j) = u j) :
    ((List.range n).map y).mapIdx f = (List.range n).map u :=
  List.ext_getElem (by simp) fun j _ hj => by simpa using h j (by simpa using hj)
end Gather
open Gather

theorem gathers_holds : Gathers := by
  intro aes g b s made fresh y γ o p n layer G hp new H
  let A := o.attempts.val
  have parts : ∀ j, ∃ (m : ℕ → Bytes) (h : ℕ → Heads), j < n → h 0 = (fun _ => 0) ∧
      (∀ a, ∀ x ∈ (made j).nonces.val[a]?, attemptMessage (s j).share (commitTape (s j).share (layer j) γ) x a
        (x.seed.elim (freshSeed (s j).share "frazil/noise" (fresh j) γ a) (bytes ·.val)) (h a) = some (m a, h (a + 1))) ∧
      (y j).1 = ((List.range A).map m).flatten ++ ((List.range A).map fun a => if Three p then [] else ((G j).sent a).getD []).flatten ∧
      (¬ Three p → ∀ a < A, (G j).sent a = some (((G j).sent a).getD [])) := fun j => by
    by_cases hj : j < n
    swap
    · exact ⟨default, default, fun c => absurd c hj⟩
    obtain ⟨h1, -, plain, h3, h4, h5, -, e⟩ := H j hj
    simp only [committed, ownOf, plain, Option.map_none, Option.elim_none] at e
    obtain ⟨u, eu, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 eu
    obtain ⟨m, h, k0, k1, k2⟩ := fold_parts (fun x a h => attemptMessage (s j).share (commitTape (s j).share _ _) x a
      (x.seed.elim (freshSeed (s j).share "frazil/noise" (fresh j) _ a) (bytes ·.val)) h) _ 0 _ _ er
    simp only [Nat.zero_add, h1, h5] at k1
    rw [h3.nonces.1, h4, List.nil_append] at k2
    rw [h1] at e
    refine ⟨m, h, fun _ => ⟨k0, k1, ?_⟩⟩
    split at e <;> rename_i c
    · rw [← Option.some.inj e]
      exact ⟨by simp [k2, show Three p from c, A], fun k => absurd c k⟩
    · obtain ⟨v, ev, e⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨L, eL, rfl⟩ := Option.map_eq_some_iff.1 ev
      obtain ⟨q1, q2⟩ := Gather.mapM_some eL
      dsimp only at q1 q2
      rw [h4] at q1 q2
      rw [← e]
      exact ⟨by simp only [k2, q1, show ¬ Three p from c, if_false]; rfl, fun _ a ha => q2 a (List.mem_range.2 ha)⟩
  choose m h P using parts
  have some' : ∀ a < A, ∀ j < n, ∃ x, (made j).nonces.val[a]? = some x := fun a ha j hj =>
    ⟨_, List.getElem?_eq_getElem (by rw [(H j hj).2.2.2.1.nonces.1, (H j hj).2.2.2.2.1]; exact ha)⟩
  have : ∀ a, ∃ x : a < A → ℕ → items.Nonce, ∀ ha : a < A, ∀ j < n, (made j).nonces.val[a]? = some (x ha j) := fun a => by
    by_cases ha : a < A
    · obtain ⟨z, -⟩ := some' a ha 0 (by have := hp.sizes; simp only [n]; omega)
      refine ⟨fun _ j => ((made j).nonces.val[a]?).getD z, fun _ j hj => ?_⟩
      obtain ⟨x, e⟩ := some' a ha j hj
      simp only [e, Option.getD_some]
    · exact ⟨fun c => absurd c ha, fun c => absurd c ha⟩
  choose x nonce using this
  have own : ∀ j < n, (s j).share.group = g ∧ (s j).share.me.val = j := fun j hj => ⟨(H j hj).1, (H j hj).2.1⟩
  have one := fun a (ha : a < A) (sym : ∀ j < n, ∀ l < n, h j a l = h l a j) =>
    (commits_holds g (fun j => (s j).share) (x a ha) hp own).1 layer γ a _ (h · a) (fun j => (m j a, h j (a + 1)))
      fun j hj => ⟨fun l hl => ⟨(H j hj).2.2.2.2.2.2.1 l hl, sym j hj l hl⟩, (P j hj).2.1 a _ (nonce a ha j hj)⟩
  have sym : ∀ a ≤ A, ∀ j < n, ∀ l < n, h j a l = h l a j := fun a => by
    induction a with
    | zero => intro _ j hj l hl; rw [(P j hj).1, (P l hl).1]
    | succ a ih => exact fun ha => (one a ha (ih (by omega))).1
  have len1 : ∀ j < n, ∀ a < A, (m j a).length = commitBytes p a j := fun j hj a ha => by
    have := attempt_length (by rw [(own j hj).1]; exact hp) ((P j hj).2.1 a _ (nonce a ha j hj))
    rwa [(own j hj).1, (own j hj).2] at this
  let v j a : Bytes := if Three p then [] else ((G j).sent a).getD []
  have len2 : ∀ j < n, ∀ a < A, (v j a).length = secondBytes p o a j := fun j hj a ha => by
    unfold secondBytes
    simp only [v]
    split <;> rename_i c
    · rfl
    · obtain ⟨h1, h2, -, h3, h4, -⟩ := H j hj
      have e1 : (G j).p = p := by show (s j).share.group.profile = _; rw [h1]
      have e2 : (G j).me = j := h2
      have := sent_length (G j) (by rw [e1]; exact ⟨hp, c⟩) (by rw [e1, e2]; exact h3) (by rw [e1, e2]; exact hj)
        (show a < (made j).order.attempts.val by rw [h4]; exact ha) ((P j hj).2.2.2 c a ha)
      rwa [e1, e2, show (G j).made.order = o from h4] at this
  have cut1 : ∀ a < A, ((List.range n).map (y · |>.1)).mapIdx (fun j z => (z.drop (termsFrom p a j)).take (commitBytes p a j)) =
      (List.range n).map (m · a) := fun a ha => cut_all _ _ _ fun j hj => by
    rw [(P j hj).2.2.1]; exact flat_cut A _ (len1 j hj) ha
  have cut2 : ∀ a < A, ((List.range n).map (y · |>.1)).mapIdx (fun j z => (z.drop (tablesFrom p o a j)).take (secondBytes p o a j)) =
      (List.range n).map (v · a) := fun a ha => cut_all _ _ _ fun j hj => by
    rw [(P j hj).2.2.1, tablesFrom, ← List.drop_drop,
      List.drop_left' (i := termsFrom p o.attempts.val j) (flat_length A (len1 j hj))]
    simpa using flat_cut A [] (len2 j hj) ha
  have at' : ∀ (w : ℕ → Bytes), ∀ j < n, ((List.range n).map w)[j]! = w j := fun w j hj => by
    rw [getElem!_pos _ j (by simpa using hj), List.getElem_map, List.getElem_range]
  have each : ∀ a, ∃ k : Desk.Held, a < A → keptAt g γ o ((List.range n).map (y · |>.1)) a = .ok k ∧
      addParts g a ((List.range n).map (m · a)) = .ok (k.e, k.w) ∧ if Three p then k.tables = none
      else ∃ T, keepParts p o.turn.val a ((List.range n).map (v · a)) = .ok T ∧ k.tables = some T := fun a => by
    by_cases ha : a < A
    swap
    · exact ⟨⟨0, 0, [], none⟩, fun c => absurd c ha⟩
    obtain ⟨e, w, q, -⟩ := (one a ha (sym a ha.le)).2
    replace q : addParts g a ((List.range n).map (m · a)) = .ok (e, w) := q
    unfold keptAt
    by_cases c : Three p
    · exact ⟨⟨e, w, _, none⟩, fun _ => ⟨by simp only [cut1 a ha, p, q, show Three g.profile from c, if_true]; rfl, q, by rw [if_pos c]⟩⟩
    · obtain ⟨T, eT⟩ : ∃ T, keepParts p o.turn.val a ((List.range n).map (v · a)) = .ok T :=
        ⟨_, if_pos ⟨by simp [n], fun j hj => by rw [at' _ j hj, len2 j hj a ha, secondBytes, if_neg c]⟩⟩
      exact ⟨⟨e, w, _, some T⟩, fun _ => ⟨by simp only [cut1 a ha, cut2 a ha, p, q, eT, show ¬ Three g.profile from c, if_false]; rfl, q,
        by rw [if_neg c]; exact ⟨T, eT, rfl⟩⟩⟩
  choose k K using each
  have all := mapM_ok (keptAt g γ o ((List.range n).map (y · |>.1))) k (l := List.range A) fun a ha => (K a (List.mem_range.1 ha)).1
  unfold Board.committed Board.add
  rw [if_pos new]
  dsimp only
  rw [if_pos ⟨by simp [n, p], fun j hj => by
    rw [at' _ j hj, (P j hj).2.2.1, List.length_append, flat_length A (len1 j hj), flat_length A (len2 j hj)]; rfl⟩, all]
  refine ⟨_, _, rfl, fun a ha => ⟨k a, ?_, ⟨_, (h · a), fun j => (m j a, h j (a + 1)), (K a ha).2.1, fun j hj =>
    ⟨nonce a ha j hj, sym a ha.le j hj, (P j hj).2.1 a _ (nonce a ha j hj)⟩⟩, ?_⟩⟩
  · have : b.batches.find? (·.digest = γ) = none := List.find?_eq_none.2 fun t ht c =>
      new t ht (of_decide_eq_true c ▸ List.take_prefix ..)
    simp [Board.kept, List.find?_append, this, A, ha]
  · have := (K a ha).2.2
    split <;> rename_i c
    · rwa [if_pos c] at this
    · rw [if_neg c] at this
      obtain ⟨T, e1, e2⟩ := this
      refine ⟨_, T, e1, e2, fun j hj => ?_⟩
      rw [List.getElem?_map, List.getElem?_range hj, (P j hj).2.2.2 c a ha]
      simp [v, c]

end Refine.Frazil.Honest
