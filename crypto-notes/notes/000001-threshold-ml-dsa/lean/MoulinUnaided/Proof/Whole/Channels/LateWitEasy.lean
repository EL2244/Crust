import Moulin.Proof.Engine.Inner
import MoulinUnaided.Proof.Whole.Channels.ComBase
import MoulinUnaided.Proof.Whole.Channels.LateWit
import MoulinUnaided.Whole.Commit.Check
open Moulin.Engine MoulinUnaided.Whole.CheckLayer
noncomputable section
open Classical Finset
namespace MoulinUnaided.Whole.LatticeCommit
theorem place_listing (K : ComKey) (o : Fin 4 → Piece × Bits) (n : Fin 4) :
    ((listing K o).drop (1792 * n)).take 1792 = (com K (digits (o n).1.val) (o n).2).list := by
  rw [listing, drop_take_flatMap (m := 1792) _ (fun _ => Value.list_length _) _ _ (by simp)]
  simp only [List.getElem_ofFn, Fin.eta]
theorem listing_length (K : ComKey) (o : Fin 4 → Piece × Bits) : (listing K o).length = 7168 := by
  simp [listing, List.ofFn_succ, Value.list_length]
theorem entry_listing {G : Setup} {t : Moulin.Engine.Task G} {j e} (hj : j ∈ Echo.pieces t e) (K : ComKey) (o : Fin 4 → Piece × Bits) :
    entry e (own t j (listing K o)) = (com K (digits (o (number e)).1.val) (o (number e)).2).list := by
  have l := listing_length K o
  rw [← place_listing]
  generalize listing K o = m at l
  have old {n : ℕ} (hn : n < 3) (x : List ℕ) : ((m.take 5376 ++ x).drop (1792 * n)).take 1792 = (m.drop (1792 * n)).take 1792 := by
    rw [List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega), List.drop_take, List.take_take,
      min_eq_left (by omega)]
  cases e
  case four =>
    rw [entry, own, if_pos (show number .four = 3 from rfl), if_pos (show j ∈ t.new from hj), List.length_append, List.length_drop, l,
      show 7168 - 5376 = 1792 from rfl, Nat.add_sub_cancel, List.drop_left]
    rfl
  all_goals rw [entry, own, if_neg (by decide), if_pos (show j ∈ t.old from hj)]; exact old (by decide) _
theorem own_both {G : Setup} {t : Moulin.Engine.Task G} {j} (h : j ∈ t.old) (h' : j ∈ t.new) (l : List ℕ) : own t j l = l := by
  rw [own, if_pos h, if_pos h', List.take_append_drop]
theorem opening_take (y : Piece × Bits) : (opening y).take 256 = (digits y.1.val).list := List.take_left' (Digits.list_length _)
theorem opening_drop (y : Piece × Bits) : (opening y).drop 256 = y.2.list := List.drop_left' (Digits.list_length _)
theorem tests : Tests := by
  refine ⟨fun K o ho => ?_, fun G K u j e d r o h1 h2 => ⟨⟨fun i hi => ⟨d, rfl, ?_⟩, fun _ i hi => ?_⟩, sum_congr rfl fun i hi => ?_⟩, ?_⟩
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    simp only [listing, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil]
  · rw [h2 i hi, (h1 i (mem_sdiff.1 hi).1).2]
  · rw [(h1 i hi).1, (h1 i hi).2, entry_listing hi, opening_take, opening_drop]
    exact ⟨_, rfl, opens_com ..⟩
  · rw [(h1 i hi).2, opening, piece_digits]
  · rintro a ha b hb h
    cases a <;> cases b <;> first | rfl | exact absurd rfl ha | exact absurd rfl hb | cases h
end MoulinUnaided.Whole.LatticeCommit

namespace MoulinUnaided.Whole.Pairwise
theorem pairs_hold : Pairs := fun G T N K f k s s' label h1 h2 h => by
  have ne : s.sender ≠ s.receiver := s.1.2.2.2
  have c : ctx s.sender s.receiver (k.table s).1 (k.table s').1 = ctx s'.sender s'.receiver (k.table s').1 (k.table s).1 := by
    rw [← h1, ← h2, ctx, ctx]
    rcases lt_or_gt_of_ne ne with l | l
    · rw [if_pos l, if_neg l.not_gt]
    · rw [if_neg l.not_gt, if_pos l]
  simp only [paired]
  rw [← c, add_comm]
  congr 1
  · rw [h1, h s', ← h1, ← h2]
  · rw [← h2, h s, ← h1]
theorem seats_hold : Seats := fun G t => by
  refine ⟨fun e he => ?_, fun e he => ?_, fun n => ?_, fun i hi j hj => ?_, fun i hi j hj ne => ⟨ne, mem_union_right _ hi, .inl hi⟩,
    fun ρ h => by simp [Task.old, Task.new, Task.to, h]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact Subset.rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact Subset.rfl
  · rcases n with e | e <;> cases e <;> simp [senders, testers, Echo.senders]
  · exact ⟨fun h => ⟨h.1.symm, hj, h.2.2.symm⟩, fun h => ⟨h.1.symm, hi, h.2.2.symm⟩⟩
end MoulinUnaided.Whole.Pairwise

namespace MoulinUnaided.Whole.DigestLayer
theorem lookup_map {β γ : Type} [BEq β] [LawfulBEq β] (f : β → γ) {j : β} : ∀ {l : List β}, j ∈ l → (l.zip (l.map f)).lookup j = some (f j)
  | a :: l, h => by
    by_cases e : j = a
    · subst e; simp
    · simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_false_of_ne e]
      exact lookup_map f ((List.mem_cons.1 h).resolve_left e)
theorem handed : Handed := fun G It Pad Share Long σ Q R _ _ _ _ _ _ A B => by
  refine ⟨fun ⟨t, l⟩ ⟨t', l'⟩ ρ hh hn h => ?_, fun b y d r ns hh ho => ?_, fun t ns j hj => lookup_map ns ?_⟩
  · obtain rfl : t = t' := Digest.fst_of_near hn
    have hl : nearAll t l = nearAll t l' := by
      obtain ⟨k⟩ := t
      cases k <;> first | exact (Prod.mk.inj hn).2 | cases hh
    refine congrArg (ρ, ·) ?_
    simp only [Hold.parts, List.map_nil, List.nil_append]
    replace hh : Reshares t := hh
    replace h : ∀ r l₁, r :: l₁ <:+ l → r.handle = A.of (.rest (A.rest ρ.1 l₁.length (valued t ρ (l₁ = []) r))) := h
    clear hn
    induction l generalizing l' with
    | nil => cases l'; exacts [rfl, nomatch hl]
    | cons r l ih =>
      rcases l' with _ | ⟨r', l'⟩
      · cases hl
      obtain ⟨e1, e2⟩ := List.cons.inj hl
      have len {o o'} (a b : List (Common G)) (e : nearAll t a = nearAll t b) : (before (It := It) t ρ o a).length = a.length ∧
          (before (It := It) t ρ o' b).length = a.length ∧ a.length = b.length := by
        have one {o} (a : List (Common G)) : (before (It := It) t ρ o a).length = a.length := by
          induction a with | nil => rfl | cons _ _ ih => exact congrArg (· + 1) ih
        have := congrArg List.length e
        rw [nearAll_length, nearAll_length] at this
        exact ⟨one a, (one b).trans this.symm, this⟩
      obtain ⟨a1, a2, a3⟩ := len (o := true) (o' := false) l l' e2
      have first : (l = []) = (l' = []) := by rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, a3]
      rw [← a3] at e1
      simp only [before, links, a1, a2, link, valued, Sum.getRight?_inl, Option.join_none, Option.bind_none, if_pos hh, if_true,
        Bool.false_eq_true, if_false, Option.getD_none, Option.getD_some, ih l' e2 fun r l' s => h r l' (s.trans (List.suffix_cons _ _))]
      have hd : r'.handle = r.handle := by
        rcases hk : l.length with _ | _ | _ | _ | n <;> rw [hk] at e1 <;> exact (congrArg Common.handle e1).symm
      rw [hd, h r l (List.suffix_refl _), ← first]
      congr 2
      simp only [near]
      rcases hk : l.length with _ | _ | _ | _ | n <;> rw [hk] at e1
      · have := congrArg Common.aux e1
        simp only [Common.near, List.length_eq_zero_iff.1 hk, if_true] at this ⊢
        rw [this]
      all_goals
        have ne : l ≠ [] := fun e => by simp [e] at hk
        simp only [Common.near, Common.mk.injEq, Body.mk.injEq, if_neg ne] at e1 ⊢
        simp_all
  · simp only [Book.rewrite, hh, not_true, if_false, if_pos ho, valued]
    congr 5
    split <;> rfl
  · simp only [parties, List.mem_append, mem_sort, mem_sdiff]
    rw [mem_union] at hj
    tauto
end MoulinUnaided.Whole.DigestLayer

namespace MoulinUnaided.Whole.BaseLayer
open Shared.Games MoulinUnaided.Box MoulinUnaided.Join
theorem up_none {G : Box.Setup} (x : Item G) : up 0 x = x := by
  cases x <;> first | rfl | simp [up, valued]
end MoulinUnaided.Whole.BaseLayer
