import Refine.MoulinMajorityFull.Proof.QuorumLoops
import Refine.MoulinMajorityFull.Proof.Stream
import Refine.MoulinMajorityFull.Proof.WireFieldTakers
open Common MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Loops
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority Refine.MoulinMajorityFull
variable {G : Setup}

theorem widerOf_self (s : quorum.Side) : widerOf s s = s := by cases s <;> rfl
theorem wider_eq (a b : quorum.Side) : wire.wider a b = ok (widerOf a b) := by cases a <;> cases b <;> rfl

def sidesOf (l : List wire.Field) : List quorum.Side := (l.filter (·.from ≠ .Coordinator)).map (·.from)
def stOf : List quorum.Side → quorum.Side × Bool
  | [] => (.Old, true)
  | h :: r => ((h :: r).foldl widerOf h, false)
theorem stOf_append (L : List quorum.Side) (s : quorum.Side) :
    stOf (L ++ [s]) = if (stOf L).2 then (s, false) else (widerOf (stOf L).1 s, false) := by
  cases L <;> simp [stOf, List.foldl_append, widerOf_self]
theorem sidesOf_coordinator (l : List wire.Field) (f : wire.Field) (h : f.from = .Coordinator) : sidesOf (l ++ [f]) = sidesOf l := by
  simp [sidesOf, List.filter_append, h]
theorem sidesOf_other (l : List wire.Field) (f : wire.Field) (h : f.from ≠ .Coordinator) :
    sidesOf (l ++ [f]) = sidesOf l ++ [f.from] := by
  simp [sidesOf, List.filter_append, h]
theorem sendersOf_eq (l : List wire.Field) : sendersOf l = (stOf (sidesOf l)).1 := by
  show (sidesOf l).foldl widerOf ((sidesOf l).headD .Old) = _
  generalize sidesOf l = L
  cases L <;> rfl

theorem senders_spec' (cs : Slice wire.Field) : wire.senders cs ⦃ s => s = sendersOf cs.val ⦄ := by
  unfold wire.senders wire.senders_loop
  refine loop.spec_decr_nat (fun x => cs.val.length - x.2.2.val) (fun x => x.2.2.val ≤ cs.val.length ∧
    (x.1, x.2.1) = stOf (sidesOf (cs.val.take x.2.2.val))) _ _ _ ?_ ⟨by simp, by simp [sidesOf, stOf]⟩
  rintro ⟨g, first, i⟩ ⟨a1, a2⟩
  unfold wire.senders_loop.body
  dsimp only at *
  split
  · rename_i hi
    have hi' : i.val < cs.val.length := by scalar_tac
    have tk : cs.val.take (i.val + 1) = cs.val.take i.val ++ [cs.val[i.val]] := List.take_succ_eq_append_getElem hi'
    step*
    subst f_post
    cases hfr : ((cs.val)[i.val]).from
    case Coordinator =>
      step*
      split
      · simp only [bind_tc_ok]
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i2_post, tk, sidesOf_coordinator _ _ hfr, ← a2]
      · rename_i h; exact absurd trivial h
    all_goals
      have ho : ((cs.val)[i.val]).from ≠ .Coordinator := by rw [hfr]; nofun
      step*
      split
      · rename_i h; exact absurd h (by simp)
      · cases first <;> simp only [bind_tc_ok, Bool.false_eq_true, if_false, if_true, wider_eq] <;> step* <;>
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩ <;>
          rw [i2_post, tk, sidesOf_other _ _ ho, stOf_append, ← a2, hfr] <;> simp
  · rename_i hi
    have hi' : ¬ i.val < cs.val.length := by scalar_tac
    simp only [spec_ok]
    rw [sendersOf_eq, ← List.take_of_length_le (show cs.val.length ≤ i.val by omega), ← a2]

variable {cr : quorum.Quorum} {t : MoulinMajority.Task G}
theorem tag_val : wire.TAG.val = 32 := by simp [wire.TAG]
theorem sideParties_length_le (s : quorum.Side) : (sideParties t s).length ≤ (allParties t).length := by
  rw [← placesOf_parties t s]
  simp only [List.length_take, List.length_drop]
  exact le_trans (min_le_right _ _) (by simp [allParties])

theorem tags_in_spec' (hc : QuorumIs cr t) (hs : Small t) (hb : 32 * (allParties t).length ≤ Usize.max) (c : wire.Field)
    (p : Usize) : c.tags_in cr p ⦃ r => r.val = if (∃ w, routeOf c = .Echo w ∨ routeOf c = .Spread w) ∧ inSide t c.from p.val
      then 32 * ((targetParties t c.to).length - if inTarget t c.to p.val then 1 else 0) else 0 ⦄ := by
  unfold wire.Field.tags_in
  refine spec_bind (route_is c) fun r hr => ?_
  subst hr
  have hl : (targetParties t c.to).length ≤ (allParties t).length := by have := targetOf_le t c.to; rw [targetParties_length]; omega
  have ot (h : routeOf c ≠ .Dealt) := other_takers_spec' hc hs c h p
  generalize routeOf c = r at ot ⊢
  cases r
  all_goals step*
  case Echo w | Spread w =>
    split
    · refine spec_bind (show c.sends cr p ⦃ b => b = decide (inSide t c.from p.val) ⦄ from by
        unfold wire.Field.sends; exact quorum_has_spec hc hs c.from p) fun b hb' => ?_
      subst hb'
      split
      · rename_i hin
        have hin' : inSide t c.from p.val := by simpa using hin
        refine spec_bind (ot nofun) fun k hk => ?_
        have : k.val ≤ (allParties t).length := by rw [hk]; omega
        have hm : wire.TAG.val * k.val ≤ Usize.max := by rw [tag_val]; omega
        step*
        rw [if_pos ⟨⟨w, by simp⟩, hin'⟩, r_post, tag_val, hk]
      · rename_i hin
        have hin' : ¬ inSide t c.from p.val := by simpa using hin
        simp [hin']
    · rename_i h; exact absurd trivial h
  all_goals
    split
    · rename_i h; exact absurd h (by simp)
    · simp only [bind_tc_ok]
      split
      · rename_i h; exact absurd h (by simp)
      · simp

theorem cut_bytes_iff (n : ℕ) : ∀ (k : ℕ) (d : Bytes), (∃ p : List Bytes, p.flatten = d ∧
    List.Forall₂ (fun x y => ∃ v e, y = MoulinMajority.pack x.1 v ++ e ∧ e.length = x.2) (List.replicate k (([] : Form), n)) p) ↔
      d.length = k * n
  | 0, d => by
    simp only [List.replicate_zero, List.forall₂_nil_left_iff, exists_eq_right, List.flatten_nil, Nat.zero_mul,
      List.length_eq_zero_iff]
    exact eq_comm
  | k + 1, d => by
    rw [List.replicate_succ]
    constructor
    · rintro ⟨_ | ⟨y, p⟩, rfl, h⟩
      · cases h
      · cases h with
        | cons h1 h2 =>
          obtain ⟨v, e, rfl, he⟩ := h1
          have := (cut_bytes_iff n k p.flatten).1 ⟨p, rfl, h2⟩
          simp only [List.flatten_cons, List.length_append] at *
          rw [he, this, Nat.succ_mul]; omega
    · intro hl
      obtain ⟨p, hp, h2⟩ := (cut_bytes_iff n k (d.drop n)).2 (by simp [hl, Nat.succ_mul])
      refine ⟨d.take n :: p, by rw [List.flatten_cons, hp, List.take_append_drop], .cons ⟨0, d.take n, by simp [MoulinMajority.pack], ?_⟩ h2⟩
      simp [hl, Nat.succ_mul]

theorem cut_head_bytes (x : Form × ℕ) (hx : x.2 = 0) (k n : ℕ) (d : Bytes) :
    (cutBy (x :: List.replicate k ([], n)) d).isSome ↔
      (∃ v, d.take x.1.size = MoulinMajority.pack x.1 v) ∧ (d.drop x.1.size).length = k * n := by
  rw [cut_isSome_iff]
  constructor
  · rintro ⟨_ | ⟨y, p⟩, hp, h⟩
    · cases h
    · cases h with
      | cons h1 h2 =>
        obtain ⟨v, e, hy, he⟩ := h1
        rw [hx] at he
        obtain rfl : e = [] := List.length_eq_zero_iff.1 he
        rw [List.append_nil] at hy
        subst hy
        rw [List.flatten_cons] at hp
        subst hp
        have hl := Byte.pack_length x.1 v
        rw [List.take_left' hl, List.drop_left' hl]
        exact ⟨⟨v, rfl⟩, (cut_bytes_iff n k _).1 ⟨p, rfl, h2⟩⟩
  · rintro ⟨⟨v, hv⟩, hl⟩
    obtain ⟨p, hp, h2⟩ := (cut_bytes_iff n k _).2 hl
    exact ⟨d.take x.1.size :: p, by rw [List.flatten_cons, hp, List.take_append_drop], .cons ⟨v, [], by rw [hv, List.append_nil], by rw [hx]; rfl⟩ h2⟩

end Refine.MoulinMajorityFull.Loops
