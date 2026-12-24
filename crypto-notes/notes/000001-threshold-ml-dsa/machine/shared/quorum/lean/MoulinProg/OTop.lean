import MoulinProg.ODid
import MoulinProg.SRead
/-! What the entries phase and free read of their input. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem shows_args {q : Lang.Proc} {xs : List Nat} {bs : List Vec} {R : Nat → (Nat → Vec) → Events → Prop} (h : q.Shows O xs bs R) :
    ∀ xs' bs', xs' = xs → bs' = bs → q.Shows O xs' bs' R := fun _ _ a b => a ▸ b ▸ h
theorem valsRead_some {n : Nat} {b : Bytes} {x : List FP} : valsRead n b = Option.some x ↔ x.length = n ∧ encP x = b := by
  unfold valsRead
  split
  · next h =>
    have s := choose_spec h
    exact ⟨fun e => Option.some.inj e ▸ s, fun e => congrArg _ (encP_inj (s.1.trans e.1.symm) (s.2.trans e.2.symm))⟩
  · next h => exact ⟨nofun, fun e => absurd ⟨x, e⟩ h⟩
theorem valsRead_len {n : Nat} {b : Bytes} {x : List FP} (h : valsRead n b = Option.some x) : b.length = lenP n := by
  have := valsRead_some.1 h
  rw [← this.2, length_encP, this.1]
theorem rest_slice {inp : Vec} {a m : Nat} (h : inp.size = a + m) : (slice inp a m).toList = inp.toList.drop a := by
  rw [toList_slice]; exact List.take_of_length_le (by rw [List.length_drop, length_toList']; omega)
theorem segP_vals {s : Vec} {n : Nat} (z : s.size = lenP n) : Rd.SegP s 0 n 0 16291530649 ↔ ∃ x, valsRead n s.toList = Option.some x := by
  refine exists_congr fun x => ?_
  rw [valsRead_some]
  refine and_congr_right fun l => ?_
  have le : (encP x).length = lenP n := by rw [length_encP, l]
  constructor
  · intro g
    have := g.1.2
    rw [le, cut, List.drop_zero, List.take_of_length_le (by rw [length_toList']; omega)] at this
    exact this.symm
  · intro g
    exact ⟨⟨by omega, by rw [le, cut, List.drop_zero, List.take_of_length_le (by rw [length_toList']; omega), g]⟩,
      fun y _ => ⟨Nat.zero_le _, val_lt y⟩⟩
theorem getD_any {a : Vec} {n d : Nat} (h : n < a.size) : a.toList.getD n d = rd a n := by
  have l : n < a.toList.length := by rw [length_toList']; exact h
  rw [← getD_toList, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l]; rfl
theorem headD_drop {a : Vec} {n d : Nat} (h : n < a.size) : (a.toList.drop n).headD d = rd a n := by
  rw [← getD_any (d := d) h, List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
theorem phaseAt_some {P : SP} {p : Nat} {x : RPhase × Nat} (h : phaseAt P p = Option.some x) :
    (P.phases[x.2]? = Option.some x.1 ∧ x.1.over = false) ∧ phNo x.1.I = p :=
  ⟨⟨(at_some h).1, (at_some h).2.1⟩, (at_some h).2.2⟩
theorem top_mates {U : Setup} {P : SP} {hd sx : Vec} (c : HCtx U P hd sx) : (mates U P.hd P.i).length + 1 = (U.par P.hd).S.length := by
  have nd : (U.par P.hd).S.Nodup := c.ok.S_sorted.imp fun x => Fin.ne_of_lt x
  have e : (U.par P.hd).S.filter (· ≠ P.i) = (U.par P.hd).S.erase P.i := by
    rw [nd.erase_eq_filter]; exact List.filter_congr fun x _ => by by_cases e : x = P.i <;> simp [e]
  have := List.length_pos_of_mem c.batch.2
  rw [mates, e, List.length_erase_of_mem c.batch.2]; omega
theorem out_extra (l : List Bytes) : outOf (.msg {} [] l) = l.flatten := by
  have e : ids.flatMap (fun _ => ([] : Bytes)) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  have n : body .nil = [] := rfl
  simp only [outOf, encM, n, e, List.nil_append, List.append_nil, List.flatMap_nil]
/-- A step without bytes changes nothing. -/
theorem steps_nil {o : Ops} {U : Setup} {P : SP} {rid : Y} {cs : List Common} {k : Key} {φ : RPhase} {t r : Nat}
    (h : 0 < (mates U P.hd P.i).length) : steps o U P rid cs k φ t r [] = Spec.still P := by
  unfold steps
  dsimp only
  split
  · exact if_neg (by rw [List.length_nil]; omega)
  split
  · split
    · next ys e => have := valsRead_len e; unfold lenP at this; simp only [List.tail_nil, List.length_nil] at this; omega
    · rfl
  split
  · rfl
  · split
    · next y e =>
      have := congrArg List.length (read_some.2 y e).2
      simp [Plan.wire, encC, encV, length_le] at this
    · rfl
theorem did_still {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {rid : Y} {pub sec : Vec} {a : Moulin.Entry} (h : Up W U o P rid pub sec) :
    Did W U o a (Spec.still P) pub pub sec 0 [] :=
  ⟨⟨[], rfl, List.nil_prefix⟩, rfl, has_iff.2 ⟨by have := h.st.sizes.2.2.1; show _ + 0 ≤ _; omega, nofun⟩, rfl, nofun, h.st.four, rfl, h.rep⟩
end Threshold.JPf
