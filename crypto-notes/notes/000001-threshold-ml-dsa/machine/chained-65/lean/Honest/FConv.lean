import Honest.FGen
import Model.PR.Facts
/-! The Sum of round 24. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

theorem wt_all {p : Nat} [FermatPrime p] {R : Par} (ok : R.Ok) (d : Distinct (placePt : Place → Zp p) R.S) (hk : R.kind = .keygen)
    {s : Place → Zp p} {v : Zp p} (f : Fit placePt R.f R.S s v) : lsum R.S (fun i => R.wt placePt i * s i) = v := by
  have eD : R.D = R.S.take (2 * R.f + 1) := by unfold Par.D; rw [if_neg (by rw [hk]; decide)]
  have sub : R.D ⊆ R.S := by rw [eD]; exact List.take_subset _ _
  have nd := (grp_S ok).nodup
  have dD : Distinct (placePt : Place → Zp p) R.D := by rw [eD]; exact d.take _
  have l : R.f + 1 ≤ R.D.length := by rw [eD, List.length_take]; have := ok.S_len; omega
  rw [← Share.wt_fit dD (f.subset sub) l, lsum_subset nd dD.nodup sub fun a _ ha => by unfold Par.wt; rw [if_neg ha]; grind]
  exact lsum_congr fun i hi => by unfold Par.wt Share.wt; rw [if_pos hi]
theorem cast_sum {p : Nat} [FermatPrime p] (l : List Place) (w : Place → Int) : lsum l (fun i => (w i : Zp p)) = (((l.map w).sum : Int) : Zp p) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsum_cons, ih, List.map_cons, List.sum_cons, Lean.Grind.Ring.intCast_add]
theorem pads_zero {F : Type} [Lean.Grind.Field F] {st : Lab → Place → Place → Nat → F} {sv : Place → Lab → Place → Place → Nat → F}
    (h : ∀ i, Reads i st (sv i)) (l : Lab) (G : List Place) (n : Nat) : lsum G (fun i => padAt (sv i) l G i n) = 0 := by
  rw [lsum_congr fun i _ => (h i).padAt l G n]; exact pad_sum _ _ _
theorem sumV_len (G : List Place) (len : Nat × Nat) (x : Place → Vec) : (sumV G len x).Len len := ⟨PB.Alg.tab_len .., PB.Alg.tab_len ..⟩
theorem conv_len {R : Par} (hk : R.kind = .keygen) (v : View) (i : Place) (z : Sec) : (R.conv v i z).Len (2865, 2865) := by
  unfold Par.conv; rw [if_pos hk, PR.addPad_tab, PR.addPad_tab]; unfold Vec.Len; simp only [PB.Alg.tab_len, and_self]
theorem sumV_get (G : List Place) (len : Nat × Nat) (x : Place → Vec) (n : Nat) :
    (n < len.1 → (sumV G len x).p.getD n 0 = lsum G fun i => (x i).p.getD n 0) ∧ (n < len.2 → (sumV G len x).q.getD n 0 = lsum G fun i => (x i).q.getD n 0) :=
  ⟨fun h => (PB.Alg.tab_getD ..).trans (if_pos h), fun h => (PB.Alg.tab_getD ..).trans (if_pos h)⟩
theorem conv_get {R : Par} (hk : R.kind = .keygen) (v : View) (i : Place) (z : Sec) {n : Nat} (hn : n < 2865) :
    (R.conv v i z).p.getD n 0 = (R.wt ptP i * z.p (if n < 2816 then n else 4494 + (n - 2816)) - ((Par.wide v n : Int) : FP)) + padAt v.s.p .late R.S i n ∧
    (R.conv v i z).q.getD n 0 = (((Par.wide v n : Int) : Fq) - R.wt ptQ i * z.q n) + padAt v.s.q .late R.S i n := by
  unfold Par.conv; rw [if_pos hk, PR.addPad_tab, PR.addPad_tab]
  simp only [PB.Alg.tab_getD, if_pos hn, and_self]
theorem conv_sum {R : Par} (ok : R.Ok) (hk : R.kind = .keygen) (ω : Om) {O : Place → Sec} {a : Sec} (fit : FitS R.f R.S O a) :
    (∀ n, n < 2865 → (sumV R.S (2865, 2865) fun i => R.conv (vw ω i) i (O i)).p.getD n 0 =
      a.p (if n < 2816 then n else 4494 + (n - 2816)) - (((R.S.map fun i => Par.wide (vw ω i) n).sum : Int) : FP)) ∧
    ∀ n, n < 2865 → (sumV R.S (2865, 2865) fun i => R.conv (vw ω i) i (O i)).q.getD n 0 =
      (((R.S.map fun i => Par.wide (vw ω i) n).sum : Int) : Fq) - a.q n := by
  have g := grp_S ok
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [(sumV_get _ (2865, 2865) _ n).1 hn, lsum_congr fun i _ => (conv_get hk (vw ω i) i (O i) hn).1, lsum_add, lsum_sub,
      wt_all ok g.dp hk (fit.1 _), cast_sum, pads_zero (reads_p ω), Lean.Grind.Semiring.add_zero]
  · rw [(sumV_get _ (2865, 2865) _ n).2 hn, lsum_congr fun i _ => (conv_get hk (vw ω i) i (O i) hn).2, lsum_add, lsum_sub,
      wt_all ok g.dq hk (fit.2 _), cast_sum, pads_zero (reads_q ω), Lean.Grind.Semiring.add_zero]
end
end Threshold.Moulin.Hon
