import Ml87.Glaze.Game.Proof.Generated.ShiftTopPremises
import Ml87.Glaze.Game.Proof.Whole
import Ml87.Glaze.Game.Proof.Figures.All
import Ml87.Glaze.Game.Proof.Figures.Reading
-- A copy of `Glaze.Game.Proof.Generated.ShiftTop` at the constants of ML-DSA-87.
/-! # The parts give the claim under a shifted key -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Real
open Finset hiding image
namespace Join
variable {Γ : Setting} {n : Numbers}

theorem rest_shift {ρ : Row} {Δ : Dealer ρ} (h : Unweighted Δ) (d : Deal ρ) (w : Pair) (S i) : Δ.rest (shift d w) S i = Δ.rest d S i := by
  have e : ((shift d w).heldBy i).estimate = update (d.heldBy i).estimate ∅ (d.estimate ∅ + w) := funext fun G => by
    by_cases z : G = ∅
    · subst z; simp [Deal.heldBy, shift]
    · simp [Deal.heldBy, shift, z]
  rw [Dealer.rest, e, h]; rfl
theorem secret_shift {ρ : Row} (d : Deal ρ) (w : Pair) : (shift d w).secret = d.secret - w := by
  simp only [Deal.secret, shift, update_self, sub_add_eq_sub_sub]
/-- Few matrices fail to smooth, and a shift keeps the rests. -/
theorem moves {test : ℕ → Pair → Prop} (h : Unweighted Γ.Δ ∧ Checks Γ.Δ test) {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} (sub : C ⊆ U.1) (Z : ℝ) :
    Moves (Γ.test U Z) shift shift (Fine U) (keyed Γ.ρ) (fun d => ∀ i ∉ C, Clear Γ.Δ test d.1 i) (2⁻¹ ^ 290) := by
  refine ⟨fun _ _ => rfl, fun a => Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2, ?_, fun a d hd w even pass => ⟨even, fun A i hi => ?_, ?_⟩⟩
  · have m := goodMatrices
    rw [GoodMatrices, Smoothing.Mostly] at m
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (m.trans (le_of_eq ?_)))
    · rw [mean_unif_prod]
      refine mean_le _ fun r _ => mean_mono _ fun A _ => ind_mono fun bad even => bad ?_
      rwa [one_div, ← inv_pow] at even
    · rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num), one_div, ENNReal.inv_pow]; simp
  · rw [rest_shift h.1]
    exact h.2 _ _ (pass i (fun c => (mem_sdiff.1 hi).2 (sub c)) _ A.1.2.1 A.1.2.2 (mem_sdiff.1 hi).1)
  · obtain ⟨d', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hd
    exact (secret_shift ..).symm
theorem keyOnlyLate_congr {K : Type} (deal : PMF (K × Pair)) {B B' : K → Rho × Mat → (Pair → Common.Vec 8 Fq) → P (Option Public × Bytes × Sig)}
    (e : ∀ o a key, (B o a key).Same (B' o a key)) : keyOnlyLate deal B = keyOnlyLate deal B' := by
  unfold keyOnlyLate
  rw [← World.rom_pr, ← World.rom_pr]
  exact Prog.Same.pr (.right _ fun a => .right _ fun d => .left (e _ _ _) _) _

/-- Over the check, forgery under a shifted key reduces to forgery beside the simulator. -/
theorem toKeyOnly (hF : FilledLate) (hC : CallingLate) (hS : SessionsLate) (forges : ForgesLate) (fails : FailsLate) {test : ℕ → Pair → Prop}
    {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} (j) {A} (fit : Fitting Γ n) (rests : Unweighted Γ.Δ ∧ Checks Γ.Δ test) (R : n.R = 1)
    (sub : C ⊆ U.1) (cnt : Stepping n A) :
    late₁ (fun d => ∀ i ∉ C, Clear Γ.Δ test d i) C n A ≤ n.bound Γ.ρ.m (keyOnlyLate (shownDeal U) (forger' C n U j A)) := by
  choose heavy cover near using fun t => Near.near_all (fit.chances t) (fit.covers t).1 (Γ.heavy t) fun C h e c a b s f =>
    ((fit.covers t).2 C h e c a b s f).imp fun _ => And.symm
  let t : (Γ.test U n.Z).Team → (Γ.test U n.Z).Entries → Chal → PMF ((Γ.test U n.Z).Toss × ℤ) :=
    (Setting.test { Γ with heavy } U n.Z).tilted
  obtain ⟨meets, rare⟩ := premises (Γ := { Γ with heavy }) (n := n) (U := U) ⟨fit.row, fit.sized, fit.chances, fun t => ⟨(fit.covers t).1, fun C h e c a b s f =>
    ⟨0, fun x => (cover t C h e c a b s f x).trans le_self_add, by simp⟩⟩, fit.order⟩ cover
  replace meets : Test.Meets { Γ.test U n.Z with tilted := t } (Fine U) (n.figures Γ.ρ.m) := meets
  have card := card_compl_set U (rows_sizes _ fit.row).1 (rows_sizes _ fit.row).2.1
  set pass : Deal Γ.ρ → Prop := fun d => ∀ i ∉ C, Clear Γ.Δ test d i
  have f := hF Γ pass n C U j A fit sub cnt
  have s := hS Γ pass n C U j A fit sub cnt
  have c (l) := hC Γ pass n C U l A fit sub cnt
  have mv := moves rests sub n.Z
  have w := forges (Γ.test U n.Z) shift shift t n.spill _ (Fine U) (n.figures Γ.ρ.m) n.counts (keyed Γ.ρ) (pass ·.1) _ n.calls n.moves meets
    (fit.covers 0).1 (fun _ _ _ _ => near ..) fit.order.2.2 mv (c j).1
  have e (l) := fails (Γ.test U n.Z) shift shift t _ (Fine U) (n.figures Γ.ρ.m) n.counts (keyed Γ.ρ) (pass ·.1) _ _ n.calls n.moves n.fail
    meets mv (c l).1 (fit.chances 0).ranges.2.2.1 rare
  have sum := (sum_le_sum fun l (_ : l ∈ U.1ᶜ) => e l)
  rw [sum_const, card, nsmul_eq_mul] at sum
  rw [← keyOnlyLate_congr _ fun o a key => ((c j).2 o a key).1] at w
  have a0 : n.α ≠ 0 := by have := fit.order.1; positivity
  have pw : exp (n.α * n.price Γ.ρ.m) ^ ((n.Qs : ℝ) / n.α) = exp (n.Qs * n.price Γ.ρ.m) := by
    rw [← exp_mul]; congr 1; field_simp
  simp only [Numbers.figures, Numbers.counts, pw] at w sum
  simp only [Numbers.bound, Numbers.small, Numbers.figures, Numbers.counts, shownDeal, R, mul_one] at *
  generalize (2⁻¹ : ℝ) ^ 290 = b at *
  nlinarith [w, sum, s, f]
/-- A setting with the same rows and no listed set, whose dealer is sound at the rate 1. -/
def unlisted (Γ : Setting) : Setting := { Γ with Δ := { Γ.Δ with pass := fun _ => True, listed := fun _ => False } }
theorem specified {test : ℕ → Pair → Prop} (h : Ready Γ test n) : (unlisted Γ).Specified n :=
  ⟨h.row.1, h.sized, h.rotation, ⟨fun _ _ _ _ l => l.elim, by
    rw [h.caps.2.2, mul_one, show {d | (unlisted Γ).Δ.pass d} = Set.univ from rfl, PMF.toOuterMeasure_apply]; simp⟩, h.covers, h.caps.1⟩
end Join

theorem shiftJoin : ShiftJoin := by
  intro h₃ h₂ hF hC hS forges fails ends Γ test C n Qr U j A rd sub cnt
  obtain ⟨⟨z, t, f, l, α⟩, qa, qs, l₁, l₂, q, r⟩ := rd.caps.1
  have row := rd.row.1
  have fit : Fitting Γ n.extracted.realized := ⟨row, rd.sized, fun _ => by rw [z, t, f, l]; exact Qty.figured _ rd.rotation _ (rd.sized _), rd.covers,
    by rw [α]; norm_num, by rw [α]; norm_num, lt_of_lt_of_le (by norm_num) l₁⟩
  set pass : Deal Γ.ρ → Prop := fun d => ∀ i ∉ C, Clear Γ.Δ test d i
  obtain ⟨a₃, c₃⟩ := h₃ Γ pass C n Qr A row rd.sized (nearHaarTame _ rd.rotation) cnt
  obtain ⟨a₂, c₂⟩ := h₂ Γ pass C n.extracted Qr _ row rd.sized (Hybrid.few_of row sub) c₃
  have a₁ := Join.toKeyOnly hF hC hS forges fails j fit rd.rests rd.caps.2.2 sub c₂
  have c := (hC Γ pass _ C U j _ fit sub c₂).2
  have up := ends Γ U _ _ _ (solver' C n Qr U j A) row rd.row.2 fun o a key => (c o a key).1
  have m : Γ.ρ.m ≤ 9 := (by decide : ∀ ρ ∈ rows, ρ.m ≤ 9) _ row
  have read := Qty.reading n.extracted.realized Γ.ρ.m (keyOnlyLate (shownDeal U) (solver' C n Qr U j A)) rd.caps.1 m ENNReal.toReal_nonneg (rd.covers 0).1
  rw [show n.extracted.realized.Qa = n.Qa from rfl, show n.extracted.realized.spill = n.spill from rfl] at read
  have R0 : (0 : ℝ) ≤ 2 ^ (0.41 : ℝ) * n.R := mul_nonneg (by positivity) (zero_le_one.trans r)
  have mx := mul_le_mul_of_nonneg_left (max_le_max_left (2⁻¹ ^ 192 : ℝ) (add_le_add_left (add_le_add_left up (n.Qa * n.spill))
    ((n.extracted.realized.calls + 2 ^ 102) ^ 2 / 2 ^ 513))) R0
  refine ⟨le_trans ?_ (in_print (Join.specified rd) rd.caps.2.1 Qr _), fun o a key => (c o a key).2⟩
  exact a₃.trans ((add_le_add_left (a₂.trans (add_le_add_left (a₁.trans (read.trans (add_le_add_right mx _))) _)) _).trans_eq
    (by simp only [Join.unlisted]; ring))

end Glaze.Game.Generated
