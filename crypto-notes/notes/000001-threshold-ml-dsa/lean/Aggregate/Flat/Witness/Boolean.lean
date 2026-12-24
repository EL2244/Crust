import Aggregate.Flat.Proof.Bool
open Aggregate.Iop Aggregate.Iop.Fields

/-! # Control: true claims pass the zerocheck and the ring switch -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E2 E4)

/-- A chance below that of each nonce. -/
abbrev lucky : ENNReal := ENNReal.ofReal (1 / 2 ^ 22 : ℚ)
/-- Let all slots meet the circuit, with its constants in the signers' slots alone, and let both claims on the last words
be true. Then some prover passes each round with a chance above 2^-22 and ends on a true claim. -/
def BooleanLive : Prop := ∀ (P : Pub) (l : Link E2) (T : ℕ → K), P.Ok → OnBlock P.n l (slotOf P.n T) →
  (∀ j < 2 ^ P.n, (P.bool8.inSlot j).check (slotOf P.n T j)) → (∀ cs cw : ℕ → E2, OnBlock P.n (P.onMu cs cw) (slotOf P.n T)) →
  ¬ Doomed lucky (fun o => ∑ y ∈ range (2 ^ (P.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1)
    ((P.boolean l).bind P.switch)

namespace Boolean
variable {S : Type} {R : S → Prop}

theorem half0 : (0 : ℚ) ≤ 63 / 64 := by norm_num
theorem half1 : (63 / 64 : ℚ) < 1 := by norm_num
theorem lucky0 : (0 : ℚ) ≤ 1 / 2 ^ 22 := by norm_num
theorem lucky1 : (1 / 2 ^ 22 : ℚ) < 1 := by norm_num
theorem nd_grind' {g : ℕ} (hg : g % 64 ≤ 56) (h0 : 1 / 2 ^ 21 ≤ Iop.pass g) : ∀ {p : Prot S},
    ¬ Doomed (ENNReal.ofReal (1 / 2 : ℚ)) R p → ¬ Doomed lucky R (grind g p)
  | .done none, h => h
  | .done (some _), h => h
  | .send _ _, h => fun h' => h fun m => not_not.1 fun hn => nd_grind' hg h0 hn (h' m)
  | .chal C μ k, h => fun h' => h <| by
    have le := (MeasureTheory.measure_mono (s := {c : Word × C | c.1 ∈ {w : Word | passes g w} ∧
      c.2 ∈ {c | ¬ Doomed (ENNReal.ofReal (1 / 2 : ℚ)) R (k c)}}) fun c hc => nd_check hc.1 (nd_grind' hg h0 hc.2)).trans h'
    have e := pr_tested μ {w : Word | passes g w} {c | ¬ Doomed (ENNReal.ofReal (1 / 2 : ℚ)) R (k c)}
    rw [pr_unif, chance_passes hg] at e
    have z := (mul_le_mul_left (ENNReal.ofReal_le_ofReal (show ((1 / 2 ^ 21 : ℚ) : ℝ) ≤ _ by exact_mod_cast h0)) _).trans
      (e.symm.trans_le le)
    rw [show lucky = ENNReal.ofReal (1 / 2 ^ 21 : ℚ) * ENNReal.ofReal (1 / 2 : ℚ) by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num [lucky]] at z
    exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).1 z
theorem nd_grind {g : ℕ} (hg : g % 64 ≤ 56) (h0 : 1 / 2 ^ 21 ≤ Iop.pass g) {p : Prot S}
    (h : ¬ Doomed (ENNReal.ofReal (63 / 64 : ℚ)) R p) : ¬ Doomed lucky R (grind g p) :=
  nd_grind' hg h0 fun h' => h (h'.mono (ENNReal.ofReal_le_ofReal (by norm_num)) fun _ x => x)

theorem nd_any {C : Type} [Fintype C] [Nonempty C] {g : ℕ} (hg : g % 64 ≤ 56) (h0 : 1 / 2 ^ 21 ≤ Iop.pass g) {k : C → Prot S}
    (h : ∀ c, ¬ Doomed lucky R (k c)) : ¬ Doomed lucky R (ground g C k) :=
  nd_ground hg Set.univ lucky0 (by rw [chance_univ, mul_one]; exact lt_of_lt_of_le (by norm_num) h0) fun c _ => h c

variable (P : Pub) (Z : ℕ → ℕ → W)

theorem closing_passes (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (hs : P.s ≤ 2 ^ P.n) (l₀ l₁ : Link E2) (z : E2)
    (rt zo zt zy : ℕ → E2) : ¬ Doomed (ENNReal.ofReal (63 / 64 : ℚ)) (True' P Z) (P.closing l₀ l₁ z rt zo zt zy
      (fun k => fT P.bool8 P.n Z (P.bool8.lag z) zo zt zy k.castSucc) (cbT P.bool8 P.n Z (P.bool8.lag z) rt zo)
      ![mT P.n Z (Bool8.linkWeight 10 l₀) zo, mT P.n Z (Bool8.linkWeight 10 l₁) zo]) := by
  have hB := bool8_ok P
  set B := P.bool8
  set n := P.n
  refine nd_all half0 half1 fun a => ?_
  let D : Drawn E2 := ⟨B.lag z, point a, rt, zt, zy⟩
  let kn : (ℕ → E2) → E2 := fun p => a 6 * Bool8.linkWeight 10 l₀ p + a 7 * Bool8.linkWeight 10 l₁ p
  have hk : AffOn (Set.Iio 19) kn :=
    ((aff_link (by norm_num) l₀).const_mul _).add ((aff_link (by norm_num) l₁).const_mul _)
  have tot := lin_total B n Z bool_row bool_lin hB.2.2.2.2 hB.1 hZ hs D zo (a 6) (a 7) 0
    (Bool8.linkWeight 10 l₀) (Bool8.linkWeight 10 l₁) 0
  simp only [zero_mul, add_zero] at tot
  exact Zero.ending_passes hk (Zero.no_msg rfl _) half0 half1 (fun _ => rfl) tot

theorem boolean_passes (hs : P.s ≤ 2 ^ P.n) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (l₀ : Link E2) (c₀ : OnBlock P.n l₀ Z)
    (hc : ∀ j < 2 ^ P.n, (P.bool8.inSlot j).check (Z j)) (c₁ : ∀ cs cw : ℕ → E2, OnBlock P.n (P.onMu cs cw) Z) :
    ¬ Doomed lucky (True' P Z) (P.boolean l₀) := by
  have close := closing_passes P Z hZ hs
  unfold Pub.boolean
  dsimp only
  set B := P.bool8
  set n := P.n
  refine nd_any (by norm_num) (by norm_num [Iop.pass, eighths]) fun c => ?_
  have c₁ := c₁ (point c.1) (point c.2)
  set l₁ := P.onMu (point c.1) (point c.2)
  rw [onBlock_iff] at c₀ c₁
  refine nd_any (by norm_num) (by norm_num [Iop.pass, eighths]) fun r => ?_
  obtain ⟨gs, hgs⟩ := Zero.skip_true (bool8_ok P) hc (point r)
  refine nd_send gs (nd_any (by norm_num) (by norm_num [Iop.pass, eighths]) fun zu =>
    nd_grind (by norm_num) (by norm_num [Iop.pass, eighths]) ?_)
  refine Zero.middle_passes half0 half1
    (qh_ok n Z ![zu.2 0, zu.2 1, 0] l₀.pl l₁.pl 0 (Bool8.linkWeight 10 l₀) (Bool8.linkWeight 10 l₁) 0) (hgs _) ?_
    (fun zo => ![mT n Z (Bool8.linkWeight 10 l₀) zo, mT n Z (Bool8.linkWeight 10 l₁) zo]) (fun zo => ?_)
    fun _ _ _ => close _ _ _ _ _ _ _
  · rw [qh_total, c₀, c₁]
    show _ = zu.2 0 * _ + zu.2 1 * _ + 0 * _
    rw [zero_mul, add_zero]
  · show zu.2 0 * _ * _ + zu.2 1 * _ * _ + 0 * _ * _ = _
    rw [zero_mul, zero_mul, add_zero]
    rfl

theorem switch_passes (hn : 6 ≤ P.n) (T : ℕ → K) (c : (ℕ → E2) × (ℕ → E2) × E2)
    (h : zh P.n (slotOf P.n T) c.1 c.2.1 = c.2.2) : ¬ Doomed lucky
      (fun o => ∑ y ∈ range (2 ^ (P.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1) (P.switch c) := by
  let S : Sys K E2 E4 := ⟨⟨P.n + 13, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, Fields.β, []⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin 64 → E2, Slices Fields.β (P.n + 13) T
      (cat (P.n - 6) c.1 (cat 13 c.2.1 (drop (P.n - 6) c.1))) s := by
    unfold Slices
    exact ⟨fun z => _, fun _ => Eq.refl _⟩
  have key := (front_switch K E2 E4 S T _ s).1 hs
  have p17 : 1 / 2 ^ 21 ≤ Iop.pass (powG 6) := by rw [show powG 6 = 17 by decide]; norm_num [Iop.pass, eighths]
  intro hd
  have := doomed_check.1 (hd s) ((slices_zh P hn T _ _ hs).trans h)
  refine nd_any (by decide) p17 (fun δ e => ?_) this
  exact doomed_ret.1 e (key (pt0 δ)).symm

end Boolean

open Aggregate.Flat.Boolean in
theorem booleanLive : BooleanLive := fun P l T hP c₀ hc c₁ => by
  have hn : 6 ≤ P.n := by
    have := hP.1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    omega
  exact nd_bind (fun c h => switch_passes P hn T c h)
    (boolean_passes P _ hP.2.2 (fun _ _ hj => if_neg (not_lt.2 hj)) l c₀ hc c₁)

end Aggregate.Flat
