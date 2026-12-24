import MoulinTables.Proof.Honest.Noise
import MoulinTables.Proof.Honest.Format
import MoulinCores.Proof.Rate.Format

/-! # The response is short and the gap is small, nearly always -/
noncomputable section
namespace MoulinTables.Rate
open Common Common.KeyOnly Common.Gauss Function Classical Real
open Finset hiding image
open MoulinCores (Chal bits slight commitment)
open MoulinCores.Rate (exp_le_inv)
open scoped ENNReal
variable {p : Profile} {C : Finset p.Party} {s : Split p}

/-- The first part of the noise is short modulo `q`. -/
def Brief (Y : Pair) : Prop := ∀ i, ∃ e : ℤ, |e| < 523380 ∧ (Y.1 i : Fq) = e
/-- `c t₀` less the second part is small modulo `q`. -/
def Close (t : Vec 6 Fq) (c : Chal) (Y : Pair) : Prop := ∀ i, ∃ e : ℤ, |e| < 225600 ∧ ((scale c (low t) i - Y.2 i : ℤ) : Fq) = e
/-- The nonce with the sum of all noises. -/
abbrev drawn (C : Finset p.Party) (s : Split p) : PMF (Pair × Pair) := joint Row.three.table (whole C s)
theorem slight_le : slight ≤ .ofReal 1.001 := ENNReal.ofReal_le_ofReal (by
  have e : bits 200 = 1 / 2 ^ 200 := by exact_mod_cast MoulinCores.bits_nat 200
  rw [e]; norm_num)
theorem q_mul (M : ℤ) : ((q * M : ℤ) : Fq) = 0 := by rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

variable (ok : p.Ok) (sums : s.Sums C 0) (sh : s.Shared C) {r : ℕ} (pr : p.Priced r)
include ok sums sh pr
theorem brief_often : mean (drawn C s) (fun z => ind ¬ Brief z.2) ≤ .ofReal 0.022 := by
  choose M hM using whole_wide ok sums sh
  let X (i) (z : Pair × Pair) : ℝ := Row.three.step₁ * z.1.1 i + (z.2.1 i - q * M z.1 i - Row.three.step₁ * z.1.1 i)
  have one (i) : mean (drawn C s) (fun z => ind ((523380 : ℝ) ≤ |X i z|)) ≤ .ofReal (0.022 / 1280) := by
    have t : Sub Row.three.table (fun x => x.1 i) (8 / 3) 1 := fun θ => (mean_first _ _ i fun x => .ofReal (exp (θ * x))).trans_le (wide_sub θ)
    refine (((t.scale _).joint fun x => (hM x i).mono pr.1 slight_le).tail 523380 (θ := 44585 / 10 ^ 9) (by norm_num)).trans ?_
    have e := exp_le_inv 11 (f := 0.667) (c := 116600) (x := (44585 / 10 ^ 9) ^ 2 * (Row.three.step₁ ^ 2 * (8 / 3) + 94000 ^ 2) / 2 - 44585 / 10 ^ 9 * 523380)
      (by norm_num) (by norm_num [Row.step₁, Row.k₁, Row.k₂, Row.n, q]) (by norm_num) (by norm_num)
    rw [one_mul, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (mean_mono _ fun z _ => (ind_mono fun h => ?_).trans (ind_exists_le fun i => (523380 : ℝ) ≤ |X i z|)).trans ?_
  · obtain ⟨i, hi⟩ := not_forall.1 h
    refine ⟨i, not_lt.1 fun a => hi ⟨z.2.1 i - q * M z.1 i, ?_, by rw [Int.cast_sub, q_mul, sub_zero]⟩⟩
    have e : X i z = (z.2.1 i - q * M z.1 i : ℤ) := by simp only [X]; push_cast; ring
    rw [e] at a
    exact_mod_cast a
  · rw [mean_sum]
    refine (sum_le_card_nsmul _ _ _ fun i _ => one i).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
theorem close_often {c : Chal} (hc : Fit c) :
    mean (unif (Vec 6 Fq)) (fun t => mean (drawn C s) fun z => ind ¬ Close t c z.2) ≤ .ofReal 0.00002 := by
  choose M hM using whole_narrow ok sums sh
  let X (i) (z : Vec 6 Fq × Pair × Pair) : ℝ := (scale c (low z.1) i : ℤ) +
    -1 * (Row.three.step₂ * z.2.1.2 i + (z.2.2.2 i - q * M z.2.1 i - Row.three.step₂ * z.2.1.2 i))
  have one (i) : mean (joint (unif (Vec 6 Fq)) fun _ => drawn C s) (fun z => ind ((225600 : ℝ) ≤ |X i z|)) ≤ .ofReal (0.00002 / 1536) := by
    have t : Sub Row.three.table (fun x => x.2 i) 8 1 := fun θ => (mean_second _ _ i fun x => .ofReal (exp (θ * x))).trans_le (narrow_sub θ)
    refine (((challenge_sub hc i).joint fun _ => ((t.scale _).joint fun x => (hM x i).mono pr.2.1 slight_le).scale (-1)).tail 225600
      (θ := 19213 / 10 ^ 8) (by norm_num)).trans ?_
    have e := exp_le_inv 20 (f := 0) (c := 4 * 10 ^ 8) (x := (19213 / 10 ^ 8) ^ 2 * (49 * (4096 ^ 2 + 126) +
      (-1) ^ 2 * (Row.three.step₂ ^ 2 * 8 + 10500 ^ 2)) / 2 - 19213 / 10 ^ 8 * 225600)
      le_rfl (by norm_num [Row.step₂, Row.k₂, Row.n, q]) (by norm_num) (by norm_num)
    have e' : exp (49 / 1000) ≤ 2 := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    rw [one_mul, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul (mul_le_mul_of_nonneg_right e' (by norm_num)) (mul_le_mul_of_nonneg_left e zero_le_two)
      (by positivity) (by norm_num)).trans (by norm_num))
  rw [← mean_joint _ (fun _ => drawn C s) fun z => ind ¬ Close z.1 c z.2.2]
  refine (mean_mono _ fun z _ => (ind_mono fun h => ?_).trans (ind_exists_le fun i => (225600 : ℝ) ≤ |X i z|)).trans ?_
  · obtain ⟨i, hi⟩ := not_forall.1 h
    refine ⟨i, not_lt.1 fun a => hi ⟨scale c (low z.1) i - z.2.2.2 i + q * M z.2.1 i, ?_, by rw [Int.cast_add _ (q * _), q_mul, add_zero]⟩⟩
    have e : X i z = (scale c (low z.1) i - z.2.2.2 i + q * M z.2.1 i : ℤ) := by simp only [X]; push_cast; ring
    rw [e] at a
    exact_mod_cast a
  · rw [mean_sum]
    refine (sum_le_card_nsmul _ _ _ fun i _ => one i).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
omit ok sums sh pr

theorem size_offset (k) : size (centred (offset k)) ≤ 512 := by
  have r (x : ZMod 512) (n : Fin (5 * 256)) : size (centred (rot x (Pi.single n (1 : Fq)))) ≤ 256 * 1 :=
    (size_centred_scale (w := 256) ((sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> simp).trans (by simp)) _).trans
      (Nat.mul_le_mul_left _ (size_le_iff.2 fun i => by simp only [centred, Pi.single_apply]; split_ifs; exacts [by decide +kernel, by simp]))
  exact (size_add _ _).trans (add_le_add (r _ 0) (r _ 256))
/-- Verify accepts under `H`, with any number of hints. -/
def Verifies (H : Bytes → Out) (k : PK) (msg : Bytes) (σ : Sig) : Prop :=
  size (centred σ.z) < 524288 - 196 ∧ σ.ct = commitment H k msg (w1At k σ (H σ.ct))
theorem fixed_verify (H : Bytes → Out) (k : PK) (msg : Bytes) (σ : Sig) : fixed H (verify call k msg σ) = PMF.pure (Verifies H k msg σ) := rfl
theorem verifies {H : Bytes → Out} {key : Key} {V : Vault p} {l : Listing p} {x : Position} {y : Plus} {j : Fin 16} {Y : Pair} {r : ℕ}
    {d : List (Vec 6 Fq)} (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (err : digitError r d.length ≤ 36000) :
    let μ := (V.nonces x.attempt).mask; let s : Sums := (modq Y.1 - μ, modq Y.2 + key.1.2.app μ)
    d.sum = s.2 → x.commit = committed r key.1.2 s.1 d → Brief Y → Close key.pub.2 (chalAt H key l x y j) Y →
    Verifies H key.pub.pk l.msg (sigAt H key V l x y j s) := by
  intro μ s hd hx hz hg
  set w := p.candidate key.1.2 x.commit y j with hw
  set c := chalAt H key l x y j with hc
  set σ := sigAt H key V l x y j s with hσ
  have s1 : size (scale c key.2.1) ≤ 196 := size_scale_challenge_int _ h1
  have s2 : size (scale c key.2.2) ≤ 196 := size_scale_challenge_int _ h2
  have near : size (centred ((key.1.2.app σ.z - scale c (scaleUp (high key.pub.2))) - fun i => 523776 * ((w i).val : Fq))) < 523776 := by
    refine (size_lt_iff (by norm_num)).2 fun i => ?_
    obtain ⟨δ, hδ, e⟩ := Honest.candidate_near r key.1.2 s.1 (modq y.int) d (p.chosen key.1.2 x.commit y j) i
    have e1 : key.1.2.app σ.z - scale c (scaleUp (high key.pub.2)) = _ :=
      Honest.point key c μ s.1 (modq y.int) (offset (p.chosen key.1.2 x.commit y j)) s.2
    obtain ⟨g, hg, eg⟩ := hg i
    have b := natAbs_le_size (scale c key.2.2) i
    rw [hd, ← hx] at e
    refine lt_of_le_of_lt (size_le_of_int (e := δ + (g - scale c key.2.2 i)) (B := 523775) ?_ (by rw [abs_le] at hδ; rw [abs_lt] at hg; omega)) (by norm_num)
    rw [Pi.sub_apply, e1, Pi.add_apply, e]
    simp only [s, add_sub_cancel_right, modq, Pi.sub_apply, Int.cast_add, Int.cast_sub, ← eg]
    show _ - 523776 * ((Moulin.bucket _ i).val : Fq) = _
    rw [Profile.chosen]; ring
  have short : size (centred σ.z) < 524288 - 196 := by
    refine (size_lt_iff (by norm_num)).2 fun i => ?_
    obtain ⟨e, he, ee⟩ := hz i
    have a := natAbs_le_size (scale c key.2.1) i
    have b := (natAbs_le_size _ i).trans (size_offset (p.chosen key.1.2 x.commit y j))
    have b' : (y.int i).natAbs ≤ 4 := by have := (y i).isLt; simp only [Plus.int]; omega
    refine lt_of_le_of_lt (size_le_of_int (e := e + scale c key.2.1 i + y.int i + centred (offset (p.chosen key.1.2 x.commit y j)) i)
      (B := 524091) ?_ (by rw [abs_lt] at he; omega)) (by norm_num)
    show (μ + modq (scale c key.2.1) + s.1 + modq y.int + offset (p.chosen key.1.2 x.commit y j)) i = _
    simp only [s, modq, centred, Pi.add_apply, Pi.sub_apply, Int.cast_add, ZMod.coe_valMinAbs, ← ee]; ring
  have hw1 : w1At key.pub.pk σ (H σ.ct) = w :=
    (MoulinCores.Honest.w1At_signature key.pub (hashAt H key l x y j) (H (hashAt H key l x y j)) w σ.z).trans (useHint_of_near near)
  exact ⟨short, by rw [hw1, hσ, hw, sigAt, Profile.assemble, MoulinCores.signature, hashAt]⟩

end MoulinTables.Rate
