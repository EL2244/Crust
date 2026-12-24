import Model.Reject.Test
import Model.Reject.Laws1
import Model.Smooth.Laws
import Model.Sign.CircBridge
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

open Skel (Dist prodF)

/-- Rational discrete Gaussians of the width of the honest dithers. -/
def ratE (f : Nat) : Dist (Nat → Int) :=
  prodF (fun n => ratGauss (1 / (2 * tEq f n)) (2 ^ 72)) (fun _ => 0) (List.range 2816)
/-- One simulated attempt: the test of the protocol at θ = 0, and the unshifted nonce with an ideal dither. -/
def sim1 (f : Nat) (x : Nat → Int) : Dist (Nat × Option (Nat → Int)) :=
  E2E.noiseLaw.bind fun E => (E2E.unifNat 𝐏ₙ).bind fun v => (ratE f).map fun e =>
    (v, if Accept.acceptBit small v (((v : Int) - E) % 𝐏) = 1 then
      some fun n => if n < 2816 then 𝐪 * E2E.lam n * x n + e n else 0
    else none)
/-- **The simulator**: a fresh block. It reads neither the key nor the challenges. Block, E and v are drawn as in the
protocol, and the dithers as Sm.ratGauss says. -/
def sim (f : Nat) (_c : Nat → NP Int) : Dist (Nat → Nat × Option (Nat → Int)) :=
  E2E.blockLaw.bind fun x => prodF (fun j => sim1 f fun n => x (2816 * j + n)) (fun _ => (0, none)) (List.range 4)

namespace LawsB
open Skel (setAt)
open Sig.Circ (sumBits setBit readNums sumNums attU attV)
set_option exponentiation.threshold 1000

theorem fair_E (h : Bool → Rat) : E2E.fairBit.E h = (h false + h true) / 2 := by
  unfold E2E.fairBit
  rw [Dist.E_unif]
  simp only [List.length_cons, List.length_nil, Skel.lsum_cons, Skel.lsum_nil]
  have : (((0 + 1 + 1 : Nat) : Nat) : Rat) = 2 := rfl
  rw [this]; grind

theorem bits_E (n : Nat) (F : (Nat → Bool) → Rat) : (E2E.draws E2E.fairBit false n).E F * 2 ^ n = sumBits n F := by
  unfold E2E.draws
  induction n generalizing F with
  | zero =>
    show (Dist.pure _).E F * 2 ^ 0 = F _
    rw [Dist.E_pure, Rat.pow_zero, Rat.mul_one]
  | succ n ih =>
    rw [prodF_range_succ]
    show _ = sumBits n (fun b => F (setBit b n false)) + sumBits n (fun b => F (setBit b n true))
    rw [← ih, ← ih]
    have e : (fun e : Nat → Bool => E2E.fairBit.E (fun x => F (setAt e n x)))
        = fun e => 1 / 2 * (F (setBit e n false) + F (setBit e n true)) := by
      funext e; rw [fair_E]
      have : ∀ v, setAt e n v = setBit e n v := fun _ => rfl
      rw [this, this]; grind
    rw [e, Dist.E_mul_left, Dist.E_add, Rat.pow_succ]
    grind

unseal sumTo in
theorem noise_list (U V : Nat → Nat) :
    let L := (List.range 12).map U ++ ((List.range 4).map V ++ [])
    Circ.noiseE (fun i => L.getD i 0) (fun j => L.getD (12 + j) 0) = Circ.noiseE U V := by
  have h12 : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  have h4 : List.range 4 = [0, 1, 2, 3] := by decide
  rw [h12, h4]
  exact rfl

attribute [local irreducible] sumBits

theorem noise_bits (g : Nat → Rat) :
    sumBits 676 (fun b => g (Circ.noiseE (attU b) (attV b))) = 2 ^ 676 * Noise.expE g := by
  have h := Circ.uniform_numbers (R := Rat) (List.replicate 12 46 ++ (List.replicate 4 31 ++ []))
    (fun L => g (Circ.noiseE (fun i => L.getD i 0) (fun j => L.getD (12 + j) 0)))
  have hs : (List.replicate 12 46 ++ (List.replicate 4 31 ++ [])).sum = 676 := by decide
  have hr : ∀ b : Nat → Bool, readNums (List.replicate 12 46 ++ (List.replicate 4 31 ++ [])) b
      = (List.range 12).map (attU b) ++ ((List.range 4).map (attV b) ++ []) := fun b => by
    rw [Circ.readNums_replicate, Circ.readNums_replicate]
    simp only [Circ.drop_drop]
    rfl
  rw [hs] at h
  have h' : (fun b => g (Circ.noiseE (attU b) (attV b))) = fun b : Nat → Bool =>
      (fun L : List Nat => g (Circ.noiseE (fun i => L.getD i 0) (fun j => L.getD (12 + j) 0)))
        (readNums (List.replicate 12 46 ++ (List.replicate 4 31 ++ [])) b) := by
    funext b
    rw [hr]
    exact congrArg g (noise_list (attU b) (attV b)).symm
  rw [h', h, Circ.sumNums_replicate]
  have inner : ∀ U : Nat → Nat, sumNums (List.replicate 4 31 ++ []) (fun l =>
      (fun L : List Nat => g (Circ.noiseE (fun i => L.getD i 0) (fun j => L.getD (12 + j) 0)))
      ((List.range 12).map U ++ l)) = ((2 ^ 31 : Nat) : Rat) ^ 4 * Noise.avgVec (2 ^ 31) 4 (fun V =>
        g (Noise.noiseE U V)) := by
    intro U
    rw [Circ.sumNums_replicate]
    congr 1
    refine Noise.avgVec_congr _ (fun V _ => ?_)
    exact congrArg g (noise_list U V)
  rw [Noise.avgVec_congr 12 (fun U _ => inner U), Noise.avgVec_mul_left, ← Semiring.mul_assoc]
  have c : ((2 ^ 46 : Nat) : Rat) ^ 12 * ((2 ^ 31 : Nat) : Rat) ^ 4 = 2 ^ 676 := by decide +kernel
  rw [c]; rfl

end LawsB

theorem noiseLaw_E (g : Nat → Rat) : E2E.noiseLaw.E g = Noise.expE g := by
  unfold E2E.noiseLaw
  rw [Dist.E_map]
  have a := LawsB.bits_E 676 (fun b => g (Circ.noiseE (Circ.attU b) (Circ.attV b)))
  rw [LawsB.noise_bits] at a
  have p : (2 : Rat) ^ 676 ≠ 0 := by decide +kernel
  generalize (2 : Rat) ^ 676 = c at a p
  generalize Noise.expE g = y at a ⊢
  generalize Dist.E _ _ = x at a ⊢
  grind

theorem pm_bind_block {β : Type} (k : (Nat → Int) → Dist β) (z : β) :
    pm (E2E.blockLaw.bind k) z = blockR (fun x => pm (k x) z) := by
  classical
  simp only [pm_eq]
  unfold Dist.pmf
  rw [Dist.E_bind, blockLaw_E]

namespace LawsB

theorem mass_map {α β : Type} (d : Dist α) (f : α → β) : (d.map f).mass = d.mass := by
  unfold Dist.mass; rw [Dist.E_map]

theorem mass_draws {α : Type} {d : Dist α} (h : d.mass = 1) (a : α) (n : Nat) : (E2E.draws d a n).mass = 1 :=
  Skel.prodF_mass _ (fun _ => h) _

theorem range_ne {n : Nat} (h : 0 < n) : List.range n ≠ [] := fun e => by
  have := congrArg List.length e
  rw [List.length_range, List.length_nil] at this; omega

theorem gauss_mass : E2E.gaussLaw.mass = 1 := by
  unfold E2E.gaussLaw E2E.unifNat
  rw [mass_map]
  exact Dist.mass_unif (range_ne (Nat.two_pow_pos 128))

theorem eLaw_mass (f : Nat) : (E2E.eLaw f).mass = 1 := by
  unfold E2E.eLaw
  refine Skel.prodF_mass _ (fun n => ?_) _
  unfold E2E.sumDither
  rw [mass_map]
  refine mass_draws ?_ _ _
  unfold E2E.ditherLaw
  rw [mass_map]
  exact mass_draws gauss_mass _ _

theorem ratE_mass (f : Nat) : (ratE f).mass = 1 := Skel.prodF_mass _ (fun _ => ratGauss_mass _ _) _

theorem ratE_supp (f : Nat) (e : Nat → Int) (he : (ratE f).Supp e) : Supp 2816 e := by
  unfold ratE at he
  exact fun i hi => prodF_range_off (a₀ := 0) (n := 2816) he i hi

theorem unif_single (N v : Nat) (c : Nat → Rat) :
    (E2E.unifNat N).E (fun u => if u = v then c u else 0) = iv (v < N) / (N : Rat) * c v := by
  unfold E2E.unifNat
  rw [Dist.E_unif, List.length_range]
  by_cases h : v < N
  · rw [Skel.lsum_congr (g := fun u => if v = u then c u else 0)
      (fun u _ => by by_cases e : u = v; simp [e]; rw [if_neg e, if_neg (fun e' => e e'.symm)]),
      Skel.lsum_ite_eq List.nodup_range (List.mem_range.2 h), iv_true h, Rat.div_def, Rat.one_mul]
  · rw [Skel.lsum_congr (g := fun _ => 0)
      (fun u hu => if_neg (fun e : u = v => h (e ▸ List.mem_range.1 hu))), Skel.lsum_zero, iv_false h, Rat.div_def]
    simp

theorem accept_iff (n : Int) (E v : Nat) (hv : v < 𝐏ₙ) :
    Accept.acceptBit small v (((v : Int) - n - E) % 𝐏) = 1 ↔ Accept.InV small v ((n + E) % 𝐏) := by
  have a := Accept.accept_iff_inV small (n + E) (r := ((v : Int) - n - E) % 𝐏) (by omega) (by omega)
  rwa [show (n + E + ((v : Int) - n - E) % 𝐏) % 𝐏 = v by omega] at a

open Classical in
theorem att_pm (De : Dist (Nat → Int)) (hm : De.mass = 1) (hs : ∀ e, De.Supp e → Supp 2816 e) (n : Int)
    (off : Nat → Int) (cond : Nat → Nat → Prop) [∀ E v, Decidable (cond E v)]
    (hc : ∀ E v, v < 𝐏ₙ → (cond E v ↔ Accept.InV small v ((n + E) % 𝐏))) (v : Nat) (o : Option (Nat → Int)) :
    pm (E2E.noiseLaw.bind fun E => (E2E.unifNat 𝐏ₙ).bind fun v => De.map fun e =>
      (v, if cond E v then some fun t => if t < 2816 then off t + e t else 0 else none)) (v, o)
    = iv (v < 𝐏ₙ) / (𝐏ₙ : ℝ) *
      (match o with
       | some Z => ofRat (Noise.accP small n v) * (iv (Supp 2816 Z) * pm De (cut 2816 (fun t => Z t - off t)))
       | none => 1 - ofRat (Noise.accP small n v)) := by
  rw [pm_eq]
  unfold Dist.pmf
  simp only [Dist.E_bind, Dist.E_map]
  cases o with
  | none =>
    have e : ∀ E u : Nat, De.E (fun e => if ((u, if cond E u then some fun t => if t < 2816 then off t + e t else 0 else none)
        : Nat × Option (Nat → Int)) = (v, none) then 1 else 0) = if u = v then (1 + iv (cond E u) * -1 : Rat) else 0 := by
      intro E u
      by_cases h1 : u = v
      · by_cases h2 : cond E u
        · simp only [h2, if_true, if_pos h1, iv_true]
          rw [De.E_congr (g := fun _ => 0) (fun _ => if_neg (by simp)), Dist.E_zero]; grind
        · simp only [h2, if_false, if_pos h1]
          rw [De.E_congr (g := fun _ => 1) (fun _ => if_pos (by rw [h1])), iv_false (fun f : False => f)]
          have : De.E (fun _ => 1) = 1 := hm
          rw [this]; grind
      · rw [if_neg h1, De.E_congr (g := fun _ => 0) (fun _ => if_neg (fun q => h1 (congrArg Prod.fst q))), Dist.E_zero]
    simp only [e, unif_single]
    rw [noiseLaw_E]
    by_cases hv : v < 𝐏ₙ
    · have e2 : (fun E : Nat => iv (v < 𝐏ₙ) / ((𝐏ₙ : Nat) : Rat) * (1 + iv (cond E v) * -1 : Rat))
          = fun E : Nat => (1 + iv (Accept.InV small v ((n + E) % 𝐏)) * -1) * (iv (v < 𝐏ₙ) / ((𝐏ₙ : Nat) : Rat)) := by
        funext E
        have : (iv (cond E v) : Rat) = iv (Accept.InV small v ((n + E) % 𝐏)) := by
          unfold iv; simp only [hc E v hv]
        rw [this, Rat.mul_comm]
      rw [e2, Noise.expE_mul_right, Circ.expE_add', Noise.expE_const, Noise.expE_mul_right, Real.ofRat_mul,
        Real.ofRat_add, Real.ofRat_mul, Real.ofRat_div, RealForm.ofRat_iv, Real.ofRat_neg, Real.ofRat_one]
      show (1 + ofRat (Noise.accP small n v) * -1) * (iv (v < 𝐏ₙ) / ((𝐏ₙ : Nat) : ℝ)) = _
      generalize ofRat (Noise.accP small n v) = a
      generalize (iv (v < 𝐏ₙ) : ℝ) / ((𝐏ₙ : Nat) : ℝ) = w
      grind
    · simp only [iv_false hv]
      rw [show (fun E : Nat => (0 : Rat) / ((𝐏ₙ : Nat) : Rat) * (1 + iv (cond E v) * -1)) = fun _ => 0 from
        funext (fun _ => by rw [Rat.div_def, Rat.zero_mul, Rat.zero_mul]), Noise.expE_const, Field.div_eq_mul_inv,
        Semiring.zero_mul, Semiring.zero_mul]
      rfl
  | some Z =>
    have e : ∀ E u : Nat, De.E (fun e => if ((u, if cond E u then some fun t => if t < 2816 then off t + e t else 0 else none)
        : Nat × Option (Nat → Int)) = (v, some Z) then 1 else 0)
        = if u = v then (iv (cond E u) * (iv (Supp 2816 Z) * De.pmf (cut 2816 (fun t => Z t - off t))) : Rat) else 0 := by
      intro E u
      by_cases h1 : u = v
      · by_cases h2 : cond E u
        · simp only [h2, if_true, if_pos h1, iv_true, Rat.one_mul]
          unfold Dist.pmf
          rw [← Dist.E_mul_left]
          refine Dist.E_congr_supp (fun e he => ?_)
          have se := hs e he
          by_cases hq : (fun t => if t < 2816 then off t + e t else 0) = Z
          · have sz : Supp 2816 Z := fun i hi => by rw [← hq]; exact if_neg (by omega)
            have ce : e = cut 2816 (fun t => Z t - off t) := by
              funext i; unfold cut
              by_cases hi : i < 2816
              · rw [if_pos hi, ← hq]; simp only [if_pos hi]; omega
              · rw [if_neg hi]; exact se i (by omega)
            rw [if_pos (by rw [h1, hq]), iv_true sz, if_pos ce, Rat.one_mul]
          · rw [if_neg (fun q => hq (Option.some.inj (congrArg Prod.snd q)))]
            by_cases sz : Supp 2816 Z
            · rw [if_neg, Rat.mul_zero]
              intro ce; apply hq
              funext i
              by_cases hi : i < 2816
              · rw [if_pos hi, ce]; unfold cut; rw [if_pos hi]; show off i + (Z i - off i) = Z i; omega
              · rw [if_neg hi]; exact (sz i (by omega)).symm
            · rw [iv_false sz, Rat.zero_mul]
        · simp only [h2, if_false, if_pos h1]
          rw [De.E_congr (g := fun _ => 0) (fun _ => if_neg (by simp)), Dist.E_zero, iv_false (fun f : False => f),
            Rat.zero_mul]
      · rw [if_neg h1, De.E_congr (g := fun _ => 0) (fun _ => if_neg (fun q => h1 (congrArg Prod.fst q))), Dist.E_zero]
    simp only [e, unif_single]
    rw [noiseLaw_E, pm_eq De]
    generalize De.pmf (cut 2816 (fun t => Z t - off t)) = m
    by_cases hv : v < 𝐏ₙ
    · have e2 : (fun E : Nat => iv (v < 𝐏ₙ) / ((𝐏ₙ : Nat) : Rat) * (iv (cond E v) * (iv (Supp 2816 Z) * m) : Rat))
          = fun E : Nat => iv (Accept.InV small v ((n + E) % 𝐏)) * (iv (Supp 2816 Z) * m * (iv (v < 𝐏ₙ) / ((𝐏ₙ : Nat) : Rat))) := by
        funext E
        have : (iv (cond E v) : Rat) = iv (Accept.InV small v ((n + E) % 𝐏)) := by
          unfold iv; simp only [hc E v hv]
        rw [this]; grind
      rw [e2, Noise.expE_mul_right, Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_div, RealForm.ofRat_iv,
        RealForm.ofRat_iv]
      show ofRat (Noise.accP small n v) * (iv (Supp 2816 Z) * ofRat m * (iv (v < 𝐏ₙ) / ((𝐏ₙ : Nat) : ℝ))) = _
      generalize ofRat (Noise.accP small n v) = a
      generalize (iv (v < 𝐏ₙ) : ℝ) / ((𝐏ₙ : Nat) : ℝ) = w
      grind
    · simp only [iv_false hv]
      rw [show (fun E : Nat => (0 : Rat) / ((𝐏ₙ : Nat) : Rat) * (iv (cond E v) * (iv (Supp 2816 Z) * m))) = fun _ => 0 from
        funext (fun _ => by rw [Rat.div_def, Rat.zero_mul, Rat.zero_mul]), Noise.expE_const, Field.div_eq_mul_inv,
        Semiring.zero_mul, Semiring.zero_mul]
      rfl

end LawsB

def eOf (s : Nat → NP Int) (c : NP Int) (x Z : Nat → Int) : Nat → Int :=
  cut 2816 (fun n => Z n - 𝐪 * E2E.lam n * x n - 𝐏 * (c * s (n / 256)).coeff (n % 256))
open Classical in
theorem pm_core1 (s : Nat → NP Int) (f : Nat) (c : NP Int) (x : Nat → Int) (v : Nat) (o : Option (Nat → Int)) :
    pm (E2E.core1 s f c x) (v, o) = iv (v < 𝐏ₙ) / (𝐏ₙ : ℝ) *
      (match o with
       | some Z => ofRat (Noise.accP small (sixSigmaTheta (part 5 20) c (E2E.polys x) s) v) * (iv (Supp 2816 Z) * pm (E2E.eLaw f) (eOf s c x Z))
       | none => 1 - ofRat (Noise.accP small (sixSigmaTheta (part 5 20) c (E2E.polys x) s) v)) := by
  have h := LawsB.att_pm (E2E.eLaw f) (LawsB.eLaw_mass f)
    (fun e he i hi => prodF_range_off (k := E2E.sumDither f) (a₀ := 0) (n := 2816) he i hi)
    (sixSigmaTheta (part 5 20) c (E2E.polys x) s)
    (fun n => 𝐪 * E2E.lam n * x n + 𝐏 * (c * s (n / 256)).coeff (n % 256))
    (fun E v => Accept.acceptBit small v (((v : Int) - sixSigmaTheta (part 5 20) c (E2E.polys x) s - E) % 𝐏) = 1)
    (fun E v hv => LawsB.accept_iff _ E v hv) v o
  have e : ∀ Z : Nat → Int, cut 2816 (fun t => Z t - (𝐪 * E2E.lam t * x t + 𝐏 * (c * s (t / 256)).coeff (t % 256)))
      = eOf s c x Z := fun Z => by
    unfold eOf; congr 1; funext t; omega
  refine Eq.trans h ?_
  cases o with
  | none => rfl
  | some Z => simp only [e]
open Classical in
theorem pm_sim1 (f : Nat) (x : Nat → Int) (v : Nat) (o : Option (Nat → Int)) :
    pm (sim1 f x) (v, o) = iv (v < 𝐏ₙ) / (𝐏ₙ : ℝ) *
      (match o with
       | some Z => pv v * (iv (Supp 2816 Z) * pm (ratE f) (cut 2816 (fun n => Z n - 𝐪 * E2E.lam n * x n)))
       | none => 1 - pv v) := by
  have h := LawsB.att_pm (ratE f) (LawsB.ratE_mass f) (LawsB.ratE_supp f)
    0 (fun n => 𝐪 * E2E.lam n * x n)
    (fun E v => Accept.acceptBit small v (((v : Int) - E) % 𝐏) = 1)
    (fun E v hv => by have := LawsB.accept_iff 0 E v hv; rwa [Int.sub_zero] at this) v o
  refine Eq.trans h ?_
  cases o with
  | none => rfl
  | some Z => rfl

end Rej
