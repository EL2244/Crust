import Problems.Solve.StmOf
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems.PK
open Lean.Grind FinSum Modular Classical Skel
open Sig.Polys
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo

theorem sib_challenge (E : Env) (ct : Bytes) : ∃ n : Nat, n ≤ 49 ∧ Sig.IsChallenge n (E.sib ct) :=
  ⟨_, (Sig.sampleInBall_challenge _ _).2.1, (Sig.sampleInBall_challenge _ _).1⟩

def t0Of (k : Key) (i : Nat) : Sig.NP Int :=
  .ofCoeffs fun j => (Rounding.power2Round (k.t.getD (256 * i + j) 0).val).2

theorem coef_ext {a b : Rq} (h : ∀ j, j < 256 → coef a j = coef b j) : a = b := by
  rw [← ofInts_coef a, ← ofInts_coef b]
  exact ofInts_congr fun j hj => by rw [h j hj]

theorem coef_scale (f : Nat → Int) {j : Nat} (hj : j < 256) : coef (ofInts f * 8192) j = f j * 8192 % 8380417 := by
  have e : ofInts f * 8192 = ofInts fun j => f j * 8192 := by
    have e1 : ofInts f = toq (.ofCoeffs f) := coef_ext fun j hj => by
      rw [coef_ofInts _ hj, coef_toq, Sig.NP.coeff_ofCoeffs _ hj]
    have e2 : (8192 : Rq) = toq (Sig.NP.C 8192) := by
      unfold toq; rw [Sig.NP.map_C]; rfl
    rw [e1, e2, show toq (.ofCoeffs f) * toq (Sig.NP.C 8192) = toq (.ofCoeffs f * Sig.NP.C 8192) from
      ((Sig.NP.isHom_map Sig.NP.isHom_intCast).map_mul _ _).symm]
    refine coef_ext fun j hj => ?_
    rw [coef_ofInts _ hj, coef_toq, Sig.NP.mul_comm]
    show (Sig.NP.C 8192 * Sig.NP.ofCoeffs f).f j % 8380417 = _
    rw [Sig.NP.C_mul_f, show (Sig.NP.ofCoeffs f).f j = f j from Sig.NP.coeff_ofCoeffs _ hj, Int.mul_comm]
  rw [e, coef_ofInts _ hj]

theorem t_split (k : Key) (i : Nat) :
    polyQ (k.t.getD · 0) 0 i = (ofInts fun j => (k.t1 i j : Int)) * 8192 + toq (t0Of k i) := by
  refine coef_ext fun j hj => ?_
  have sp := Rounding.power2Round_spec (k.t.getD (256 * i + j) 0).val
  have hv : (k.t.getD (256 * i + j) 0).val < 8380417 := Sig.ZP.val_lt _
  rw [coef_add, coef_scale _ hj, coef_toq, t0Of, Sig.NP.coeff_ofCoeffs _ hj]
  have e : coef (polyQ (k.t.getD · 0) 0 i) j = ((k.t.getD (256 * i + j) 0).val : Int) := by
    unfold coef polyQ; rw [Sig.NP.coeff_ofCoeffs _ hj, Nat.zero_add]
  rw [e]
  have e1 : (k.t1 i j : Int) = (Rounding.power2Round (k.t.getD (256 * i + j) 0).val).1 := Int.toNat_of_nonneg sp.2.2.2.1
  rw [e1]
  omega

theorem polysQ_sigFlat (σ : Bytes) (l : Nat) : polysQ (sigFlat σ) l = ofInts (Sig.Encode.sigZ σ l) :=
  ofInts_congr fun j hj => by
    unfold sigFlat
    rw [show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]

theorem slack_small (E : Env) (k : Key) (σ : Bytes) (h : Nat → Nat → Bool) (i : Nat) {j : Nat} (hj : j < 256) :
    let c := E.sib (Sig.Encode.sigC σ)
    let w1 := useHints (E.xa k.ρ) (fun i => ofInts fun j => (k.t1 i j : Int)) (toq c) (Sig.Encode.sigZ σ) h
    let e := Sig.cmod (coef (slack (E.xa k.ρ) k.t c (sigFlat σ) w1 i) j) 8380417
    (-724481 ≤ e ∧ e ≤ 724481) := by
  intro c w1 e
  obtain ⟨n, hn, hc⟩ := sib_challenge E (Sig.Encode.sigC σ)
  have hb := Sig.challenge_mul_abs_le (b := 4096) (s := t0Of k i) hc (fun j hj => by
    have := Rounding.power2Round_spec (k.t.getD (256 * i + j) 0).val
    rw [t0Of, Sig.NP.coeff_ofCoeffs _ hj]; omega) j
  let ap := approx (E.xa k.ρ) (fun i => ofInts fun j => (k.t1 i j : Int)) (toq c) (Sig.Encode.sigZ σ) i
  have es : slack (E.xa k.ρ) k.t c (sigFlat σ) w1 i = (ofInts (fun j => 523776 * w1 i j) - ap) + toq (c * t0Of k i) := by
    have e1 : toq (c * t0Of k i) = toq c * toq (t0Of k i) := (Sig.NP.isHom_map Sig.NP.isHom_intCast).map_mul _ _
    have e2 : matVec (E.xa k.ρ) (polysQ (sigFlat σ)) i = matVec (E.xa k.ρ) (fun l => ofInts (Sig.Encode.sigZ σ l)) i := by
      rw [show polysQ (sigFlat σ) = fun l => ofInts (Sig.Encode.sigZ σ l) from funext (polysQ_sigFlat σ)]
    unfold slack
    rw [t_split, e1, e2]
    simp only [ap, approx]
    grind
  have hclose := Rounding.useHint_close (γ := 261888) (Or.inr (by decide)) (h i j) (coef ap j)
  have hm := Rounding.modpm_q_spec (coef ap j - Rounding.useHint 261888 (h i j) (coef ap j) * (2 * 261888))
  have hw : w1 i j = Rounding.useHint 261888 (h i j) (coef ap j) := rfl
  have hq := Sig.cmod_q (coef (slack (E.xa k.ρ) k.t c (sigFlat σ) w1 i) j)
  have ev : coef (slack (E.xa k.ρ) k.t c (sigFlat σ) w1 i) j =
      ((523776 * w1 i j % 8380417 - coef ap j) % 8380417 + (c * t0Of k i).coeff j % 8380417) % 8380417 := by
    rw [es, coef_add, coef_sub, coef_ofInts _ hj, coef_toq]
  simp only [Rounding.norm_eq] at hclose
  show -724481 ≤ Sig.cmod _ 8380417 ∧ Sig.cmod _ 8380417 ≤ 724481
  rw [← hw] at hclose hm
  clear hw es
  generalize w1 i j = v at *
  generalize coef ap j = a at *
  generalize Sig.cmod (coef (slack (E.xa k.ρ) k.t c (sigFlat σ) w1 i) j) 8380417 = x at *
  generalize coef (slack (E.xa k.ρ) k.t c (sigFlat σ) w1 i) j = y at *
  generalize Rounding.modpm (a - v * (2 * 261888)) 8380417 = m at *
  generalize (c * t0Of k i).coeff j = u at *
  omega

theorem solOf_ok (E : Env) (k : Key) (σ : Bytes) {w1 : Nat → Nat → Int} (h : sigW1 E k σ = some w1) (μ : Y) :
    (solOf E k σ w1 μ).Ok (E.xa k.ρ) k.t (E.sib (Sig.Encode.sigC σ)) := by
  unfold sigW1 at h
  split at h
  · obtain ⟨hh, -, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨fun i j => ?_, fun n _ => ?_, fun n _ => ?_, fun i _ => ?_⟩
    · exact Rounding.useHint_range (γ := 261888) (Or.inr (by decide)) _ _
    · have := Sig.Encode.sigZ_range σ (n / 256) (n % 256)
      show -724481 ≤ Sig.Encode.sigZ σ _ _ ∧ Sig.Encode.sigZ σ _ _ ≤ 724481
      omega
    · have := slack_small E k σ hh (n / 256) (j := n % 256) (by omega)
      simp only [solOf]
      exact this
    · generalize useHints _ _ _ _ hh = w1
      have e : polysQ (solOf E k σ w1 μ).e i = slack (E.xa k.ρ) k.t (E.sib (Sig.Encode.sigC σ)) (sigFlat σ) w1 i := by
        rw [← ofInts_cmod (slack _ _ _ _ _ i)]
        refine ofInts_congr fun j hj => ?_
        simp only [solOf]
        rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
      rw [e]
      show matVec _ (polysQ (sigFlat σ)) i - _ + slack _ _ _ _ _ i = ofInts fun j => 523776 * w1 i j
      unfold slack
      grind
  · cases h

end Problems.PK
