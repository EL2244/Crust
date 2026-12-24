import LowerBounds.Aggregate.Whole.Main
import LowerBounds.Aggregate.Witness.Designs
/-! # The bound on whole signatures is met within 7 bits a signer

Set-up shows all keys. The aggregator finds the one nonce that fits each signature and sends it, in 25,600 bits. The decoder
repeats the attempt on this nonce. So the premises of `Whole65` hold, and no proof that lets set-up show the keys can pass
25,600 bits a signer. The control sends nothing: its decoder never recovers a signature, and the conclusion fails. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 26000
variable {N L : ℕ} {M : Type}

def nonceBits (N : ℕ) : (Fin N → Nonce) ≃ (Fin (25600 * N) → Bool) := Fintype.equivOfCardEq (by
  rw [Fintype.card_fun (α := Fin N), card_Nonce, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul])
def encN (y : Fin N → Nonce) : List Bool := List.ofFn (nonceBits N y)
theorem encN_injective : Injective (encN (N := N)) := fun _ _ h => (nonceBits N).injective (List.ofFn_injective h)
/-- A nonce that fits the signature, if there is one. -/
def nonceOf (k : Key) (σ : Option Signature) : Nonce := Classical.epsilon fun y => ∃ c, respond k y c = σ

variable [Fintype M] (msg : Fin N → M)
/-- Send the nonces, or, if `send` is false, nothing. -/
def nonces (send : Bool) (L : ℕ) : Design M N L where
  Ω := World N M × Unit
  St := (Fin N → Key) × (Fin N → Dig)
  Pub := Fin N → Key
  R := Unit
  key ω := ω.1.key
  stored _ _ := 0
  digest ω := ω.1.digest
  msg _ := msg
  setup ω := .ret (ω.1.key, fun j => ω.1.digest j (msg j))
  shown := Prod.fst
  agg k _ σ := .ret (if send then encN fun j => nonceOf (k j) (σ j) else [])
  ver _ _ := .ret true
  named _ _ := univ
/-- Repeat each attempt. -/
def again (send : Bool) : (nonces msg send L).Decoder := fun st a H =>
  .ret fun j => if h : ∃ y : Fin N → Nonce, encN y = a then signer.attempt (st.1 j) (fun w => H (st.2 j, w)) (h.choose j) else none

theorem nonceOf_eq {k : Key} {h : W1 → Seed} {ys : Fin L → Nonce} {s : Signature} (e : signer.sign k h ys = some s) :
    signer.attempt k h (nonceOf k (some s)) = some s := by
  obtain ⟨i, hi, -⟩ := signer.sign_some e
  have h1 : respond k (ys i) (h (signer.commit k (ys i))) = some s := by rw [← signer_respond]; exact hi
  obtain ⟨c, hc⟩ : ∃ c, respond k (nonceOf k (some s)) c = some s :=
    Classical.epsilon_spec (p := fun y => ∃ c, respond k y c = some s) ⟨_, _, h1⟩
  rw [nonce_fixed hc h1]; exact hi

theorem recovers (z : Coins (nonces msg true L).scheme.Ω (Dig × W1) Seed (nonces msg true L).scheme.R Nonce Unit N L)
    (ha : ∀ j, ((nonces msg true L).scheme.sigs signer z j).isSome) :
    (nonces msg true L).Recovers signer (again msg true) N (25600 * N) z := by
  refine ⟨List.length_ofFn.le, (card_fin N).ge, fun j _ => ⟨ha j, ?_⟩⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (ha j)
  have h : ∃ y : Fin N → Nonce, encN y = encN fun j => nonceOf (z.ω.1.1.key j) ((nonces msg true L).scheme.sigs signer z j) :=
    ⟨_, rfl⟩
  let att := signer.attempt (z.ω.1.1.key j) fun w => z.H (z.ω.1.1.digest j (msg j), w)
  exact (dif_pos h).trans ((congrArg att (congrFun (encN_injective h.choose_spec) j)).trans
    ((congrArg (fun σ => att (nonceOf (z.ω.1.1.key j) σ)) hs).trans ((nonceOf_eq hs).trans hs.symm)))

/-- **Witness.** For `N ≤ 2^40` the premises of `Whole65` hold with `δ = N 2^-53`, no counted call and `25600 N` bits. -/
theorem nonces_meet (hN : N ≤ 2 ^ 40) : Stock (nonces msg true 13107) (Equiv.refl _) ∧
    (nonces msg true 13107).DecoderReads (again msg true) 0 ∧
    1 - N / 2 ^ 53 ≤ Pr fun p : Coins (nonces msg true 13107).scheme.Ω (Dig × W1) Seed (nonces msg true 13107).scheme.R
      Nonce Unit N 13107 × (Fin N → Rho) => (nonces msg true 13107).Recovers signer (again msg true) N (25600 * N)
        ((nonces msg true 13107).derive p.1 p.2 ((nonces msg true 13107).scheme.mu p.1.ω)) := by
  let A := nonces msg true 13107
  have hs : Stock A (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  let l : Lens (Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N 13107 × (Fin N → Rho))
      (Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Unit N 13107 × (Fin N → Rho)) :=
    ⟨fun p => (⟨p.1.ω, p.1.H, p.1.r, p.1.ys, ()⟩, p.2), fun p b => (⟨b.1.ω, b.1.H, b.1.r, b.1.ys, p.1.f⟩, b.2),
      fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨hs, fun _ _ _ _ _ => le_rfl, (all_sign A _ hs hN).trans ?_⟩
  rw [← l.Pr_get fun p => A.Recovers signer (again msg true) N (25600 * N) (A.derive p.1 p.2 (A.scheme.mu p.1.ω))]
  exact Pr_mono fun p hp => recovers msg (A.derive (l.get p).1 (l.get p).2 (A.scheme.mu (l.get p).1.ω)) hp

/-- **Control.** An empty aggregate meets all premises but recovery, which never holds, and the conclusion fails for `p ≥ 1/2`. -/
theorem nothing_fails (h0 : 0 < N) : Stock (nonces msg false L) (Equiv.refl _) ∧
    (nonces msg false L).DecoderReads (again msg false) 0 ∧
    (∀ z : Coins (nonces msg false L).scheme.Ω (Dig × W1) Seed (nonces msg false L).scheme.R Nonce Unit N L,
      ¬ (nonces msg false L).Recovers signer (again msg false) N 0 z) ∧
    ∀ p : ℝ, 1 / 2 ≤ p → ¬ ((N : ℝ) * 25593 - Real.logb 2 (1 / p) ≤ (0 : ℕ) + 1) := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ _ => le_rfl, fun z hz => ?_, fun p hp h => ?_⟩
  · obtain ⟨h1, h2⟩ := hz.2.2 ⟨0, h0⟩ (mem_univ _)
    have e : ¬ ∃ y : Fin N → Nonce, encN y = [] := fun ⟨y, e⟩ => by
      have := congrArg List.length e
      rw [encN, List.length_ofFn, List.length_nil] at this; omega
    rw [← h2.symm.trans (dif_neg e) |>.symm] at h1
    exact absurd h1 (by simp)
  · have n0 : (1 : ℝ) ≤ N := by exact_mod_cast h0
    have h2 : Real.logb 2 (1 / p) ≤ 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), div_le_iff₀ (by positivity)]
      norm_num; linarith
    push_cast at h; linarith
end LowerBounds.Aggregate.MLDSA
