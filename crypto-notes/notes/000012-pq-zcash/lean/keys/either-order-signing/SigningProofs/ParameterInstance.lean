import SigningProofs.HeadlineTheorems
import SigningProofs.ClassParInstance
/-! auth_many_bound at one parameter set: (A, b0) uniform, lam = 256, seeds 32 B, strings 64 B, capped link, SIS norm 1.458 x 1,595,771. -/
namespace EitherOrderSigning
open LedgerRules LedgerRules.Safe DecisionTreeGames Classical ManyMessageSet
abbrev MatPar := (Fin 6 → Fin 10 → ManyMessageSet.I → Fin 8380417) × (Fin 6 → ManyMessageSet.I → Fin 8380417)
@[reducible] noncomputable def parSet (a : MatPar) := fPar (NegacyclicNorm.std 256) (fun k j i => (a.1 k j i).val) fun k i => (a.2 k i).val
noncomputable instance (a) : Fintype (parSet a).Y := .ofFinite _
theorem auth_many_set {W Sd Z Kl Nu : Type} [DecidableEq W] [Fintype W] [Fintype Sd] [Nonempty Sd] [AddCommGroup Z] [Fintype Nu] {n} [NeZero n] (G : Cls W)
    {P : Kl → Pub Z (Fin 256)} (J : ∀ a, Impl (parSet a) P) [∀ a, Fintype (J a).Mu] [∀ a, Nonempty (J a).Mu] (κ : ∀ a, HashEnv W (J a).sig n) (on' C)
    (A : Fam (fun a => (J a).sig) (fun _ => lay ..) fun a => frontJ (κ a) G Sd on' Nu C) {Q qt q w : ℕ} (b : ∀ a x, (A a x).Le Q qt q [])
    {ee γ m eSIS eLWE : ℝ} (he : Ee q ee) (hw : w = 2 ^ 256) (sd : Fintype.card Sd = w) (c : ∀ a, (J a).γ = γ ∧ Fintype.card (J a).Mu = w ^ 2)
    (hm : avg (fun a => (J a).m) ≤ m) (si : advSIS 512 A q (fun a => (J a).emb) (1.458 * 1595771) ≤ eSIS) (ky : ∀ k d, advLWE 512 A q k d ≤ eLWE) :
    let R := 512 * qt; let Q := Q + 1; let M := Q + R + 2
    mean 512 A true ≤ mean 512 A false + ((Q + n) * n / w + 2 * (n + 3 * R) * (Q + n + 3 * R) / w ^ 2) +
      γ ^ R * (ee * (q + 2) * (17 * M / w + √(17 * M * eSIS) + 2 * R * (Q + R + 1) * m) + 2 * ee * n * eLWE) := by
  have := auth_many_bound G Sd J κ on' C A b he (by norm_num) (fun a => ⟨(c a).1, (c a).2, le_trans (add_le_add_left (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)) _) beta⟩) hm si ky
  rwa [sd, Nat.cast_pow, Fintype.card_fin, show (2 : ℝ) ^ 256 = w by rw [hw, Nat.cast_pow, Nat.cast_ofNat]] at this
end EitherOrderSigning
#print axioms EitherOrderSigning.auth_many_set
