import Moulin.JBase
import Model.SK.Kem
import Model.SK.Enc
/-! The static bounds, joined to IND-CCA. -/
namespace Threshold.Moulin
open Skel
open E2E.RO (advCCA ccaOf ccaOf_budget hopKem KemQ)

/-- Decapsulation fails with chance at most δ. -/
def Fails (δ : Rat) : Prop := mlkem.gen.E (fun x => (mlkem.enc x.1).Pr fun r => decide (mlkem.dec x.2 r.1 ≠ r.2)) ≤ δ
/-- One advantage against IND-CCA for each of k keys and r ciphertexts, and the loss for c decapsulations. -/
noncomputable def viaCca (k r c : Nat) (D : KemAdv) (γ δ : Rat) : Rat :=
  lsum (List.range k) (fun u => lsum (List.range r) fun t => advCCA mlkem.toKem (ccaOf mlkem.toKem k r D u t)) + k * r * (δ + ((r : Rat) + c) * γ)
theorem good_of {γ δ : Rat} (s : Spread γ) (f : Fails δ) : mlkem.toKem.Good δ γ :=
  let ⟨_, g⟩ := kem_good s; ⟨g.gen_mass, g.enc_mass, g.gen_ok, f, g.spread⟩
theorem budget_less {Q A α : Type} {f g : Q → Nat} (h : ∀ q, g q ≤ f q) (T : Prog Q A α) : ∀ n, T.Budget f n → T.Budget g n := by
  induction T with
  | ret x => exact fun _ _ => trivial
  | coin d k ih => exact fun n b y s => ih y n (b y s)
  | ask q k ih => exact fun n b => ⟨Nat.le_trans (h q) b.1, fun a => (ih a _ (b.2 a)).mono (by have := h q; omega)⟩
/-- **Each bound of this shape on the game with many keys and ciphertexts is a bound on IND-CCA**, and each of the adversaries decapsulates at
most c times. f counts the decapsulations, and may count more. -/
theorem kem_cca {x y w γ δ : Rat} {k r c : Nat} {D : KemAdv} {f : KemQ mlkem.toKem → Nat} (h : x ≤ 21 / 20 * (y + advKem k r D + w))
    (b : D.Budget f c) (e : ∀ q, KemQ.isDec _ q ≤ f q) (s : Spread γ) (a : Fails δ) : x ≤ 21 / 20 * (y + viaCca k r c D γ δ + w) ∧
      ∀ u t ek ct z, (ccaOf mlkem.toKem k r D u t ek ct z).Budget (fun _ => 1) c := by
  refine ⟨?_, ccaOf_budget _ _ _ _ (budget_less e D c b)⟩
  have := hopKem mlkem.toKem δ γ (good_of s a) k r c D (budget_less e D c b)
  unfold advKem at h
  unfold viaCca
  grind
end Threshold.Moulin
