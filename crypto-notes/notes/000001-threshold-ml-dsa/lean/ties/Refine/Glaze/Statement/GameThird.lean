import Refine.Glaze.Statement.GameStreams
import Refine.Glaze.Statement.Parts.Wide
/-! # The integer draw at three variances (Sample1, Lemma N4 and rule (R5) of proofs/glaze-centred.md) -/
noncomputable section
namespace Refine.Glaze.Third
open Rust glaze Play Real
open Common (renyi gaussVec)
open Mldsa (par)
open Rime.Lemmas.Sampler (value)

/-- The place, in a string of Rime's model, of bit p of a string of Sample1. -/
def spread (p : ℕ) : ℕ :=
  if p < 180 then 44 * (p / 4) + p % 4 else if p < 303 then p + 1800 else if p < 369 then p + 1840 else 2289 + 20 * ((p - 369) / 4) + (p - 369) % 4
/-- **The four lanes of Sample1 are the first four lanes of Rime's model**, in value and in tie, on distinct bits. -/
def Lanes : Prop := spread.Injective ∧ ∀ (X : ℕ → Bool) B, ∀ g < 4, value X B B g =
  (Gauss.lane 4 (X ∘ spread) B g fun r => X (spread (369 + 4 * r + g)), Gauss.tied 4 (X ∘ spread) B g)
/-- **The law of Sample1** on uniform bytes, at each variance that the sampler takes. A try fails with chance at most 2^-138,
and the value lies near the discrete Gaussian. -/
def One : Prop := ∀ v, Gauss.Allowed v →
  (∀ i, flows {f | ∀ y, Nonce.sample1 v f i ≠ some (y, i + Gauss.words v 1 * 8)} ≤ 2⁻¹ ^ 138) ∧
  ∃ p, HasLaw (Nonce.sample1 v) (fun y (c : Fin 256) => y[c]) p ∧
    renyi 16384 p (gaussVec fun _ => √(v.1 / v.2)) ≤ .ofReal (exp (16383 * (256 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ))))
/-- **The third draw is independent of the first**, and takes the place of polynomial l. -/
def Apart : Prop := ∀ l k (t : Nonce.Rest) p₂ p₁, t.v₀ ≠ t.v₂ → HasLaw (Nonce.draw₂ l k t) id p₂ → HasLaw (Nonce.sample1 t.v₀) id p₁ →
  HasLaw (Nonce.draw l k t) id (p₂.bind fun n => p₁.map (n.set l))
/-- **(R5) for the draw of n_0.** At each of the 50 numbered rows, for a key with the variances of its row, the draw has a law
on uniform bytes, and its divergence of order 2^14 from the discrete Gaussian is at most 2^-81.4. This prices one pass of step 4,
and no bound reads it. It supports 2^-80.6 for each signer, not the 2^-80.8 of the rows that need 2^-81.69. -/
def Near : Prop := ∀ r d, IsListed r → Derives r d → ∀ t : Nonce.Rest,
  [t.v₁, t.v₂, t.v₀] = [d.var1, d.var2, d.var0].map (fun v => ((v.1.val - 16 ^ 2 * v.2.val).toNat, v.2.val.toNat)) →
  let l := (par (setOf r.format)).l; let k := (par (setOf r.format)).k
  ∃ p, HasLaw (Nonce.draw l k t) (fun n (i : Fin ((l + k) * 256)) => (n[i.val / 256]!)[i.val % 256]!) p ∧
    renyi 16384 p (gaussVec fun i => √((t.var l (i.val / 256)).1 / (t.var l (i.val / 256)).2)) ≤ .ofReal (exp (16383 * 2 ^ (-81.4 : ℝ)))

def Claim : Prop := Lanes ∧ One ∧ Apart ∧ Near

end Refine.Glaze.Third
