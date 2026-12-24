import Glaze.Game.Quantum.At228.Statement.Extract

/-! # Glaze: the argument accepts honest proofs, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Statement/Complete`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. -/
noncomputable section
namespace Glaze.Game.At228
open Common hiding Vec
open Polynomial Classical
variable {Γ : Setting}

/-- **Completeness.** On each table of the oracles, a party that committed to values which meet the relation gives an opening. The
verifier accepts it, unless the work ran out of tries and no position was shown. -/
def Complete : Prop := ∀ (Γ : Setting) (g : (z : Ora₃ Γ) → z.Ans) id i B (e : ℕ → Leaf) (s : FullClaim Γ) r, Γ.ρ ∈ rows →
  (∀ z, g z ∈ z.law.support) → Tame s.w.rounded → (∀ k, |s.c k| ≤ 1) → s.n < B * Γ.ρ.K → (e s.n).1.κ = (e 0).1.κ → (e s.n).Proves s r →
  ∀ m ∈ (fixed g (commitPool id i B e)).support, ∀ o ∈ (fixed g (m.prove id i s r)).support, ∃ o' ∈ o,
    (∃ p, o'.proof.shown p ≠ none) → fixed g (o'.check (id, i, m.tree.top) B s.shown) = pure True

/-- **The work rarely runs out.** On fresh points, `2²⁰` tries all fail with chance under `2⁻³⁶⁹`. -/
def WorkEnds : Prop := ∀ (Γ : Setting) (t : Start Γ) q v n,
  (Env.random Ora₃.law).Pr ((·.2 = ∅) <$> work t q v (2 ^ 20) n) ≤ 2⁻¹ ^ 369

/-- **Both together.** With random oracles, commit, prove and check end in acceptance with chance at least `1 - 2⁻³⁶⁹`. -/
def Accepts : Prop := ∀ (Γ : Setting) id i B (e : ℕ → Leaf) (s : FullClaim Γ) r, Γ.ρ ∈ rows → Tame s.w.rounded → (∀ k, |s.c k| ≤ 1) →
  s.n < B * Γ.ρ.K → (e s.n).1.κ = (e 0).1.κ → (e s.n).Proves s r → 1 - 2⁻¹ ^ 369 ≤ (Env.random Ora₃.law).Pr do
    let m ← commitPool id i B e
    (← m.prove id i s r).elim (pure False) fun o => o.check (id, i, m.tree.top) B s.shown

/-- Moves the first column of each masking polynomial so that the identities hold at each point. -/
def solve (t : Start Γ) (γ : Fin 6 → Mix) (q : Quotients) (e : Fin 7 → Score) (v : Fin 7 → Fin 236 → Score) (i : Fin 7) (g : Fin 236) : Score :=
  let col := Values.col (v, 0) i; let rows (r : Fin 146) := col (r.castLE (by norm_num)) + (added t.2.2.2.1 t.2.2.2.2.2.2 r).eval (e i)
  v i g + ∑ j : Fin 6, let l := (γ j).laws Γ.ρ t.2.1
    if g.val = 146 + 11 * j then (poly (q.1 j)).eval (e i) - (γ j).rules rows / vanish.eval (e i) - maskOne (e i) col j
    else if g.val = 212 + 4 * j then (poly (q.2 j)).eval (e i) * e i + (-l.coeff 0 - overΩ (poly (q.2 j) * X)) / 16 -
      spread l (fun c => (basis c).eval (e i)) rows - maskTwo (e i) col j else 0
/-- **The simulator's values at the seven points** are uniform values with 84 of them solved for. -/
def Solved : Prop := ∀ (Γ : Setting) (t : Start Γ) γ q (e : Fin 7 → Score), (∀ i, 2 ^ 20 ≤ (e i).val) →
  given (Common.unif _) (Identities t γ q e) = (Common.unif _).map (solve t γ q e)

/-- **Control.** The identities carry the relation. A prover that runs the honest code on any matrix, whether or not it meets the constraints,
passes all other tests of the verifier. -/
def IdentitiesNeeded : Prop := ∀ (Γ : Setting) (g : (z : Ora₃ Γ) → z.Ans) κ (b : Name Γ) (s : Shown) leaf (w : Spot → Score),
  (∀ z, g z ∈ z.law.support) → (∀ k, |s.2.2.1 k| ≤ 1) → ∀ x ∈ (sealing κ).support, ∀ f ∈ (fixed g (x.commit b)).support,
  ∀ π ∈ (fixed g (x.prove f b s leaf w)).support, (∃ p, π.shown p ≠ none) → let t : Start Γ := (b, s, f.digest, leaf, π.root, π.test, π.later)
  fixed g (π.check b s f.digest leaf) = pure (Identities t (g (.mix t)) π.q (g (.points t π.q)) π.v.1)

/-- **Control.** The identities alone bind nothing. For each statement, true or false, and all messages before them, a prover can send values
at the seven points that meet the identities. -/
def PositionsNeeded : Prop := ∀ (Γ : Setting) (t : Start Γ) γ q, ∀ e ∈ (Ora₃.points t q).law.support, ∃ v, Identities t γ q e v

end Glaze.Game.At228
