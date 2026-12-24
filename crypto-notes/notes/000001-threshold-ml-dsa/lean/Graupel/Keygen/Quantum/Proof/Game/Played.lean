import Graupel.Keygen.Quantum.Proof.Game.KeySolvers
import Graupel.Keygen.Links.Proof.JoinKeys
/-! # The game by Born's rule -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Common _root_.Quantum
open Program.Quantum (Plays ByBorn byBorn covered)

/-- A layer that answers each marked call by one call is a game by Born's rule, beside its private oracles. -/
theorem Passes.born {I Q α Z : Type} {R : Q → Type} {V : Z → Type} {o : Q → Bool} {w m q d h : ℕ} {L : Layer I R α Unit V Prop}
    (p : Passes L o (fun _ => true) 0 w m) (ν : (z : Z) → PMF (V z)) {𝒜 : Attacker I Q R α} (u : 𝒜.Caps o 1 q d h) :
    ByBorn (laws ν L.ν) ((𝒜.through L).tree ()) 𝒜.start ((Env.random ν).Pr (L.run 𝒜.shadow ())) := by
  have pw : Law.Pointwise o (fun _ => true) 1 L.host := by
    have := pointwise_of p.marked
    rwa [show (Sum.elim (fun _ => true) fun _ => true : Z ⊕ L.Z → Bool) = fun _ => true from funext fun | .inl _ | .inr _ => rfl] at this
  rw [Layer.run, Links.Join.random_aside ν L.ν (laws ν L.ν) (fun _ => rfl) fun _ => rfl]
  exact byBorn _ u.1 (Plays.after (pre := L.first ()) (Prog.Calls.none _ 0).law fun y =>
    Plays.loose (p := 𝒜.shadow y.1) ⟨.refl _, u.2 _⟩ pw L.last y.2)
attribute [local irreducible] Layer.run Game.real in
theorem Claim.played : Claim.Played := by
  intro T N C R J loads E F Q L n K₀ κ σ _ _ _ party G Φ
  have k := ((Game.is_real (loads := loads) (F := F) (Q := Q) L n party G).comp Keys.rooting).comp (Keys.keyed Φ)
  refine ⟨k.mono le_rfl (by omega) (by omega), fun 𝒜 q d h u => ?_⟩
  have := k.2.born (Game.Oracles.law J) u
  rwa [k.1] at this
theorem Claim.covers : Claim.Covers := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A _ _ c s =>
  let ⟨𝒜, e, u⟩ := covered A c; ⟨𝒜, e, u, e ▸ s⟩
end Graupel.Keygen.Quantum
