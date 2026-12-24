import Faest.QProof.Defs
/-! Adversary semantics with the oracle as state: a handler returns points to overwrite. -/
namespace Faest
variable {m d : Nat} {S : Sig} {α σ : Type}

/-- A handler reads the current oracle and returns an answer, a new state and points to overwrite. -/
abbrev WH (S : Sig) (m : Nat) (σ : Type) := (q : S.Q) → σ → Prog (RO m) (S.R q × σ × Cache m)

def wr (ws : Cache m) (H : Fn m) : Fn m := ovr (fun q => ws.lookup q) H

noncomputable def runA (h : WH S m σ) : QProg S m d α → σ → Fn m → QState d →
    (α → σ → Fn m → QState d → Rat) → Rat
  | .pure a, s, H, ψ, K => K a s H ψ
  | .unif _ k, s, H, ψ, K => avg fun i => runA h (k i) s H ψ K
  | .query q k, s, H, ψ, K => (h q s).ev H fun r => runA h (k r.1) r.2.1 (wr r.2.2 H) ψ K
  | .gate U _ k, s, H, ψ, K => runA h k s H (applyGate U ψ) K
  | .measure b k, s, H, ψ, K => runA h (k true) s H (cut b true ψ) K + runA h (k false) s H (cut b false ψ) K
  | .qquery x put _ k, s, H, ψ, K => runA h k s H (fun w => ψ (put (H (x w)) w)) K

/-- `H` on `LT`, `B` elsewhere. -/
def mix (LT : List Query) (B H : Fn m) : Fn m := fun q => if q ∈ LT then H q else B q

noncomputable def NN (LT : List Query) (φ : PState m d) : Rat := E0 LT fun H => qnorm (φ H)

/-- One counted query: `h0` and `h1` differ by at most `c` in square-root terms. -/
def StepOK (LT : List Query) (tmax : Nat) (c : Rat) (d : Nat) (h0 h1 : WH S m σ) (q : S.Q) : Prop :=
  ∀ (s : σ) (B : Fn m) (φ : PState m d) (K : S.R q → σ → Fn m → QState d → Rat),
    DegS LT tmax φ → (∀ r s H, QF (K r s H)) →
    Tri (E0 LT fun H => (h0 q s).ev (mix LT B H) fun r => K r.1 r.2.1 (wr r.2.2 (mix LT B H)) (φ H))
      (E0 LT fun H => (h1 q s).ev (mix LT B H) fun r => K r.1 r.2.1 (wr r.2.2 (mix LT B H)) (φ H))
      c (NN LT φ)

end Faest
