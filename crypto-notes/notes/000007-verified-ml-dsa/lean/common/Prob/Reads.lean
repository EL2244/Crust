import Prob.Pick
import Prob.First
/-! Wrappers as data, and programs that read entries of a table which is drawn as it is read. -/
namespace Skel
variable {Q A Q' A' Q'' A'' J C α : Type}

/-- A wrapper answers each query of a program over Q, A by a program over Q', A', and keeps a state. -/
structure Wrapper (Q A Q' A' : Type) : Type 1 where
  σ : Type
  init : σ
  step : σ → Q → Prog Q' A' (A × σ)
/-- The one run of T through W. -/
def Wrapper.run (W : Wrapper Q A Q' A') (T : Prog Q A α) : Prog Q' A' (α × W.σ) := T.via W.step W.init
/-- The queries of V are answered by W. -/
def Wrapper.over (V : Wrapper Q A Q' A') (W : Wrapper Q' A' Q'' A'') : Wrapper Q A Q'' A'' :=
  ⟨V.σ × W.σ, (V.init, W.init), fun s q => ((V.step s.1 q).via W.step s.2).map fun r => (r.1.1, r.1.2, r.2)⟩

/-- Programs over Q, A that also read the entry, in C, of a table at a point of J. -/
abbrev Reads (J C Q A α : Type) := Prog (Q ⊕ J) (A ⊕ C) α
def Reads.read (j : J) : Reads J C Q A C := .ask (.inr j) fun | .inr x => .ret x | _ => Prog.fail
/-- A program that reads no entry. -/
def Reads.up : Prog Q A α → Reads J C Q A α
  | .ret x => .ret x
  | .ask q k => .ask (.inl q) fun | .inl a => up (k a) | _ => Prog.fail
  | .coin d k => .coin d fun b => up (k b)
def Reads.isRead : Q ⊕ J → Nat | .inl _ => 0 | .inr _ => 1
/-- An entry is drawn from its law when it is first read. -/
def Reads.draw [DecidableEq J] (law : J → Dist C) (τ : Table J C) : Q ⊕ J → Prog Q A ((A ⊕ C) × Table J C)
  | .inl q => .ask q fun a => .ret (.inl a, τ)
  | .inr j => match look τ j with
    | some x => .ret (.inr x, τ)
    | none => .coin (law j) fun x => .ret (.inr x, (j, x) :: τ)
def Reads.drawn [DecidableEq J] (law : J → Dist C) (T : Reads J C Q A α) : Prog Q A α := (T.via (draw law) []).map (·.1)
/-- Two programs with the same law of result and final state against each challenger. -/
def Prog.Alike (T T' : Prog Q A α) : Prop := ∀ (σ : Type) (st : Step σ Q A) (s : σ), Dist.Eqv (T.run st s) (T'.run st s)
end Skel
