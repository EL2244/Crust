import Gyre.Own.Proof
import Gyre.Engine.Proof.QuantumStock
/-! # Short masks at their own width, against quantum queries

The quantum bounds name a circuit for each term of MLWE (`Gyre.Engine.ByCircuits`). The circuit below reads a sample at the masks' width, keeps the
same queries, layers and classical calls, and has the same advantage. The premise `Stays` holds for the layers of the engine, with and without
resharing (`StaysQuantum`), and for their forms with a keyed family (`Gyre.Prf.Main.stays_keyed`). -/
noncomputable section
namespace Gyre.Own
open Common Classical Quantum Gyre.Engine

/-- The code of `toMasks` for attempt `τ`. -/
def maskLayer (H : Bytes → Out) (E : Rho → Mat) (L : ℕ) (strong : Bool) (τ : ℕ) :
    Outer H E ((Rho × Mat) × Vec 6 Fq) (World.plain H E).R Prop :=
  let W := World.plain H E
  codeLayer (fun j => (j, ·) <$> sample Stock.key) (fun k => (k.1.1, image k.1.1.2 k.2)) ([] : Online.Log)
    (fun k x log =>
      let a := k.1.1; let s := k.2; let t := image a.2 s
      let answer (j : ℕ) (d : Vec 6 Fq) (m mu : Bytes) : W.Prog (Online.Shown × Option Sig) :=
        if j < τ then Online.simulated W.hash L a.2 t (Stock.sign W.hash 55 L a s m) mu
        else if j = τ then do
          let (v, _, c) ← Online.view W.hash a.2 s k.1.2 d mu
          pure ((← if Online.Passes t c v then Online.failing W.hash t mu 127 else pure v, none), none)
        else Online.attempt W.hash a.2 s d mu
      match x with
      | .inl y => (·, log) <$> call y
      | .inr (d, m) => do
        let r ← answer log.length d m (← digest W.hash (.of a t) m)
        pure (r.1, (m, r.2) :: log))
    fun k r => do pure ((← accepts W.hash 55 (.of k.1.1 (image k.1.1.2 k.2)) r.1.1 r.1.2) ∧
      if strong then (r.1.1, some r.1.2) ∉ r.2 else r.1.1 ∉ r.2.map Prod.fst)
/-- Each circuit for ML-DSA-65's instance has a twin for the masks' width, with the same advantage and counts. -/
def Circuits : Prop := ∀ H E L (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) (o : Q → Bool)
  (on : Layer Unit R α Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) (Bytes × Sig)) (q d h M c : ℕ) strong τ,
  Stays o on c → A.Caps o 1 q d h → Sends o A.shadow M →
  let W := World.plain H E; let n := c * (M + 2) + h
  W.mlwe65 (Function.curry (played A on (mlweLayer H E L strong τ) n)) =
    W.mlwe width (Function.curry (played A on (maskLayer H E L strong τ) n)) ∧
  (circuit A on (maskLayer H E L strong τ) n).Caps (privately _ _) 1 q d n

theorem run_masks (H E L b τ B j) : (maskLayer H E L b τ).run B j = toMasks (.plain H E) b L B τ j.1 j.2 := by
  refine (run_codeLayer ..).trans ?_
  simp only [bind_map_left]
  unfold toMasks Online.play
  refine congrArg _ (funext fun s => ?_)
  refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · _ _) (funext fun x => funext fun log => ?_)) (funext fun r => rfl)
  rcases x with y | ⟨d, m⟩ <;> rfl
theorem circuits : Circuits := fun H E L Q α R A o on q d h M c strong τ st caps sends => by
  have s := st _ _ _ _ (mlweLayer H E L strong τ) (inferInstanceAs (IsEmpty Empty)) A q d h M caps sends
  have s' := st _ _ _ _ (maskLayer H E L strong τ) (inferInstanceAs (IsEmpty Empty)) A q d h M caps sends
  refine ⟨Eq.trans (Eq.symm ?_) (((terms _).1 strong L (on.run A.shadow) τ).trans ?_), s'.1⟩
  · exact mlwe_same _ _ fun a t => by have := s.2 (a, t); rwa [run_mlwe] at this
  · exact mlwe_same _ _ fun a t => by have := s'.2 (a, t); rwa [run_masks] at this
end Gyre.Own
