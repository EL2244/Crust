import Sylvanite.Spec.Lemmas.Math.Quantum.SimLocal
/-! The thin simulator (ThinLayer.lean, ThinStep.lean) as a simulator. -/
noncomputable section
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (E : (C.suite N).cl.Thin) {M : Reg Bytes} {α : Type}

variable (ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q))
  (Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F) (hT : Tags T)
  (d : (C.suite N).ServerKey)
  {K₁ : Type} [LinearOrder K₁] (κ : (M.on (inD T u E M)).D ↪ K₁) (n : ℕ)

/-- The simulator for `u` keys made by `mk`. A key that is not made ends the simulation, so once
`u` keys are asked for, as `thinOuter u` does first, the stand-in `d` is not reached. -/
def thinSimOf (mk : Comp (Q₂ C N) (R₂ C N) (Made C N)) :
    QSim (TR C N) (RB Bytes Block) (regS C N M) ℕ where
  Z := _
  reg := regL T E κ n
  e := eL T E κ n
  z₀ := listZ κ n
  init_eq := init_listE κ n
  σ := Thinned u E
  init := {}
  corrupt := Thinned.cs
  wake := pure
  query q s := Prod.snd <$> s.run T E ρ Pt hT d κ n () (fcall (.inl (.inl (.query q.down))))
  call
    | .inl q, s => s.run T E ρ Pt hT d κ n (Classical.arbitrary _) (fcall (.inl (.inr q)))
    | .inr q, s => callL T E ρ Pt hT d κ n mk q s
  wake_local _ _ := .pure _
  query_local _ s _ h := (s.query_local T E ρ Pt hT d κ n h).map _
  call_local
    | .inl _, s, _ => s.run_local T E ρ Pt hT d κ n _ (Cost.ask _)
    | .inr q, s, _ => callL_local T E ρ Pt hT d κ n mk q s

/-- **The simulator.** -/
abbrev thinSim := thinSimOf T E ρ Pt hT d κ n (mk₂ T)

end Sylvanite.Final.QPrf.TS
