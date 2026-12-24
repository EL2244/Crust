import Sylvanite.Spec.Lemmas.Math.Quantum.PrfGateDefs
import Sylvanite.Proof.Math.Quantum.PrfDefs
import Sylvanite.Spec.Final.QuantumSim
/-!
R2 and R4 as one game with gates: the input hash at the keys' ids is the oracle, and all other
hashes are the fixed function `H`. An ancilla holds the tag hash during a query.
-/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u) (G : Syms S u)

variable {M : Reg (Q S QR)}

variable (u M) in
abbrev GG := GateGame (R1 S u) (reg1 u M) (Grp S u) S.P.F

def gcall (x : (Op (R1 S u) (reg1 u M) ⊕ Tri S u) ⊕ Gate (reg1 u M) (Grp S u) S.P.F) :
    GG u M (SumR (SumR OpR (R1 S u)) GateR x) :=
  ask (Q := (Op (R1 S u) (reg1 u M) ⊕ Tri S u) ⊕ Gate (reg1 u M) (Grp S u) S.P.F)
    (R := SumR (SumR OpR (R1 S u)) GateR) x

variable [DecidableEq QR] (Z : Outs S u) (H : ∀ q, R S RR q)

noncomputable def gworld : ∀ q : IQ S u, Side S u RR → GG u M (IR S u q × Side S u RR)
  | .ht g, T => pure (H (K.htIn g), T)
  | .sym i q, T => pure (G i q, T)
  | .reveal g a, T => (·, T) <$> gcall (.inr (.reveal g a))
  | .out p, T => pure (Z p, T)
  | .hc _ x c, T => pure (T.1.overlay H (hcIn K x c), T)
  | .hide _ x, T => (fun d => (d, T.1, (x, d) :: T.2)) <$> coin (PMF.uniformOfFintype S.H.Dig)
  | .unveil x c, T => pure ((), T.unveil K x c)

open Classical in
/-- A classical hash call of the adversary. -/
noncomputable def ghash (s : St S u) (T : Log (Q S QR) (R S RR)) (q : Q S QR) : GG u M (R S RR q) :=
  match K.tri q with
  | none => pure (T.overlay H q)
  | some (p, none) => (fun r : S.H.R1 => K.join (fun _ => r) H q) <$> gcall (.inl (.inr p))
  | some (p, some v) =>
    if p.1 ∈ s.cor then (fun r : S.H.R1 => K.over (fun _ _ =>
      if Correct G p.1 (H (K.htIn (p.1, p.2.1))) r v then some (Z p) else none) H q) <$>
      gcall (.inl (.inr p))
    else (fun b : Option S.P.F => K.over (gated s (some ∘ Z) fun _ => b) H q) <$>
      gcall (.inr (.test p))

noncomputable def gperm (e : Equiv.Perm (M.W × S.H.RT)) : GG u M Unit :=
  (fun _ => ()) <$> gcall (.inl (.inl (.act (Instr.perm (W := (reg1 u M).W) e))))

noncomputable def gquery (s : St S u) (T : Log (Q S QR) (R S RR)) (q : Query (R S RR) M) :
    GG u M Unit := do
  gperm (load K q H)
  gcall (.inl (.inl (.query (reads_hit K G q s.cor (some ∘ Z) H).query)))
  gcall (.inl (.inl (.query (reads_rest K G q s.cor (T.overlay H)).query)))
  gcall (.inr (.query (reads_gate K q s (some ∘ Z) H).query))
  gperm (load K q H)

noncomputable def gstep : ∀ x : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u), St S u × Side S u RR →
    GG u M (SumR OpR (SumR (R S RR) (PR S u)) x × (St S u × Side S u RR))
  | .inl (.act I), s => (·, s) <$> gcall (.inl (.inl (.act
      (I.onLeft (W' := (reg1 u M).W) (Equiv.refl _)))))
  | .inl (.query q), s => (·, s) <$> gquery K G Z H s.1 s.2.1 q
  | .inr (.inl q), s => (·, s) <$> ghash K G Z H s.1 s.2.1 q
  | .inr (.inr q), s => (fun o => (o.1.1, o.1.2, o.2)) <$> (server K q s.1).sim (gworld K G Z H) s.2

/-- The game with gates. -/
noncomputable def gateProg {α : Type} (B : Adv S u RR M α) : GG u M α :=
  Prod.fst <$> B.sim (gstep K G Z H) ({}, [], [])

end Sylvanite.Suite.QPrf
