import Model.AS.DefL
import Model.AG.Chain
import Model.PH.Defs
import Model.PH.Shut
/-! The other events with adaptive corruption, over the store and over ideal channels. They speak of parties that stand at the end. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel E2E E2E.RO E2E.AL E2E.AD E2E.AX E2E.AG
variable {K : Kem1}

noncomputable def guessedA : FinA (Party × Vec) := fun o U s => if Cor U o.1 then .ret false else guessedC U o s
/-- The entries of places that are not corrupted. -/
noncomputable def heard (U : Setup) (s : World) : World :=
  { s with said := s.said.filter fun x => ∀ r ∈ s.runs[x.1]?, (U.par r.hd).C x.2.1 = false }
def Fine (U : Setup) (s : World) (v : VSt) : Prop := FitSaid U (heard U s) ∧ FitShut U (heard U s) v ∧ Rooted s
/-- The chance of an event that reads the vault. -/
noncomputable def playV (U : Setup) (cap : Caps) {α : Type} (A : AdvA α) (G : Setup → World → VSt → Prop) (S : Sys NQ EA) : Rat :=
  envLaw.E fun E => ((((A E).via (ctrlA cap E false) (U, {})).via (vaultA .one E) .init).out (lowA S cap.run)).Pr fun r =>
    decide (G r.1.2.1 r.1.2.2 r.2)
def StmtFine : Prop := ∀ (U : Setup) (nC : Nat) (cap : Caps) (α : Type) (A : AdvA α), Sets U nC →
  playV U cap A (fun U s v => ¬ Fine U s v) engA ≤ cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384)
def StmtGuess (sim : SimB) : Prop := ∀ (U : Setup) (nC : Nat) (cap : Caps) (A : AdvA (Party × Vec)) (qH qM : Nat), Sets U nC → WithinI A qH qM →
  Parts .one cap (adv2 sim U cap A guessedA) (qH + 384 * qM + 6) (8 * qM + 64) (playA .one U cap false A (fun _ => guessedA) engA)
    (cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384))

/-- The processes of corrupted parties count for nothing; numbers stay. -/
noncomputable def muted (U : Setup) (s : RWorld K) : RWorld K :=
  { s with procs := s.procs.map fun P => if Cor U P.p then { P with hd := { P.hd with kind := .keygen }, phases := [] } else P }
def upC {α : Type} : Prog (RCmd K) (RAns K) α → Prog (RCmdA K) (RAnsA K) α
  | .ret x => .ret x
  | .ask q k => .ask (.c q) fun a => match a with | .a y => upC (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => upC (k b)
/-- The old name of each stored share is held by a party that is not corrupted. -/
def Lasting (U : Setup) (s : RWorld K) : Prop := ∀ p, ∀ d ∈ s.disk p, ∀ y, d.old = some y → ∃ q, ¬ Cor U q ∧ ∃ e ∈ s.disk q, e.name = y
noncomputable def rbrokenA : EndA K Unit := fun E _ U s => .ret (decide ¬ (SKC.RConsistent U E s ∧ SKC.AllStored U s ∧ Lasting U s))
noncomputable def rfoundA : EndA K ((Party × Nat) × Vec) := fun _ o U s => .ret (decide (¬ Cor U o.1.1 ∧ Found o s))
noncomputable def runfitA : EndA K (List (Nat × Nat × Vec)) := fun E o U s => runfit U E o (muted U s)
noncomputable def rlockA {α : Type} : EndA K α := fun E o U s => rlock U E o (muted U s)
abbrev Replies := List (Nat × Nat × RReply × Bytes × Nat)
section
variable (K) (X : Codec → Setup → Caps → (np nk cm nC : Nat) → Prop)
def Each : Prop := ∀ cd U cap np nk cm nC, np ≤ 2 ^ 120 → Sets U nC → X cd U cap np nk cm nC
def StmtNoGood : Prop := Each fun cd U cap np nk cm nC => ∀ (A : RAdvA K Unit) (qH qR qM qA : Nat), WithinA A qH qR qM qA →
  rplayA U cap np false BorneA A rbrokenA (boxLE K cd nk cm) ≤
    cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384) + cap.kg * (1 / 2 ^ 258 + (qR + 86 * qM : Nat) / 2 ^ 407)
/-- sim names the holder in the ideal game. -/
def StmtFound (sim : Codec → Setup → Caps → (np nk cm : Nat) → RAdvA K ((Party × Nat) × Vec) → AdvA (Party × Vec)) : Prop :=
  Each fun cd U cap np nk cm _ => ∀ A, (rplayA U cap np false BorneA A rfoundA (boxLE K cd nk cm) ≤
      playA .one (wide U cap) cap false (sim cd U cap np nk cm A) (fun _ => guessedA) engA +
      rplayA U cap np false BorneA (fun E => (A E).map fun _ => ()) rbrokenA (boxLE K cd nk cm)) ∧
    ∀ qH qR qM qA, WithinA A qH qR qM qA → WithinI (sim cd U cap np nk cm A) (qH + 600 * qM) (2 ^ 19 * qM)
def StmtFit : Prop := Each fun cd U cap np nk cm nC => ∀ A : RAdvA K Replies,
  rplayA U cap np false BorneA (fun E => (A E).bind fun l => upC (replay l)) runfitA (boxLE K cd nk cm) ≤ cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384)
def StmtEncResp : Prop := Each fun cd U cap np nk cm nC => ∀ (α : Type) (A : RAdvA K α),
  rplayA U cap np false BorneA A rlockA (boxLE K cd nk cm) ≤ cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384)
def StmtPart : Prop := Each fun cd U cap np nk cm nC => ∀ (β : Type) (A : RAdvA K (Replies × β)) (fin : EndA K (_ × β)),
  (∀ E o U s, RPart U (muted U s) o.1 → Never (fin E o U s)) →
  rplayA U cap np false BorneA (fun E => (A E).bind fun a => (upC (replay2 a.1)).map (·, a.2)) fin (boxLE K cd nk cm) ≤ cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384)
end

end E2E.AS
