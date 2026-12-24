import Signer.Game
import Processor.Game
import Quant.Stmt
/-! The statements of security, for any way to run the entries. With each command the adversary names a value x of X; on machine
code this is the binary and the shell that make the call. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical
open Problems (Y Mat matLaw abar polysQ advMLWE succSTM)

/-- MSIS for a uniform A: x ≠ 0 with [A | I] x = 0 and all coefficients at most ζ' = max(2(γ₁ - β), ζ + γ₂) in size. -/
noncomputable def succMSIS (B : Mat → Dist (Nat → Int)) : Rat := matLaw.E fun A => (B A).Pr fun x =>
  decide ((∃ n < 3840, x n ≠ 0) ∧ (∀ n < 3840, (x n).natAbs ≤ 1048336) ∧ ∀ i < 8, abar A (polysQ x) i = 0)
/-- A distinguisher for MLWE and solvers for SelfTargetMSIS and MSIS. -/
structure Red extends MlDsa.Red where
  short : Mat → Dist (Nat → Int)
noncomputable def Red.adv (B : Red) (strong : Bool) : Rat :=
  advMLWE B.dist + succSTM B.solve + if strong then succMSIS B.short else 0
structure QRed extends Quant.QRed where
  short : Mat → QP R X Y (Nat → Int)
noncomputable def QRed.den (B : QRed) : Red :=
  { B.toQRed.den with short M := ((B.short M).den id).out ⟨_, .pure [], lazy (FinSum.univ Y)⟩ }

variable {X : Type} (run : X → Exec) (off : X → Cmd → Nat)
/-- The chance of a forgery. -/
noncomputable def succ (strong : Bool) : Prog (Cmd × X) Ans Forgery → Rat :=
  Processor.wins (fun w c => step (run c.2) w c.1) {} (won strong)
/-- All queries: q of the adversary, and those of k key generations and n further calls. -/
def all (q k n : Nat) : Nat := q + 2 ^ 19 * (k + n + 1)
/-- For all adversaries with q queries to the oracles, k keys, n further calls and no command that off refuses: the bound with the
advantage ε for each key g, and the counts P. -/
def Bound (ε : Prog (Cmd × X) Ans Forgery → Nat → Nat → Bool → Rat) (P : Prog (Cmd × X) Ans Forgery → Nat → Nat → Prop) : Prop :=
  ∀ strong A (q k n : Nat), A.Budget (fun c => off c.2 c.1) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isSign) n → let c := all q k n
    succ run strong A ≤ lsum (List.range k) (fun g => ε A g c strong + (c : Rat) / 2 ^ 255 + (c : Rat) ^ 2 / 2 ^ 510) ∧ ∀ g, P A g c
def Secure (red : Prog (Cmd × X) Ans Forgery → Nat → Red) : Prop :=
  Bound run off (fun A g _ => (red A g).adv) fun A g c => ∀ sb M t, Prog.Budget (fun _ => 1) ((red A g).solve sb M t) c

/-- Calls of the oracles as commands. -/
def lift {α : Type} : Orc α → Prog Cmd Ans α
  | .ret a => .ret a
  | .ask p k => .ask (.xof p) fun a => match a with | .y y => lift (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => lift (k b)
/-- Bound for quantum adversaries on any registers G, where q counts classical queries and calls in superposition. -/
def BoundQ (ε : ∀ G : Reg XQ Y, QP G (Cmd × X) Ans Forgery → Nat → Nat → Bool → Rat)
    (P : ∀ G : Reg XQ Y, QP G (Cmd × X) Ans Forgery → Nat → Nat → Prop) : Prop :=
  ∀ strong G A x (q k n : Nat) (e : Rat), 0 < e → Quant.Plain A → A.Budget (fun c => off c.2 c.1) 0 0 → A.Budget (·.1.isXof) 1 q →
    A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isSign) 0 n → let c := all q k n
    succ run strong (A.den fun U => (lift U).mapQ (·, x)) ≤ lsum (List.range k) (fun g =>
      (1 + e) * ((1 + 1 / 2 ^ 60) * ε G A g c strong + (c : Rat) / 2 ^ 255 + (c : Rat) ^ 2 / 2 ^ 396 +
        (c : Rat) ^ 3 / 2 ^ 448) + (1 + 1 / e) * (q : Rat) ^ 2 / 2 ^ 254) ∧ ∀ g, P G A g c
def SecureQ (red : ∀ G : Reg XQ Y, QP G (Cmd × X) Ans Forgery → Nat → QRed) : Prop :=
  BoundQ run off (fun G A g _ => (red G A g).den.adv) fun G A g c =>
    ∀ M, ((red G A g).short M).Budget (fun _ => 1) 1 c ∧ ∀ t, ((red G A g).dist M t).Budget (fun _ => 1) 1 c ∧
      ∀ sb, ((red G A g).solve sb M t).Budget (fun _ => 1) 1 c

/-! The program, and machine code: one of the binaries B under a shell that is admissible, on at most 2^31 bytes. -/
def program (code : Entry → Lang.Proc) (_ : Unit) : Exec := fun e => (code e).events
variable {ι : Type} (B : ι → Processor.Binary Entry) (code : Entry → Lang.Proc)
noncomputable def unfit (x : ι × Processor.Shell Entry) : Cmd → Nat
  | .xof _ | .expose _ => 0
  | .make | .again _ => Processor.unfit (B x.1) code x.2 []
  | .sign _ _ _ msg _ => Processor.unfit (B x.1) code x.2 [msg]
end MlDsa.Signer
