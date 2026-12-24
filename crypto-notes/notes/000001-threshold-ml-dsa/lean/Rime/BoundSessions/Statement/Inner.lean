import Rime.BoundSessions.Model.Encoding
import Rime.BoundSessions.Proof.ExpandA.Spec
import Rime.BoundSessions.Proof.Sessions.Spec
/-! # Bound sessions: the bound in the inner game

The terms of the masked form, with two changes. The distinguisher for MLWE, the solver of SelfTargetMSIS and the key-only forger run the layer loosen, and the term for two equal draws
of fresh bytes counts offers and commitments. The distinguisher for F also answers tags and gates. Rows, Sides and
Lifts make the reductions quantum programs around a quantum adversary, with counted calls. All bounds of this module
keep the identity keys in the game with named rnd, which asks more than EUF-CMA, and their distinguisher for ML-KEM
draws one seed for each run first. Rime.BoundSessions.Statement.Identity carries the bounds on typed oracles to
EUF-CMA for Hedged adversaries. The bounds on bytes (Whole) and with SHAKE128 (Wide), the strong win among them, are
not carried. -/
open Rime.Bound Rime.BoundSessions.Bound Rime.BoundSessions.Encoding Rime.BoundSessions.Whole Rime.Encoding Rime.Recorded
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Wire frame role sess strings)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Recorded
export Rime.Recorded (Released heads zero)
end Rime.BoundSessions.Recorded
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit Pos calls width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Cells Choice EachMasked Fit Written atop mark)
export Common.Hop (Flat Solver)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Bound

end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (WiredMasked stream)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Whole

end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (Ask Ask.isOra With atop byte of zero)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions
open Classical Finset Function Shared.Games Common Rime.BoundSessions.Keygen
open Rime.Bound (Choice Fit Written atop)
open Rime.BoundSessions.Bound (whole RowsKey Msis AsksKey FlatKey)
open Common.Hop (Solver Flat)
variable {ρ : Row} {W : World ρ.n}

namespace Bound
section
variable (S : Solvers) (C' : PieceSet (Masked.setting ρ W)) (x : Choice)
/-- The right side on typed oracles for the win c. -/
def termsMasked (c : Win) (ld : Fin ρ.n) (A : Attacker (Sg ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  whole S (Sg ρ W) (Share.work ρ) c C' ld A v N (masked C' x)
end
/-- The weak, the released and the strong win, and the released win read by message and commitment hash, at the gains v. -/
def UnderMasked (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice) (A : Attacker (Sg ρ W)) (v : Gains) (N : ℕ) : Prop :=
  (∀ c, (game _ c).chance A ≤ termsMasked solvers C' x c ld A v N) ∧ (Recorded.game _ Released).chance A ≤
    termsMasked solvers C' x .released ld A v N + max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))
/-- The bounds for any gains that bound the adversary. -/
def Bound : Prop :=
  EachMasked fun _ _ C' ld x => ∀ A v N, Pos v → v.Bounds Call.isOra A → Sends Call.isOra A N → UnderMasked C' ld x A v N
/-- The bounds for classical adversaries with q oracle calls. -/
def Counted : Prop := EachMasked fun _ _ C' ld x => ∀ A q N, (∀ i, Law.Calls Call.isOra (A i) q) → Sends Call.isOra A N →
  UnderMasked C' ld x A (Gains.counted q) N
/-- The bounds for the shadow of a quantum adversary. -/
def Quantum : Prop := EachMasked fun ρ W C' ld x => ∀ (A : Foe (Sg ρ W)) q d h N, A.Caps Call.isOra 1 q d h →
  Sends Call.isOra A.shadow N → UnderMasked C' ld x A.shadow (Gains.quantum q d h) N
/-- The solvers of MLWE, SelfTargetMSIS and MSIS in run r as quantum programs. -/
def RowsMasked (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice) (r : ℕ) : Prop :=
  let T := Sg ρ W; let w := Share.work ρ; let D := toDealt T C' ld r; let X := loosen ρ W; let L := Share.toSums C'
  let J := Core.Many.toIdeal C'; let F := Core.Many.frame ρ W x.tries; let k := width (Masked.setting ρ W)
  let own (n : ℕ) := atop (Masked.setting ρ W) w 2 (2 * (4 * ρ.n + (w + 3 * ((ρ.K + 1) * n))))
  (∀ weak, Solver (D.comp (X.comp (L.comp (J.comp (Core.toKey F (.claim weak)))))) Call.isOra (fun _ => false)
    (fun A => (Core.toKey F (.claim weak)).run (J.run (L.run (X.run (D.run A)))))
    (fun s => (s.1.2.1.data, (), s.2.2.1.cells, (), s.2.2.2.2.g, s.2.2.2.2.set))
    (fun d => d.1.Fits ld ∧ Cells W.qC d.2.2.1 ∧ Written (8 * F.na) d.2.2.2.2) k (own (9 * (x.tries + 1))) True) ∧
  Solver (D.comp (X.comp (L.comp (J.comp (Core.toSis F))))) Call.isOra (fun _ => true)
    (fun A => (Core.toSis F).run (J.run (L.run (X.run (D.run A)))))
    (fun s => (s.1.2.1.data, (), s.2.2.1.cells, (), s.2.2.2.2.g, s.2.2.2.2.set))
    (fun d => d.1.Fits ld ∧ Cells W.qC d.2.2.1 ∧ Written F.na d.2.2.2.2) k (own (16 * (x.tries + 1))) True ∧
  Msis T w C' ld r
/-- Each reduction on typed oracles, but the key-only forger, as a quantum program. -/
def Rows : Prop := EachMasked fun ρ W C' ld x => ∀ r, RowsKey (Sg ρ W) (Share.work ρ) C' ld r ∧ RowsMasked C' ld x r
/-- The calls of each problem's own oracle, for the forger with named rnd and the distinguisher that draws seeds first,
and the laws of all private tables. -/
def Sides : Prop := EachMasked fun ρ W C' ld _ => ∀ r, AsksKey (Sg ρ W) (Share.work ρ) C' ld r ∧ FlatKey (Sg ρ W) C' ld r ∧
  Flat (loosen ρ W).ν ∧ Flat (Share.toSums C').ν ∧ Flat (Core.Many.toIdeal C').ν
/-- The claims on typed oracles. -/
def Claims : Prop := Bound ∧ Counted ∧ Quantum ∧ Rows ∧ Sides ∧ Tags ∧ Host
end Bound

namespace Whole
open Rime.BoundSessions.Whole
/-- The frame of the bounds, for the adversaries and gains that meet P, on bytes. -/
def Each (P : ∀ {G} {T : Signer G} {C : Coding T}, Whole.Attacker C → Gains → Prop) : Prop :=
  EachMasked fun ρ _ C' ld x => ∀ w whole A v N, WiredMasked w → P (C := codeMasked w) A v → Sends Whole.Ask.isOra A N →
    Under (codeMasked w) whole (Share.work ρ) Released A v N (fun c B u => Bound.termsMasked solvers C' x c ld B u N)
      fun B u => Bound.termsMasked solvers C' x .released ld B u N + max 0 (u.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))
def Bound : Prop := Each fun A v => Pos v ∧ v.Bounds Whole.Ask.isOra A
def Counted : Prop := Each fun A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls Whole.Ask.isOra (A i) q
def Quantum : Prop := Each fun {_ _ C} A v =>
  ∃ (F : Foe C) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps Whole.Ask.isOra 1 q d h
/-- The forger with named rnd behind toRec, as a quantum program. -/
def Row : Prop := EachMasked fun ρ W _ _ _ => Whole.Forger (Sg ρ W) (Share.work ρ)
/-- A uniform stream gives each use of the hash its law, and each head of this form has an input. -/
def Laws : Prop := EachMasked fun ρ W _ _ _ => ∀ w : Wire (Masked.setting ρ W), WiredMasked w → Read (codeMasked w) fun k =>
  k < 16 ∨ role w.pre ≤ k ∧ k < role w.pre + 10 ∨ k = 44 ∨ sess w.pre ≤ k ∧ k < sess w.pre + 8
/-- Two uses of the hash with the sizes that the specification fixes have equal inputs only if they are equal. An entry of
round 4 is hashed as its joined strings. -/
def OneToOne : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (w : Wire (Masked.setting ρ W)),
  (WiredMasked w → let all := Sum.elim (Encoding.input w) (codeMasked w).input
    Set.InjOn all {x | Sum.elim Encoding.Sized (codeMasked w).sized x ∧ (all x).length < 2 ^ 64}) ∧
  (∀ l, Encoding.entryBytes w (.ofFour l) = l.flatMap B.bytes) ∧
  ∀ (j : Party (Masked.setting ρ W)) (l : List Seed), l.length = fourLength j →
    Encoding.Sized (G := Masked.setting ρ W) (.entry (.ofFour l))
/-- The claims on bytes. -/
def Claims : Prop := Bound ∧ Counted ∧ Quantum ∧ Row ∧ Laws ∧ Met ∧ Host ∧ Shape ∧ Behind ∧ Lifts ∧ OneToOne ∧ Shared
end Whole

namespace Wide
open Rime.BoundSessions.Wide
/-- The frame of the bounds, for the adversaries and gains that meet P, with SHAKE128 under ExpandA. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachMasked fun ρ W C' ld x => let t := BoundSessions.Wide.whole (Sg ρ W) (Share.work ρ) C' ld (Bound.masked C' x)
    (∀ A v N, P (Rime.Wide.Ask.isOra Call.isOra) A v → Sends (Rime.Wide.Ask.isOra Call.isOra) A N →
      Under (Share.work ρ) Released t (zero ρ) A v N) ∧
    ∀ w A v N, WiredMasked w → P (Rime.Wide.Ask.isOra Whole.Ask.isOra) A v →
      Sends (Rime.Wide.Ask.isOra Whole.Ask.isOra) A N →
      UnderBoth (codeMasked w) (Share.work ρ) Released t (zero ρ) A v N
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- The solvers of MLWE, SelfTargetMSIS and MSIS in run r as quantum programs. -/
def RowsMasked (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice) (r : ℕ) : Prop :=
  let T := Sg ρ W; let w := Share.work ρ; let D := planted T C' ld r; let X := loosen ρ W; let L := Share.toSums C'
  let J := Core.Many.toIdeal C'; let F := Core.Many.frame ρ W x.tries; let k := width (Masked.setting ρ W)
  let own (n : ℕ) := Rime.Wide.atop (Masked.setting ρ W) w 2 (2 * (4 * ρ.n + (w + 3 * ((ρ.K + 1) * n))))
  (∀ weak, Solver (D.comp (X.comp (L.comp (J.comp (Core.toKey F (.claim weak)))))) mark (fun _ => false)
    (fun A => (Core.toKey F (.claim weak)).run (J.run (L.run (X.run (D.run A)))))
    (fun s => (stored s.1, (), s.2.2.1.cells, (), s.2.2.2.2.g, s.2.2.2.2.set))
    (fun d => d.1.1.Fits ld ∧ Bound.Cells W.qC d.2.2.1 ∧ Written (8 * F.na) d.2.2.2.2) k (own (9 * (x.tries + 1))) True) ∧
  Solver (D.comp (X.comp (L.comp (J.comp (Core.toSis F))))) mark (fun _ => true)
    (fun A => (Core.toSis F).run (J.run (L.run (X.run (D.run A)))))
    (fun s => (stored s.1, (), s.2.2.1.cells, (), s.2.2.2.2.g, s.2.2.2.2.set))
    (fun d => d.1.1.Fits ld ∧ Bound.Cells W.qC d.2.2.1 ∧ Written F.na d.2.2.2.2) k (own (16 * (x.tries + 1))) True ∧
  BoundSessions.Wide.Msis T w C' ld r
/-- Each reduction below the inner game, but the key-only forger, as a quantum program: its layer, the data that it reads
at a call, its calls for a call and its own calls for a message. -/
def Rows : Prop := EachMasked fun ρ W C' ld x => BoundSessions.Wide.Forger (Sg ρ W) (Share.work ρ) ∧
  ∀ r, BoundSessions.Wide.RowsKey (Sg ρ W) (Share.work ρ) C' ld r ∧ RowsMasked C' ld x r
/-- The claims with SHAKE128 under ExpandA. -/
def Claims : Prop := Bound ∧ Counted ∧ Quantum ∧ Rows ∧ Host ∧ Lifts
end Wide
end Rime.BoundSessions
