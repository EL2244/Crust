import KeyMoves.Statement.EngineClaim
import Common.KeyOnly.Proof.Fixed
import Common.Tools.OracleTable

/-! # One working key under a fixed key and a fixed hash: the games between messages and ideal steps, for any caller and any last test -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open SeedEngine.Setting (engine func Answers)
open MoulinTables (Book Vault KeyTest around keeper)
open MoulinTables.Run (Joined)
open MoulinTables.Run.Frame (Ports Turn turn hashed matching MailCalls)
open scoped ENNReal

/-- The values of a list of programs, as a function that has the values `d` elsewhere. -/
def gather {Y ι : Type} {A : Y → Type} {V : ι → Type} (d : (i : ι) → V i) (x : (i : ι) → Prog Y A (V i)) : List ι → Prog Y A ((i : ι) → V i)
  | [] => pure d
  | i :: l => do let v ← x i; (update · i v) <$> gather d x l
/-- The chance of `φ` on the result and on what `obs` shows of the last state. -/
def one {Y α O : Type} {A : Y → Type} (E : Env Y A) (obs : E.σ → O) (P : Prog Y A α) (φ : α → O → Prop) : ℝ≥0∞ :=
  mean (E.start.bind (lawWith E.answer P)) fun r => ind (φ r.1 (obs r.2))

namespace Team
variable (t : Team) (Q : ℕ) (key : KeyOnly.Key) (g : Bytes → Out) {α : Type}
/-- The upper digits that a call for the key holds at `none`. -/
def upper (ring : Option Public → t.F.R.Slot × MoulinTables.Run.Frame.Entry → t.p.Party → t.F.words.R) (l : t.F.R.Slot × MoulinTables.Run.Frame.Entry) :
    t.F.words.R := 2 ^ l.2.elim (fun _ => 17) (fun _ => 16) * t.F.words.alg (t.F.words.pr (∑ j, ring none l j))
section Ports
variable {Y Z β : Type} {A : Y → Type} {B : Z → Type} (E : Ports t.F t.C t.C' Y A Z β B)
/-- Ports that store the value plus `u`, with the same points on `C⁺`. -/
def raise (u : t.F.R.Slot × MoulinTables.Run.Frame.Entry → t.F.words.R) : Ports t.F t.C t.C' Y A Z β B :=
  { E with store := fun l v y => E.store l (v + u l) fun j => y j + t.F.words.pts.fill (t.F.words.slot l.1) t.C'.1 (u l) 0 j }
/-- The preparers, with upper digits in the stored key if `up` holds. -/
def host (up : Bool) (υ : t.F.Dg → t.F.Rounds) : (c : Bytes ⊕ t.F.Turn t.C t.C' Z) → t.F.Home →
    t.F.Code Y A (Two (fun _ => Out) (Turn.Reply β B) c × t.F.Home)
  | .inl z, s => (·, s) <$> hashed z
  | .inr (.key a b), s => turn Q (if up then t.raise E (t.upper b) else E) key υ (.key a b) s
  | .inr x, s => turn Q E key υ x s
/-- The game around a caller, as a program that calls the engine alone. -/
def play (up : Bool) (P : t.F.Player t.C t.C' Z β B α) (φ : α → List Bytes → Prop) : Prog Y A Prop :=
  (aside MoulinTables.Wire.Table.law do
    let υ ← sample (unif (t.F.Dg → t.F.Rounds)); let r ← P.serve (t.host Q key E up υ) {}
    pure (φ r.1 r.2.desk.book.signed)).via fun | .inl z => call z | .inr z => pure (g z)
end Ports
def onMail (P : t.F.MailPlayer t.C t.C' α) (φ : α → List Bytes → Prop) : ℝ≥0∞ :=
  (SeedEngine.Setting.real t.X.profile).law (t.play Q key g (t.F.mailPorts t.C t.C') true P φ) True
def onRuns (up : Bool) (P : t.F.RunPlayer t.C t.C' α) (φ : α → List Bytes → Prop) : ℝ≥0∞ :=
  (func t.X.profile matching).law (t.play Q key g (t.F.runPorts t.C t.C') up P φ) True
def onWire (P : MoulinTables.Wire.Player t.F.R α) (φ : α → List Bytes → Prop) : ℝ≥0∞ :=
  fixed (V := fun _ => Out) g (do
    let r ← aside MoulinTables.Wire.Table.law (P.serve (σ := MoulinTables.Wire.Desk t.F.R × Vault t.p) (fun
      | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) MoulinTables.Wire.Table.Val) (.inl z)
      | .inr x, s => MoulinTables.Wire.move t.C t.C'.1 Q key x s) ({}, {}))
    pure (φ r.1 r.2.1.book.signed)) True
def onIdeal (P : MoulinTables.Adversary t.p α) (φ : α → List Bytes → Prop) : ℝ≥0∞ :=
  fixed (V := fun _ => Out) g (do let r ← (around t.C t.C'.1 Q P).serve (keeper key) {}; pure (φ r.1.1 r.1.2.signed)) True

/-! ## Both ends as hosts on the oracles of the working key -/
abbrev Ask := Bytes ⊕ t.Move
abbrev Ask.Reply : t.Ask → Type := Two (fun _ => Out) t.Reply
abbrev OwnCode := Prog t.Own (Own.Val t)
def own (z : t.Own) : t.OwnCode (Own.Val t z) := call z
/-- The hidden seed takes its pieces `υ` from their own label, and what stood in their place is shown instead. -/
def turned (a : t.G.Answers × (t.F.Dg × t.G.Sets → t.F.Index → MoulinTables.Fp)) : t.G.Answers × (t.F.Dg × t.G.Sets → t.F.Index → MoulinTables.Fp) :=
  (fun | .seed rid U => let b := a.1 (.seed rid U); if U = t.C' then (({ b.1.1 with round := a.2 (rid, U) }, b.1.2), b.2) else b | u => a.1 u,
    fun y => if y.2 = t.C' then (a.1 (.seed y.1 y.2)).1.1.round else a.2 y)
/-- A move on messages. Hidden streams, the pieces `υ_U` and pads are the values of all labels. -/
def stepMail (x : t.Ask) (s : t.F.Home × t.G.Real) : t.OwnCode (Ask.Reply t x × t.F.Home × t.G.Real) := do
  let hid : t.G.Answers ← gather (Classical.arbitrary _) (fun u => t.own (.inr (.engine u))) univ.toList
  let υ : t.F.Dg × t.G.Sets → t.F.Index → MoulinTables.Fp ← gather 0 (fun y => t.own (.inr (.round y.1 y.2))) univ.toList
  (fun r => (r.1.1, r.1.2, r.2)) <$> (t.host Q key (t.F.mailPorts t.C t.C') true (fun rid U => (t.turned (hid, υ)).2 (rid, U)) x s.1).serve (fun
    | .inl (.inl c), e => (engine t.X.profile c e).via fun z => t.own (.inl (.inl z))
    | .inl (.inr z), e => pure (g z, e)
    | .inr (.pads l), e => (·, e) <$> gather 0 (fun a => t.own (.inr (.pad l a))) univ.toList
    | .inr z, e => (·, e) <$> t.own (.inl (.inr z))) { s.2 with hid := (t.turned (hid, υ)).1.table }
def firstMail : t.F.Home × t.G.Real := ({}, SeedEngine.Setting.Real.first (Classical.arbitrary _))
@[reducible] def envMail : Env t.Ask (Ask.Reply t) := ⟨_, .pure (t.firstMail, fun _ => none), under (ro (Own.law t)) (t.stepMail Q key g)⟩
/-- A call of the ideal steps, with book and vault. -/
def stepBook {Y : Type} {A : Y → Type} (y : MoulinTables.Call t.p) (b : Book t.p × Vault t.p) : Prog Y A (y.Reply × Book t.p × Vault t.p) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((Book.step t.C t.C'.1 Q y b.1).serve (keeper key) b.2).via fun z => pure (g z)
/-- A move through the translators, on the ideal steps. -/
def stepIdeal : (x : t.Ask) → t.Below × Book t.p × Vault t.p → t.OwnCode (Ask.Reply t x × t.Below × Book t.p × Vault t.p)
  | .inl z, s => pure (g z, s)
  | .inr x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (t.down Q x s.1).serve (fun
      | .inl (.inl z), b => pure (g z, b) | .inl (.inr y), b => t.stepBook Q key g y b | .inr z, b => (·, b) <$> t.own z) s.2
@[reducible] def envIdeal : Env t.Ask (Ask.Reply t) := ⟨_, .pure ((t.start, {}, {}), fun _ => none), under (ro (Own.law t)) (t.stepIdeal Q key g)⟩
end Team

/-! ## The steps for one working key -/
section Steps
open MoulinTables.Run.Frame (through translate)
def MailNormal : Prop := ∀ (t : Team) Q key g (α : Type) (P : t.F.MailPlayer t.C t.C' α) φ,
  one (t.envMail Q key g) (·.1.1.desk.book.signed) P φ ≤ t.onMail Q key g P φ
def MailToRuns : Prop := ∀ (t : Team) Q key g (α : Type) (P : t.F.MailPlayer t.C t.C' α) φ k ε h h' h'' m b, Joined t.X k ε → MailCalls P h h' h'' m b →
  t.onMail Q key g P φ ≤ t.onRuns Q key g true (through t.X P) φ + .ofReal (t.F.error k h'' m)
/-- Upper digits do not show in the functionality. -/
def UpperDigits : Prop := ∀ (t : Team) Q key g (α : Type) (P : t.F.RunPlayer t.C t.C' α) φ k ε, Joined t.X k ε →
  t.onRuns Q key g true P φ ≤ t.onRuns Q key g false P φ
def RunsToWire : Prop := ∀ (t : Team) Q key g (α : Type) (P : t.F.RunPlayer t.C t.C' α) φ k ε, Joined t.X k ε →
  t.onRuns Q key g false P φ ≤ t.onWire Q key g (translate t.X P) φ
def WireToIdeal : Prop := ∀ (t : Team) Q key g (α : Type) (P : MoulinTables.Wire.Player t.F.R α) φ k ε h h' m, Joined t.X k ε → P.Calls h h' m →
  t.onWire Q key g P φ ≤ t.onIdeal Q key g (MoulinTables.Wire.translate t.C t.C'.1 Q P) φ + .ofReal (2 * (h' + m) * ε)
def IdealNormal : Prop := ∀ (t : Team) Q key g (α : Type) (P : t.F.MailPlayer t.C t.C' α) φ,
  t.onIdeal Q key g (MoulinTables.Wire.translate t.C t.C'.1 Q (translate t.X (through t.X P))) φ ≤ one (t.envIdeal Q key g) (·.1.2.1.signed) P φ
end Steps

/-! ## Many systems side by side -/
section Many
variable {ι O α : Type} {Y : ι → Type} {A : (i : ι) → Y i → Type}
/-- Each system starts at its first call. -/
def sideBy (E : (i : ι) → Env (Y i) (A i)) (x : (i : ι) × Y i) (s : (i : ι) → Option (E i).σ) : PMF (A x.1 x.2 × ((i : ι) → Option (E i).σ)) :=
  ((s x.1).elim (E x.1).start .pure).bind fun a => ((E x.1).answer x.2 a).map fun r => (r.1, update s x.1 (some r.2))
/-- The chance of `W` on the result and on what shows of each system, which is `o` if it has not started. -/
def many (E : (i : ι) → Env (Y i) (A i)) (obs : (i : ι) → (E i).σ → O) (o : O) (P : Prog ((i : ι) × Y i) (fun x => A x.1 x.2) α) (W : α → (ι → O) → Prop) : ℝ≥0∞ :=
  mean (lawWith (sideBy E) P fun _ => none) fun r => ind (W r.1 fun i => (r.2 i).elim o (obs i))
end Many
/-- **The hybrid over systems in the order of their first calls.** -/
def Hybrid : Prop := ∀ (ι O κ : Type) (Y : ι → Type) (A : (i : ι) → Y i → Type) (E E' : (i : ι) → Env (Y i) (A i)) (obs : (i : ι) → (E i).σ → O)
  (obs' : (i : ι) → (E' i).σ → O) (o : O) (c : κ → (i : ι) → Y i → Bool) (N : ι → κ → ℕ) (ε : ι → ℝ≥0∞),
  (∀ i (α : Type) (P : Prog (Y i) (A i) α) φ, (∀ k, P.Calls (c k i) (N i k)) → one (E i) (obs i) P φ ≤ one (E' i) (obs' i) P φ + ε i) →
  ∀ (α : Type) (P : Prog ((i : ι) × Y i) (fun x => A x.1 x.2) α) W (e : ℝ≥0∞), (∀ k i, P.Calls (fun x => x.1 = i ∧ c k x.1 x.2) (N i k)) →
    Names (fun x => some x.1) (∑ i ∈ ·, ε i ≤ e) P ∅ → many E obs o P W ≤ many E' obs' o P W + e

end KeyMoves.OnEngine
