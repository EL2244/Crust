import Bridge.Statement
import Bridge.Played
import Bridge.Group
import Moulin.Stmt
import Common.Threshold
/-! The parties of Moulin/Game as a scheme in the threshold game of Common, and a reduction from that game to Moulin/Game.

A party runs one step of Moulin/Game on a world that holds its own secrets and one of its processes, and the public keys and the public
parts of stored shares from a board. A process bears the number of the run that started it. -/
noncomputable section
namespace Bridge
open Threshold Threshold.Moulin Skel Classical Function
open Common (call Two)
open Common.Threshold (Types Committee Command Note Scheme Model Log Move Adversary Goal onOracles)
open E2E (Y)

/-- Parties are named by committee and index. A command carries a move of Moulin/Game and names a machine of the family. -/
abbrev Names (Ξ : Type) : Types :=
  { Id := Id, Card := Id, Pub := Unit, Key := Octets, Msg := Octets, Sig := Octets, Label := Moulin.Num, Aux := Cmd XQ × Ξ }
variable {Ξ σ : Type} (m₀ : Machine XQ σ) (m : Ξ → Machine XQ σ) (W : Moulin.Num → Com) (verify : Bytes → Bytes → Bytes → Orc (Option Bool))
abbrev Input (Ξ : Type) := Command (Names Ξ) ⊕ Cmd XQ × Ξ

/-! ## The scheme -/

def com (d : Moulin.Num) : Committee (Names Ξ) := ⟨(W d).T, (Finset.range (W d).N).image (d, ·), d⟩
/-- The family as the parties know it. -/
def plain (d : Moulin.Num) : Com := { W d with bad := [] }
def corrupt : Finset Id := Finset.univ.biUnion fun d => (W d).bad.toFinset.image (d, ·)
def move : Input Ξ → Cmd XQ × Ξ
  | .inl (.keygen _ a) | .inl (.reshare _ _ a) | .inl (.other a) | .inr a => a
  | .inl (.sign r) | .inl (.coordinate r) => r.aux
/-- The command names the party, its committee and the work of its move. Only a command to sign calls begin. -/
def Fits (i : Id) (run : ℕ) : Input Ξ → Prop
  | .inl (.keygen c (.start p .keygen .., _)) => p = i ∧ c = com W i.1
  | .inl (.reshare old new (.start p .leave d .., _)) => p = i ∧ old.com = com W i.1 ∧ new = com W d
  | .inl (.reshare old new (.start p .join d .., _)) => p = i ∧ old.com = com W d ∧ new = com W i.1
  | .inl (.sign ⟨h, _, M, .call _ .begin _ M', _⟩) => h.com = com W i.1 ∧ M = M'
  | .inl (.other (c, _)) => Free i c
  | .inr (.call h e .., _) => h = run ∧ e ≠ .begin
  | _ => False
/-- The run whose process a move concerns, and the move with the process named g. -/
def handle (run : ℕ) : Cmd XQ → ℕ | .call h .. => h | _ => run
def aimed (g : ℕ) : Cmd XQ → Cmd XQ | .call _ e a b => .call g e a b | c => c

/-- The secret, stored shares and processes of a party, and whether it answered a command to sign that named another key than the batch holds. -/
structure Party (σ : Type) where
  secret : Bytes := []
  files : List (Id × Bytes × Bytes) := []
  procs : ℕ → Option (Proc σ) := fun _ => none
  misnamed : Prop := False
/-- The ideal resource: public keys of parties, and the public parts of the stored shares that honest parties wrote, which it shows to honest parties alone. -/
structure Board where
  keys : Id → Option Bytes
  written : List (Id × Bytes)
inductive Ask | read | post (key : Option Bytes) (files : List Bytes) | claim (key : Octets)
def Board.serve (bad : Id → Prop) (c : Option Id) (x : Ask) (z : Board) : Board × Board :=
  let z : Board := match c, x with
    | some i, .post k l => if bad i then z else ⟨update z.keys i k, l.map (i, ·) ++ z.written⟩
    | some i, .claim k => if bad i ∧ z.keys i = none ∧ k.length = ekLen then { z with keys := update z.keys i (some k.nat) } else z
    | _, _ => z
  (if ∃ i ∈ c, ¬ bad i then z else { z with written := [] }, z)
def Party.world (s : Party σ) (i : Id) (z : Board) (h : ℕ) : World σ :=
  ⟨z.keys, fun _ => s.secret, s.files ++ (z.written.filter (·.1 ≠ i)).map fun x => (x.1, x.2, []), (s.procs h).toList, [], false⟩
/-- A key generation notes the key that the public part v of its store reports. -/
def notes : Option (Entry × Bytes) → List (Note (Names Ξ))
  | some (.keygen, v) => if h : ∃ k : Octets, v.take (P.pkLen + 1) = 5 :: k.nat then [.key h.choose] else []
  | _ => []
def board (x : Ask) := call (R := Two (fun _ : XQ => Y) fun _ => Board) (.inr x)
def Party.act (i : Id) (run : ℕ) (x : Input Ξ) (s : Party σ) :
    Common.Prog (XQ ⊕ Ask) (Two (fun _ => Y) fun _ => Board) ((Ans × List (Note (Names Ξ))) × Party σ) :=
  if Fits W i run x then do
    let h := handle run (move x).1
    let z : Board ← board .read
    match ← onOracles (up (step (m (move x).2) W (s.world i z h) (aimed 0 (move x).1))) with
    | none => pure ((.seen [], []), s)
    | some (a, w) =>
      let files := w.files.filter (·.1 = i)
      let _ ← board (.post (w.ek i) (files.map (·.2.1)))
      pure ((a, notes (w.procs.getLast?.map fun p => (p.task.e, m₀.view p.store))), ⟨w.secret i, files, update s.procs h w.procs.getLast?,
        s.misnamed ∨ ∃ r, x = .inl (.sign r) ∧ ∃ y ∈ w.begun, y.2.2.1 ≠ Octets.nat r.share.key⟩)
  else pure ((.seen [], []), s)
/-- A signature counts unless the verifier refuses it. -/
abbrev scheme : Scheme (Names Ξ) XQ fun _ => Y where
  In := Cmd XQ × Ξ
  Out := Ans
  State := Party σ
  Shared := Board
  Ask := Ask
  Ans _ := Board
  setup := pure ((), fun _ => {}, ⟨fun _ => none, []⟩)
  card _ i := i
  coins := .pure ()
  step i run x _ := Party.act m₀ m (plain W) i run x
  ideal bad c x z := pure (z.serve bad c x)
  verify _ k M s := (∃ v ∈ ·, v ≠ some false) <$> up (verify (Octets.nat k) (Octets.nat M) (Octets.nat s))

/-! ## The model and the goals -/

def coins : Cmd XQ → Option Octets | .start _ _ _ _ _ _ c => some c | _ => none
/-- Static corruption. The adversary chooses the coins of runs, never twice the same for one party, and a key generation that has
noted its key takes no further call. -/
def model : Model (scheme m₀ m W verify) := { Model.static fun c => (W c.label).f with
  allows w i run x := (∀ k, ¬ w.Noted i (handle run (move x).1) (.key k)) ∧
    ∀ c ∈ coins (move x).1, ∀ run t, w.Started i run t → c ∉ coins (move (.inl t)).1 }
abbrev Forged (Ξ : Type) := Common.Threshold.Forgery (Names Ξ)
/-- A win counts if no party answered a command to sign that named another key. -/
def named (win : Goal (scheme m₀ m W verify) (Forged Ξ)) : Goal (scheme m₀ m W verify) (Forged Ξ) := fun f g => do
  pure ((← win f g) ∧ ∀ i, ¬ (g.state i).misnamed)
/-- A valid signature under a key that was born, on a message that no committee of the family excuses at level 1, counted at approval. -/
def unexcused : Goal (scheme m₀ m W verify) (Forged Ξ) := fun f g => do
  pure ((← (scheme m₀ m W verify).verify () f.origin.key f.msg f.sig) ∧ g.log.Born f.origin ∧
    ∀ d, ¬ (model m₀ m W verify).Trivial g.log g.log.Approved false ⟨f.origin.key, com (plain W) d⟩ f.msg 1)
/-- A win of TS-UF-1, counted at approval, where each approval of the message under the key names the committee that made the key. -/
def atHome : Goal (scheme m₀ m W verify) (Forged Ξ) := fun f g => do
  pure ((← (model m₀ m W verify).unapproved 1 f g) ∧
    ∀ c r, g.log.Approved c r → r.share.key = f.origin.key → r.msg = f.msg → r.share = f.origin)

/-! ## The reduction -/
variable [Inhabited Ξ]

/-- The log, the keys, for each process its number in Moulin/Game, its kind and the public part of its store, and the number of processes. -/
structure Track where
  log : Log (scheme m₀ m W verify)
  keys : Id → Option Bytes := fun _ => none
  procs : Id → ℕ → Option (ℕ × Entry × Bytes) := fun _ _ => none
  count : ℕ := 0
def events : Ans → List (Ev Bytes) | .seen l => l | .y _ => []
variable {m₀ m W verify}
/-- The record after the move c of party i, for the process of the run h, was answered by the events l. -/
def Track.after (t : Track m₀ m W verify) (i : Id) (h : ℕ) (c : Cmd XQ × Ξ) (l : List (Ev Bytes)) : Track m₀ m W verify :=
  let t : Track m₀ m W verify := if l = [] then t else match c.1 with
    | .make _ => { t with keys := update t.keys i (some ((replies l).headD ([], [])).1) }
    | .start _ e _ a b .. =>
      { t with procs := update t.procs i (update (t.procs i) h (some (t.count, e, m₀.view ((m c.2).blank a b)))), count := t.count + 1 }
    | _ => t
  { t with procs := update t.procs i (update (t.procs i) h ((t.procs i h).map fun p => (p.1, p.2.1, (stored l).getD p.2.2))) }
/-- Each move of the common game is answered by at most one move of Moulin/Game. -/
def relay : (x : Move (scheme m₀ m W verify)) → Track m₀ m W verify → Prog (Cmd XQ × Ξ) Ans (x.Reply × Track m₀ m W verify)
  | .oracle q, t => .ask (.xof q, default) fun | .y y => .ret (y, t) | _ => .ret (default, t)
  | .step i run x, t =>
    if ¬ t.log.Corrupt i ∧ (model m₀ m W verify).allows t.log i run x ∧ (x.isLeft → ∀ c, ¬ t.log.Started i run c) then
      if Fits (plain W) i run x then
        let h := handle run (move x).1
        .ask (aimed (((t.procs i h).map (·.1)).getD t.count) (move x).1, (move x).2) fun a =>
          let t := t.after i h (move x) (events a)
          let n := notes ((t.procs i h).map (·.2))
          .ret (some (a, n), { t with log := t.log.add (.step i run x a n) })
      else .ret (some (.seen [], []), { t with log := t.log.add (.step i run x (.seen []) []) })
    else .ret (none, t)
  | .corrupt _, t => .ret (none, t)
  | .ideal c x, t =>
    if ∀ i ∈ c, t.log.Corrupt i then
      let z := (Board.serve t.log.Corrupt c x ⟨t.keys, []⟩).1
      match c, x with
      | some i, .claim k => .ask (.claim i k, default) fun _ => .ret (some z, { t with keys := z.keys })
      | _, _ => .ret (some z, t)
    else .ret (none, t)
def down {α : Type} : Common.Prog (Move (scheme m₀ m W verify)) Move.Reply α → Track m₀ m W verify → Prog (Cmd XQ × Ξ) Ans α
  | .ret a, _ => .ret a
  | .draw p k, t => .coin (if h : ∃ d, p.map some = pmf d then h.choose else .zero) fun b => down (k b) t
  | .ask x k, t => (relay x t).bind fun r => down (k r.1) r.2
/-- What the adversary gets at the start. -/
def first (W : Moulin.Num → Com) : Unit × (Id → Option (Party σ)) := ((), fun i => if i ∈ corrupt W then some {} else none)
def reduce (A : Adversary (scheme m₀ m W verify) (Forged Ξ)) : Prog (Cmd XQ × Ξ) Ans Forgery :=
  (down (A (first W)) { log := ⟨(), (corrupt W).toList.map .corrupt⟩ }).map fun f => (f.origin.key, f.msg, f.sig)
/-- The moves of Moulin/Game that can answer a move. -/
def Sends : Move (scheme m₀ m W verify) → Cmd XQ × Ξ → Prop
  | .oracle q, c => c = (.xof q, default)
  | .step _ _ x, c => ∃ g, c = (aimed g (move x).1, (move x).2)
  | .ideal (some i) (.claim k), c => c = (.claim i k, default)
  | _, _ => False
/-- Each draw takes finitely many values with rational chances. -/
def Rational {Q α : Type} {R : Q → Type} : Common.Prog Q R α → Prop
  | .ret _ => True
  | .draw p k => (∃ d, p.map some = pmf d) ∧ ∀ b, Rational (k b)
  | .ask _ k => ∀ y, Rational (k y)

/-! ## The claims -/

/-- A bound on Moulin/Game is a bound on both goals in the common game, and counts of moves carry over. -/
def Contained : Prop := ∀ (Ξ σ : Type) [Inhabited Ξ] (m₀ : Machine XQ σ) (m : Ξ → Machine XQ σ) W verify
  (A : Adversary (scheme m₀ m W verify) (Forged Ξ)),
  (Family m₀ m → (∀ k M s, Whole (verify k M s)) → (∀ d, (W d).Fit) → Rational (A (first W)) →
    ∀ win ∈ [unexcused m₀ m W verify, atHome m₀ m W verify],
      (model m₀ m W verify).adv rom (corrupt W) (named m₀ m W verify win) A ≤ played m₀ m W verify (reduce A)) ∧
  (∀ (cost : Cmd XQ × Ξ → ℕ) o n, (∀ x c, Sends x c → cost c ≤ (o x).toNat) → (A (first W)).Calls o n → (reduce A).Budget cost n) ∧
  ∀ (cost : Cmd XQ × Ξ → ℕ) o, (∀ x c, Sends x c → cost c ≠ 0 → o x) → (A (first W)).Calls o 0 → (reduce A).Budget cost 0
/-- The same for a program and the verifier of the games, at the game under Secure in Moulin/Stmt. -/
def OnProgram : Prop := ∀ code W (A : Adversary (scheme (codeMachine code) (fun _ : Unit => codeMachine code) W Fips.verify) (Forged Unit)),
  ((∀ d, (W d).Fit) → Rational (A (first W)) → ∀ win ∈ [unexcused _ _ W _, atHome _ _ W _],
    (model _ _ W _).adv rom (corrupt W) (named _ _ W _ win) A ≤ succ (codeMachine code) W Fips.verify ((reduce A).mapQ (·.1))) ∧
  ∀ (cost : Cmd XQ → ℕ) o n, (∀ x c, Sends x c → cost c.1 ≤ (o x).toNat) → (A (first W)).Calls o n → ((reduce A).mapQ (·.1)).Budget cost n
/-- The moves of the common game that a count of Moulin/Game marks. -/
def marked (cost : Cmd XQ → ℕ) : Move (scheme m₀ m W verify) → Bool
  | .oracle q => cost (.xof q) ≠ 0
  | .step _ _ x => cost (move x).1 ≠ 0
  | .ideal (some i) (.claim k) => cost (.claim i k) ≠ 0
  | _ => false
/-- The five counts of Secure meet the premise on counts. -/
def Counted : Prop := ∀ (Ξ σ : Type) [Inhabited Ξ] (m₀ : Machine XQ σ) (m : Ξ → Machine XQ σ) W verify,
  ∀ cost ∈ [Cmd.isXof, Cmd.isCall, Cmd.isMake, Cmd.isKeyRun, Cmd.isKeygen], ∀ (x : Move (scheme m₀ m W verify)) c,
    Sends x c → cost c.1 ≤ (marked cost x).toNat
/-- Under each oracle function, a signature counts in the common game unless Verify_internal of Fips204 refuses it. -/
def Judged : Prop := ∀ (Ξ σ : Type) (m₀ : Machine XQ σ) (m : Ξ → Machine XQ σ) W O b (pk M s : Octets), Bounded b → M ≠ [] →
  Common.fixed O ((scheme m₀ m W Fips.verify).verify () pk M s) = .pure (Fips204.verifyInternal P (xof O) b pk M s ≠ some false)

end Bridge
