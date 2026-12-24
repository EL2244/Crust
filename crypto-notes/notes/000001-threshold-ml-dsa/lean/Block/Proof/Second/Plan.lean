import Block.Proof.Middle
import Block.Proof.Sharing
/-! # From the middle game to the core: the joint state and its facts -/
noncomputable section
namespace Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets Public KeyingStage BatchStage TryStage)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

/-- The resources of the reduction, with the state of the core. -/
structure Joint where (b : Prep) (n : Memo) (B : Board rounds) (p : Public) (u : Secrets)
/-- What the log says: the commands on which parties started runs, and the holdings on the key's line. -/
structure Said where (started : ℕ → Command τ → Prop) (lined : Holding τ → Prop)
def Said.Le (s s' : Said) : Prop := (∀ j c, s.started j c → s'.started j c) ∧ ∀ h, s.lined h → s'.lined h
/-- The attempts that were requested. -/
def Said.tried (s : Said) : Set (ℕ × Slot) := attempts fun c => ∃ j, s.started j c
variable (g : Table) (bad : ℕ → Prop) (Q : Caps) (J : Joint)

def Joint.Named (sid : ℕ) (t : Task) : Prop := ∃ N, J.b.named sid = some (t, N)
def Joint.Drawn (sid : ℕ) (t : Task) : Prop := J.Named sid t ∧ (J.b.drawn sid).isSome
/-- The core was asked for the check at `a`. -/
def Joint.Asked (a : Place) : Prop :=
  J.Drawn a.sid a.task ∧ (J.B.check bad a.at).isSome ∧ J.n.check (a.sid, a.view.length) = some (truthCheck g J.u a)
/-- The value of `i₀` cancels the true sum. -/
def Joint.Cancels (a : Place) : Prop :=
  (J.B.counted a.at (a.task.lead bad)).getD 0 + (J.B.check bad a.at).getD 0 + truthCheck g J.u a = 0
def Joint.Passed (a : Place) : Prop := J.Asked g bad a ∧ J.Cancels g bad a
/-- The views of an attempt. -/
inductive Path (t : Task) (pub : Digits) (msg : Bytes) (D : Auth) (dw : Slot → Fin 768 → Fp) : List In → Prop
  | one : Path t pub msg D dw [.loaded D dw]
  | two {W} : (pickAt g t.key msg (unpack W + pub)).isSome → Path t pub msg D dw [.W W, .loaded D dw]
  | three {W v} : (pickAt g t.key msg (unpack W + pub)).isSome → Path t pub msg D dw [.v v, .W W, .loaded D dw]
  | four {W v σ} : (pickAt g t.key msg (unpack W + pub)).isSome → Path t pub msg D dw [.sum σ, .v v, .W W, .loaded D dw]
/-- The public digits of attempt `a`. -/
def Joint.pub (sid : ℕ) (t : Task) (a : Slot) : Digits :=
  pubDigits (g (.expandA t.key.1)) ((lead bad J.b ⟨sid, t, none, []⟩).pub a)
/-- The places at which a party may commit. -/
def Joint.Vows (s : Said) (j : ℕ) (a : Place) : Prop := J.Drawn a.sid a.task ∧ a.attempt = none ∧
  (∀ old h S c, a.task = .reshare old h S c → s.started j (.reshare h c (.reshare a.sid old S false))) ∧
  (a.task.receivers.isSome ∧ ((∃ sd D x db, a.view = [.seed sd, .sums D x db]) ∨ ∃ Xi bits t' y sd D x db,
      a.view = [.opened Xi bits t', .go, y, .seed sd, .sums D x db] ∧ J.Passed g bad { a with view := [.seed sd, .sums D x db] }) ∨
    a.task.receivers = none ∧ ∃ D dw, a.view = [.loaded D dw])
/-- The places at which a party may send. -/
def Joint.Sends (s : Said) (j : ℕ) (a : Place) : Prop := J.Drawn a.sid a.task ∧ match a.attempt with
  | none => a.view = [] ∨ a.task.receivers.isSome ∧ ((∃ D x db, a.view = [.sums D x db]) ∨ ∃ y sd D x db,
      a.view = [.go, y, .seed sd, .sums D x db] ∧ J.Passed g bad { a with view := [.seed sd, .sums D x db] })
  | some (k, msg) => ∃ old h S z D dw, a.task = .batch old h S z ∧ s.started j (.sign ⟨h, S, msg, .attempt a.sid k⟩) ∧
      J.Passed g bad ⟨a.sid, a.task, none, [.loaded D dw]⟩ ∧ Path g a.task (J.pub g bad a.sid a.task k) msg D dw a.view
/-- Party `j` sent for attempt `k` of `sid` on `msg` under the view `L`. -/
def Joint.Sent (j sid : ℕ) (k : Slot) (msg : Bytes) (L : List In) : Prop :=
  ∃ t S, (J.B.sent (⟨sid, t, some (k, msg), L⟩, S) j).isSome
/-- The stage of an attempt at the core, once it was asked up to the view `L`. -/
def stageAt (c : (Fin 768 → Fp) → Poly) (msg : Bytes) : List In → TryStage
  | [_] => .opened msg
  | [.W W, _] => .tested W (c W)
  | [.v _, .W W, _] => .masked (c W)
  | _ => .done

/-- The facts on the board alone. -/
structure Joint.Boarded (s : Said) : Prop where
  sent : ∀ a j, (J.B.sent a j).isSome → ¬ bad j ∧ a = a.1.at ∧ J.Sends g bad s j a.1
  vowed : ∀ a j, (J.B.vowed a j).isSome → a = a.1.at ∧ J.Vows g bad s j a.1 ∧ J.B.used j (rounds.ctx a.1)
  once : ∀ a a' j, (J.B.vowed a j).isSome → (J.B.vowed a' j).isSome → rounds.ctx a.1 = rounds.ctx a'.1 → a = a'
  counted : ∀ a j, (J.B.counted a j).isSome → (J.B.vowed a j).isSome
  path : ∀ j sid k msg msg' L L', J.Sent j sid k msg L → J.Sent j sid k msg' L' → msg = msg' ∧ (L <:+ L' ∨ L' <:+ L)
/-- The sessions, their caps and their start at the core. -/
structure Joint.Started (s : Said) : Prop where
  fit : ∀ sid t, J.Named sid t → t.Fit bad
  drawn : ∀ sid, (J.b.drawn sid).isSome → ∃ t, J.Named sid t
  pub : ∀ sid f, J.b.drawn sid = some f → ∀ i j, (f i).pub = (f j).pub
  one : ∀ sid sid' c c', J.Named sid (.keygen c) → J.Named sid' (.keygen c') → sid = sid'
  made : J.b.count.1 = 0 → ∀ sid c, ¬ J.Named sid (.keygen c)
  gen : J.p.made → ∃ sid c, J.Drawn sid (.keygen c)
  began : ∀ sid, (J.p.keying sid).isSome → J.p.made
  /-- The named sessions that have not started fit under the caps. -/
  room : ∃ R Z : Finset ℕ, (∀ sid t, J.Named sid t → (J.b.drawn sid).isSome ∨ (t.receivers.isSome → t.gen ∨ sid ∈ R) ∧
    (t.receivers = none → sid ∈ Z)) ∧ J.p.count.1 + #R ≤ J.b.count.2.1 ∧ J.p.count.2 + #Z ≤ J.b.count.2.2 ∧
    J.b.count.2.1 ≤ Q.resharings ∧ J.b.count.2.2 ≤ Q.blocks
  old : ∀ sid t, J.Drawn sid t → ∀ old h, (∃ S c, t = .reshare old h S c) ∨ (∃ S k, t = .batch old h S k) →
    s.lined h ∧ J.p.key = some h.key ∧ J.p.Kept old
  fresh : ∀ sid, J.b.drawn sid = none → J.p.keying sid = none ∧ J.p.batch sid = none ∧ ∀ l, J.n.check (sid, l) = none
  signed : ∀ msg ∈ J.p.signed, ∃ sid old h S z k, J.Drawn sid (.batch old h S z) ∧
    ∀ j ∈ S, ¬ bad j → s.started j (.sign ⟨h, S, msg, .attempt sid k⟩)
  opened : ∃ O : Finset (ℕ × Slot), #O = J.p.signed.length ∧ ∀ x ∈ O, J.p.tries x.1 x.2 ≠ .fresh ∧ x ∈ s.tried
  cap : s.tried.encard ≤ Q.attempts
  coins : J.p.coins = J.b.coins
  tossed : ∀ sid t, J.Named sid t → J.b.Tossed sid t
  joined : ∀ sid ∈ J.b.joined, J.p.key.isSome
/-- What the core has answered in a key generation or resharing. -/
structure Joint.Keyed (sid : ℕ) (t : Task) : Prop where
  first : J.n.first sid = truth g bad J.u J.b J.B ⟨sid, t, none, []⟩ + ((J.u.keying sid).total J.u.s).seed
  stage : (J.n.check (sid, 2) = none ∧ J.n.check (sid, 5) = none ∧ J.p.keying sid = some (t.gen, .started)) ∨
    ∃ sd D x db, J.Asked g bad ⟨sid, t, none, [.seed sd, .sums D x db]⟩ ∧
      (¬ J.Cancels g bad ⟨sid, t, none, [.seed sd, .sums D x db]⟩ ∨
        J.n.second sid = (((J.u.keying sid).total J.u.s).opened t.gen (g (.weights (label sid) sd)) (g (.expandA sd.rho)),
          listing (g (.weights (label sid) sd)) (modq (J.u.keying sid).wide.1, fun l => (J.u.keying sid).wide.2 l)) ∧
        (J.n.check (sid, 5) = none ∧ J.p.keying sid = some (t.gen, .seeded sd) ∨ ∃ Xi bits t' y,
          let a : Place := ⟨sid, t, none, [.opened Xi bits t', .go, y, .seed sd, .sums D x db]⟩
          J.Asked g bad a ∧ (J.Cancels g bad a → (t.gen → Accepted bits t') →
            J.p.Kept sid ∧ (t.gen → J.p.key = some (keyOf sd t')))))
/-- What the core has answered in a batch. -/
structure Joint.Batched (sid old : ℕ) (t : Task) : Prop where
  first : J.n.first sid = truth g bad J.u J.b J.B ⟨sid, t, none, []⟩
  stage : (J.n.check (sid, 1) = none ∧ J.p.batch sid = some (old, t.coin, J.pub g bad sid t, .started)) ∨
    ∃ D dw, J.Asked g bad ⟨sid, t, none, [.loaded D dw]⟩ ∧ (J.Cancels g bad ⟨sid, t, none, [.loaded D dw]⟩ →
      J.p.batch sid = some (old, t.coin, J.pub g bad sid t, .ready D.1 dw))
/-- What the core has answered in an attempt. -/
def Joint.Tried (sid : ℕ) (k : Slot) : Prop :=
  (J.p.tries sid k = .fresh ∧ ∀ l, J.n.round (sid, k, l) = none) ∨ ∃ t msg L L₀, J.Drawn sid t ∧ L ≠ [] ∧ L <:+ L₀ ∧
    J.Sent (t.lead bad) sid k msg L₀ ∧ J.p.tries sid k = stageAt (challenge g bad J.b ⟨sid, t, none, []⟩ k msg) msg L ∧
    (∀ L', L' <:+ L → L' ≠ [] → J.n.round (sid, k, L'.length) = some (truth g bad J.u J.b J.B ⟨sid, t, some (k, msg), L'⟩)) ∧
    ∀ l, L.length < l → J.n.round (sid, k, l) = none
structure Joint.Inv (s : Said) : Prop where
  board : J.Boarded g bad s
  started : J.Started bad Q s
  keyed : ∀ sid t, J.Drawn sid t → t.receivers.isSome → J.Keyed g bad sid t
  batched : ∀ sid old h S k, J.Drawn sid (.batch old h S k) → J.Batched g bad sid old (.batch old h S k)
  tried : ∀ sid k, J.Tried g bad sid k
  /-- Only key generation sets the key. -/
  unset : (∀ sid c, J.Named sid (.keygen c) → J.n.check (sid, 5) = none) → J.p.key = none

/-- What lasts, when party `i` or the adversary calls a resource. -/
structure Joint.Grows (i : Option ℕ) (J' : Joint) : Prop where
  named : ∀ sid x, J.b.named sid = some x → J'.b.named sid = some x
  drawn : ∀ sid f, J.b.drawn sid = some f → J'.b.drawn sid = some f
  passed : ∀ a, J.Passed g bad a → J'.Passed g bad a
  kept : ∀ o, J.p.Kept o → J'.p.Kept o
  key : ∀ k, J.p.key = some k → J'.p.key = some k
  sent : ∀ a j, i ≠ some j → J'.B.sent a j = J.B.sent a j
end Block.Middle.OnCore
