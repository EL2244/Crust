import Refine.MoulinMajorityFull.Proof.AbsQuorum
import Refine.MoulinMajorityFull.Proof.LocalFlow
import Refine.MoulinMajorityFull.Proof.ProgramIs
import Rust.MoulinMajorityFull.Types.Prep
open _root_.Rust MoulinMajority
open moulin_majority_full moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
open Aeneas Aeneas.Std
variable {G : Setup}

def endKind {α : Type} : Aeneas.Std.core.result.Result α End → Halt → Prop
  | .Err .Disclosed, h => h = .disclosed
  | .Err (.Failed .EchoTag), h => h = .complaint ∨ h = .fail
  | .Err (.Failed .FreeName), h => h = .disk
  | .Err .Disk, h => h = .disk
  | .Err .Source, h => h = .source
  | .Err _, h => h = .fail
  | .Ok _, _ => False

theorem endKind_err {α : Type} {t : Aeneas.Std.core.result.Result α End} {h : Halt} (he : endKind t h) :
    ∃ e, t = .Err e := by
  rcases t with a | e
  · exact he.elim
  · exact ⟨e, rfl⟩

structure RunningIs {Self S : Type} (X : Tables) (I : prep.Running Self) (line : Self → Line) (p : Role G S)
    (Rel : Self → S → Prop) (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec Aeneas.Std.U8) → S → Message G →
      Finset (Party G) → Bool → Bool → Step → Prop)
    (Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop)
    (Shown : program.Program → S → Bytes → Prop) : Prop where
  (carry : ∀ x s fs dt b echo lists spread step, Rel x s → Flight fs dt s b echo lists spread step →
    Meets X line endKind (I.carry x fs dt) ((p.head b echo lists spread step).run s) (line x)
      (fun t x' v => Rel x' v.2 ∧ ∃ ld y, t = .Ok ld ∧ v.1 = .done y ∧ Out fs ld v.2 y))
  (noted : ∀ x s c o, Rel x s → c.val < 64 → ∃ x', I.noted x c o = .ok (o, x') ∧ Rel x' s ∧ line x' = line x)
  (sid : ∀ x s, Rel x s → ∃ r, I.rid x = .ok r ∧ bytes r.val = ridOf s)
  (group : ∀ x s, Rel x s → ∃ c, I.quorum x = .ok c ∧ QuorumIs c.val (taskOf s))
  (link : ∀ x s, Rel x s → ∃ o, I.link x = .ok o ∧ o.isSome = member)
  (shown : ∀ x s q m, Rel x s → Prog.Is q m → (∃ e, Shown q s e) → ∃ v, I.revealed x q = .ok v ∧ Shown q s (bytes v.val))
structure RunningCore {Self S : Type} (X : Tables) (I : prep.Running Self) (line : Self → Line) (p : Role G S)
    (Rel : Self → S → Prop) (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec Aeneas.Std.U8) → S → Message G →
      Finset (Party G) → Bool → Bool → Step → Prop)
    (Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop) : Prop where
  (carry : ∀ x s fs dt b echo lists spread step, Rel x s → Flight fs dt s b echo lists spread step →
    Meets X line endKind (I.carry x fs dt) ((p.head b echo lists spread step).run s) (line x)
      (fun t x' v => Rel x' v.2 ∧ ∃ ld y, t = .Ok ld ∧ v.1 = .done y ∧ Out fs ld v.2 y))
  (noted : ∀ x s c o, Rel x s → c.val < 64 → ∃ x', I.noted x c o = .ok (o, x') ∧ Rel x' s ∧ line x' = line x)
  (sid : ∀ x s, Rel x s → ∃ r, I.rid x = .ok r ∧ bytes r.val = ridOf s)
  (group : ∀ x s, Rel x s → ∃ c, I.quorum x = .ok c ∧ QuorumIs c.val (taskOf s))
  (link : ∀ x s, Rel x s → ∃ o, I.link x = .ok o ∧ o.isSome = member)

theorem RunningIs.core {Self S : Type} {X : Tables} {I : prep.Running Self} {line : Self → Line} {p : Role G S}
    {Rel : Self → S → Prop} {ridOf : S → Bytes} {taskOf : S → MoulinMajority.Task G} {member : Bool}
    {Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec Aeneas.Std.U8) → S → Message G →
      Finset (Party G) → Bool → Bool → Step → Prop}
    {Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop}
    {Shown : program.Program → S → Bytes → Prop}
    (h : RunningIs X I line p Rel ridOf taskOf member Flight Out Shown) : RunningCore X I line p Rel ridOf taskOf member Flight Out :=
  ⟨h.carry, h.noted, h.sid, h.group, h.link⟩

def Role.Quiet {Self S : Type} (p : Role G S) (Rel : Self → S → Prop) (y : Landing G) (s : S) : Prop :=
  ∃ s', ((p.tail y).run s).run = pure (.ok ((y.r, y.lst), s')) ∧ ∀ x, Rel x s → Rel x s'

theorem send_prog {S : Type} (p : Role G S) (b : Message G) (e : Finset (Party G)) (li sp : Bool) (st : Step) (s : S) :
    ((p.oneRound b e li sp st).run s).run = ((p.head b e li sp st).run s).run >>= fun r => match r with
      | .error h => pure (.error h)
      | .ok (.last m, s1) => pure (.ok (.last m, s1))
      | .ok (.done y, s1) => (fun q => q.map fun a => (Last.done a.1, a.2)) <$> ((p.tail y).run s1).run := by
  simp only [Role.oneRound, StateT.run_bind, ExceptT.run_bind]
  congr 1
  funext r
  rcases r with h | ⟨y | m, s1⟩
  · rfl
  · dsimp only
    rw [StateT.run_map, ExceptT.run_map]
  · rfl

theorem party_quiet (K : Kem) (y : Landing G) (H : Here G) (h2 : 2 ≤ y.n) (hw : ¬ (y.n = 22 ∧ H.l.task matches .keygen _)) :
    ((Here.takeTail K y).run H).run = pure (.ok ((y.r, y.lst), ({ H with
      l := { H.l with taken := (fit G.point H.l.task.parties H.l.task.f y.r.list).elim 0 fun z =>
        (List.range H.l.live).countP fun n => (z 0 n).1 = 1 }, received := H.l.task.receives y.n H.received (H.l.received y.x),
      past := y.r :: H.past } : Here G))) := by
  have h0 : ¬ (y.n = 0 ∧ H.bare = false) := fun h => by omega
  have h0' : y.n ≠ 0 := by omega
  have h1 : y.n ≠ 1 := by omega
  simp only [Here.takeTail, StateT.run_bind, StateT.run_get, lift, StateT.run_lift, h0', h1, false_and, if_false,
    ExceptT.run_bind, ExceptT.run_pure, pure_bind, StateT.run_set, StateT.run_pure]
  split_ifs with hc
  · exact absurd hc hw
  · rfl

end Refine.MoulinMajorityFull
