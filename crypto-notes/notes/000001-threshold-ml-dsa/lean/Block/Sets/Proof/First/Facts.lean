import Block.Proof.First.Facts
import Block.Sets.Statement
import Block.Sets.Proof.First.Hosts
/-! # Facts on a party's state, and steps that draw nothing -/
noncomputable section
namespace Block.Sets.Middle
open Block.Middle
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets)
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
section
variable (g : Table) (b : Prep) (i : ℕ) (m : Machine)
/-- The party takes part in the session `sid` with the task `t`. -/
def Part (sid : ℕ) (t : Task) : Prop :=
  (i, sid, false) ∈ b.fetched ∧ (∃ N, b.named sid = some (t, N)) ∧ i ∈ t.S ∧ ∀ o ∈ t.old, Has b i m o t.com
def Picked (sid : ℕ) (a : Slot) (msg : Bytes) (c : Option Pick) (L : List In) : Prop :=
  ∀ p ∈ c, ∀ W, L.getLast? = some (.W W) → ∀ t N, b.named sid = some (t, N) →
    pickAt g sid t.key msg (unpack W + pubDigits sid (g (.expandA t.key.1)) ((m.got sid false).pub a)) = some p
def RunOk : Run → Prop
  | .keying sid t _ => Part b i m sid t ∧ t.Keying
  | .joining sid t h listed => t.receivers = some h.com ∧ (listed → (i, sid, true) ∈ b.fetched ∧ ∃ N, b.named sid = some (t, N))
  | .batch sid t old h _ => Part b i m sid t ∧ ∃ S k, t = .batch old h S k
  | .online sid a msg c L => (i, sid, false) ∈ b.fetched ∧ Picked g b m sid a msg c L
  | .gathering .. => True
structure Facts : Prop where
  got : ∀ sid new f, (i, sid, new) ∈ b.fetched → b.drawn sid = some f → m.got sid new = f i
  stored : ∀ o x, m.stored o = some x → Has b i m o x.hold.com
  loaded : ∀ sid l, m.loaded sid = some l → Part b i m sid l.task ∧ ∃ S k, l.task = .batch l.old l.hold S k
  runs : ∀ n r, m.runs n = some r → RunOk g b i m r
end
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {u : Secrets} {b : Prep} {i n : ℕ} {m m' : Machine} {B : Board rounds}
theorem Part.mono (h : ∀ o c, Has b i m o c → Has b i m' o c) {sid t} (p : Part b i m sid t) : Part b i m' sid t :=
  ⟨p.1, p.2.1, p.2.2.1, fun o e => h _ _ (p.2.2.2 o e)⟩
theorem RunOk.mono (e : m'.got = m.got) (h : ∀ o c, Has b i m o c → Has b i m' o c) {r} (p : RunOk g b i m r) : RunOk g b i m' r := by
  cases r with
  | keying => exact ⟨p.1.mono h, p.2⟩
  | joining => exact p
  | batch => exact ⟨p.1.mono h, p.2⟩
  | online => exact ⟨p.1, by unfold Picked; rw [e]; exact p.2⟩
  | gathering => trivial
theorem Facts.set (F : Facts g b i m) {r : Option Run} (h : ∀ x ∈ r, RunOk g b i m x) : Facts g b i (m.set n r) := by
  refine ⟨F.got, F.stored, F.loaded, fun n' x e => RunOk.mono (m := m) rfl (fun _ _ => id) ?_⟩
  by_cases e' : n' = n
  · subst e'; exact h x ((show (m.set n' r).runs n' = r from update_self ..).symm.trans e)
  · exact F.runs n' x ((update_of_ne e' ..).symm.trans e)
theorem Facts.spend (F : Facts g b i m) (s) : Facts g b i { m with spent := s } :=
  ⟨F.got, F.stored, F.loaded, fun n x e => RunOk.mono (m := m) rfl (fun _ _ => id) (F.runs n x e)⟩
theorem Facts.load (F : Facts g b i m) {sid} {l : Loaded} (h : Part b i m sid l.task ∧ ∃ S k, l.task = .batch l.old l.hold S k) :
    Facts g b i { m with loaded := update m.loaded sid (some l) } := by
  refine ⟨F.got, F.stored, fun s x e => ?_, fun n x e => RunOk.mono (m := m) rfl (fun _ _ => id) (F.runs n x e)⟩
  by_cases e' : s = sid
  · subst e'; cases (update_self ..).symm.trans e; exact h
  · exact F.loaded s x ((update_of_ne e' ..).symm.trans e)
theorem Facts.store (F : Facts g b i m) {sid} {x : Stored} (f : (i, sid, x.new) ∈ b.fetched)
    (h : ∃ t N, b.named sid = some (t, N) ∧ t.receivers = some x.hold.com) : Facts g b i (m.store n sid x) := by
  have F' := F.set (n := n) (r := none) nofun
  have mono (o c) (H : Has b i (m.set n none) o c) : Has b i (m.store n sid x) o c := by
    obtain ⟨y, hy, f', r⟩ := H
    by_cases e : o = sid
    · subst e; exact ⟨x, update_self .., f, r⟩
    · exact ⟨y, (update_of_ne e ..).trans hy, f', r⟩
  refine ⟨F.got, fun o y e => ?_, fun s l e => ⟨(F'.loaded s l e).1.mono mono, (F'.loaded s l e).2⟩,
    fun n' r e => RunOk.mono (m := m.set n none) (m' := m.store n sid x) rfl mono (F'.runs n' r e)⟩
  by_cases e' : o = sid
  · subst e'; cases (update_self ..).symm.trans e; exact ⟨x, e, f, h⟩
  · exact mono _ _ (F'.stored o y ((update_of_ne e' ..).symm.trans e))
theorem Part.live (P : PrepFacts bad u b) {sid t} (p : Part b i m sid t) (at' L) (h : at'.isSome → t.old.isSome) :
    Live b (Place.at ⟨sid, t, at', L⟩) := ⟨⟨rfl, p.2.1⟩, P.fetched _ _ _ p.1, h⟩
theorem Part.got {sid t} (p : Part b i m sid t) : (upMachine bad u b i m).got sid false = lift bad u t sid i (m.got sid false) := by
  obtain ⟨N, e⟩ := p.2.1
  simp only [upMachine, if_pos p.1, taskOf_eq e]

variable (g Q bad u b i) in
def up (B : Board rounds) : Block.Middle.Real := ((upPrep bad u b, u.s), upBoard g bad u b B)
variable (g Q bad u b i) in
/-- Two programs of a party that draw nothing and stay in step. -/
def Det (p p' : Machine.Result) (B : Board rounds) : Prop := ∃ r B', lawWith (mid g Q bad i) p' ((b, u), B) = .pure (r, (b, u), B') ∧
  lawWith (real g Q bad i) p (up g bad u b B) =
    .pure (((mend g bad i ((b, u), B') r.1.1, r.1.2), upMachine bad u b i r.2), up g bad u b B') ∧ BoardFacts b B' ∧ Facts g b i r.2
namespace Det
variable {p p' : Machine.Result}
theorem notes (F : BoardFacts b B) (F' : Facts g b i m) (l) :
    Det g Q bad u b i (pure ((none, l), upMachine bad u b i m)) (pure ((none, l), m)) B := ⟨_, B, rfl, rfl, F, F'⟩
theorem quiet (F : BoardFacts b B) (F' : Facts g b i m) : Det g Q bad u b i (upMachine bad u b i m).quiet m.quiet B := notes F F' []
theorem step {α : Type} {q q' : Party α} {k k' : α → Machine.Result} {a : α} {B' : Board rounds}
    (h' : lawWith (mid g Q bad i) q' ((b, u), B) = .pure (a, (b, u), B'))
    (h : lawWith (real g Q bad i) q (up g bad u b B) = .pure (a, up g bad u b B')) (d : Det g Q bad u b i (k a) (k' a) B') :
    Det g Q bad u b i (q >>= k) (q' >>= k') B := by
  unfold Det; rw [law_then h, law_then h']; exact d
theorem ora {z} {k k' : z.Answer → Machine.Result} (d : Det g Q bad u b i (k (g z)) (k' (g z)) B) :
    Det g Q bad u b i (ora z >>= k) (ora z >>= k') B := step (law_ora (fun _ _ => rfl) ..) (law_ora (fun _ _ => rfl) ..) d
theorem plain {α : Type} {q : Party α} {k k' : α → Machine.Result} (n : NoDraw q) (c : q.Calls (!isOra ·) 0)
    (d : ∀ a, Det g Q bad u b i (k a) (k' a) B) : Det g Q bad u b i (q >>= k) (q >>= k') B :=
  step (law_plain (fun _ _ => rfl) n c _) (law_plain (fun _ _ => rfl) n c _) (d _)
theorem send {a x x'} {k k' : Unit → Machine.Result} (e : x = x' + gap g bad u b a.1 i x')
    (d : Det g Q bad u b i (k ()) (k' ()) (B.act bad i (.send a x')).2) :
    Det g Q bad u b i (act (.send a x) >>= k) (act (.send a x') >>= k') B :=
  step (a := ()) (PMF.bind_pure _) ((PMF.bind_pure _).trans (congrArg (fun y => PMF.pure ((), _, y)) (send_up e))) d
theorem commit {a x x'} {k k' : Unit → Machine.Result} (e : x = x' + gapCheck g bad u a.1 i)
    (d : Det g Q bad u b i (k ()) (k' ()) (B.act bad i (.commit a x')).2) :
    Det g Q bad u b i (act (.commit a x) >>= k) (act (.commit a x') >>= k') B :=
  step (a := ()) (PMF.bind_pure _) ((PMF.bind_pure _).trans (congrArg (fun y => PMF.pure ((), _, y)) (commit_up e))) d
theorem follow {r} {k k' : Unit → Machine.Result} (d : Det g Q bad u b i (k ()) (k' ()) (B.act bad i (.follow r)).2) :
    Det g Q bad u b i (act (.follow r) >>= k) (act (.follow r) >>= k') B := step (a := ()) (PMF.bind_pure _) (PMF.bind_pure _) d
theorem ite {c : Prop} [Decidable c] {q q'} (d : c → Det g Q bad u b i p p' B) (d' : Det g Q bad u b i q q' B) :
    Det g Q bad u b i (if c then p else q) (if c then p' else q') B := by split_ifs with h; exacts [d h, d']
theorem release {a} (F : BoardFacts b B) (F' : Facts g b i m) (d : ∀ B', BoardFacts b B' → Det g Q bad u b i p p' B') :
    Det g Q bad u b i ((upMachine bad u b i m).given (act (.release a)) p) (m.given (act (.release a)) p') B :=
  step (a := (B.act bad i (.release a)).1) (PMF.bind_pure _)
    ((PMF.bind_pure _).trans (congrArg (fun y : Prop × _ => PMF.pure (y.1, _, y.2)) release_up))
    (ite (fun _ => d _ (F.release (bad := bad))) (quiet (F.release (bad := bad)) F'))
theorem passes {a} (P : PrepFacts bad u b) (F : BoardFacts b B) (F' : Facts g b i m)
    (d : ∀ B', BoardFacts b B' → Det g Q bad u b i p p' B') :
    Det g Q bad u b i ((upMachine bad u b i m).given (act (.passes a)) p) (m.given (act (.passes a)) p') B := by
  have e : (upBoard g bad u b B).act bad i (.passes a) =
      ((midAct g bad i (.passes a) ((b, u), B)).1, upBoard g bad u b (midAct g bad i (.passes a) ((b, u), B)).2) := by
    simp only [Board.act, midAct, Board.Passes, check_up P F]
    by_cases c : B.leave i = some a ∧ ∃ x ∈ check g bad u b B a, ∀ j ∈ honest bad a.2, ∃ σ ∈ B.counted a j, σ + x = 0
    · rw [if_pos c]; exact if_pos c
    · rw [if_neg c]; exact if_neg c
  have F₁ : BoardFacts b (midAct g bad i (.passes a) ((b, u), B)).2 := by
    simp only [midAct]; split_ifs; exacts [⟨F.sent, F.vowed, F.counted⟩, F]
  exact step (a := (midAct g bad i (.passes a) ((b, u), B)).1) (PMF.bind_pure _)
    ((PMF.bind_pure _).trans (congrArg (fun y : Prop × _ => PMF.pure (y.1, _, y.2)) e)) (ite (fun _ => d _ F₁) (quiet F₁ F'))
end Det
end Block.Sets.Middle
