import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.StartEval
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.Base
open Moulin.Proof.Box MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Cored
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β : Type} {Q : Type} {R : Q → Type} {σ : Type}

theorem runC_keeps (ch : Pick) {ans : (q : Q) → σ → Feed → R q × σ × Feed} {I : σ → Prop}
    (h : ∀ q s f, I s → I (ans q s f).2.1) (p : Prog Q R α) : ∀ s f, I s → I (runC ch ans p s f).2.1 := by
  induction p with
  | ret a => exact fun _ _ a => a
  | ask q k ih => exact fun s f a => ih _ _ _ (h q s f a)
  | draw p k ih => exact fun s f a => ih _ _ _ a
inductive All (V : α → Prop) : Prog Q R α → Prop
  | ret {a} : V a → All V (.ret a)
  | ask {q k} : (∀ y, All V (k y)) → All V (.ask q k)
  | draw {γ : Type} {p : PMF γ} {k} : (∀ y, All V (k y)) → All V (.draw p k)
theorem All.run {V : α → Prop} {p : Prog Q R α} (h : All V p) (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed) :
    ∀ s f, V (runC ch ans p s f).1 := by
  induction h with
  | ret a => exact fun _ _ => a
  | ask _ ih => exact fun _ _ => ih _ _ _
  | draw _ ih => exact fun _ _ => ih _ _ _
theorem All.bind {V : α → Prop} {W : β → Prop} {p : Prog Q R α} (h : All V p) {g : α → Prog Q R β}
    (hg : ∀ a, V a → All W (g a)) : All W (p >>= g) := by
  induction h with
  | ret a => exact hg _ a
  | ask _ ih => exact .ask ih
  | draw _ ih => exact .draw ih
theorem all_true (p : Prog Q R α) : All (fun _ => True) p := by
  induction p with
  | ret a => exact .ret trivial
  | ask q k ih => exact .ask ih
  | draw p k ih => exact .draw ih
theorem All.map {V : α → Prop} {W : β → Prop} {p : Prog Q R α} (h : All V p) {g : α → β} (hg : ∀ a, V a → W (g a)) :
    All W (g <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun a v => .ret (hg a v)

theorem All.mono {V W : α → Prop} {p : Prog Q R α} (h : All V p) (e : ∀ a, V a → W a) : All W p := by
  induction h with
  | ret a => exact .ret (e _ a)
  | ask _ ih => exact .ask ih
  | draw _ ih => exact .draw ih

def More (late : Prop) (s s' : State G) : Prop := ∃ new, s'.stored = new ++ s.stored ∧ (¬ late → new = [])
theorem More.same {late} {s s' : State G} (h : s'.stored = s.stored) : More late s s' := ⟨[], h, fun _ => rfl⟩
theorem More.trans {late} {s s' s'' : State G} (h : More late s s') (h' : More late s' s'') : More late s s'' := by
  obtain ⟨a, e, u⟩ := h; obtain ⟨b, e', v⟩ := h'
  exact ⟨b ++ a, by rw [e', e, List.append_assoc], fun n => by rw [u n, v n]; rfl⟩
def Unstored (late : Prop) : PostCommit G α → Prop
  | .ask x k => (x matches .store .. → late) ∧ ∀ y, Unstored late (k y)
  | _ => True
theorem unstored_true (F : PostCommit G α) : Unstored True F := by
  induction F with
  | ask x k ih => exact ⟨fun _ => trivial, ih⟩
  | _ => trivial
abbrev hooks (w : Bool → X Vals) : Hooks G X := ⟨id, w, fun _ _ => pure⟩
theorem settle_more {late} (w) (c : ℕ) (F : PostCommit G (Option ReadyBatch)) (hF : Unstored late F) (s : State G) :
    All (fun y => More late s y.2) (State.settle (hooks w) c F s) := by
  induction F generalizing s with
  | done b => exact .ret (.same rfl)
  | fail => exact .ret (.same rfl)
  | send m k _ => simp only [State.settle]; cases s.runs[c]? <;> exact .ret (.same rfl)
  | ask x k ih =>
    simp only [State.settle]
    rcases s.runs[c]? with _ | a
    · exact .ret (.same rfl)
    refine All.bind (V := fun y => More late s y.2) ?_ fun y v => (ih y.1 (hF.2 _) y.2).mono fun _ => v.trans
    cases x
    case store key share => exact .ret ⟨[_], rfl, fun n => absurd (hF.1 rfl) n⟩
    case report => exact .ret (.same rfl)
    all_goals exact (all_true _).map fun _ _ => .same rfl
theorem enter_more (w) (e : Entry G) (s : State G) : All (fun y => y.2.stored = s.stored) (State.enter (hooks w) e s) := by
  have fin (p : PostCommit G (Option ReadyBatch)) (hp : Unstored False p) (a) :
      All (fun y => y.2.stored = s.stored) (State.settle (hooks w) s.runs.length p { s with runs := s.runs ++ [a] }) :=
    (settle_more w _ p hp _).mono fun _ ⟨_, e, u⟩ => by rw [e, u id]; rfl
  unfold State.enter
  dsimp only
  split
  · rw [bind_map_left]; exact (all_true _).bind fun _ _ => fin _ (by exact trivial) _
  · exact fin _ (by exact trivial) _
  · exact fin _ (by exact trivial) _

def Bare' (w : World G) : Prop := w.tables = [] ∧ ∀ x ∈ w.committed, x.2 = 0
theorem early_settle (v) (w : World G) (c : ℕ) (a : PrepRun G) (F : PreCommit G (PrepResult G)) (s : State G) :
    All (fun y => (Bare' w → Bare' y.1.2) ∧ y.2.stored = s.stored)
      ((w.settle (mode (hooks v) fun _ _ _ => pure 0) c a F).run s) := by
  cases F
  case done κ =>
    simp only [World.settle, World.commit]
    rcases Transcript.sid _ with _ | I
    · exact .ret ⟨id, rfl⟩
    simp only [Option.elim]
    split
    · exact (enter_more v _ s).map fun _ e => ⟨id, e⟩
    · exact (enter_more v _ s).map fun _ e => ⟨fun h => ⟨h.1, fun x hx =>
        (List.mem_append.1 hx).elim (h.2 x) fun m => List.mem_singleton.1 m ▸ rfl⟩, e⟩
  all_goals exact .ret ⟨id, rfl⟩
def Made : StepCall G → Prop | .move (.reply ..) | .move (.online (.next ..)) => False | _ => True
theorem core_all (x : StepCall G) (hx : Made x) (z : GameState G) :
    All (fun y => (Bare' z.1 → Bare' y.2.1) ∧ More (x matches .next ..) z.2 y.2.2) (x.answer z) := by
  obtain ⟨w, s⟩ := z
  rcases x with (⟨j, t⟩ | _ | c | _ | (o | _ | ⟨c, ts, msg⟩ | _)) | ⟨c, r, p, d, v⟩ | ⟨c, r, p⟩ <;> try exact hx.elim
  · simp only [StepCall.answer, host, MoulinMajority.answer]
    refine All.map (V := fun y => (Bare' w → Bare' y.1.2) ∧ y.2.stored = s.stored) ?_ fun _ h => ⟨h.1, .same h.2⟩
    show All _ ((ite _ _ _ : StateT _ _ _).run s)
    split
    exacts [(early_settle (fun _ => drawWideMask) _ _ _ _ s).mono fun _ h => h, .ret ⟨id, rfl⟩]
  · simp only [StepCall.answer, host, MoulinMajority.answer]
    cases w.runs[c]? <;> exact .ret ⟨id, .same rfl⟩
  · exact .ret ⟨id, .same rfl⟩
  · exact .ask fun _ => .ret ⟨id, .same rfl⟩
  · simp only [StepCall.answer, host, MoulinMajority.answer]
    refine All.map (V := fun y => y.1.2 = w ∧ y.2.stored = s.stored) ?_ fun _ h => ⟨h.1 ▸ id, .same h.2⟩
    refine All.map (p := State.answer realHooks (.sign c ts msg) s) (V := fun y => y.2.stored = s.stored) ?_ fun _ h => ⟨rfl, h⟩
    simp only [State.answer]
    repeat' split
    all_goals first
      | exact .ret rfl
      | exact (settle_more (late := False) _ _ _ (by exact ⟨nofun, fun _ => trivial⟩) _).mono fun _ ⟨_, e, u⟩ => by rw [e, u id]; rfl
  · exact .ret ⟨id, .same rfl⟩
  · simp only [StepCall.answer]
    repeat' split
    all_goals first | exact .ret ⟨id, .same rfl⟩ | exact (early_settle _ _ _ _ _ s).map fun _ h => ⟨h.1, .same h.2⟩
  · simp only [StepCall.answer]
    repeat' split
    all_goals try exact .ret ⟨id, .same rfl⟩
    next y _ =>
    refine All.map (V := fun y => More True s y.2) ?_ fun _ ⟨n, e, _⟩ => ⟨id, n, e, fun u => absurd trivial u⟩
    cases y
    exacts [.ret (.same rfl), (settle_more (fun _ => drawWideMask) _ _ (unstored_true _) _).mono fun _ h => h]
end Refine.MoulinMajorityFull.Cored
