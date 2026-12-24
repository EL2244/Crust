-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.Settle`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpChain
import MoulinHelped.Adaptive.Static.Proof.Simulation.Plan
open Moulin.Proof.Box MoulinMajority MoulinMajority.IdealSigner
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call fixed_sample serve_bind)
variable {G : Setup} {α β : Type} (g : Oracles) (l : List KeyState)

@[simp] theorem onBox_pure (a : α) : onBox G g (pure a) l = PMF.pure (a, l) := rfl
@[simp] theorem onBox_bind (p : OverIdeal α) (f : α → OverIdeal β) :
    onBox G g (p >>= f) l = (onBox G g p l).bind fun r => onBox G g (f r.1) r.2 := by
  unfold onBox; rw [serve_bind, fixed_bind]
@[simp] theorem onBox_map (f : α → β) (p : OverIdeal α) : onBox G g (f <$> p) l = (onBox G g p l).map fun r => (f r.1, r.2) := by
  rw [map_eq_pure_bind, onBox_bind]; rfl
@[simp] theorem onBox_sample (p : PMF α) : onBox G g (sample p) l = p.map (·, l) := rfl
theorem onBox_call (x : IdealSigner.Call) : onBox G g (call x) l = fixed g (IdealSigner.answer G.caps (IdealSigner.step G.caps) x l) :=
  congrArg (fixed g) (bind_pure (IdealSigner.answer G.caps (IdealSigner.step G.caps) x l))
@[simp] theorem onBox_boxed (p : X α) : onBox G g (viaIdeal p) l = (fixed g p).map (·, l) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, l) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
theorem onBox_under {of : ℕ} {k : KeyState} (hk : l[of]? = some k) (x : IdealSigner.Step) : onBox G g (under of x) l =
    (fixed g (IdealSigner.step G.caps x k)).map fun o => o.elim (none, l) fun r => (some r.1, l.set of r.2) := by
  rw [under, onBox_call]
  simp only [IdealSigner.answer, hk, fixed_map]
  congr 1; funext o; cases o <;> rfl
theorem onBox_key (cls : Moulin.Proof.Class) (h : l.length < G.maxKeys) : onBox G g (call (IdealSigner.Call.key cls)) l =
    keyLaw.map fun s => (some l.length, l ++ [⟨cls, s, [], none, none, ⟨[], []⟩⟩]) := by
  rw [onBox_call]
  show fixed g (if l.length < G.maxKeys then _ else _) = _
  rw [if_pos h, fixed_map, fixed_sample]

theorem fixed_serve (s : State G) (a : OnlineRun G) (x : Ask) : fixed g (s.serve a x) = PMF.pure (x.ans g, s.did g a x) := by
  cases x with
  | offsets r A mu wt =>
    have h : fixed g (each 32 fun τ : Fin 32 => (wt τ).elim (pure none) (pickOffset r hash A mu)) =
        PMF.pure fun τ : Fin 32 => (wt τ).bind (Up.Table.pick g r A mu) :=
      Up.fixed_each_pure g fun τ => by
        cases wt τ with
        | none => rfl
        | some x => exact Up.fixed_steer g r A mu x
    rw [State.serve, fixed_map, h, PMF.pure_map]
    congr 2
  | _ => rfl
theorem did_runs (s : State G) (a : OnlineRun G) (x : Ask) : (s.did g a x).runs = s.runs := by cases x <;> rfl
def State.called (s : State G) (a : OnlineRun G) (p : PostCommit G β) : State G := (p.asks g).foldl (State.did g a) s
theorem foldl_did_runs (a : OnlineRun G) : ∀ (x : List Ask) (s : State G), (x.foldl (State.did g a) s).runs = s.runs
  | [], _ => rfl
  | x :: l, s => (foldl_did_runs a l _).trans (did_runs g s a x)
theorem called_runs (s : State G) (a : OnlineRun G) (p : PostCommit G β) : (s.called g a p).runs = s.runs := foldl_did_runs g a _ s
def State.sends (s : State G) (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares)
    (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) : Response G × State G :=
  let y := a.send f (f.body a.own.2) k s.tags
  (.sent (f.body a.own.2), { s with runs := s.runs.set c y.1, tags := y.2 })
def State.ends (s : State G) (c : ℕ) (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) : Response G × State G :=
  let s' := s.called g a p
  match p.head g with
  | .send f k => s'.sends c a f k
  | .done b => (a.deposit b, { s' with runs := s'.runs.modify c (·.ready b) })
  | _ => (.quiet, s')
theorem fixed_settle (wide : Bool → X Vals) {pad : Pad G} {c : ℕ} {a : OnlineRun G} (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G,
    s.runs[c]? = some a → fixed g (State.settle (plainHooks wide pad) c p s) = PMF.pure (s.ends g c a p) := by
  induction p with
  | done b => intro s h; simp only [State.settle, h]; rfl
  | fail => intro s _; rfl
  | send f k _ =>
    intro s h
    simp only [State.settle, h, Option.elim, plainHooks, pure_bind, Option.getD_some]
    rfl
  | ask x k ih =>
    intro s h
    simp only [State.settle, h, Option.elim]
    show fixed g (s.serve a x >>= _) = _
    rw [fixed_bind, fixed_serve, PMF.pure_bind]
    exact ih _ _ (by rw [did_runs]; exact h)
theorem onBox_settle {c : ℕ} {a : OnlineRun G} (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, s.runs[c]? = some a →
    onBox G g (State.settle Sim.hooks c p s) l = match p.head g with
      | .send f k => (onBox G g (Sim.before a f.step (s.called g a p)) l).map fun r =>
          (r.1.sends c (r.1.runs[c]?.getD a) f k, r.2)
      | _ => PMF.pure (s.ends g c a p, l) := by
  induction p with
  | done b => intro s h; simp only [State.settle, h]; rfl
  | fail => intro s _; rfl
  | send f k _ =>
    intro s h
    simp only [State.settle, h, Option.elim, onBox_bind]
    rfl
  | ask x k ih =>
    intro s h
    simp only [State.settle, h, Option.elim]
    show onBox G g (viaIdeal (s.serve a x) >>= _) l = _
    rw [onBox_bind, onBox_boxed, fixed_serve, PMF.pure_map, PMF.pure_bind]
    exact ih _ _ (by rw [did_runs]; exact h)

def State.flew (s : State G) (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (v : Vals) :
    Response G × State G :=
  (.sent { sum := v }, { s with runs := s.runs.set c { a with log := (f, { sum := v }) :: a.log }, fast.waits := (c, k) :: s.fast.waits })
theorem fixed_brief {η : Hooks G X} (lift : ∀ {β : Type} (p : X β), η.lift p = p) {c : ℕ} {a : OnlineRun G} (x : Vals) (p : PostCommit G Unit) :
    ∀ s : State G, s.runs[c]? = some a → fixed g (State.fastSettle η c x p s) = match p.head g with
      | .send f k => (fixed g (η.pad a f x (s.called g a p))).map fun r => r.2.flew c a f k r.1
      | _ => PMF.pure (.quiet, s.called g a p) := by
  induction p with
  | done b => intro s _; rfl
  | fail => intro s _; rfl
  | send f k _ => intro s h; simp only [State.fastSettle, h, Option.elim, fixed_map]; rfl
  | ask z k ih =>
    intro s h
    simp only [State.fastSettle, h, Option.elim, lift]
    show fixed g (s.serve a z >>= _) = _
    rw [fixed_bind, fixed_serve, PMF.pure_bind]
    exact ih _ _ (by rw [did_runs]; exact h)
theorem onBox_brief {c : ℕ} {a : OnlineRun G} (x : Vals) (p : PostCommit G Unit) : ∀ s : State G, s.runs[c]? = some a →
    onBox G g (State.fastSettle Sim.hooks c x p s) l = match p.head g with
      | .send f k => (onBox G g (Sim.pad a f x (s.called g a p)) l).map fun r => (r.1.2.flew c a f k r.1.1, r.2)
      | _ => PMF.pure ((.quiet, s.called g a p), l) := by
  induction p with
  | done b => intro s _; rfl
  | fail => intro s _; rfl
  | send f k _ => intro s h; simp only [State.fastSettle, h, Option.elim, onBox_map]; rfl
  | ask z k ih =>
    intro s h
    simp only [State.fastSettle, h, Option.elim]
    show onBox G g (viaIdeal (s.serve a z) >>= _) l = _
    rw [onBox_bind, onBox_boxed, fixed_serve, PMF.pure_map, PMF.pure_bind]
    exact ih _ _ (by rw [did_runs]; exact h)
def State.Briefly (s : State G) (c : ℕ) (a : OnlineRun G) (p : PostCommit G Unit) (y : Response G × State G) : Prop := match p.head g with
  | .send f k => ∃ v s', (s.called g a p).Paid a f s' ∧ y = s'.flew c a f k v
  | _ => y = (.quiet, s.called g a p)
theorem briefly_of (wide : Bool → X Vals) {pad : Pad G} (h : Pad.Fits g pad) {s : State G} {c : ℕ} {a : OnlineRun G} (ha : s.runs[c]? = some a)
    (x : Vals) (p : PostCommit G Unit) : ∀ y ∈ (fixed g (State.fastSettle (plainHooks wide pad) c x p s)).support, s.Briefly g c a p y := by
  intro y hy
  rw [fixed_brief g (fun _ => rfl) x p s ha] at hy
  unfold State.Briefly
  generalize p.head g = q at hy
  cases q with
  | send f k => obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact ⟨r.1, r.2, h a f x _ r hr, rfl⟩
  | _ => exact (PMF.mem_support_pure_iff ..).1 hy
theorem paid_formed (s : State G) (a : OnlineRun G) (f : Outgoing G OutputShares) (y : Vals) (pads notes) :
    s.Paid a f (State.formed { s with fast.pads := pads, fast.notes := notes } a f y).2 := ⟨pads, notes, _, some y, fun _ => rfl, rfl⟩
theorem paid_none {s : State G} {a : OnlineRun G} {f : Outgoing G OutputShares} (h : ¬ f.holds (s.last a)) : s.Paid a f s :=
  ⟨_, _, _, none, fun e => absurd (e _) h, rfl⟩
theorem fits_padded : Pad.Fits g (State.padded (G := G)) := fun a f x s r hr => by
  unfold State.padded at hr
  dsimp only at hr
  split_ifs at hr with h
  · rw [fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨v, -, hr⟩ := hr
    exact (PMF.mem_support_pure_iff ..).1 hr ▸ paid_formed s a f _ _ s.fast.notes
  · exact (PMF.mem_support_pure_iff ..).1 hr ▸ paid_none h
theorem fits_ideal : Pad.Fits g (State.ideal (G := G)) := fun a f x s r hr => by
  unfold State.ideal at hr
  dsimp only at hr
  by_cases h : f.holds (s.last a)
  · rw [if_pos h, fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨v, -, hr⟩ := hr
    exact (PMF.mem_support_pure_iff ..).1 hr ▸ paid_formed s a f _ _ _
  · rw [if_neg h] at hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ paid_none h
end MoulinHelped.Adaptive
