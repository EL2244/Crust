import Common.Hops.Proof.HiddenBase
import Common.Hops.Proof.LawVal
import MoulinHelped.Proof.Fast.LinkStepFrame
import MoulinHelped.Proof.LinkWatch
open Common Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {Q α β σ τ : Type} {R : Q → Type}

theorem mix_le_val {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (Rel : PMF σ → τ → Prop) (last : ∀ a ν t, Rel ν t → avg ν (fin a) ≤ fin' a t)
    (step : ∀ x ν t (F : R x × σ → ℝ≥0∞) F', Rel ν t → (∀ r ν' t', Rel ν' t' → avg ν' (fun s => F (r, s)) ≤ F' (r, t')) →
      avg ν (fun s => avg (h x s) F) ≤ avg (h' x t) F') (p : Prog Q R α) : ∀ ν t, Rel ν t → avg ν (Hop.val h fin p) ≤ Hop.val h' fin' p t := by
  induction p with
  | ret a => intro ν t e; simp only [val_ret, funext (val_ret h fin a)]; exact last a ν t e
  | draw q k ih => intro ν t e; rw [val_draw, funext (val_draw h fin q k), avg_comm]; exact avg_mono _ fun b => ih b ν t e
  | ask x k ih =>
    intro ν t e; rw [val_ask, funext (val_ask h fin x k)]
    exact step x ν t _ _ e fun r ν' t' e' => ih r ν' t' e'

def sumsLaw (d : Transcript G) : PMF (Party G → Vals) :=
  (unif (Table G)).map fun π j => padOver j (d.task.signers \ G.corrupt) (fun i => (π j i, π i j)) .online
def putP (d : Transcript G) (v : Party G → Vals) (P : Pads G) : Pads G := P.map fun y => (y.1, if y.1 = d then v else y.2)
def Free (μ : PMF (Pads G)) (d : Transcript G) : Prop :=
  (∀ P ∈ μ.support, (P.lookup d).isSome) ∧ μ.bind (fun P => (sumsLaw d).map (putP d · P)) = μ
def Fits (μ : PMF (Pads G)) (Q : Pads G) : Prop := ∀ d, (∃ v, Q.lookup d = some v ∧ ∀ P ∈ μ.support, P.lookup d = some v) ∨
  Q.lookup d = none ∧ ((∀ P ∈ μ.support, P.lookup d = none) ∨ Free μ d)
variable {μ : PMF (Pads G)} {P Q₀ : Pads G} {d d' : Transcript G} {v : Party G → Vals}
theorem look_cons (d d' : Transcript G) (v) (P : Pads G) : ((d, v) :: P).lookup d' = if d' = d then some v else P.lookup d' := by
  rw [List.lookup_cons]; by_cases h : d' = d
  · simp [h]
  · rw [if_neg h, beq_false_of_ne h]
theorem look_put : (putP d v P).lookup d' = (P.lookup d').map fun u => if d' = d then v else u := by
  induction P with
  | nil => rfl
  | cons y P ih =>
    rw [putP, List.map_cons, look_cons, show y = (y.1, y.2) from rfl, look_cons]
    by_cases a : d' = y.1
    · rw [if_pos a, if_pos a, Option.map_some, a]
    · rw [if_neg a, if_neg a]; exact ih
theorem put_none (h : P.lookup d = none) : putP d v P = P := by
  refine (List.map_congr_left fun y m => ?_).trans (List.map_id P)
  have : y.1 ≠ d := fun c => by simpa [c] using List.lookup_eq_none_iff.1 h y m
  simp [this]
theorem put_comm (ne : d' ≠ d) (v w) (P : Pads G) : putP d' w (putP d v P) = putP d v (putP d' w P) := by
  simp only [putP, List.map_map]
  refine List.map_congr_left fun y _ => ?_
  by_cases c : y.1 = d <;> by_cases c' : y.1 = d' <;> simp_all
theorem Free.map (h : Free μ d) (f : Pads G → Pads G) (l : ∀ P, (f P).lookup d = P.lookup d) (c : ∀ v P, putP d v (f P) = f (putP d v P)) :
    Free (μ.map f) d := by
  refine ⟨fun P m => ?_, ?_⟩
  · obtain ⟨P₀, m₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rw [l]; exact h.1 P₀ m₀
  · conv_rhs => rw [← h.2]
    rw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun P => by rw [PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun w => c w P))
theorem Free.avg (h : Free μ d) (F : Pads G → ℝ≥0∞) : Common.avg μ F = Common.avg (sumsLaw d) fun v => Common.avg μ fun P => F (putP d v P) := by
  conv_lhs => rw [← h.2]
  simp only [avg_bind', Key.avg_map]; exact avg_comm ..
theorem put_cons (ne : d' ≠ d) (v w) (P : Pads G) : putP d' w ((d, v) :: P) = (d, v) :: putP d' w P := by simp [putP, ne.symm]
theorem Fits.used (h : Fits μ Q₀) (f : Pads G → Pads G) (l : ∀ d' ≠ d, ∀ P, (f P).lookup d' = P.lookup d')
    (c : ∀ d' ≠ d, ∀ w P, putP d' w (f P) = f (putP d' w P)) (v) : Fits (μ.map fun P => (d, v) :: f P) ((d, v) :: Q₀) := fun d' => by
  have sup {p : Option (Party G → Vals) → Prop} (ne : d' ≠ d) (u : ∀ P ∈ μ.support, p (P.lookup d')) :
      ∀ P ∈ (μ.map fun P => (d, v) :: f P).support, p (P.lookup d') := fun P m => by
    obtain ⟨P₀, m₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rw [look_cons, if_neg ne, l d' ne]; exact u P₀ m₀
  by_cases e : d' = d
  · refine .inl ⟨v, by rw [look_cons, if_pos e], fun P m => ?_⟩
    obtain ⟨P₀, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rw [look_cons, if_pos e]
  rw [look_cons, if_neg e]
  exact (h d').imp (fun ⟨w, a, b⟩ => ⟨w, a, sup (p := (· = some w)) e b⟩) fun ⟨a, b⟩ => ⟨a, b.imp (sup (p := (· = none)) e) fun u =>
    u.map _ (fun P => by rw [look_cons, if_neg e, l d' e]) fun w P => by rw [put_cons e, c d' e]⟩
theorem Fits.grown (h : Fits μ Q₀) (n : ∀ P ∈ μ.support, P.lookup d = none) :
    Fits (μ.bind fun P => (sumsLaw d).map fun v => (d, v) :: P) Q₀ := fun d' => by
  have sup {P} (m : P ∈ (μ.bind fun P => (sumsLaw d).map fun v => (d, v) :: P).support) : ∃ P₀ ∈ μ.support, ∃ v, P = (d, v) :: P₀ := by
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at m
    obtain ⟨P₀, m, v, -, rfl⟩ := m; exact ⟨P₀, m, v, rfl⟩
  obtain ⟨P₁, m₁⟩ := μ.support_nonempty
  by_cases e : d' = d
  · subst e
    refine .inr ⟨((h d').resolve_left fun ⟨w, _, b⟩ => by simpa [n P₁ m₁] using b P₁ m₁).1, .inr ⟨fun P m => ?_, ?_⟩⟩
    · obtain ⟨P₀, -, v, rfl⟩ := sup m; simp
    · rw [PMF.bind_bind]
      refine bind_congr_on fun P m => ?_
      rw [PMF.bind_map]
      refine (congrArg _ (funext fun v => ?_)).trans (PMF.bind_const _ _)
      exact congrArg (PMF.map · _) (funext fun w => by have := put_none (v := w) (n P m); simp only [putP] at this; simp [putP, this])
  have old {p : Option (Party G → Vals) → Prop} (u : ∀ P ∈ μ.support, p (P.lookup d')) :
      ∀ P ∈ (μ.bind fun P => (sumsLaw d).map fun v => (d, v) :: P).support, p (P.lookup d') := fun P m => by
    obtain ⟨P₀, m₀, v, rfl⟩ := sup m; rw [look_cons, if_neg e]; exact u P₀ m₀
  refine (h d').imp (fun ⟨w, a, b⟩ => ⟨w, a, old (p := (· = some w)) b⟩) fun ⟨a, b⟩ => ⟨a, b.imp (old (p := (· = none))) fun u =>
    ⟨old (p := (·.isSome)) u.1, ?_⟩⟩
  conv_rhs => rw [← u.2]
  simp only [PMF.bind_bind, PMF.bind_map]
  refine congrArg _ (funext fun P => ?_)
  simp only [comp_def, PMF.map]
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun w => congrArg _ (funext fun v => by rw [put_cons e]))

variable (g : (z : Ora) → z.Ans)
theorem fixed_draw (d : Transcript G) : fixed g ((fun π j => padOver j (d.task.signers \ G.corrupt) (fun i => (π j i, π i j)) .online) <$>
    (sample (unif (Table G)) : X _)) = sumsLaw d := (fixed_map ..).trans (congrArg (PMF.map _) (PMF.bind_pure _))
def Under (F F' : β × State G → ℝ≥0∞) : Prop := ∀ r s μ, Fits μ s.fast.pads → avg μ (fun P => F (r, setP P s)) ≤ F' (r, s)
theorem framed_le {p : StateT (State G) X β} (h : Framed p) {s : State G} (f : Fits μ s.fast.pads) {F F'} (u : Under F F') :
    avg μ (fun P => avg (fixed g (p (setP P s))) F) ≤ avg (fixed g (p s)) F' := by
  conv_rhs => rw [show p s = p (setP s.fast.pads s) from rfl, h]
  simp only [h s, fixed_map, Key.avg_map]
  rw [avg_comm]; exact avg_mono _ fun r => u r.1 (setP s.fast.pads r.2) μ f
theorem sooner_pad (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) {s : State G} (h : Fits μ s.fast.pads) {F F'} (u : Under F F') :
    avg μ (fun P => avg (fixed g (State.padded a f x (setP P s))) F) ≤ avg (fixed g (State.padded a f x s)) F' := by
  simp only [State.padded, show ∀ P, (setP P s).last a = s.last a from fun _ => rfl, show ∀ P, (setP P s).fast.pads = P from fun _ => rfl]
  split_ifs with c
  swap; · simp only [fixed_pure, avg_pure]; exact u 0 s μ h
  let y (v : Party G → Vals) := (f.body (additiveShares a.transcript.task a.party a.own.2)).sum + v a.party + x
  let out (v : Party G → Vals) := State.formed { s with fast.pads := (a.transcript, v) :: s.fast.pads } a f (y v)
  have one (v) (φ : Pads G → Pads G) (l c) : avg μ (fun P => F ((out v).1, setP ((a.transcript, v) :: φ P) (out v).2)) ≤ F' (out v) :=
    (Key.avg_map μ (fun P => (a.transcript, v) :: φ P) fun P => F ((out v).1, setP P (out v).2)).ge.trans (u _ (out v).2 _ (h.used φ l c v))
  simp only [fixed_bind, avg_bind', fixed_pure, avg_pure]
  rcases h a.transcript with ⟨v, e, e'⟩ | ⟨e, e' | e'⟩
  · rw [e]
    refine (avg_le_avg fun P m => le_of_eq ?_).trans ((one v id (fun _ _ _ => rfl) fun _ _ _ _ => rfl).trans_eq (avg_pure v fun b => F' (out b)).symm)
    rw [e' P m]; exact avg_pure ..
  · rw [e, Option.elim, fixed_draw]
    refine (avg_le_avg fun P m => le_of_eq (by rw [e' P m, Option.elim, fixed_draw])).trans ?_
    rw [avg_comm]; exact avg_mono _ fun v => one v id (fun _ _ _ => rfl) fun _ _ _ _ => rfl
  · rw [e, Option.elim, fixed_draw, e'.avg]
    refine avg_mono _ fun v => (avg_le_avg fun P m => le_of_eq ?_).trans (one v (putP a.transcript v)
      (fun d' ne P => by rw [look_put]; simp [ne]) fun d' ne w P => put_comm ne ..)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (e'.1 P m)
    rw [look_put, hw, Option.map_some, if_pos rfl]; exact avg_pure ..
theorem brief_le (c : ℕ) (x : Vals) (p : PostCommit G Unit) {F F'} (u : Under F F') : ∀ (s : State G) μ, Fits μ s.fast.pads →
    avg μ (fun P => avg (fixed g (State.fastSettle realHooks c x p (setP P s))) F) ≤ avg (fixed g (State.fastSettle realHooks c x p s)) F' := by
  induction p with
  | done b => exact fun s μ h => framed_le g (p := fun s => pure (Response.quiet, s)) (fun _ _ => rfl) h u
  | fail => exact fun s μ h => framed_le g (p := fun s => pure (Response.quiet, s)) (fun _ _ => rfl) h u
  | send f k _ =>
    intro s μ h
    simp only [State.fastSettle, show ∀ P, (setP P s).runs = s.runs from fun _ => rfl]
    cases s.runs[c]? with
    | none => exact framed_le g (p := fun s => pure (.quiet, s)) (fun _ _ => rfl) h u
    | some a =>
      simp only [Option.elim, fixed_map, Key.avg_map]
      exact sooner_pad g a f x h fun r s' μ' h' => le_of_eq_of_le (by rfl) (u _ { s' with runs := _, fast.waits := _ } μ' h')
  | ask z k ih =>
    intro s μ h
    simp only [State.fastSettle, show ∀ P, (setP P s).runs = s.runs from fun _ => rfl]
    cases s.runs[c]? with
    | none => exact framed_le g (p := fun s => pure (.quiet, s)) (fun _ _ => rfl) h u
    | some a =>
      simp only [Option.elim, fixed_bind, avg_bind']
      exact framed_le g (serve_set a z) h fun r s' μ' h' => ih r s' μ' h'
theorem answer_le (x : OnlineMove G) {s : State G} (h : Fits μ s.fast.pads) {F F'} (u : Under F F') :
    avg μ (fun P => avg (fixed g (State.answer realHooks x (setP P s))) F) ≤ avg (fixed g (State.answer realHooks x s)) F' := by
  have quiet {F F' : Response G × State G → ℝ≥0∞} (u : Under F F') := framed_le g (p := fun s => pure (Response.quiet, s)) (fun _ _ => rfl) h u
  cases x with
  | fastSign c ts msg x =>
    simp only [State.answer, show ∀ P, (setP P s).runs = s.runs from fun _ => rfl, show ∀ P, (setP P s).attemptsSpent = s.attemptsSpent from fun _ => rfl]
    cases s.runs[c]? with
    | none => exact quiet u
    | some a =>
      dsimp only
      rcases a.result with _ | _ | pool
      · exact quiet u
      · exact quiet u
      dsimp only
      split_ifs <;> first | exact quiet u | exact brief_le g _ _ _ u { s with attemptsSpent := _, runs := _ } μ h
  | fastNext c r x =>
    simp only [State.answer, show ∀ P, (setP P s).runs = s.runs from fun _ => rfl,
      show ∀ P, (setP P s).fast.waits = s.fast.waits from fun _ => rfl]
    rcases s.runs[c]? with _ | a <;> rcases s.fast.waits.lookup c with _ | k
    exacts [quiet u, quiet u, quiet u, brief_le g _ _ _ u { s with runs := _, fast.waits := _ } μ h]
  | _ => exact framed_le g (answer_set _ id) h u
theorem predraw_le (e : ℕ) (r : Broadcast G) (w : World G) {s : State G} (h : Fits μ s.fast.pads) : ∃ μ', Fits μ' s.fast.pads ∧
    ∀ Φ, avg μ (fun P => avg (fixed g (predraw e r (w, setP P s))) Φ) = avg μ' fun P => Φ (w, setP P s) := by
  simp only [predraw, nextDg, show ∀ P, (setP P s).runs = s.runs from fun _ => rfl, show ∀ P, (setP P s).fast.pads = P from fun _ => rfl]
  have same {p : Pads G → X (GameState G)} (e : ∀ P ∈ μ.support, p P = pure (w, setP P s)) : ∃ μ', Fits μ' s.fast.pads ∧
      ∀ Φ, avg μ (fun P => avg (fixed g (p P)) Φ) = avg μ' fun P => Φ (w, setP P s) := ⟨μ, h, fun Φ => le_antisymm
    (avg_le_avg fun P m => by rw [e P m]; exact (avg_pure ..).le) (avg_le_avg fun P m => by rw [e P m]; exact (Eq.ge (avg_pure ..)))⟩
  rcases ha : s.runs[e]? with _ | a
  · exact same fun _ _ => rfl
  simp only [Option.map_some, Option.elim]
  by_cases kp : ∀ b ∈ some a, b.party ∉ b.transcript.task.signers
  · exact same fun _ _ => if_pos (.inr kp)
  by_cases n : ∀ P ∈ μ.support, P.lookup (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) = none
  · refine ⟨_, h.grown n, fun Φ => ?_⟩
    rw [avg_bind']
    refine le_antisymm (avg_le_avg fun P m => le_of_eq ?_) (avg_le_avg fun P m => ge_of_eq ?_) <;>
    · rw [if_neg (not_or.2 ⟨by rw [n P m]; nofun, kp⟩), ← fixed_draw g, fixed_map, fixed_map, Key.avg_map, Key.avg_map, Key.avg_map]; rfl
  · refine same fun P m => if_pos (.inl ?_)
    rcases h ⟨a.transcript.task, r :: a.transcript.past⟩ with ⟨v, -, e'⟩ | ⟨-, e' | e'⟩
    exacts [by rw [e' P m]; rfl, (n e').elim, e'.1 P m]
theorem host_after (x : OnlineMove G) (w : World G) (s : State G) : host (mode realHooks fun _ _ _ => pure 0) (.online x) (w, s) =
    (fun r => (r.1, w, r.2)) <$> State.answer realHooks x s := Law.bind_assoc (State.answer realHooks x s) _ _
theorem eager_le (x : Move G) (w : World G) {s : State G} (h : Fits μ s.fast.pads) {F F' : x.Reply × GameState G → ℝ≥0∞}
    (u : ∀ w, Under (fun r => F (r.1, w, r.2)) fun r => F' (r.1, w, r.2)) :
    avg μ (fun P => avg (fixed g (eagerHost x (w, setP P s))) F) ≤ avg (fixed g (host (mode realHooks fun _ _ _ => pure 0) x (w, s))) F' := by
  by_cases c : MoveShort x
  · obtain ⟨y, rfl, e, r, pre⟩ : ∃ y, x = .online y ∧ ∃ e r, ∀ z, eagerHost (.online y) z =
        predraw e r z >>= host (mode realHooks fun _ _ _ => pure 0) (.online y) := by
      rcases x with _ | _ | _ | _ | y <;> first | exact c.elim | skip
      cases y <;> first | exact c.elim | exact ⟨_, rfl, _, _, fun _ => rfl⟩
    obtain ⟨μ', h', e'⟩ := predraw_le g e r w h
    simp only [pre, fixed_bind, avg_bind', e', host_after, fixed_map, Key.avg_map]
    exact answer_le g y h' (u w)
  · have e (z) : eagerHost x z = host (mode realHooks fun _ _ _ => pure 0) x z := by
      rcases x with _ | _ | _ | _ | y <;> first | rfl | skip
      cases y <;> first | rfl | exact (c trivial).elim
    conv_rhs => rw [show s = setP s.fast.pads s from rfl, host_set c]
    simp only [e, host_set c, fixed_map, Key.avg_map]
    rw [avg_comm]; exact avg_mono _ fun r => u r.2.1 r.1 (setP s.fast.pads r.2.2) μ h
instance : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
theorem sooner : Sooner := fun G α last un A => by
  rw [eager, game, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le Ora.law (play (pure ((), GameState.init)) eagerHost (fun a s => last a s.2) A)
    (play (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0)) (fun a z => last a z.2) A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [one_mul, add_zero, fixed_pure, avg_pure]
    rw [fixed_run g eagerHost fun a s => last a s.2, fixed_run g (host (mode realHooks fun _ _ _ => pure 0)) fun a s => last a s.2]
    refine le_trans ((avg_pure GameState.init _).symm.trans_le (mix_le_val (fun ν (z : GameState G) => ∃ μ, Fits μ z.2.fast.pads ∧ ν = μ.map fun P => (z.1, setP P z.2))
      ?_ ?_ (A ()) (.pure GameState.init) GameState.init ⟨.pure [], fun d => .inr ⟨rfl, .inl fun P m => ?_⟩, (PMF.pure_map (fun P => (GameState.init.1, setP P GameState.init.2)) []).symm⟩)) le_self_add
    · rintro a _ z ⟨μ, -, rfl⟩
      rw [Key.avg_map]; simp only [setP, un a z.2]; exact (Key.avg_const ..).le
    · rintro x _ ⟨w, s⟩ F F' ⟨μ, h, rfl⟩ hF
      rw [Key.avg_map]
      exact eager_le g x w h fun w' r s' μ' h' => (Key.avg_map μ' (fun P => (w', setP P s')) fun z => F (r, z)).ge.trans (hF r _ (w', s') ⟨μ', h', rfl⟩)
    · rw [(PMF.mem_support_pure_iff ..).1 m]; rfl
  simpa [lazy_pure] using this
end MoulinHelped.Fast.Link
