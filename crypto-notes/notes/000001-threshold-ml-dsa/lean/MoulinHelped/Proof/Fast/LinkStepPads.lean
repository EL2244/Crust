import MoulinHelped.Proof.Fast.LinkEarly
import MoulinHelped.Proof.LinkStepReply
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Step
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

section
variable (g : (z : Ora) → z.Ans) {P : Pads G}
def Same (P : Pads G) (F F' : β × State G → ℝ≥0∞) : Prop := ∀ r s P', (∀ d, P'.lookup d = P.lookup d) → F (r, s) ≤ F' (r, setP P' s)
theorem quiet_le {F F'} (u : Same P F F') (s : State G) :
    avg (fixed g (pure (Response.quiet, s) : X (Response G × State G))) F ≤ avg (fixed g (pure (Response.quiet, setP P s) : X (Response G × State G))) F' :=
  (avg_pure ..).trans_le ((u _ s P fun _ => rfl).trans_eq (avg_pure (Response.quiet, setP P s) F').symm)
theorem serve_runs (s : State G) (a : OnlineRun G) (x : Ask) : ∀ r ∈ (fixed g (s.serve a x)).support, r.2.runs = s.runs := fun r m => by
  cases x <;> simp only [State.serve, fixed_map, fixed_pure, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at m <;>
    first | (subst m; rfl) | (obtain ⟨_, -, rfl⟩ := m; rfl)
theorem brief_same {V} {a : OnlineRun G} (c : ℕ) (x : Vals) (p : PostCommit G Unit) (e : P.lookup a.transcript = some V) {F F'} (u : Same P F F') :
    ∀ s : State G, s.runs[c]? = some a →
    avg (fixed g (State.fastSettle bared c (V a.party + x) p s)) F ≤ avg (fixed g (State.fastSettle realHooks c x p (setP P s))) F' := by
  induction p with
  | done b => exact fun s _ => quiet_le g u s
  | fail => exact fun s _ => quiet_le g u s
  | send f k _ =>
    intro s h
    simp only [State.fastSettle, show (setP P s).runs = s.runs from rfl, h, Option.elim, fixed_map, avgM, bared, realHooks, State.bare, State.padded,
      show (setP P s).last a = s.last a from rfl, show (setP P s).fast.pads = P from rfl, e]
    split_ifs with c
    · simp only [fixed_pure, avg_pure, pure_bind, add_assoc]
      exact u _ _ ((a.transcript, V) :: P) fun d => by rw [look_cons]; split_ifs with q; exacts [q ▸ e.symm, rfl]
    · simp only [fixed_pure, avg_pure]; exact u _ _ P fun _ => rfl
  | ask z k ih =>
    intro s h
    simp only [State.fastSettle, show (setP P s).runs = s.runs from rfl, h, Option.elim, fixed_bind, avgB]
    rw [show realHooks.lift ((setP P s).serve a z) = up P <$> s.serve a z from serve_set a z s P, fixed_map, avgM]
    exact avg_le_avg fun r m => ih r.1 r.2 (serve_runs g s a z r m ▸ h)
theorem opens_same {a : OnlineRun G} {s : State G} {c ts msg} (x y : Vals) (h : s.runs[c]? = some a)
    (e : a.party ∈ a.transcript.task.signers → ∃ V, P.lookup ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩ = some V ∧ y = V a.party)
    {F F'} (u : Same P F F') : avg (fixed g (State.answer bared (.fastSign c ts msg (y + x)) s)) F ≤
      avg (fixed g (State.answer realHooks (.fastSign c ts msg x) (setP P s))) F' := by
  simp only [State.answer, show (setP P s).runs = s.runs from rfl, show (setP P s).attemptsSpent = s.attemptsSpent from rfl, h]
  rcases a.result with _ | _ | pool
  · exact quiet_le g u s
  · exact quiet_le g u s
  dsimp only
  split_ifs with q q' q' <;> first | exact quiet_le g u s | skip
  all_goals
    obtain ⟨V, e', rfl⟩ := e q'.2.2.2.2
    exact brief_same g (a := ⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩) _ x _ e' u
      { s with attemptsSpent := _, runs := _ } (by simp)
theorem goes_same {a : OnlineRun G} {s : State G} {c r V} (x : Vals) (h : s.runs[c]? = some a)
    (e : P.lookup ⟨a.transcript.task, r :: a.transcript.past⟩ = some V) {F F'} (u : Same P F F') :
    avg (fixed g (State.answer bared (.fastNext c r (V a.party + x)) s)) F ≤ avg (fixed g (State.answer realHooks (.fastNext c r x) (setP P s))) F' := by
  simp only [State.answer, show (setP P s).runs = s.runs from rfl, show (setP P s).fast.waits = s.fast.waits from rfl, h]
  rcases s.fast.waits.lookup c with _ | k
  · exact quiet_le g u s
  · exact brief_same g (a := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) _ x _ e u { s with runs := _, fast.waits := _ }
      (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1)
end

def padOf (t : Task G) (T : Table G) (j : Party G) : Vals := padOver j (t.signers \ G.corrupt) (fun i => (T j i, T i j)) .online
structure Tied (L : List (Link G × Transcript G)) (t t' : Tabs G) (P : Pads G) : Prop where
  real : ∀ I : SessionId G, I.2.1 ≠ (fun _ => none) → t'.lookup I = t.lookup I
  both : ∀ y ∈ L, ∃ T, t.lookup (padKey y.1) = some T ∧ P.lookup y.2 = some (padOf y.1.task T)
  keys : ∀ I : SessionId G, I.2.1 = (fun _ => none) → (t.lookup I).isSome → ∃ y ∈ L, padKey y.1 = I
  pads : ∀ d, (P.lookup d).isSome → ∃ y ∈ L, y.2 = d
variable {L : List (Link G × Transcript G)} {t t' : Tabs G} {P : Pads G}
theorem Tied.same (h : Tied L t t' P) {P' : Pads G} (e : ∀ d, P'.lookup d = P.lookup d) : Tied L t t' P' :=
  ⟨h.real, by simpa only [e] using h.both, h.keys, by simpa only [e] using h.pads⟩
theorem tab_cons (I J : SessionId G) (T) (t : Tabs G) : ((I, T) :: t).lookup J = if J = I then some T else t.lookup J := by
  rw [List.lookup_cons]; by_cases h : J = I
  · simp [h]
  · rw [if_neg h, beq_false_of_ne h]
theorem Tied.rid (h : Tied L t t' P) {I : SessionId G} (r : I.2.1 ≠ fun _ => none) (T) : Tied L ((I, T) :: t) ((I, T) :: t') P := by
  have off {J : SessionId G} (e : J.2.1 = fun _ => none) : ((I, T) :: t).lookup J = t.lookup J := by rw [tab_cons, if_neg fun q : J = I => r (q ▸ e)]
  exact ⟨fun J e => by rw [tab_cons, tab_cons, h.real J e], fun y m => by rw [off rfl]; exact h.both y m,
    fun J e => by rw [off e]; exact h.keys J e, h.pads⟩
variable (g : (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z)
theorem tables_le (h : Tied L t t' P) {l : Link G} {e r w} {s : State G} {a : OnlineRun G} (ha : s.runs[e]? = some a) (e1 : a.party = l.party)
    (e2 : a.transcript.task = l.task) (tie : l.party ∈ l.task.signers → ∀ y ∈ L, (padKey y.1 = padKey l ↔ y.2 = ⟨l.task, r :: a.transcript.past⟩)) {Φ Φ'}
    (u : ∀ t₁ y P₁, Tied ((if l.party ∈ l.task.signers then [(l, ⟨l.task, r :: a.transcript.past⟩)] else []) ++ L) t₁ t' P₁ →
      (l.party ∈ l.task.signers → ∃ V, P₁.lookup ⟨l.task, r :: a.transcript.past⟩ = some V ∧ y = V l.party) → Φ (t₁, y) ≤ Φ' (w, setP P₁ s)) :
    avg (fixed g (padTabs l t)) Φ ≤ avg (fixed (fun z => g (.inl z)) (predraw e r (w, setP P s))) Φ' := by
  simp only [padTabs, predraw, nextDg, show (setP P s).runs = s.runs from rfl, show (setP P s).fast.pads = P from rfl, ha, Option.map_some,
    Option.elim, e2]
  by_cases kp : l.party ∈ l.task.signers
  swap
  · rw [if_pos kp, if_pos (.inr fun b m => by cases m; rwa [e1, e2]), fixed_pure, fixed_pure, avg_pure, avg_pure]
    exact u t 0 P (by rw [if_neg kp]; exact h) (absurd · kp)
  rw [if_neg (not_not.2 kp)]; simp only [if_pos kp] at u
  replace tie := tie kp
  rcases q : t.lookup (padKey l) with _ | T
  · have n : ¬ (P.lookup (⟨l.task, r :: a.transcript.past⟩ : Transcript G)).isSome := fun c => by
      obtain ⟨y, m, c⟩ := h.pads _ c; obtain ⟨T, b, -⟩ := h.both y m
      rw [(tie y m).2 c, q] at b; cases b
    rw [if_pos rfl, if_neg (not_or.2 ⟨n, fun c => c a rfl (by rwa [e1, e2])⟩)]
    simp only [fixed_map, fixed_sample', avgM]
    refine avg_le_avg fun T _ => u _ _ ((⟨l.task, r :: a.transcript.past⟩, padOf l.task T) :: P) ⟨fun I c => ?_, fun y m => ?_, fun I c b => ?_, fun d b => ?_⟩
      fun _ => ⟨_, by rw [look_cons, if_pos rfl], by simp only [tab_cons, if_true, Option.getD_some]; rfl⟩
    · rw [tab_cons, if_neg fun v => c (by rw [v]; rfl), h.real I c]
    · rw [tab_cons, look_cons]
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨T, if_pos rfl, if_pos rfl⟩
      · obtain ⟨T', b, b'⟩ := h.both y m
        have ne : padKey y.1 ≠ padKey l := fun v => by rw [v, q] at b; cases b
        rw [if_neg ne, if_neg (mt (tie y m).2 ne)]; exact ⟨T', b, b'⟩
    · rw [tab_cons] at b; split_ifs at b with v
      exacts [⟨_, List.mem_cons_self, v.symm⟩, (h.keys I c b).imp fun y m => ⟨List.mem_cons_of_mem _ m.1, m.2⟩]
    · rw [look_cons] at b; split_ifs at b with v
      exacts [⟨_, List.mem_cons_self, v.symm⟩, (h.pads d b).imp fun y m => ⟨List.mem_cons_of_mem _ m.1, m.2⟩]
  · obtain ⟨y, m, c⟩ := h.keys _ rfl (by rw [q]; rfl)
    obtain ⟨T', b, b'⟩ := h.both y m
    rw [c, q] at b; cases b
    rw [(tie y m).1 c, show y.1.task = l.task from congrArg (·.1) c] at b'
    rw [if_neg nofun, if_pos (.inl (by rw [b']; rfl))]
    simp only [fixed_map, fixed_pure, avgM, avg_pure, q, Option.getD_some]
    refine u _ _ P ⟨h.real, fun y m => ?_, fun I c b => ?_, fun d b => ?_⟩ fun _ => ⟨_, b', rfl⟩
    · exact (List.mem_cons.1 m).elim (fun v => v ▸ ⟨T, q, b'⟩) (h.both y)
    · exact (h.keys I c b).imp fun y m => ⟨List.mem_cons_of_mem _ m.1, m.2⟩
    · exact (h.pads d b).imp fun y m => ⟨List.mem_cons_of_mem _ m.1, m.2⟩
end MoulinHelped.Fast.Link
