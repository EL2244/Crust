import Adaptive.ManyTestB
import Adaptive.ManyTSim
/-! More controls of the count: holders, overlap, corruptions, plays, and the clock. -/
namespace Threshold.Moulin.Control
open Skel hiding upd
open Skel.Dist Classical
open E2E (Y)
variable {σ : Type} {s : State σ Reqs} {pk M : Bytes}

/-- A launched request was begun by t − f holders that are not corrupted. -/
theorem launched_holders (hW : ∀ d, (s.1 d).Fit) {x : Req} (h : Launched s pk M x) : ∃ H : List Nat, H.Nodup ∧ H ⊆ holders x.task ∧
    (s.1 x.d).least ≤ H.length + (s.1 x.d).f ∧ (holders x.task).length + (s.1 x.d).b ≤ 2 * (H.length + (s.1 x.d).f) ∧
    ∀ i ∈ H, Honest s.1 (x.d, i) ∧ ((x.d, i), x, M) ∈ s.2.2 := by
  obtain ⟨-, L, q, u, v, a⟩ := h
  have l := List.Nodup.length_le_of_subset (q.2.2.1.filter (· ∈ (s.1 x.d).bad)) (l₂ := (s.1 x.d).bad) fun i m => of_decide_eq_true (List.mem_filter.1 m).2
  have e := List.length_eq_countP_add_countP (l := L) (· ∈ (s.1 x.d).bad)
  simp only [List.countP_eq_length_filter, decide_eq_true_eq] at e
  have := (hW x.d).2.2.2.2.1
  have := q.1
  refine ⟨L.filter (· ∉ (s.1 x.d).bad), q.2.2.1.filter _, fun i m => u (List.mem_filter.1 m).1, by omega, by omega, fun i m => ?_⟩
  obtain ⟨m, b⟩ := List.mem_filter.1 m
  have o : Honest s.1 (x.d, i) := ⟨q.2.2.2 i m, of_decide_eq_true b⟩
  exact ⟨o, a i m o⟩
def logOn (x : Req) (l : List Nat) : Reqs := l.map fun i => ((0, i), x, [9])
theorem mem_logOn {x y : Req} {l : List Nat} {p M} (h : (p, y, M) ∈ logOn x l) : y = x ∧ p.2 ∈ l := by
  obtain ⟨i, m, e⟩ := List.mem_map.1 h
  cases e
  exact ⟨rfl, m⟩
def req4 (t : Bytes) : Req := ⟨0, t, [], [], req0.inp⟩
def task3 : Bytes := .replicate 66 0 ++ [3, 4, 1, 2, 3, 0]
/-- Party 0 is corrupt, and 1 and 2 have begun: launched among four holders at the overlap 2, not at 3, and not if 0 is no holder. -/
theorem launched_four (w : World σ) : Launched (W4 2, w, logOn (req4 (task4 4)) [1, 2]) [] [9] (req4 (task4 4)) ∧
    ¬ Launched (W4 3, w, logOn (req4 (task4 4)) [1, 2]) [] [9] (req4 (task4 4)) ∧ ¬ Launched (W4 2, w, logOn (req4 task3) [1, 2]) [] [9] (req4 task3) := by
  refine ⟨⟨rfl, [0, 1, 2], show Quorum (W4 2) _ _ _ by unfold Quorum Com.least; decide +kernel, by decide +kernel,
    show _ + (W4 2 0).b ≤ _ by decide +kernel, fun i m o => List.mem_map.2 ⟨i, (List.mem_cons.1 m).resolve_left fun e => o.2 (e ▸ List.mem_cons_self), rfl⟩⟩,
    fun h => ?_, fun ⟨_, L, q, u, _, a⟩ => ?_⟩
  · obtain ⟨H, n, -, -, b, c⟩ := launched_holders (s := (W4 3, w, _)) (fun d => (fit_four d).2.1) h
    have l : H.length ≤ 2 := n.length_le_of_subset (l₂ := [1, 2]) fun i m => (mem_logOn (c i m).2).2
    have e : (holders (req4 (task4 4)).task).length = 4 := by decide +kernel
    have b : (holders (req4 (task4 4)).task).length + 3 ≤ 2 * (H.length + 1) := b
    omega
  · have e : holders (req4 task3).task = [1, 2, 3] := by decide +kernel
    have l : L.length ≤ 2 := q.2.2.1.length_le_of_subset (l₂ := [1, 2]) fun i m => (mem_logOn (a i m ⟨q.2.2.2 i m, fun z => by
      have := e ▸ u m
      rw [show i = 0 from List.mem_singleton.1 z] at this
      exact absurd this (by decide)⟩)).2
    exact absurd (Nat.le_trans q.1 l) (show ¬ (W4 2 0).least ≤ 2 by decide)
def reqN (n : Bytes) : Req := { req0 with nonces := n }
theorem launch3 {W : Num → Com} {b} (e : W 0 = W3 b 0) (w : World σ) {t : Reqs} {n} (h : ∀ i ∈ [0, 1, 2], i ∉ b → ((0, i), reqN n, [9]) ∈ t) :
    Launched (W, w, t) [] [9] (reqN n) :=
  ⟨rfl, [0, 1, 2], show Quorum W 0 (asked req0.inp) _ by unfold Quorum Com.least; rw [e]; dsimp only [W3]; decide +kernel,
    show _ ⊆ holders req0.task by decide +kernel, show (holders req0.task).length + (W 0).b ≤ _ by rw [e]; dsimp only [W3]; decide +kernel,
    fun i m o => h i m fun z => o.2 (show i ∈ (W 0).bad by rw [e]; exact z)⟩
/-- Two sessions count twice. -/
theorem covers_two (w : World σ) : Covers (W3 [], w, logOn (reqN [1]) [0, 1, 2] ++ logOn (reqN [2]) [0, 1, 2]) [] [9] 2 := by
  refine ⟨[reqN [1], reqN [2]], by simp [reqN], Nat.le_refl _, fun x m => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact launch3 rfl w fun i m _ => List.mem_append_left _ (List.mem_map.2 ⟨i, m, rfl⟩)
  · exact launch3 rfl w fun i m _ => List.mem_append_right _ (List.mem_map.2 ⟨i, m, rfl⟩)
/-- A corruption launches a request that two of three have begun. -/
theorem launched_by_corruption (w : World σ) : ¬ Covers (W3 [], w, logOn (reqN []) [1, 2]) [] [9] 1 ∧
    Covers (corruption (W3 []) (0, 0), w, logOn (reqN []) [1, 2]) [] [9] 1 := by
  refine ⟨fun ⟨l, _, b, c⟩ => ?_, [reqN []], by simp, Nat.le_refl _, fun x m => ?_⟩
  · obtain ⟨x, m⟩ := List.exists_mem_of_length_pos (l := l) b
    obtain ⟨-, L, q, -, -, a⟩ := c x m
    have l : L.length ≤ 2 := q.2.2.1.length_le_of_subset (l₂ := [1, 2]) fun i m => (mem_logOn (a i m ⟨q.2.2.2 i m, nofun⟩)).2
    exact absurd (Nat.le_trans q.1 l) (show ¬ (W3 [] 0).least ≤ 2 by decide)
  · cases List.mem_singleton.1 m
    exact launch3 (b := [0]) rfl w fun i m n => List.mem_map.2 ⟨i, (List.mem_cons.1 m).resolve_left fun e => n (e ▸ List.mem_cons_self), rfl⟩
def ask5 : Octets := .replicate 16 0 ++ [5]
/-- Help from a party that is not asked to approve is listed. -/
theorem assist_listed : ∃ r, Surely (stepM loud (W3 []) (wB, []) (.call 1 .assist ask5 [9])) r ∧
    r.2.2 = [((0, 1), { req0 with inp := ask5.nat }, [9])] := by
  have a : 1 ∉ asked ask5.nat := by decide +kernel
  simp only [stepM, step, wB, List.getElem?_cons_succ, List.getElem?_cons_zero, World.run, loud, Prog.map, Prog.bind]
  rw [if_pos (by decide)]
  refine ⟨_, Surely.ret, ?_⟩
  simp [begins, replies, holder, start, Proc.req, a, show Octets.nat [9] = [9] from rfl, req0]
/-- A play from the start that wins. -/
theorem more_won : 1 ≤ chance (stepMA toy) (W3 [], start _, []) (fun o s => wonM toy check (More 1 o s) o s)
    (((thief cmds).map forge).map alone) := won_after_corruption.1 ▸ secure_le_bound toy check _ _
/-- Along each play with n commands, at most n requests are launched. -/
theorem covers_play {Q α : Type} (m : Machine Q σ) (A : Prog (Adaptive (Cmd Q)) (Ans ⊕ Loot σ) α) : ∀ (s : State σ Reqs) n, (∀ d, (s.1 d).Fit) →
    A.Budget (·.cost Cmd.isCall 1) n → LazyTools.Rets (fun r => ∀ pk M k, Covers r.2 pk M k → k ≤ s.2.2.length + n) (A.via (stepMA m) s) := by
  induction A with
  | ret o => exact fun s n hW _ _ _ _ c => Nat.le_trans (covers_le hW c) (Nat.le_add_right ..)
  | coin d k ih => exact fun s n hW h b hb => ih b s n hW (h b hb)
  | ask c k ih =>
    intro s n hW h
    have l := h.1
    refine LazyTools.Rets.bind (p := fun r => (∀ d, (r.2.1 d).Fit) ∧ r.2.2.2.length ≤ s.2.2.length + c.cost Cmd.isCall 1) ?_
      fun r z => (ih r.1 r.2 _ z.1 (h.2 _)).mono fun _ y pk M j v => by have := y pk M j v; have := z.2; dsimp only at *; omega
    cases c with
    | corrupt p =>
      simp only [stepMA, adaptive, LazyTools.Rets]
      split
      · next f => exact ⟨fit_corruption hW f, Nat.le_add_right ..⟩
      · exact ⟨hW, Nat.le_add_right ..⟩
    | base c =>
      simp only [stepMA, adaptive, stepM]
      split
      · exact (LazyTools.rets_map (p' := fun r => r.2.2.length ≤ s.2.2.length + c.isCall) _ fun r => by
          have := begins_le s.2.1 r.2 c; rw [List.length_append]; omega).map fun _ z => ⟨hW, z⟩
      · exact ⟨hW, Nat.le_add_right ..⟩

def timeAt (n : Nat) : Time := { now := n, procs := .replicate 4 (0, false) }
/-- A request at a live process is listed; one at an expired process and a tick are not. -/
theorem listed_in_time : (∃ r, Surely (stepMT loud ⟨1, 5⟩ (W3 []) (wB, timeAt 4, []) (.base (.call 1 .begin ask0 [9]))) r ∧ r.2.2.2 = [((0, 1), req0, [9])]) ∧
    ∀ c ∈ [Timed.base (.call 1 .begin ask0 [9]), .tick 1], ∃ r, Surely (stepMT loud ⟨1, 5⟩ (W3 []) (wB, timeAt 5, []) c) r ∧ r.2.2.2 = [] := by
  have b : ask0.nat = req0.inp := by decide +kernel
  refine ⟨?_, fun c m => ?_⟩
  · simp only [stepMT, stepT, timeAt, List.replicate, step, wB, List.getElem?_cons_succ, List.getElem?_cons_zero, World.run, loud, Prog.map]
    rw [if_neg (by decide), if_pos (by decide)]
    refine ⟨_, Surely.ret, ?_⟩
    simp [Timed.cmd, begins, replies, holder, start, Proc.req, show Octets.nat [9] = [9] from rfl]
    rw [b]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · have e : stepT loud (W3 []) ⟨1, 5⟩ (wB, timeAt 5) (.base (.call 1 .begin ask0 [9])) = .ret (.seen [], wB, timeAt 5) := rfl
      rw [stepMT, e]
      exact ⟨_, Surely.ret, by simp [Timed.cmd, begins]⟩
    · exact ⟨_, Surely.ret, rfl⟩
def mute : Machine XQ Unit := ⟨fun _ _ => (), fun _ => [5], fun _ _ _ => .ret []⟩
def wC : World Unit := { copied with procs := copied.procs ++ [⟨(0, 1), ⟨.keygen, 0, [], [], []⟩, [], [], ()⟩] }
/-- On a world and a time written by hand, a session has no good party, the windows are calm and the end with a clock is won. No play is shown that reaches them. -/
theorem calm_wins : wC.NoGood (W4 2) ∧ Surely (wonMT mute ⟨1, 5⟩ lax (More 1) ([], [9], [sig 0 0]) (W4 2, wC, {}, [])) true := by
  have up : ∀ {P}, P ∈ copied.procs → P ∈ wC.procs := List.mem_append_left _
  obtain ⟨r, ns, L, a, b, c⟩ := noGood_at_gap.1
  refine ⟨⟨r, ns, L, a, fun p m o => let ⟨P, x, y⟩ := b p m o; ⟨P, up x, y⟩, fun p m o => let ⟨P, x, P', x', y⟩ := c p m o; ⟨P, up x, P', up x', y⟩⟩, ?_⟩
  have k : Calm (W4 2) ⟨1, 5⟩ {} := fun d u => by
    rw [show List.range (W4 2 d).N = [0, 1, 2, 3] from rfl]; simp [W4]
  unfold wonMT
  rw [if_neg (by simp [wC, copied, start]), if_pos ⟨.inl k, ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩, by simp, Nat.le_refl _,
    fun z => absurd (covers_le (s := (W4 2, wC, [])) (fun d => (fit_four d).1) z) (Nat.not_succ_le_zero 0)⟩]
  rw [Orc.mapM_cons', lax, show ((sig 0 0).nat.length == 65) = true by decide +kernel]
  exact Surely.ret
theorem lines_time (m : Machine XQ σ) (C W) {w : World σ} {t : Reqs} (h : Lines w t) (T c) :
    LazyTools.Rets (fun r => Lines r.2.1 (c.cmd.toList.flatMap (begins w · r.2.1) ++ t)) (stepT m W C (w, T) c) := by
  simp only [stepT_eq, ticking]
  cases e : inner C w T c with
  | none => simp only [LazyTools.Rets, begins_idle]; exact h
  | some q => exact (lines_step m W h q).map fun r z => by rw [begins_inner e]; exact z
theorem wonT_more {ρ : Type} (m : Machine XQ σ) (C v) (st : Step ρ XQ Y) (A : Prog (Adaptive (Timed XQ)) (Ans ⊕ Loot σ) Forgery) : ∀ W w T t u, Lines w t →
    (((A.via (stepTA m C) (W, w, T)).bind fun r => wonT m r.2.1 C v r.1 r.2.2).run st u).E (fun r => ind r.1) ≤
      ((((A.map alone).via (adaptive Timed.cmd (stepMT m C)) (W, w, T, t)).bind fun r => wonMT m C v (More 1) r.1 r.2).run st u).E fun r => ind r.1 := by
  induction A with
  | ret o =>
    intro W w T t u h
    simp only [Prog.map, Prog.via, Prog.bind, wonT, wonMT]
    split
    · exact Rat.le_refl
    · split
      · next c =>
        rw [if_pos ⟨c.1, c.2.1, by simp [alone], Nat.le_refl _, fun z => c.2.2 (covers_signed (s := (W, w, t)) h z)⟩]
        simp only [alone, Orc.mapM_cons', List.mapM_nil, Prog.E_run_bind, Prog.E_run_map]
        exact E_mono _ fun r => by simp [Prog.run, Orc.pure_eq]
      · simp only [Prog.run, E_pure, ind_false]; exact E_nonneg _ fun _ => ind_nonneg _
  | coin d k ih => intro W w T t u h; simp only [Prog.map, Prog.via, Prog.bind, Prog.run, E_bind]; exact E_mono _ fun b => ih b W w T t u h
  | ask c k ih =>
    intro W w T t u h
    cases c with
    | corrupt p =>
      simp only [Prog.map, Prog.via, Prog.bind, stepTA, adaptive]
      by_cases f : Corruptible W p
      · simp only [if_pos f]; exact ih _ _ _ T t u (by unfold World.shed; split <;> exact h)
      · simp only [if_neg f]; exact ih _ _ w T t u h
    | base c =>
      rw [show (Prog.ask (Adaptive.base c) k).map alone = .ask (.base c) fun a => (k a).map alone from rfl]
      simp only [Prog.via, stepTA, adaptive, stepMT]
      split
      · simp only [Orc.bind_bind, Orc.map_bind']
        rw [Prog.E_run_bind, Prog.E_run_bind]
        exact rets_le st (lines_time m C W h T c) (fun r z => ih _ W r.1.2.1 r.1.2.2 _ r.2 z) u
      · exact ih _ W w T t u h
/-- **A win of SecureTA is a win of the second claim of StrongTA.** -/
theorem secureT_le_bound (m : Machine XQ σ) (C v W) (A : Prog (Adaptive (Timed XQ)) (Ans ⊕ Loot σ) Forgery) :
    chance (stepTA m C) (W, start σ, {}) (fun o s => wonT m s.1 C v o s.2) A ≤
      chance (adaptive Timed.cmd (stepMT m C)) (W, start σ, {}, []) (wonMT m C v (More 1)) (A.map alone) :=
  wonT_more m C v _ A W _ {} [] [] nofun
end Threshold.Moulin.Control
