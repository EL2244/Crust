import Adaptive.Many
import Adaptive.Controls
/-! Controls of the count of requests. -/
namespace Threshold.Moulin.Control
open Skel hiding upd
open Skel.Dist Classical
open E2E (Y)
variable {Q σ : Type} {s : State σ Reqs} {pk M : Bytes}

/-- A launched request was begun by a party that is not corrupted. -/
theorem launched_mem (hW : ∀ d, (s.1 d).Fit) {x : Req} (h : Launched s pk M x) : ∃ p, Honest s.1 p ∧ (p, x, M) ∈ s.2.2 := by
  obtain ⟨-, L, q, -, -, a⟩ := h
  refine byContradiction fun n => ?_
  have l : L.length ≤ (s.1 x.d).bad.length := q.2.2.1.length_le_of_subset fun i m => byContradiction fun b =>
    n ⟨_, ⟨q.2.2.2 i m, b⟩, a i m ⟨q.2.2.2 i m, b⟩⟩
  have := (hW x.d).2.2.2.2.1
  have := q.1
  unfold Com.least at this
  omega
/-- It was begun by T − f parties that were asked to approve and are not corrupted. -/
theorem launched_needs (hW : ∀ d, (s.1 d).Fit) {x : Req} (h : Launched s pk M x) : ∃ H : List Nat, H.Nodup ∧ (s.1 x.d).T ≤ H.length + (s.1 x.d).f ∧
    ∀ i ∈ H, i ∈ asked x.inp ∧ Honest s.1 (x.d, i) ∧ ((x.d, i), x, M) ∈ s.2.2 := by
  obtain ⟨-, L, q, -, -, a⟩ := h
  have nd := q.2.2.1.filter (· ∈ asked x.inp)
  refine ⟨(L.filter (· ∈ asked x.inp)).filter (· ∉ (s.1 x.d).bad), nd.filter _, ?_, fun i m => ?_⟩
  · have l := List.Nodup.length_le_of_subset (nd.filter (· ∈ (s.1 x.d).bad)) (l₂ := (s.1 x.d).bad) fun i m => of_decide_eq_true (List.mem_filter.1 m).2
    have e := List.length_eq_countP_add_countP (l := L.filter (· ∈ asked x.inp)) (· ∈ (s.1 x.d).bad)
    simp only [List.countP_eq_length_filter, decide_eq_true_eq] at e
    have := (hW x.d).2.2.2.2.1
    have := q.2.1
    omega
  · obtain ⟨m, b⟩ := List.mem_filter.1 m
    obtain ⟨m, c⟩ := List.mem_filter.1 m
    have o : Honest s.1 (x.d, i) := ⟨q.2.2.2 i m, of_decide_eq_true b⟩
    exact ⟨of_decide_eq_true c, o, a i m o⟩
/-- There are no more requests than entries, and a command adds one entry at most. -/
theorem covers_le (hW : ∀ d, (s.1 d).Fit) {k : Nat} (h : Covers s pk M k) : k ≤ s.2.2.length := by
  obtain ⟨l, a, b, c⟩ := h
  have := a.length_le_of_subset (l₂ := s.2.2.map (·.2.1)) fun x m => let ⟨_, _, z⟩ := launched_mem hW (c x m); List.mem_map_of_mem (f := (·.2.1)) z
  rw [List.length_map] at this
  omega
theorem begins_le (w w' : World σ) (c : Cmd Q) : (begins w c w').length ≤ c.isCall := by
  cases c <;> first | exact Nat.zero_le _ | skip
  simp only [begins]
  split
  · exact Nat.zero_le _
  · rw [List.length_map]; exact Option.length_toList_le
theorem covers_corruption {W : Num → Com} {p k} {u : World σ × Reqs} (h : Covers (W, u) pk M k) : Covers (corruption W p, u) pk M k :=
  let ⟨l, a, b, c⟩ := h
  ⟨l, a, b, fun x m => let ⟨e, L, q, v, y, z⟩ := c x m; ⟨e, L, q, v, y, fun i hi o => z i hi (honest_corruption.1 o).1⟩⟩
/-- More never holds for the empty list. -/
theorem more_nil {l : Nat} {o : Many} (h : More l o s) : o.2.2 ≠ [] ∧ l ≠ 0 :=
  have a : o.2.2 ≠ [] := fun e => h.2 ⟨[], .nil, by rw [e]; exact Nat.le_refl _, nofun⟩
  ⟨a, fun e => a (List.length_eq_zero_iff.1 (Nat.le_zero.1 (e ▸ h.1)))⟩
def req0 : Req := ⟨0, .replicate 66 0 ++ [3, 3, 0, 1, 2], [], [], .replicate 16 0 ++ [7]⟩
/-- Three parties have begun one request: it excuses one signature, and not two. -/
theorem covers_one (w : World σ) : let s : State σ Reqs := (W3 [], w, [((0, 0), req0, [9]), ((0, 1), req0, [9]), ((0, 2), req0, [9])])
    Covers s [] [9] 1 ∧ ¬ Covers s [] [9] 2 ∧ ¬ Covers s [] [8] 1 := by
  intro s
  have one : ∀ {M x}, Launched s [] M x → x = req0 ∧ M = [9] := fun h => by
    obtain ⟨p, -, m⟩ := launched_mem (s := s) fit_none h
    simp only [s, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with m | m | m <;> exact m.2
  refine ⟨⟨[req0], by simp, Nat.le_refl _, fun x m => ?_⟩, fun ⟨l, a, b, c⟩ => ?_, fun ⟨l, _, b, c⟩ => ?_⟩
  · cases List.mem_singleton.1 m
    refine ⟨rfl, [0, 1, 2], show Quorum (W3 []) _ _ _ by unfold Quorum Com.least; decide +kernel, by decide +kernel,
      show _ + (W3 [] 0).b ≤ _ by decide +kernel, fun i m _ => ?_⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simpa using m
    rcases this with rfl | rfl | rfl <;> simp [s, req0]
  · exact absurd (Nat.le_trans b (a.length_le_of_subset (l₂ := [req0]) fun x m => List.mem_singleton.2 (one (c x m)).1)) (by decide)
  · obtain ⟨x, m⟩ := List.exists_mem_of_length_pos (l := l) b
    exact absurd (one (c x m)).2 (by decide)

/-- Each entry has its line in begun. -/
def Lines (w : World σ) (t : Reqs) : Prop := ∀ e ∈ t, (e.1, asked e.2.1.inp, e.2.1.key.take 1952, e.2.2) ∈ w.begun
theorem covers_signed (h : Lines s.2.1 s.2.2) (c : Covers s pk M 1) : s.2.1.Signed s.1 pk M := by
  obtain ⟨l, -, b, c⟩ := c
  obtain ⟨x, m⟩ := List.exists_mem_of_length_pos (l := l) b
  obtain ⟨e, L, q, -, -, a⟩ := c x m
  exact ⟨x.d, _, L, q, fun i hi o => e ▸ h _ (a i hi o)⟩
theorem run_begun (m : Machine Q σ) (w : World σ) (P c priv put) : LazyTools.Rets (fun r => r.2.begun = w.begun ∨
    r.2.begun = (P.who, asked c.inp, (P.task.msg.drop 1248).take 1952, c.msg) :: w.begun) (w.run m P c priv put) :=
  LazyTools.rets_map _ fun _ => by dsimp only; split; exact .inr rfl; exact .inl rfl
theorem lines_step (m : Machine Q σ) (W : Num → Com) {w : World σ} {t : Reqs} (h : Lines w t) (c : Cmd Q) :
    LazyTools.Rets (fun r => Lines r.2 (begins w c r.2 ++ t)) (step m W w c) := by
  have up : ∀ {w' : World σ} {y}, w'.begun = w.begun ∨ w'.begun = y :: w.begun → Lines w' t := fun z e a =>
    z.elim (· ▸ h e a) (· ▸ List.mem_cons_of_mem _ (h e a))
  cases c with
  | xof p => exact fun _ => h
  | make p => simp only [step]; split; exact fun ys _ => LazyTools.rets_map _ fun _ => h; exact h
  | claim p ek => simp only [step, LazyTools.Rets]; split <;> exact h
  | hear p inp => simp only [step]; split; exact LazyTools.rets_map _ fun _ => h; exact h
  | copy j kg => exact h
  | start p e other a b inp coins =>
    simp only [step]
    split
    · split
      · exact (run_begun ..).mono fun _ z => up z
      · exact h
    · exact h
  | call j e inp msg =>
    have id' : Lines w (begins w (Cmd.call (Q := Q) j e inp msg) w ++ t) := by simp only [begins, if_true]; exact h
    simp only [step]
    split
    · next P a =>
      split
      · refine (run_begun ..).mono fun r z y b => (List.mem_append.1 b).elim (fun b => ?_) (up z y)
        simp only [begins, a] at b
        split at b
        · cases b
        · next n =>
          cases List.mem_singleton.1 b
          rw [z.resolve_left fun q => n (by rw [q])]
          simp only [Proc.req, List.take_take]
          exact List.mem_cons_self
      · exact id'
    · exact id'
theorem rets_le {A α ρ : Type} {I : α → Prop} {T : Prog Q A α} (st : Step ρ Q A) (h : LazyTools.Rets I T) {f g : α × ρ → Rat}
    (e : ∀ r, I r.1 → f r ≤ g r) : ∀ u, (T.run st u).E f ≤ (T.run st u).E g := by
  induction T with
  | ret x => intro u; simp only [Prog.run, E_pure]; exact e _ h
  | ask q k ih => intro u; simp only [Prog.run, E_bind]; exact E_mono _ fun r => ih r.1 (h _) r.2
  | coin d k ih => intro u; simp only [Prog.run, E_bind]; exact E_mono_supp fun b hb => ih b (h b hb) u
def alone (o : Forgery) : Many := (o.1, o.2.1, [o.2.2])
theorem won_more {ρ : Type} (m : Machine Q σ) (v) (st : Step ρ Q Y) (A : Prog (Adaptive (Cmd Q)) (Ans ⊕ Loot σ) Forgery) : ∀ W w t u, Lines w t →
    (((A.via (stepA m) (W, w, ())).bind fun r => won m r.2.1 r.2.2.1 v r.1).run st u).E (fun r => ind r.1) ≤
      ((((A.map alone).via (stepMA m) (W, w, t)).bind fun r => wonM m v (More 1 r.1 r.2) r.1 r.2).run st u).E fun r => ind r.1 := by
  induction A with
  | ret o =>
    intro W w t u h
    simp only [Prog.map, Prog.via, Prog.bind, won, wonM]
    split
    · exact Rat.le_refl
    · split
      · next c =>
        rw [if_pos ⟨c.1, c.2.1, by simp [alone], Nat.le_refl _, fun z => c.2.2 (covers_signed (s := (W, w, t)) h z)⟩]
        simp only [alone, Orc.mapM_cons', List.mapM_nil, Prog.E_run_bind, Prog.E_run_map]
        exact E_mono _ fun r => by simp [Prog.run, Orc.pure_eq]
      · simp only [Prog.run, E_pure, ind_false]; exact E_nonneg _ fun _ => ind_nonneg _
  | coin d k ih => intro W w t u h; simp only [Prog.map, Prog.via, Prog.bind, Prog.run, E_bind]; exact E_mono _ fun b => ih b W w t u h
  | ask c k ih =>
    intro W w t u h
    cases c with
    | corrupt p =>
      simp only [Prog.map, Prog.via, Prog.bind, stepA, stepMA, adaptive]
      by_cases f : Corruptible W p
      · simp only [if_pos f]; exact ih _ _ _ t u (by unfold World.shed; split <;> exact h)
      · simp only [if_neg f]; exact ih _ _ w t u h
    | base c =>
      rw [show (Prog.ask (Adaptive.base c) k).map alone = .ask (.base c) fun a => (k a).map alone from rfl]
      simp only [Prog.via, stepA, stepMA, adaptive, step0, stepM]
      split
      · simp only [Orc.bind_bind, Orc.map_bind']
        rw [Prog.E_run_bind, Prog.E_run_bind]
        exact rets_le st (lines_step m W h c) (fun r z => ih _ W r.1.2 _ r.2 z) u
      · exact ih _ W w t u h
/-- **A win of SecureA is a win of BoundA.** -/
theorem secure_le_bound (m : Machine XQ σ) (v W) (A : Prog (Adaptive (Cmd XQ)) (Ans ⊕ Loot σ) Forgery) :
    chance (stepA m) (W, start σ, ()) (fun o s => won m s.1 s.2.1 v o) A ≤
      chance (stepMA m) (W, start σ, []) (fun o s => wonM m v (More 1 o s) o s) (A.map alone) :=
  won_more m v _ A W _ [] [] nofun
end Threshold.Moulin.Control
