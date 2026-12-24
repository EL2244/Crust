import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreBase
/-! # The counts behind the caps, for each set of parties that may fall -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Adaptive.Approvals (Does early late)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α : Type} {o : Oracles} {z z' : GameState G} {w w' : World G} {s s' : State G} {F : Finset (Party G)}

/-! ## Runs that are led -/
theorem leads_congr (h : ∀ F k, ledAt F k w' = ledAt F k w) : leads w' = leads w := by simp only [leads, ledBy, h]
theorem leads_zero (h : ∀ F, ledAt F 0 w ≤ G.maxKeys ∧ ledAt F 1 w = 0 ∧ ledAt F 2 w ≤ G.maxReshares) : leads w = 0 := by
  rw [leads, if_pos fun F => ⟨(h F).1, (h F).2.2⟩]
  exact Nat.le_zero.1 (Finset.sup_le fun F _ => (h F).2.1.le)
/-- New runs of one batch at unequal parties add one led batch at most. -/
theorem leads_append {new : List (PrepRun G)} {t : Task G} (bt : Batched t) (task : ∀ a ∈ new, a.transcript.task = t) (nd : (new.map (·.party)).Nodup) :
    leads { w with runs := w.runs ++ new } ≤ leads w + 1 := by
  obtain ⟨S, key, K, rfl⟩ := bt
  have other (F k) (n : k ≠ 1) : ledAt F k { w with runs := w.runs ++ new } = ledAt F k w := by
    simp only [ledAt, List.countP_append, Nat.add_eq_left, List.countP_eq_zero]
    intro a m u; rw [task a m, decide_eq_true_iff] at u; exact n u.2.symm
  have one (F) : ledAt F 1 { w with runs := w.runs ++ new } ≤ ledAt F 1 w + 1 := by
    simp only [ledAt, List.countP_append, Nat.add_le_add_iff_left]
    rw [List.countP_eq_length_filter, ← List.length_map (·.party), ← List.toFinset_card_of_nodup (nd.sublist (List.filter_sublist.map _))]
    refine Finset.card_le_one.2 fun a ma b mb => ?_
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ma); obtain ⟨y, my, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 mb)
    obtain ⟨mx, ux⟩ := List.mem_filter.1 mx; obtain ⟨my, uy⟩ := List.mem_filter.1 my
    rw [task x mx, decide_eq_true_iff] at ux; rw [task y my, decide_eq_true_iff] at uy
    exact Option.some.inj (ux.1.symm.trans uy.1)
  simp only [leads, ledBy, other _ 0 (by decide), other _ 2 (by decide)]
  split_ifs
  exacts [Finset.sup_le fun F m => (one F).trans (Nat.succ_le_succ (Finset.le_sup (f := fun F => ledAt F 1 w) m)), Nat.le_succ _]
theorem sum_set {f : α → ℕ} {l : List α} {e : ℕ} {a b : α} (h : l[e]? = some a) : ((l.set e b).map f).sum + f a = (l.map f).sum + f b := by
  induction l generalizing e with
  | nil => cases h
  | cons x l ih =>
    cases e with
    | zero => cases h; simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
    | succ e => have := ih h; simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega
/-- A move that is no start keeps each count of led runs. -/
theorem led_same [Bad] (hG : G.Ok) (x : Move G) {y} (h : Sessions.Good z) (d : Does o x z y z') (n : ¬ isStart x) (F k) : ledAt F k z'.1 = ledAt F k z.1 := by
  obtain ⟨-, mv⟩ := Approvals.Core.step hG x z y z' h.duty d
  rw [led_eq, led_eq]
  rcases x with _ | ⟨e, r, p⟩ | _ | _ | _ | _ | _ | _
  · exact (n rfl).elim
  · rcases mv with v | ⟨j, d, v, -, w, -⟩
    · rw [v.1]
    obtain ⟨lt, ea⟩ := List.getElem?_eq_some_iff.1 v
    rw [w, List.countP_set lt, ea]; dsimp only
    split_ifs with c
    · have := (List.countP_pos_iff (p := fun a : Party G × Transcript G => decide (@Task.IsLeader (Bad.of F) G a.2.task a.1 ∧ a.2.task.cap.1 = k))).2
        ⟨_, List.mem_of_getElem? v, c⟩
      omega
    · omega
  · rw [mv.1]
  · rw [show z' = z from mv]
  · rw [show z' = z from mv]
  · rw [early, mv.1, early]
  · rw [early, mv.1, early]
  · rw [show z' = z from mv]
theorem leads_step [Bad] (hG : G.Ok) (x : Move G) {y} (h : Sessions.Good z) (d : Does o x z y z') (n : ¬ isStart x) : leads z'.1 ≤ leads z.1 :=
  (leads_congr (led_same hG x h d n)).le

/-! ## Attempts -/
/-- The attempts that a run names, if it is the run of a batch at the least party outside F. -/
def cost (F : Finset (Party G)) (a : Party G × Transcript G) : ℕ :=
  if Batched a.2.task ∧ @Task.IsLeader (Bad.of F) G a.2.task a.1 then (a.2.past.map (·.request.1.length)).sum else 0
theorem spentBy_eq (F) (s : State G) : spentBy F s = ((s.runs.map fun a => (a.party, a.transcript)).map (cost F)).sum := by
  unfold spentBy
  induction s.runs with
  | nil => rfl
  | cons a l ih => rw [List.filter_cons, List.map_cons, List.map_cons, List.sum_cons, ← ih, cost]; split_ifs with c c' c' <;> simp_all [named]
theorem cost_cons (j : Party G) (d : Transcript G) (r : Broadcast G) : cost F (j, ⟨d.task, r :: d.past⟩) =
    cost F (j, d) + if Batched d.task ∧ @Task.IsLeader (Bad.of F) G d.task j then r.request.1.length else 0 := by
  unfold cost; dsimp only; split_ifs
  exacts [by rw [List.map_cons, List.sum_cons, Nat.add_comm], rfl]
theorem cost_quiet {a : Party G × Transcript G} (h : Batched a.2.task → ∀ r ∈ a.2.past, r.request.1 = []) : cost F a = 0 := by
  unfold cost; split_ifs with c
  exacts [List.sum_eq_zero fun n m => by obtain ⟨r, mr, rfl⟩ := List.mem_map.1 m; rw [h c.1 r mr]; rfl, rfl]
theorem quiet_after [Bad] {d : Transcript G} (h : Batched d.task → ∀ r ∈ d.past, r.request.1 = []) (bt : Batched d.afterCommit.task) :
    ∀ r ∈ d.afterCommit.past, r.request.1 = [] := fun r m => by
  replace h := h (batched_after bt)
  unfold Transcript.afterCommit at m; split_ifs at m
  · exact h r m
  simp only [List.mem_reverse, List.mem_append, List.mem_cons] at m
  rcases m with m | rfl | m
  · exact h r (List.mem_reverse.1 (List.mem_of_mem_take m))
  · rw [Transcript.reply, List.getD_eq_getElem?_getD]
    rcases e : d.past.reverse[7 - 1]? with _ | r
    exacts [rfl, h r (List.mem_reverse.1 (List.mem_of_getElem? e))]
  · exact h r (List.mem_reverse.1 (List.mem_of_mem_drop m))
theorem spent_le {n : ℕ} (h : ∀ F, spentBy F s' ≤ spentBy F s + n) : spent s' ≤ spent s + n :=
  Finset.sup_le fun F m => (h F).trans (Nat.add_le_add_right (Finset.le_sup (f := fun F => spentBy F s) m) n)
theorem spent_zero (h : NoBatch z) : spent z.2 = 0 := Nat.le_zero.1 (Finset.sup_le fun F _ => by
  rw [spentBy_eq]
  exact (List.sum_eq_zero fun n m => by obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m; exact cost_quiet fun bt => (h.2 a ma bt).elim).le)
/-- A move that names no request and opens no session keeps each count of attempts. -/
theorem spentBy_quiet [Bad] (hG : G.Ok) (x : Move G) {y} (h : Sessions.Good z) (q : Lineage.Quiet x) (d : Does o x z y z') (n : ¬ isWave x) (F) :
    spentBy F z'.2 = spentBy F z.2 := by
  obtain ⟨-, mv⟩ := Approvals.Core.step hG x z y z' h.duty d
  rcases x with _ | ⟨e, r, p⟩ | _ | _ | _ | ⟨e, r, p⟩ | _ | _
  · rw [mv.1]
  · rcases mv with v | ⟨j, d, v, -, -, w | w⟩
    · rw [v.2]
    · rw [w]
    rw [spentBy_eq, spentBy_eq]
    refine (congrArg (fun l => (l.map (cost F)).sum) w.1).trans ?_
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, cost_quiet (quiet_after (d := ⟨d.task, r :: d.past⟩) fun bt r' m =>
      (List.mem_cons.1 m).elim (fun e => e ▸ q) (h.early _ (List.mem_of_getElem? v) bt r'))]; rfl
  · rw [mv.2]
  · rw [show z' = z from mv]
  · rw [show z' = z from mv]
  · rcases mv.2 with v | ⟨j, d, v, -, w, -⟩
    · rw [v]
    have := sum_set (f := cost F) (b := (j, ⟨d.task, r :: d.past⟩)) v
    rw [cost_cons, show r.request.1 = [] from q, List.length_nil, ite_self, ← w] at this
    rw [spentBy_eq, spentBy_eq]; exact Nat.add_right_cancel this
  · exact (n rfl).elim
  · rw [show z' = z from mv]
theorem spent_step [Bad] (hG : G.Ok) (x : Move G) {y} (h : Sessions.Good z) (q : Lineage.Quiet x) (d : Does o x z y z') (n : ¬ isWave x) :
    spent z'.2 ≤ spent z.2 := spent_le (n := 0) fun F => (spentBy_quiet hG x h q d n F).le
/-- A session that opens from a run with no request adds its attempts at the least signer outside F alone. -/
theorem spentBy_sign [Bad] (hG : G.Ok) {c ts msg y} {a : OnlineRun G} (h : Sessions.Good z) (d : Does o (.online (.sign c ts msg)) z y z')
    (at' : z.2.runs[c]? = some a) (q : ∀ r ∈ a.transcript.past, r.request.1 = []) (F) :
    spentBy F z'.2 ≤ spentBy F z.2 + if @Task.IsLeader (Bad.of F) G a.transcript.task a.party then ts.length else 0 := by
  obtain ⟨-, -, v | ⟨j, d, v, -, bt, w, -⟩⟩ := Approvals.Core.step hG _ z y z' h.duty d
  · rw [v]; exact Nat.le_add_right ..
  rw [late, List.getElem?_map, at'] at v
  cases v
  rw [spentBy_eq, spentBy_eq]
  refine (congrArg (fun l => (l.map (cost F)).sum) w).le.trans ?_
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, cost_cons, cost_quiet fun _ => q, Nat.zero_add]
  refine Nat.add_le_add_left ?_ _
  split_ifs with c c'
  exacts [le_rfl, (c' c.2).elim, Nat.zero_le _, le_rfl]

/-! ## The caps -/
/-- The attempts that the log of openings counts at the least party outside F. -/
def openedBy (F : Finset (Party G)) (l : Entries G) : ℕ := ((l.filter fun y => @Task.IsLeader (Bad.of F) G y.2.1 y.1).map (·.2.2)).sum
/-- The runs name the attempts that the log counts. -/
def Tally (z : Stand G) : Prop := ∀ F, openedBy F z.opened ≤ spentBy F z.s
theorem capped {z : Stand G} (h : Tally z) (l : leads z.w ≤ G.maxBatches) (n : spent z.s ≤ G.maxAttempts) : z.Capped := by
  unfold leads at l; split_ifs at l with c
  swap; · omega
  exact capped_of (c _).1 ((Finset.le_sup (f := fun F => ledBy F 1 z.w) (mem_univ _)).trans l) (c _).2
    ((h _).trans ((Finset.le_sup (f := fun F => spentBy F z.s) (mem_univ _)).trans n))
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
