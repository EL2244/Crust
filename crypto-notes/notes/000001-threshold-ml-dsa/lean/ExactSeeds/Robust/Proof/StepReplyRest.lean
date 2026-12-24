import ExactSeeds.Robust.Proof.Speaks
import ExactSeeds.Robust.Proof.StepPlain
import ExactSeeds.Robust.Proof.StepReplyTest
import ExactSeeds.Robust.Proof.StepReplyPass
import ExactSeeds.Robust.Proof.StepReplyFold
import ExactSeeds.Robust.Proof.StepReplyOrder
/-! The act of taking a reply, from the call of the chain to the next message. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}

section Acts
variable {Q τ : Type} {R : Q → Type} (side : X.G.Side X.ρ Q R τ) (m : X.Mem) (i : X.G.H) (n : ℕ) (u : X.G.Sight) (e : X.G.Msg)
  (root : Option X.G.Dg) (y : X.G.Dg × X.G.Coins) (x : τ)
/-- The closed attempts after the reply. -/
def shutBy (r : Request X.Γ) : X.G.H → List X.Shut := update m.ended i
  (((List.range r.attempts.length).filter fun a => u.Ends X.t ∧ r.Refuses ((X.next u e y).hints X.t) u.view (u.said X.t e) a).map
    (fun a => (⟨r, u.view ++ [u.said X.t e], a⟩, (X.next u e y).g, (X.next u e y).seen a)) ++ m.ended i)
/-- The act after the call of the chain, in an audit and in a run. -/
def onAudit : Prog Q R (X.G.Answer X.ρ × X.Mem × τ) :=
  if (X.next u e y).Reveals X.t ∧ root = none then closes side m i true n x else
    speaks X.pk side m i n (X.next u e y) .done (root.getD (X.next u e y).g) x
def onRun (r : Request X.Γ) : Prog Q R (X.G.Answer X.ρ × X.Mem × τ) :=
  if (X.next u e y).Reveals X.t ∧ root = none then closes side m i false n x else
    (u.replies X.t e (X.ch u e)).foldlM (fun s z => side.rules (.reply i n z) s.2) (.done, x) >>= fun z =>
      if (X.next u e y).step X.t = .stop then pure (.stopped, Mem.put { m with ended := shutBy m i u e y r } false i n none, z.2) else
        speaks X.pk side { m with ended := shutBy m i u e y r } i n (X.next u e y) z.1 (root.getD (X.next u e y).g) z.2
def afterCall : Prog Q R (X.G.Answer X.ρ × X.Mem × τ) :=
  if u.Stops X.t y.2 then closes side m i u.au n x else
    u.key.elim (onRun side m i n u e root y x) fun _ => onAudit side m i n u e root y x
theorem takes_eq (oracle : (z : X.G.Hash) → Prog Q R z.Ans) : takes oracle (fun y => pure (X.H y)) X.pk side m i n u e root x =
    oracle (.chain (u.round + 1) u.g (u.keep X.t e)) >>= fun y => afterCall side m i n u (u.keep X.t e) root y x := by
  unfold takes afterCall
  refine congrArg (oracle (.chain (u.round + 1) u.g (u.keep X.t e)) >>= ·) (funext fun y => ?_)
  refine if_congr Iff.rfl rfl ?_
  obtain ⟨task, a, b, c, d, f, g, h⟩ := u
  cases task with
  | audit l => rfl
  | run r l =>
    simp only [challenges_eq X.pk (H := X.H) (hash := fun y => (pure (X.H y) : Prog Q R Out)) fun _ => rfl, pure_bind]
    rfl
end Acts

theorem run_key (h : u.au = false) : ∃ r, u.key = .inl r := by
  rcases k : u.key with r | l
  · exact ⟨r, rfl⟩
  · rw [au_iff.2 ⟨l, k⟩] at h; cases h
theorem both_closes (I : Inv μ none ((m, s), L, T) ((m, x), (st', W), T)) (run : (m.tasks au i)[n]? = some (some u)) :
    Coupled (Agree μ) 1 0 (lawWith X.leftHost (closes (X.boxed μ) m i au n s) (L, T))
      (lawWith (X.rightHost μ) (closes X.revealer m i au n x) ((st', W), T)) := by
  cases au
  · obtain ⟨-, a, -, -, -, -, old⟩ := I.order.tasks _ i n u run nofun
    obtain ⟨r, key⟩ := run_key a
    obtain ⟨z, z', st₁, st₁', l, q, same, mv⟩ := both_close (μ := μ) (s := s) (st' := st') I.tied.same (old r key)
    simp only [Engine.closes, Bool.false_eq_true, if_false, l, lawWith_map, right_rule q, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, inv_shut (E := m.ended) I run key mv same fun _ _ => .inl⟩
  · exact .pure ⟨rfl, inv_shut_audit I⟩
theorem keep_keep (u : X.G.Sight) (e : X.G.Msg) : u.keep X.t (u.keep X.t e) = u.keep X.t e := by
  funext a z; simp only [Sight.keep]; split_ifs <;> rfl
/-- The new closed attempts come from this round. -/
theorem shut_new (key : u.key = .inl r) (t : X.Takes u e y) (call : T (.chain (u.round + 1) u.g e) = some y) (j : X.G.H) :
    ∀ w ∈ shutBy m i u e y r j, w ∈ m.ended j ∨ (j = i ∧ X.Closes T u w) := by
  intro w h
  unfold shutBy at h
  by_cases q : j = i
  · subst q
    rw [update_self, List.mem_append, List.mem_map] at h
    rcases h with ⟨a, h, rfl⟩ | h
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at h
      exact .inr ⟨rfl, e, y, t, call, r, a, key, h.1, h.2.1, h.2.2, by rw [next_g.1]⟩
    · exact .inl h
  · rw [update_of_ne q] at h; exact .inl h
variable {root : Option X.G.Dg}
theorem both_afterCall (I : Inv μ none ((m, s), L, T) ((m, x), (st', W), T)) (run : (m.tasks au i)[n]? = some (some u))
    (ok : Cleared (pub ((m, s), L, T) ((m, x), (st', W), T)) u) (nr : au = true → ¬ u.Reveals X.t) (kept : u.keep X.t e = e)
    (call : T (.chain (u.round + 1) u.g e) = some y) :
    Coupled (Agree μ) 1 0 (lawWith X.leftHost (afterCall (X.boxed μ) m i n u e root y s) (L, T))
      (lawWith (X.rightHost μ) (afterCall X.revealer m i n u e root y x) ((st', W), T)) := by
  obtain ⟨-, rfl, lead, goes, -⟩ := I.order.tasks _ i n u run nofun
  unfold afterCall
  by_cases stop : u.Stops X.t y.2
  · rw [if_pos stop, if_pos stop]; exact both_closes I run
  rw [if_neg stop, if_neg stop]
  have tk : X.Takes u e y := ⟨goes, kept, stop⟩
  have stp : X.Steps T u (X.next u e y) := ⟨e, y, tk, call, rfl⟩
  rcases key : u.key with r | l
  · have a : u.au = false := Bool.eq_false_iff.2 fun h => by obtain ⟨l, h⟩ := au_iff.1 h; rw [key] at h; cases h
    rw [a] at run
    simp only [Sum.elim_inl, onRun]
    split_ifs with q q'
    · exact both_closes I run
    all_goals
      obtain ⟨z, z', st₁, st₁', live, l, f, same, mv, lv, last⟩ := both_fold (μ := μ) (s := s) I.order I.tied.filled I.tied.same run key tk
        (Leads.path lead (.single stp)) (allows I.order I.tied ok)
      rw [l, pure_bind, lawWith_seq]
      erw [f]
      rw [PMF.pure_bind]
    · obtain rfl : live = false := by
        cases live
        · rfl
        · exact ((lv.1 rfl).1 q').elim
      exact .pure ⟨rfl, inv_shut I run key mv same (shut_new key tk call)⟩
    · exact speaksKeeps X μ _ _ L T x st₁' W i n _ z z' _ (inv_pending I run key stp ok mv lv q' same (shut_new key tk call)) last
  · have a : u.au = true := au_iff.2 ⟨l, key⟩
    rw [a] at run
    simp only [Sum.elim_inr, onAudit]
    split_ifs with q
    · exact both_closes I run
    have rv (h) : False := nr a (after_check (Leads.grown lead) ⟨e, y, tk, rfl⟩ h)
    exact speaksKeeps X μ _ _ L T x st' W i n _ _ _ _ (inv_pending_audit I run stp (nr a))
      ⟨fun a g h => (rv (.inl ⟨a, g, h⟩)).elim, fun a g D h => (rv (.inr (.inl ⟨a, g, D, h⟩))).elim,
        fun a h => (rv (.inr (.inr ⟨a, h⟩))).elim⟩
theorem left_closes {z} (h : z ∈ (lawWith X.leftHost (closes (X.boxed μ) m i au n s) (L, T)).support) :
    Beside T z.2.2 ∧ z.1.2.2.1.1.values = s.1.1.values ∧ Noted m z.1.2.1 := by
  cases au
  · obtain ⟨w, l, q⟩ := left_close (μ := μ) (i := i) (n := n) s
    simp only [Engine.closes, Bool.false_eq_true, if_false, l, map_pure, mem_lawWith_pure] at h
    subst h; exact ⟨fun _ _ => rfl, q, _, _, _, rfl⟩
  · obtain rfl := mem_lawWith_pure.1 h
    exact ⟨fun _ _ => rfl, rfl, _, _, _, rfl⟩
/-- In the first game the rest of the act keeps the table off tallies, the values, and the memory but for notes. -/
theorem left_afterCall {z} (h : z ∈ (lawWith X.leftHost (afterCall (X.boxed μ) m i n u e root y s) (L, T)).support) :
    Beside T z.2.2 ∧ z.1.2.2.1.1.values = s.1.1.values ∧ Noted m z.1.2.1 := by
  unfold afterCall at h
  split_ifs at h
  · exact left_closes h
  rcases key : u.key with r | l <;> rw [key] at h
  · obtain ⟨w, l, q⟩ := left_fold (μ := μ) (i := i) (n := n) (u.replies X.t e (X.ch u e)) (.done, s)
    simp only [Sum.elim_inl, onRun, l, pure_bind] at h
    split_ifs at h
    · exact left_closes h
    · obtain rfl := mem_lawWith_pure.1 h
      exact ⟨fun _ _ => rfl, q, _, _, _, rfl⟩
    · obtain ⟨a, b, _, _, _, c⟩ := left_speaks h
      exact ⟨a, b.trans q, _, _, _, c⟩
  · simp only [Sum.elim_inr, onAudit] at h
    split_ifs at h
    exacts [left_closes h, left_speaks h]
/-- A call of the oracle breaks or keeps the invariant. -/
theorem inv_call (I : Inv μ none ((m, s), L, T) ((m, x), (st', W), T)) {z : X.G.Hash} {r} (h : r ∈ (ro X.G.uniform z T).support) :
    X.Break m T none m r.2 (X.vals μ m s.1.1) ∨ Inv μ none ((m, s), L, r.2) ((m, x), (st', W), r.2) := by
  have l : X.mid μ (.inl (.inr z)) ((m, s), L, T) = (ro X.G.uniform z T).map fun r => (r.1, (m, s), L, r.2) := by
    simp only [mid, under, leftFront, front, lawWith_map, leftCall, lawWith_call, SlotRuns.Proof.beside, PMF.map_comp]; rfl
  have l' : X.shown μ (.inl (.inr z)) ((m, x), (st', W), T) = (ro X.G.uniform z T).map fun r => (r.1, (m, x), (st', W), r.2) := by
    simp only [shown, under, rightFront, front, lawWith_map, rightCall, lawWith_call, SlotRuns.Proof.beside, PMF.map_comp]; rfl
  have k := step_hash X μ z _ _ I
  rw [l, l'] at k
  obtain ⟨b, -, k | ⟨-, k⟩⟩ := coupled_pick k.of_map h
  · exact .inl k
  · have t : b.2 = r.2 := k.table
    exact .inr (t ▸ k)
/-- A bad step from the memory `m` and the table `T`, or equal answers and the invariant. -/
def Ended (μ : X.G.Streams) (m : X.Mem) (T : X.Tb) (r : (X.G.Answer X.ρ × X.Mem × X.Party) × X.BoxLog × X.Tb)
    (r' : (X.G.Answer X.ρ × X.Mem × X.G.Log) × (X.St × VaultLog X.G) × X.Tb) : Prop :=
  X.Break m T none r.1.2.1 r.2.2 (X.vals μ r.1.2.1 r.1.2.2.1.1) ∨ Agree μ r r'
theorem both_takes (I : Inv μ none ((m, s), L, T) ((m, x), (st', W), T)) (run : (m.tasks au i)[n]? = some (some u))
    (ok : Cleared (pub ((m, s), L, T) ((m, x), (st', W), T)) u) (nr : au = true → ¬ u.Reveals X.t) (b : Beside T' T) :
    Coupled (Ended μ m T') 1 0 (lawWith X.leftHost (takes X.leftCall (fun y => pure (X.H y)) X.pk (X.boxed μ) m i n u e root s) (L, T))
      (lawWith (X.rightHost μ) (takes X.rightCall (fun y => pure (X.H y)) X.pk X.revealer m i n u e root x) ((st', W), T)) := by
  rw [takes_eq, takes_eq, leftCall, rightCall, lawWith_call_seq, lawWith_call_seq]
  simp only [leftHost, rightHost, SlotRuns.Proof.beside, PMF.bind_map]
  refine coupled_bind (coupled_self _) ?_
  rintro r _ ⟨rfl, hr⟩
  rcases inv_call I hr with c | J
  · refine coupled_left fun w hw _ => .inl ?_
    obtain ⟨t, q, k⟩ := left_afterCall hw
    have V : X.vals μ w.1.2.1 w.1.2.2.1.1 = X.vals μ m s.1.1 := by
      obtain ⟨_, _, _, k⟩ := k
      rw [k]; simp only [vals, q]; rfl
    rw [V]
    exact break_carry c b t k
  · refine (both_afterCall J run (fun q => ⟨⟨(J.order.tasks _ i n u run nofun).2.2.1, (ok q).1.2⟩, (ok q).2⟩) nr (keep_keep u e)
      (by rw [(mem_ro _ hr).1, update_self])).mono (fun _ _ => .inr) le_rfl le_rfl
end ExactSeeds.Robust.Proof.Setup.Taking
