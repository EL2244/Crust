import Refine.SeedEngine.Proof.Run.Form
import Refine.SeedEngine.Proof.Run.Hand
/-! # A run: the steps before a message -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Party}

theorem hand_loop_spec (O : Others) (W : Words64) (h : RunOk x.plan) (R : Runs r x)
    (nd : x.claims ≠ [] → x.plan.weighed.val ≤ x.done ∧
      ∀ f ∈ x.plan.folds.val, Check.GroupsThere x.plan f x.mem (x.done - x.plan.weighed.val)) :
    run.Run.prepare_loop ⟨0#usize, r.claims.len⟩ r ⦃ r' =>
      Runs r' (withHanded x ((x.plan.folds.val.zip x.claims).foldl x.handIn x.mem.handed)) ⦄ := by
  obtain ⟨l1, l2, -⟩ := R.claims
  unfold run.Run.prepare_loop
  refine index_loop _ (fun i r' => Runs r' (withHanded x (((x.plan.folds.val.zip x.claims).take i).foldl x.handIn x.mem.handed)))
    _ _ _ _ (by simp) R ?_ ?_
  · intro i it it' r' hi e I
    have hi : i.val < x.claims.length := by simpa [l1] using hi
    obtain ⟨n1, n2⟩ := nd (List.ne_nil_of_length_pos (by omega))
    simp only [run.Run.prepare_loop.body, e, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
    have ep : r'.plan = x.plan := I.fixed.1
    have lt : i.val < r'.plan.folds.val.length := by rw [ep]; omega
    step as ⟨f, hf⟩
    rw [empty_true (h.plain.whole.2.2.1 f (ep ▸ hf ▸ List.getElem_mem lt)).1]
    simp only [bind_tc_ok, if_true]
    rw [← bind_assoc]
    refine spec_bind (hand_spec O W h I i hi n1 n2) fun r1 h1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by simp; omega)]
    simpa [hi.trans_le l2] using h1
  · intro it it' r' e I
    simp only [run.Run.prepare_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [l1])] at I
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem prepare_idle (c : r.plan.checks.val = []) (a : r.active.val = []) : run.after.Run.prepare_active r ⦃ r' => r' = r ⦄ := by
  replace c : r.plan.checks.len = 0#usize := UScalar.eq_of_val_eq (by simp [c])
  replace a : r.active.len = 0#usize := UScalar.eq_of_val_eq (by simp [a])
  unfold run.after.Run.prepare_active run.after.Run.prepare_active_loop0 run.after.Run.prepare_active_loop1
  simp only [c]
  refine spec_bind (index_loop _ (fun _ y => y = r) (fun y => y = r) _ _ _ le_rfl rfl (by simp) ?_) ?_
  · rintro it it' _ e rfl
    simp [run.after.Run.prepare_active_loop0.body, e]
  · rintro y ey
    rw [ey]
    simp only [a]
    refine index_loop _ (fun _ y => y = r) _ _ _ _ le_rfl rfl (by simp) ?_
    rintro it it' _ e rfl
    simp [run.after.Run.prepare_active_loop1.body, e]
theorem prepare_active_spec (h : Basic x.plan) (R : Runs r x) : run.after.Run.prepare_active r ⦃ r' => r' = r ⦄ :=
  prepare_idle (R.fixed.1 ▸ (h.plain.in_batch h.batch).1) R.unused.2.2

theorem ite_bind {α β : Type} {c : Prop} [Decidable c] (m n : Halts α) (f : α → Halts β) :
    (if c then m >>= f else n >>= f) = (if c then m else n) >>= f := by split <;> rfl

theorem link_keeps {e z} (g : (if x.Prepares then x.linkStep else pure (.ok (), x)) = .ok (e, z)) :
    z.plan = x.plan ∧ z.me = x.me ∧ z.waiting = x.waiting ∧ z.done = x.done ∧ z.setup = x.setup ∧ z.print = x.print := by
  unfold Party.linkStep at g
  repeat' split at g
  all_goals simp only [need_bind, draws_bind, halts_pure] at g
  all_goals first
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj g; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj g.2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (obtain ⟨-, _, -, g⟩ := g; obtain ⟨-, rfl⟩ := Prod.mk.inj g; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem rows_keep {c : Prop} [Decidable c] {z} (g : (if c then x.weighRows else pure x) = .ok z) :
    z.plan = x.plan ∧ z.done = x.done ∧ z.me = x.me ∧ z.setup = x.setup ∧ z.print = x.print := by
  unfold Party.weighRows at g
  repeat' split at g
  all_goals simp only [need_bind, draws_bind, halts_pure] at g
  all_goals first
    | (subst g; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    | (obtain ⟨-, _, -, rfl⟩ := g; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem prepare_spec (O : Others) (W : Words64) (h : RunOk x.plan) (R : Runs r x) {a : Move Unit} (e : x.prepare = .ok a) :
    run.Run.prepare r ⦃ o r' => Ends (fun _ _ => True) o r' a ⦄ := by
  unfold run.Run.prepare
  simp only [Party.prepare, ite_bind] at e
  step with runForm_spec W h.plain R as ⟨o, r1, E⟩
  by_cases c : x.stage = .Ready
  swap
  · rw [if_pos c, halts_pure] at e
    rw [if_neg c] at E
    subst e
    cases o <;> simp only [Ends] at E
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 E
  rw [if_neg (not_not.2 c)] at e
  rw [if_pos c] at E
  cases o <;> simp only [Ends] at E
  have R1 := E.2
  have h1 : RunOk x.form.plan := h
  generalize x.form = y at e R1 h1
  obtain ⟨lw, ew⟩ := waiting_at R1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at e ⊢
  step as ⟨v, hv⟩
  step as ⟨b, hb⟩
  have eb : b = true ↔ y.waiting[y.done]! = [] := by rw [hb, hv, ← ew]; simp [nats]
  split <;> rename_i d
  swap
  · rw [if_pos (eb.not.1 d), halts_pure] at e
    subst e
    exact (spec_ok _).2 ⟨rfl, R1.remains⟩
  rw [if_neg (not_not.2 (eb.1 d))] at e
  obtain ⟨⟨e1, z⟩, g1, e⟩ := halts_bind.1 e
  have keep := link_keeps g1
  step with step_link_spec O W h1 R1 g1 as ⟨o, r2, E⟩
  cases o <;> cases e1 <;> simp only [Ends] at E
  swap
  · rw [if_pos nofun, halts_pure] at e
    subst e
    simp only [bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 E
  have R2 := E.2
  have h2 : RunOk z.plan := keep.1 ▸ h1
  rw [if_neg (by simp)] at e
  simp only [bind_tc_ok] at e ⊢
  step with complete_spec h2.plain R2 (by rw [keep.2.2.1, keep.2.2.2.1]; exact eb.1 d) as ⟨b1, hb1⟩
  split <;> rename_i d1
  swap
  · rw [if_pos (hb1.not.1 d1), halts_pure] at e
    subst e
    exact (spec_ok _).2 ⟨rfl, R2.remains⟩
  rw [if_neg (not_not.2 (hb1.1 d1))] at e
  obtain ⟨u, g2, e⟩ := halts_bind.1 e
  obtain ⟨nd, e⟩ := need_bind.1 e
  obtain rfl := halts_pure.1 e
  have h3 : RunOk u.plan := (rows_keep g2).1 ▸ h2
  step with batch_spec O W h2 R2 (x' := u) (by rwa [Party.Prepares, keep.1, keep.2.1, keep.2.2.2.1]) as ⟨r3, R3⟩
  step with hand_loop_spec O W h3 R3 nd as ⟨r4, R4⟩
  step with prepare_active_spec (by exact (h3 : Basic u.plan)) R4 as ⟨r5, e5⟩
  subst e5
  simp only [run.firm.Run.prepare_firm, R4.seals.1, bind_tc_ok]
  exact (spec_ok _).2 ⟨trivial, R4.fixed, ⟨R4.view.1, rfl, R4.view.2.2⟩, R4.store, R4.link, R4.claims, R4.coins, R4.waiting, R4.tables, R4.panels,
    ⟨R4.bounds.1, R4.bounds.2.1, nofun, nofun⟩, R4.unused, rfl, R4.seals.2⟩

/-- The steps of the engine changed the store, the link and the waiting sums alone, as the machine does. -/
structure Readied (r : run.Run) (x : Party) (a : Move Unit) (r' : run.Run) : Prop where
  code : r' = { r with store := r'.store, link := r'.link, waiting := r'.waiting }
  model : a.2 = { x with stage := a.2.stage, mem := a.2.mem, link := a.2.link, waiting := a.2.waiting }
  stage : a.2.stage = if a.1 = .ok () then .Prepared else x.stage
  store : Stands x.plan r'.store a.2.mem
  link : HoldsLink r' a.2
  waiting : r'.waiting.val.map (nats ·.val) = a.2.waiting ∧ (a.2.waiting = x.waiting ∨ a.2.waiting = x.form.waiting)
/-- prepare on a state with no claims and no coins: the steps of the engine, and then those of a firm party. -/
theorem Core.prepare (O : Others) (W : Words64) (h : Framed x.plan) (hk : x.plan.link.isSome → LinkOk x.plan)
    (ha : ∀ l ∈ x.plan.link, l.after.val < cap) (C : Core r x) (hs : r.stage = x.stage) (A : HoldsWaiting r x) (eg : nats r.given.val = givens x.plan)
    (K : HoldsLink r x) (bare : r.claims.val = [] ∧ x.claims = [] ∧ r.coins = none ∧ x.coins = none ∧ r.active.val = [] ∧ x.plan.checks.val = [])
    {a : Move Unit} (e : x.prepare = .ok a) {post : core.result.Result Unit Abort × run.Run → Prop} (bad : ∀ r' z, a.1 = .error z → Readied r x a r' → post (.Err z, r'))
    (good : ∀ r', a.1 = .ok () → Readied r x a r' → (do
      let s ← run.firm.Run.prepare_firm r'
      ok (.Ok (), { s with stage := .Prepared }) : Result (core.result.Result Unit Abort × run.Run)) ⦃ post ⦄) : run.Run.prepare r ⦃ post ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bare
  unfold run.Run.prepare
  simp only [Party.prepare, ite_bind] at e
  refine spec_bind (C.form W h hs A) ?_
  rintro ⟨o, r1⟩ E
  simp only [uncurry'] at E
  by_cases c : x.stage = .Ready
  swap
  · rw [if_pos c, halts_pure] at e
    rw [if_neg c] at E
    obtain ⟨rfl, rfl⟩ := E
    subst e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, Std.uncurry_apply_pair]
    exact (spec_ok _).2 (bad _ _ rfl ⟨rfl, rfl, rfl, C.store, K, A.all, .inl rfl⟩)
  rw [if_neg (not_not.2 c)] at e
  rw [if_pos c] at E
  obtain ⟨rfl, f1, S1, w1⟩ := E
  have C1 : Core r1 x.form := by rw [f1]; exact ⟨C.fixed, C.view, S1, C.panels, C.me⟩
  have K1 : HoldsLink r1 x.form := by rw [f1]; exact K
  have ld : x.done < x.form.waiting.length := by simpa [Party.form] using A.done
  obtain ⟨lw, ew⟩ : ∃ h : r1.done.val < r1.waiting.val.length, nats (r1.waiting.val[r1.done.val]).val = x.form.waiting[x.form.done]! := by
    have l : r1.waiting.val.length = x.form.waiting.length := by rw [← w1, List.length_map]
    have e : r1.done.val = x.done := C1.view.2.1
    exact ⟨by omega, by rw [← w1, show x.form.done = r1.done.val from e.symm, getElem!_pos _ _ (by simp; omega)]; simp⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair] at e ⊢
  step as ⟨v, hv⟩
  step as ⟨b, hb⟩
  have eb : b = true ↔ x.form.waiting[x.form.done]! = [] := by rw [hb, hv, ← ew]; simp [nats]
  split <;> rename_i d
  swap
  · rw [if_pos (eb.not.1 d), halts_pure] at e
    subst e
    exact (spec_ok _).2 (bad _ _ rfl ⟨by rw [f1], rfl, rfl, S1, K1, w1, .inr rfl⟩)
  rw [if_neg (not_not.2 (eb.1 d))] at e
  obtain ⟨⟨e1, z⟩, g1, e⟩ := halts_bind.1 e
  refine spec_bind (Core.step_link (x := x.form) O W h hk ha C1 K1 g1) ?_
  rintro ⟨o, r2⟩ ⟨f2, mo, ez, S2, K2⟩
  obtain ⟨m, l, rfl⟩ : ∃ m l, z = { x.form with mem := m, link := l } := ⟨_, _, ez⟩
  have f : r2 = { r with store := r2.store, link := r2.link, waiting := r2.waiting } := by rw [f2, f1]
  have w2 : r2.waiting.val.map (nats ·.val) = x.form.waiting := by rw [f2]; exact w1
  rcases Take.cases' mo with ⟨z, rfl, rfl⟩ | ⟨_, _, rfl, rfl, -⟩
  · rw [if_pos nofun, halts_pure] at e
    subst e
    simp only [bind_tc_ok, Take.passed_on, Std.uncurry_apply_pair]
    exact (spec_ok _).2 (bad _ _ rfl ⟨f, rfl, rfl, S2, K2, w2, .inr rfl⟩)
  have C2 : Core r2 { x.form with mem := m, link := l } := by rw [f2]; exact ⟨C1.fixed, C1.view, S2, C1.panels, C1.me⟩
  rw [if_neg (by simp)] at e
  simp only [bind_tc_ok, Std.uncurry_apply_pair] at e ⊢
  refine spec_bind (C2.complete (by exact h) ⟨w2, ld, fun w hw => (List.not_mem_nil (eb.1 d ▸ hw)).elim⟩ (by rw [f]; exact eg) (eb.1 d))
    fun c1 hc1 => ?_
  split <;> rename_i d1
  swap
  · rw [if_pos (hc1.not.1 d1), halts_pure] at e
    subst e
    exact (spec_ok _).2 (bad _ _ rfl ⟨f, rfl, rfl, S2, K2, w2, .inr rfl⟩)
  rw [if_neg (not_not.2 (hc1.1 d1))] at e
  obtain ⟨u, g2, e⟩ := halts_bind.1 e
  obtain rfl : { x.form with mem := m, link := l } = u := by
    have (y : Party) (c : y.coins = none) : y.weighRows = pure y := by
      unfold Party.weighRows
      split
      exacts [rfl, by rename_i g; cases c.symm.trans g]
    rw [this { x.form with mem := m, link := l } b4, ite_self] at g2
    exact halts_pure.1 g2
  obtain rfl := halts_pure.1 (need_bind.1 e).2
  have idle : run.Run.batch r2 ⦃ s => s = r2 ⦄ := by
    unfold run.Run.batch
    refine spec_bind (C2.prepares (by exact h)) fun p _ => ?_
    have : r2.coins = none := by rw [f]; exact b3
    cases p <;> simp [this]
  step with idle as ⟨r3, e3⟩
  subst e3
  have none : run.Run.prepare_loop ⟨0#usize, r3.claims.len⟩ r3 ⦃ s => s = r3 ⦄ := by
    unfold run.Run.prepare_loop
    refine index_loop _ (fun _ s => s = r3) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by rw [f] at hi; simp [b1] at hi) ?_
    rintro it it' _ e rfl
    simp [run.Run.prepare_loop.body, e]
  step with none as ⟨r4, e4⟩
  subst e4
  step with prepare_idle (r := r4) (C2.fixed.1 ▸ b6) (by rw [f]; exact b5) as ⟨r5, e5⟩
  subst e5
  refine good _ rfl ⟨f, rfl, rfl, ?_, K2, w2, .inr rfl⟩
  simpa [Party.form, b2] using S2

theorem prepare_keeps {z} (g : x.prepare = .ok (.ok (), z)) :
    z.plan = x.plan ∧ z.done = x.done ∧ z.me = x.me ∧ z.setup = x.setup ∧ z.stage = .Prepared ∧ z.print = x.print := by
  simp only [Party.prepare, ite_bind] at g
  split at g
  · cases halts_pure.1 g
  split at g
  · cases halts_pure.1 g
  obtain ⟨⟨e1, y⟩, g1, g⟩ := halts_bind.1 g
  obtain ⟨a1, a2, -, a3, a4, a5⟩ := link_keeps g1
  split at g
  · rename_i c; cases halts_pure.1 g; exact absurd rfl c
  split at g
  · cases halts_pure.1 g
  obtain ⟨u, g2, g⟩ := halts_bind.1 g
  obtain ⟨b1, b2, b3, b4, b5⟩ := rows_keep g2
  cases halts_pure.1 (need_bind.1 g).2
  exact ⟨b1.trans a1, b2.trans a3, b3.trans a2, b4.trans a4, rfl, b5.trans a5⟩

end Refine.SeedEngine.Batch.Proof
