import Refine.SeedEngine.Proof.OnSlots.Laws
/-! # Plans with parts and claims by slot: before a message -/
noncomputable section
namespace Refine.SeedEngine.Batch.OnSlots.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {r : run.Run} {x : Party} {P : Plan} {f : Folds}

theorem batch_loop_spec (W : Words64) (ep : x.plan = P) (h : Runnable P) {s} (S : Stands P s x.mem) (c : alloc.vec.Vec check.Claim)
    (hc : c.val = []) (u st t j) (G : Gives st t j) (there : ∀ f ∈ P.folds.val, RowsThere x f) {a : List Check.Claimed × ℕ}
    (e : P.folds.val.foldlM (init := ([], j)) (fun a f => (batch x f t a.2).map fun b => (a.1 ++ [b.1], b.2)) = some a) :
    run.Run.batch_loop ⟨0#usize, P.folds.len⟩ P.terms P.parties P.nodes P.steps P.publics P.lines P.regions P.ties P.numbers P.factors
      P.factors_ready P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals s c u st ⦃ c' st' =>
      Gives st' t a.2 ∧ c'.val.length = a.1.length ∧ a.1.length = P.folds.val.length ∧
        ∀ i (h : i < c'.val.length), ∀ σ ∈ a.1[i]?, Holding P P.folds.val[i]! 0 c'.val[i] σ ⦄ := by
  have := P.folds.property
  unfold run.Run.batch_loop
  refine index_loop _ (fun i (y : alloc.vec.Vec check.Claim × mldsa.keccak.Stream) => ∃ a : List Check.Claimed × ℕ,
    (P.folds.val.take i).foldlM (init := ([], j)) (fun a f => (batch x f t a.2).map fun b => (a.1 ++ [b.1], b.2)) = some a ∧
    Gives y.2 t a.2 ∧ y.1.val.length = a.1.length ∧ a.1.length = i ∧
      ∀ i (h : i < y.1.val.length), ∀ σ ∈ a.1[i]?, Holding P P.folds.val[i]! 0 y.1.val[i] σ) _ _ _ _ (by simp)
    ⟨([], j), rfl, G, by simp [hc], rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨c, st⟩ hi e' ⟨y, I0, I1, I2, I3, I4⟩
    have hi : i.val < P.folds.val.length := by simpa using hi
    obtain ⟨z, hz, I0'⟩ := foldlM_take _ _ _ _ e i.val hi y I0
    obtain ⟨⟨σ, j'⟩, hb, rfl⟩ := Option.map_eq_some_iff.1 hz
    dsimp only at I1 I2 I3 I4
    simp only [run.Run.batch_loop.body, e', bind_tc_ok]
    step as ⟨f, hf⟩
    subst hf
    have law := batch_law (x := x) W (ep ▸ h) (ep ▸ List.getElem_mem hi) (ep ▸ S) st t _ u σ j' (there _ (List.getElem_mem hi)) I1 hb
    rw [ep] at law
    step with law as ⟨d, st', hd, G'⟩
    step as ⟨c', hc'⟩
    refine ⟨_, rfl, _, I0', G', by simp [hc', I2], by simp [I3], fun n hn τ hτ => ?_⟩
    by_cases g : n < c.val.length
    · simp only [hc', List.getElem_append_left g]
      exact I4 n g τ (by rwa [List.getElem?_append_left (I2 ▸ g)] at hτ)
    · obtain rfl : n = i.val := by simp [hc'] at hn; omega
      obtain rfl : σ = τ := by simpa [← I3] using hτ
      simpa [hc', I2, I3, hi] using hd
  · rintro it it' ⟨c, st⟩ e' ⟨y, I0, I1, I2, I3, I4⟩
    simp only [run.Run.batch_loop.body, e', bind_tc_ok]
    rw [List.take_of_length_le (by simp), e] at I0
    obtain rfl := Option.some.inj I0
    exact (spec_ok _).2 ⟨_, rfl, I1, I2, by simpa using I3, I4⟩

theorem batch_spec (W : Words64) (h : Runnable x.plan) (R : Runs r x) {x' : Party}
    (e : (if x.Prepares ∧ x.done = x.plan.weighed.val then weighRows x else pure x) = .ok x') : run.Run.batch r ⦃ r' => Runs r' x' ⦄ := by
  have same (e : (pure x : Halts Party) = .ok x') : (ok r : Result run.Run) ⦃ r' => Runs r' x' ⦄ := (spec_ok _).2 (halts_pure.1 e ▸ R)
  obtain ⟨e1, -⟩ := R.fixed
  obtain ⟨-, -, e5, -⟩ := R.view
  unfold run.Run.batch
  step with prepares_spec h.plain R as ⟨p, hp⟩
  by_cases c : x.Prepares ∧ x.done = x.plan.weighed.val
  swap
  · rw [if_neg c] at e
    have : p = true → ¬ r.done = r.plan.weighed := fun a b => c ⟨hp.1 a, by rw [← e5, b, e1]⟩
    cases p <;> simp_all
  have : r.done = r.plan.weighed := UScalar.eq_of_val_eq (by rw [e5, c.2, e1])
  simp only [hp.2 c.1, if_true, bind_tc_ok, decide_eq_true this, Aeneas.Std.uncurry_apply_pair]
  rw [if_pos c, weighRows] at e
  have rel := R.coins
  generalize hy : x.coins = oy at rel e
  generalize hs : r.coins = os at rel
  cases rel with
  | none => exact same e
  | @some st y rel =>
    dsimp only at e ⊢
    rw [need_bind, draws_bind] at e
    obtain ⟨⟨n1, n2⟩, a, g, e⟩ := e
    obtain rfl := halts_pure.1 e
    simp only [e1]
    step with batch_loop_spec (x := x) W rfl h R.store r.claims (List.length_eq_zero_iff.1 (by rw [R.claims.1, n1]; rfl)) r.without st _ _ rel n2 g
      as ⟨cl, st', G, l1, l2, hc⟩
    refine ⟨⟨rfl, R.fixed.2⟩, R.view, R.store, R.link, ⟨l1, l2.le, fun i hi σ hσ => ?_⟩, .some G, R.waiting, R.tables, R.panels,
      R.bounds, R.unused, R.seals⟩
    simpa [c.2] using hc i hi σ hσ

theorem hand_one (W : Words64) (h : Runnable x.plan) {v} (R : Runs r (withHanded x v)) (i : Usize) (hi : i.val < x.claims.length)
    (le : x.plan.weighed.val ≤ x.done) (one : ¬ BySlot x.plan.folds.val[i.val]!)
    (there : Check.GroupsThere x.plan x.plan.folds.val[i.val]! x.mem (x.done - x.plan.weighed.val)) :
    (do let r1 ← run.Run.hand_level r i; run.Run.hand_left r1 i) ⦃ r' =>
      Runs r' (withHanded x (x.handIn v (x.plan.folds.val[i.val]!, x.claims[i.val]))) ⦄ := by
  have um := umax W
  have := cap_eq
  have m32 := me_lt32 (x := withHanded x v) h.plain R
  have lf : i.val < x.plan.folds.val.length := hi.trans_le R.claims.2.1
  have mem := List.getElem_mem lf
  rw [getElem!_pos x.plan.folds.val _ lf] at one there ⊢
  obtain ⟨⟨f1, f2, f3⟩, -⟩ := facts h mem one
  have dr := R.bounds.2.1
  have rc := h.plain.lengths.2.2.2.2.2.1
  let l := x.done - x.plan.weighed.val
  let f := x.plan.folds.val[i.val]
  let v1 := if l < f.levels.val.length ∧ x.plan.parties.wide.val.testBit x.me then
    update v (nats f.levels.val)[l]! (Check.values x.plan f x.mem l x.claims[i.val]) else v
  have claim {r v} (R : Runs r (withHanded x v)) : ∃ h : i.val < r.claims.val.length,
      Check.Claims x.plan f (min l f.blocks.val.length) r.claims.val[i.val] x.claims[i.val] := by
    have lc : i.val < r.claims.val.length := R.claims.1 ▸ hi
    have := R.claims.2.2 _ lc x.claims[i.val] (by simp)
    exact ⟨lc, by rwa [getElem!_pos x.plan.folds.val _ lf, held_one one] at this⟩
  refine spec_bind (?_ : _ ⦃ r1 => Runs r1 (withHanded x v1) ⦄) fun r1 R1 => ?_
  · obtain ⟨e1, e2, -⟩ := R.fixed
    obtain ⟨-, -, e5, -⟩ := R.view
    obtain ⟨lc, cl⟩ := claim R
    dsimp only at e1 e2 e5
    unfold run.Run.hand_level
    simp only [e1]
    step as ⟨g, hg⟩
    step as ⟨lv, hlv⟩
    have el : lv.val = l := by rw [hlv, e5]
    subst hg
    split <;> rename_i c
    swap
    · exact (spec_ok _).2 (by rwa [show v1 = v from if_neg fun d => c (by simpa [nums, el] using d.1)])
    have c : l < f.levels.val.length := by simpa [nums, el] using c
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have k := bit_one ha hb
    rw [e2] at k
    split <;> rename_i d
    swap
    · exact (spec_ok _).2 (by rwa [show v1 = v from if_neg fun g => d (by simp [nums, k, g.2])])
    have d : x.plan.parties.wide.val.testBit x.me = true := by
      cases g : x.plan.parties.wide.val.testBit x.me <;> simp_all [nums]
    step as ⟨cl0, back, hcl, hback⟩
    subst hcl
    rw [min_eq_left (f1 ▸ c).le, ← el] at cl
    step with ((checkedOn_holds W _ h.plain _ (List.mem_append_left _ mem) (single h mem one).1 _ _ R.store).2.1 lv _ _ (f1 ▸ el ▸ c) cl (el ▸ there)).1 as ⟨val, c1, hc1, hval⟩
    step as ⟨p, hp⟩
    obtain ⟨g1, g2, g3⟩ := f2 l (f1 ▸ c)
    have ep : (nats f.levels.val)[l]! = p.val := by rw [getElem!_pos _ _ (by simpa using c), hp]; simp [nats, el, f]
    rw [ep] at g1 g2 g3
    have lh := R.store.handed.1
    step as ⟨_, back1, _, hback1⟩
    rw [show v1 = _ from if_pos ⟨c, d⟩, ep, hback, hc1, hback1]
    have S := R.store.set_handed (p := p.val) (d := val) (v := Check.values x.plan f x.mem l x.claims[i.val]) (by rw [g2, g3, ← el]; exact hval)
      (a := r.store.handed.set p val) (by simp)
    have same : r.claims.set i r.claims.val[i.val] = r.claims := by apply alloc.vec.Vec.ext; simp
    rw [same]
    exact ⟨⟨rfl, R.fixed.2⟩, R.view, S, R.link, R.claims, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.seals⟩
  · obtain ⟨e1, e2, -⟩ := R1.fixed
    obtain ⟨-, -, e5, -⟩ := R1.view
    obtain ⟨lc, cl⟩ := claim R1
    have m32 := me_lt32 (x := withHanded x v1) h.plain R1
    dsimp only at e1 e2 e5
    unfold run.Run.hand_left
    simp only [e1]
    step as ⟨g, hg⟩
    subst hg
    change _ ⦃ r' => Runs r' (withHanded x (f.last.elim v1 fun a =>
      if (step x.plan a.2.val).round.val = x.done + 1 ∧ Sends (step x.plan a.2.val) x.me then update v1 a.2.val (Check.left x.plan x.mem x.claims[i.val])
      else v1)) ⦄
    split <;> rename_i hl
    · rw [show f.last = none from hl]; exact (spec_ok _).2 R1
    rename_i a
    obtain ⟨w, p⟩ := a
    obtain ⟨g0, g1, g2, g3, g4⟩ := f3 _ hl
    rw [show f.last = some (w, p) from hl, Option.elim_some]
    dsimp only at g1 g2 g3 g4 ⊢
    step as ⟨n, hn⟩
    step as ⟨n1, hn1⟩
    split <;> rename_i c
    swap
    · exact (spec_ok _).2 (by rwa [if_neg fun d => c (by simpa [nums, hn, hn1, e5] using d.1)])
    have c : (step x.plan p.val).round.val = x.done + 1 := by rw [← hn, c, hn1, e5]
    step with step_at p g1 as ⟨s, hs⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have k := bit_one ha hb
    rw [e2, hs] at k
    split <;> rename_i d
    swap
    · exact (spec_ok _).2 (by rwa [if_neg fun g => d (by simp [nums, k, show _ = true from g.2])])
    have d : Sends (step x.plan p.val) x.me := by
      unfold Sends; cases g : (step x.plan p.val).senders.val.testBit x.me <;> simp_all [nums]
    step as ⟨cl0, hcl⟩
    subst hcl
    rw [min_eq_right (by simp only [l, f]; omega)] at cl
    step with ((checkedOn_holds W _ h.plain _ (List.mem_append_left _ mem) (single h mem one).1 _ _ R1.store).2.2 _ _ cl).1 g0 as ⟨val, hval⟩
    have lh := R1.store.handed.1
    step as ⟨_, back1, _, hback1⟩
    rw [if_pos ⟨c, d⟩, hback1]
    have S := R1.store.set_handed (p := p.val) (d := val) (v := Check.left x.plan x.mem x.claims[i.val]) (by rw [g2, g3]; exact hval)
      (a := r1.store.handed.set p val) (by simp)
    exact ⟨⟨rfl, R1.fixed.2⟩, R1.view, S, R1.link, R1.claims, R1.coins, R1.waiting, R1.tables, R1.panels, R1.bounds, R1.unused, R1.seals⟩

theorem hand_loop_spec (W : Words64) (h : Runnable x.plan) (R : Runs r x)
    (nd : x.claims ≠ [] → x.plan.weighed.val ≤ x.done ∧ ∀ f ∈ x.plan.folds.val, GroupsThere x f (x.done - x.plan.weighed.val)) :
    run.Run.prepare_loop ⟨0#usize, r.claims.len⟩ r ⦃ r' =>
      Runs r' (withHanded x ((x.plan.folds.val.zip x.claims).foldl (handIn x) x.mem.handed)) ⦄ := by
  obtain ⟨l1, l2, -⟩ := R.claims
  unfold run.Run.prepare_loop
  refine index_loop _ (fun i r' => Runs r' (withHanded x (((x.plan.folds.val.zip x.claims).take i).foldl (handIn x) x.mem.handed)))
    _ _ _ _ (by simp) R ?_ ?_
  · intro i it it' r' hi e I
    have hi : i.val < x.claims.length := by simpa [l1] using hi
    have lf : i.val < x.plan.folds.val.length := by omega
    obtain ⟨n1, n2⟩ := nd (List.ne_nil_of_length_pos (by omega))
    have mem := List.getElem_mem lf
    have g := n2 _ mem
    simp only [run.Run.prepare_loop.body, e, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
    have ep : r'.plan = x.plan := I.fixed.1
    have lt : i.val < r'.plan.folds.val.length := by rw [ep]; omega
    step as ⟨f, hf⟩
    have ef : f = x.plan.folds.val[i.val] := by rw [hf]; simp only [ep]
    rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by simp; omega), List.getElem_zip]
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
    generalize ((x.plan.folds.val.zip x.claims).take i.val).foldl (handIn x) x.mem.handed = v at I ⊢
    unfold GroupsThere at g
    unfold handIn
    rw [← ef] at g mem ⊢
    step as ⟨b, hb⟩
    by_cases c : BySlot f
    · rw [if_neg (by simpa [hb, BySlot] using c), if_pos c]
      rw [if_pos c] at g
      have lc : i.val < r'.claims.val.length := I.claims.1 ▸ hi
      have H := I.claims.2.2 _ lc x.claims[i.val] (by simp)
      rw [getElem!_pos x.plan.folds.val _ lf, ← ef, held_all c] at H
      have ed : r'.done.val = x.done := I.view.2.2.1
      have dr : x.done ≤ rounds x.plan := I.bounds.2.1
      have rc := h.plain.lengths.2.2.2.2.2.1
      have law := (Slots.Proof.onClaims_of Check.Slots.Proof.spread_holds W r' (withHanded x v).mem i f _ x.claims[i.val].all
        (by rw [hf]; exact List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem lc) (sited (x := withHanded x v) h I mem c)
        (ep ▸ (spread h mem c).2) (ep ▸ (spread h mem c).1) (ep ▸ I.store) (by rw [ep, ed]; exact n1) (by omega)
        (by rw [ep, ed]; exact H)).1 (by rw [ep, ed]; exact g)
      step with law as ⟨r2, e2, S⟩
      refine ⟨_, rfl, ?_⟩
      rw [ep, ed, I.fixed.2.1] at S
      rw [e2]
      exact ⟨I.fixed, I.view, S, I.link, I.claims, I.coins, I.waiting, I.tables, I.panels, I.bounds, I.unused, I.seals⟩
    · rw [if_pos (by simpa [hb, BySlot] using c), if_neg c, ← bind_assoc]
      rw [if_neg c] at g
      have at' : x.plan.folds.val[i.val]! = f := by rw [getElem!_pos x.plan.folds.val _ lf, ef]
      refine spec_bind (hand_one W h I i hi n1 (at' ▸ c) (at' ▸ g)) fun r1 h1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [at'] at h1
  · intro it it' r' e I
    simp only [run.Run.prepare_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [l1])] at I
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem rows_keep {c : Prop} [Decidable c] {z} (g : (if c then weighRows x else pure x) = .ok z) :
    z.plan = x.plan ∧ z.done = x.done ∧ z.me = x.me ∧ z.setup = x.setup ∧ z.print = x.print := by
  unfold weighRows at g
  repeat' split at g
  all_goals simp only [need_bind, draws_bind, halts_pure] at g
  all_goals first
    | (subst g; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    | (obtain ⟨-, _, -, rfl⟩ := g; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem prepare_spec (W : Words64) (h : Runnable x.plan) (R : Runs r x) {a : Move Unit} (e : prepare x = .ok a) :
    run.Run.prepare r ⦃ o r' => Ends (fun _ _ => True) o r' a ⦄ := by
  unfold run.Run.prepare
  simp only [prepare, ite_bind] at e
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
  have h1 : Runnable x.form.plan := h
  generalize x.form = y at e R1 h1
  obtain ⟨lw, ew⟩ := waiting_at R1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at e ⊢
  step as ⟨v, hv⟩
  step as ⟨b, hb⟩
  have eb : b = true ↔ y.waiting[y.done]! = [] := by rw [hb, hv, ← ew]; simp [nats]
  split <;> rename_i d
  swap
  · rw [if_pos (.inl (eb.not.1 d)), halts_pure] at e
    subst e
    exact (spec_ok _).2 ⟨rfl, R1.remains⟩
  have idle : run.Run.step_link r1 ⦃ o r2 => o = .Ok () ∧ r2 = r1 ⦄ := by
    unfold run.Run.step_link
    step with prepares_spec h1.plain R1 as ⟨p, _⟩
    have : r1.plan.link = none := R1.fixed.1 ▸ h1.batch.2.1
    split <;> simp [this]
  step with idle as ⟨o, r2, e1, e2⟩
  subst e1 e2
  simp only [bind_tc_ok]
  step with complete_spec h1.plain R1 (eb.1 d) as ⟨b1, hb1⟩
  split <;> rename_i d1
  swap
  · rw [if_pos (.inr (hb1.not.1 d1)), halts_pure] at e
    subst e
    exact (spec_ok _).2 ⟨rfl, R1.remains⟩
  rw [if_neg (not_or.2 ⟨not_not.2 (eb.1 d), not_not.2 (hb1.1 d1)⟩)] at e
  obtain ⟨u, g2, e⟩ := halts_bind.1 e
  obtain ⟨nd, e⟩ := need_bind.1 e
  obtain rfl := halts_pure.1 e
  have h3 : Runnable u.plan := (rows_keep g2).1 ▸ h1
  step with batch_spec W h1 R1 (x' := u) g2 as ⟨r3, R3⟩
  step with hand_loop_spec W h3 R3 nd as ⟨r4, R4⟩
  step with prepare_active_spec (by exact basic h3) R4 as ⟨r5, e5⟩
  subst e5
  simp only [run.firm.Run.prepare_firm, R4.seals.1, bind_tc_ok]
  exact (spec_ok _).2 ⟨trivial, R4.fixed, ⟨R4.view.1, rfl, R4.view.2.2⟩, R4.store, R4.link, R4.claims, R4.coins, R4.waiting, R4.tables, R4.panels,
    ⟨R4.bounds.1, R4.bounds.2.1, nofun, nofun⟩, R4.unused, rfl, R4.seals.2⟩

theorem prepare_keeps {z} (g : prepare x = .ok (.ok (), z)) :
    z.plan = x.plan ∧ z.done = x.done ∧ z.me = x.me ∧ z.setup = x.setup ∧ z.stage = .Prepared ∧ z.print = x.print := by
  simp only [prepare, ite_bind] at g
  split at g
  · cases halts_pure.1 g
  split at g
  · cases halts_pure.1 g
  obtain ⟨u, g2, g⟩ := halts_bind.1 g
  obtain ⟨b1, b2, b3, b4, b5⟩ := rows_keep g2
  cases halts_pure.1 (need_bind.1 g).2
  exact ⟨b1, b2, b3, b4, rfl, b5⟩

end Refine.SeedEngine.Batch.OnSlots.Proof
