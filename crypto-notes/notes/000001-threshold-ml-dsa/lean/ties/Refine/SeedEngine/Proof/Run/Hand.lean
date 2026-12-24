import Refine.SeedEngine.Proof.Run.Base
/-! # A run: the claims, and what the engine hands in -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Party}

theorem foldlM_take {α β : Type} (f : β → α → Option β) (l : List α) (b c : β) (e : l.foldlM f b = some c) (i : ℕ) (hi : i < l.length) :
    ∀ y, (l.take i).foldlM f b = some y → ∃ z, f y l[i] = some z ∧ (l.take (i + 1)).foldlM f b = some z := by
  intro y hy
  rw [← List.take_append_drop i l, List.foldlM_append, hy, List.drop_eq_getElem_cons hi] at e
  simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, Option.bind_eq_some_iff] at e
  obtain ⟨z, hz, -⟩ := e
  exact ⟨z, hz, by rw [List.take_add_one, List.foldlM_append, hy]; simp [hi, hz]⟩

theorem batch_loop_spec (O : Others) (W : Words64) {P : Plan} (h : RunOk P) {s m} (S : Stands P s m) (c : alloc.vec.Vec check.Claim)
    (hc : c.val = []) (u st t j) (G : Gives st t j) (there : ∀ f ∈ P.folds.val, Check.RowsThere P f m) {a : List Check.Claimed × ℕ}
    (e : P.folds.val.foldlM (init := ([], j)) (fun a f => (Check.batch P f m t a.2).map fun b => (a.1 ++ [b.1], b.2)) = some a) :
    run.Run.batch_loop ⟨0#usize, P.folds.len⟩ P.terms P.parties P.nodes P.steps P.publics P.lines P.regions P.ties P.numbers P.factors
      P.factors_ready P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals s c u st ⦃ c' st' =>
      Gives st' t a.2 ∧ c'.val.length = a.1.length ∧ a.1.length = P.folds.val.length ∧
        ∀ i (h : i < c'.val.length), ∀ σ ∈ a.1[i]?, Check.Claims P P.folds.val[i]! 0 c'.val[i] σ ⦄ := by
  have := P.folds.property
  unfold run.Run.batch_loop
  refine index_loop _ (fun i (y : alloc.vec.Vec check.Claim × mldsa.keccak.Stream) => ∃ a : List Check.Claimed × ℕ,
    (P.folds.val.take i).foldlM (init := ([], j)) (fun a f => (Check.batch P f m t a.2).map fun b => (a.1 ++ [b.1], b.2)) = some a ∧
    Gives y.2 t a.2 ∧ y.1.val.length = a.1.length ∧ a.1.length = i ∧
      ∀ i (h : i < y.1.val.length), ∀ σ ∈ a.1[i]?, Check.Claims P P.folds.val[i]! 0 y.1.val[i] σ) _ _ _ _ (by simp)
    ⟨([], j), rfl, G, by simp [hc], rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨c, st⟩ hi e' ⟨y, I0, I1, I2, I3, I4⟩
    have hi : i.val < P.folds.val.length := by simpa using hi
    obtain ⟨z, hz, I0'⟩ := foldlM_take _ _ _ _ e i.val hi y I0
    obtain ⟨⟨σ, j'⟩, hb, rfl⟩ := Option.map_eq_some_iff.1 hz
    dsimp only at I1 I2 I3 I4
    simp only [run.Run.batch_loop.body, e', bind_tc_ok]
    step as ⟨f, hf⟩
    subst hf
    step with (O.checked W P h.plain h.check _ (List.mem_append_left _ (List.getElem_mem hi)) s m S).1 st t _ u σ j' (there _ (List.getElem_mem hi)) I1 hb
      as ⟨d, st', hd, G'⟩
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

theorem batch_spec (O : Others) (W : Words64) (h : RunOk x.plan) (R : Runs r x) {x' : Party}
    (e : (if x.Prepares ∧ x.done = x.plan.weighed.val then x.weighRows else pure x) = .ok x') : run.Run.batch r ⦃ r' => Runs r' x' ⦄ := by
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
  rw [if_pos c, Party.weighRows] at e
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
    step with batch_loop_spec O W h R.store r.claims (List.length_eq_zero_iff.1 (by rw [R.claims.1, n1]; rfl)) r.without st _ _ rel n2 g
      as ⟨cl, st', G, l1, l2, hc⟩
    refine ⟨⟨rfl, R.fixed.2⟩, R.view, R.store, R.link, ⟨l1, l2.le, fun i hi σ hσ => ?_⟩, .some G, R.waiting, R.tables, R.panels,
      R.bounds, R.unused, R.seals⟩
    rw [holding h.plain (by dsimp only at hi; omega)]
    simpa [c.2] using hc i hi σ hσ

/-- The facts on levels and Open that hold in all check rings. -/
theorem folds_facts {P : Plan} (h : RunOk P) {f : Folds} (hf : f ∈ P.folds.val) : f.levels.val.length = f.blocks.val.length ∧
    (∀ l < f.blocks.val.length, let p := (nats f.levels.val)[l]!
      p < P.steps.val.length ∧ (step P p).ring = f.ring ∧ (step P p).count.val = 2 * Check.blocks f l - 2) ∧
    ∀ a ∈ f.last, f.blocks.val ≠ [] ∧ a.2.val < P.steps.val.length ∧ (step P a.2.val).ring = f.ring ∧ (step P a.2.val).count.val = 1 ∧
      P.weighed.val + f.blocks.val.length < (step P a.2.val).round.val := by
  have c := h.check.2 f (List.mem_append_left _ hf)
  have gen {R : Type} [CommRing R] (C : Check.Checks R) (c : Check.FoldsOk C P f) (e : f.ring = C.whole) : f.levels.val.length = f.blocks.val.length ∧
      (∀ l < f.blocks.val.length, let p := (nats f.levels.val)[l]!
        p < P.steps.val.length ∧ (step P p).ring = f.ring ∧ (step P p).count.val = 2 * Check.blocks f l - 2) ∧
      ∀ a ∈ f.last, f.blocks.val ≠ [] ∧ a.2.val < P.steps.val.length ∧ (step P a.2.val).ring = f.ring ∧ (step P a.2.val).count.val = 1 ∧
        P.weighed.val + f.blocks.val.length < (step P a.2.val).round.val := by
    refine ⟨c.levels.1, fun l hl => ?_, fun a ha => ?_⟩
    · obtain ⟨⟨a, -, b, d, -⟩, -⟩ := c.levels.2.2 l hl
      exact ⟨a, b.trans e.symm, d⟩
    · have := c.last
      rw [ha] at this
      obtain ⟨a, -, ⟨b, -, d, g, -⟩, k⟩ := this
      exact ⟨a, b, d.trans e.symm, g, c.levels.2.1 h.batch ▸ k⟩
  rcases h.plain.rings_whole (x := f.ring) (List.mem_map_of_mem hf) with e | e | ⟨n, e, -, n2⟩ | e | e | e <;> rw [e] at c
  · exact gen _ c e
  · exact gen _ c e
  · have w : (Check.Wide.checkL n.val).whole = f.ring := by
      have : zRing n.val = .Z n := zRing_self n (by omega)
      rw [e]; exact congrArg program.Ring.L (program.Ring.Z.inj this)
    refine ⟨c.levels.1, fun l hl => ?_, fun a ha => ?_⟩
    · obtain ⟨⟨a, -, b, d, -⟩, -⟩ := c.levels.2.2 l hl
      exact ⟨a, b.trans w, d⟩
    · obtain ⟨-, ⟨b, -, d, g, -⟩, k⟩ := c.last a ha
      have := c.ring.last
      rw [ha] at this
      exact ⟨this.1, b, d.trans w, g, k⟩
  · exact gen _ c.1 e
  · exact gen _ c e
  · exact gen _ c.1 e

/-- The state with other handed vectors. -/
abbrev withHanded (x : Party) (v : ℕ → Vec) : Party := { x with mem.handed := v }

theorem hand_spec (O : Others) (W : Words64) (h : RunOk x.plan) {v} (R : Runs r (withHanded x v)) (i : Usize) (hi : i.val < x.claims.length)
    (le : x.plan.weighed.val ≤ x.done) (there : ∀ f ∈ x.plan.folds.val, Check.GroupsThere x.plan f x.mem (x.done - x.plan.weighed.val)) :
    (do let r1 ← run.Run.hand_level r i; run.Run.hand_left r1 i) ⦃ r' =>
      Runs r' (withHanded x (x.handIn v (x.plan.folds.val[i.val]!, x.claims[i.val]))) ⦄ := by
  have um := umax W
  have := cap_eq
  have m32 := me_lt32 (x := withHanded x v) h.plain R
  have lf : i.val < x.plan.folds.val.length := hi.trans_le R.claims.2.1
  have mem := List.getElem_mem lf
  obtain ⟨f1, f2, f3⟩ := folds_facts h mem
  rw [getElem!_pos x.plan.folds.val _ lf]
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
    exact ⟨lc, by rwa [getElem!_pos x.plan.folds.val _ lf, Holding, if_pos (h.plain.whole.2.2.1 _ mem).1] at this⟩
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
    step with ((O.checked W _ h.plain h.check _ (List.mem_append_left _ mem) _ _ R.store).2.1 lv _ _ (f1 ▸ el ▸ c) cl (el ▸ there _ mem)).1 as ⟨val, c1, hc1, hval⟩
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
    step with ((O.checked W _ h.plain h.check _ (List.mem_append_left _ mem) _ _ R1.store).2.2 _ _ cl).1 g0 as ⟨val, hval⟩
    have lh := R1.store.handed.1
    step as ⟨_, back1, _, hback1⟩
    rw [if_pos ⟨c, d⟩, hback1]
    have S := R1.store.set_handed (p := p.val) (d := val) (v := Check.left x.plan x.mem x.claims[i.val]) (by rw [g2, g3]; exact hval)
      (a := r1.store.handed.set p val) (by simp)
    exact ⟨⟨rfl, R1.fixed.2⟩, R1.view, S, R1.link, R1.claims, R1.coins, R1.waiting, R1.tables, R1.panels, R1.bounds, R1.unused, R1.seals⟩

end Refine.SeedEngine.Batch.Proof
