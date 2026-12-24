import Refine.SeedEngine.Proof.After.Claims.Lists
/-! # A run after the message: the levels of a round, new claims and the values that are handed in -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives)
open Refine.SeedEngine.Proof
variable {X : seed_engine.Ext} {aes : Cipher} {k : keys.Keys} {r : run.Run} {x : Online}

theorem Item.ok {P : Plan} {u v} (h : Running P) (c : Item P u v) : DueOk P (v.folds P) :=
  (h.checks _ (check_mem c.2.2.1)).2.2.2.2 _ (folds_mem c.2.2.2.1)
theorem Item.serves {P : Plan} {u v} (S : Serves X aes k P) (c : Item P u v) : ChecksOn P (v.folds P) :=
  S.checks _ (check_mem c.2.2.1) _ (folds_mem c.2.2.2.1)
theorem Item.check {P : Plan} {u v} (c : Item P u v) : cell P.checks u.check ⦃ y => y = checkOf P v.check ⦄ :=
  c.1 ▸ check_at u.check (c.1 ▸ c.2.2.1)
theorem Item.ring {P : Plan} {u v} (c : Item P u v) : cell (checkOf P v.check).folds u.ring ⦃ y => y = v.folds P ⦄ := by
  have := folds_at (P := P) (c := v.check) u.ring (c.2.1 ▸ c.2.2.2.1)
  rwa [c.2.1] at this

/-- The numbers of check and ring, on which the order depends. -/
def keysOf (l : List Pending) : List (ℕ × ℕ) := l.map fun a => (a.check, a.ring)
theorem sorted_of {a b : List Pending} (e : keysOf a = keysOf b) (h : b.Pairwise fun u v => ¬ v.Before u) : a.Pairwise fun u v => ¬ v.Before u := by
  have (l : List Pending) : (l.Pairwise fun u v => ¬ v.Before u) ↔ (keysOf l).Pairwise fun u v => ¬ (v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)) := by
    rw [keysOf, List.pairwise_map]; rfl
  rwa [this, e, ← this]

theorem fold_active_spec (h : Running x.plan) (S : Serves X aes k x.plan) (R : Drives r x) (n : Usize) {st t i a} (G : Gives st t i)
    (e : x.fold n.val t i = .ok a) :
    run.after.Run.fold_active r n st ⦃ b r' st' => b = a.1 ∧ Drives r' { x with pending := a.2.1 } ∧ Gives st' t a.2.2 ⦄ := by
  have H : List.Forall₂ (Item x.plan) r.active.val x.pending := R.pending.1.2
  have e1 := R.fixed.1
  have St : Stands x.plan r.store x.mem := R.store
  unfold run.after.Run.fold_active run.after.Run.fold_active_loop
  unfold Online.fold at e
  rw [e1]
  refine spec_bind (Pₘ := fun y : Plan × alloc.vec.Vec run.after.Active × mldsa.keccak.Stream × Bool => y.1 = x.plan ∧ y.2.2.2 = a.1 ∧
    Gives y.2.2.1 t a.2.2 ∧ List.Forall₂ (Item x.plan) y.2.1.val a.2.1 ∧ keysOf a.2.1 = keysOf x.pending) ?_ ?_
  · generalize ef : (fun (a : Bool × List Pending × ℕ) (c : Pending) => _) = f at e
    refine index_loop _ (fun j (y : alloc.vec.Vec run.after.Active × mldsa.keccak.Stream × Bool) => ∃ z : Bool × List Pending × ℕ,
      (x.pending.take j).foldlM f (true, [], i) = .ok z ∧ y.2.2 = z.1 ∧ Gives y.2.1 t z.2.2 ∧
      List.Forall₂ (Item x.plan) y.1.val (z.2.1 ++ x.pending.drop j) ∧ keysOf z.2.1 = keysOf (x.pending.take j)) _ _ _ _ (by simp)
      ⟨_, rfl, rfl, G, H, rfl⟩ ?_ ?_
    · rintro j it it' ⟨v, s, g⟩ hj e' ⟨⟨g', l, p⟩, I0, I1, I2, I3, I4⟩
      dsimp only at I1 I2 I3 I4
      subst I1
      have hj : j.val < x.pending.length := by simpa [H.length_eq] using hj
      obtain ⟨z, hz, I0'⟩ := halts_take e hj I0
      have ll : l.length = j.val := by simpa [keysOf, hj.le] using congrArg List.length I4
      rw [List.drop_eq_getElem_cons hj] at I3
      obtain ⟨hv, c, put⟩ := forall₂_at I3
      simp only [ll] at hv c put
      have key (c' : Pending) (d : (c'.check, c'.ring) = (x.pending[j.val].check, x.pending[j.val].ring)) :
          keysOf (l ++ [c']) = keysOf (x.pending.take (j.val + 1)) := by
        rw [List.take_succ_eq_append_getElem hj, keysOf, keysOf, List.map_append, List.map_append, List.map_singleton, List.map_singleton, d]
        exact congrArg (· ++ _) I4
      generalize x.pending[j.val] = w at *
      simp only [run.after.Run.fold_active_loop.body, e', bind_tc_ok]
      step as ⟨u, back, hu, hback⟩
      rw [← hu] at c
      refine spec_bind c.check ?_
      rintro _ rfl
      refine spec_bind c.ring ?_
      rintro _ rfl
      have stay (b : Bool) (hz : z = (b, l ++ [w], p)) : ∃ z' : Bool × List Pending × ℕ,
          (x.pending.take (j.val + 1)).foldlM f (true, [], i) = .ok z' ∧ b = z'.1 ∧ Gives s t z'.2.2 ∧
          List.Forall₂ (Item x.plan) (back u).val (z'.2.1 ++ x.pending.drop (j.val + 1)) ∧ keysOf z'.2.1 = keysOf (x.pending.take (j.val + 1)) :=
        ⟨z, I0', by rw [hz], by rw [hz]; exact I2, by rw [hz, hback]; simpa using put u w c, by rw [hz]; exact key w rfl⟩
      subst ef
      dsimp only at hz
      cases g
      · exact (spec_ok _).2 ⟨_, rfl, stay false (halts_pure.1 hz).symm⟩
      rw [if_pos rfl] at hz ⊢
      obtain ⟨w1, hz⟩ := need_bind.1 hz
      step as ⟨i1, hi1⟩
      have ok' := c.ok h
      split
      · rename_i d
        have d : n.val - (w.folds x.plan).weighed.val ≤ (w.folds x.plan).levels.val.length := by simpa [hi1] using d
        rw [if_pos d] at hz
        obtain ⟨⟨w2, w3, w4⟩, hz⟩ := need_bind.1 hz
        obtain ⟨⟨o, q⟩, hb, hz⟩ := draws_bind.1 hz
        have hz := halts_pure.1 hz
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        have e4 : i4.val = w.level := by omega
        have law := ((c.serves S r.store x.mem St).2.1 i4 u.claim w.claim (by rw [← ok'.2.2.1]; omega) (e4 ▸ c.2.2.2.2) (e4 ▸ w3)).2
          s t p o q (e4 ▸ w4) I2 (e4 ▸ hb)
        step with law as ⟨b, c1, s1, G1, hc⟩
        refine ⟨_, rfl, z, I0', ?_⟩
        subst hz
        rcases o with _ | σ
        · obtain ⟨rfl, rfl⟩ := hc
          exact ⟨rfl, G1, by rw [hback]; simpa using put u w c, key w rfl⟩
        · obtain ⟨rfl, hc⟩ := hc
          refine ⟨rfl, G1, ?_, key _ rfl⟩
          rw [hback]
          simpa using put { u with claim := c1 } { w with level := w.level + 1, claim := σ } ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, e4 ▸ hc⟩
      · rename_i d
        have d : ¬ n.val - (w.folds x.plan).weighed.val ≤ (w.folds x.plan).levels.val.length := by simpa [hi1] using d
        rw [if_neg d] at hz
        exact (spec_ok _).2 ⟨_, rfl, stay true (halts_pure.1 hz).symm⟩
    · rintro it it' ⟨v, s, g⟩ e' ⟨z, I0, I1, I2, I3, I4⟩
      simp only [run.after.Run.fold_active_loop.body, e', bind_tc_ok]
      simp only [alloc.vec.Vec.len_val, H.length_eq, List.take_length, List.drop_length, List.append_nil] at I0 I3 I4
      rw [e] at I0
      cases I0
      exact (spec_ok _).2 ⟨_, rfl, rfl, I1, I2, I3, I4⟩
  · rintro ⟨p, v, s, g⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    subst h1
    have len : a.2.1.length = x.pending.length := by simpa [keysOf] using congrArg List.length h5
    exact (spec_ok _).2 ⟨h2, ⟨⟨rfl, R.fixed.2⟩, R.view, R.store, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names,
      ⟨⟨sorted_of h5 R.pending.1.1, h4⟩, len ▸ R.pending.2⟩, R.seals⟩, h3⟩

theorem begin_ring_spec (W : Words64) (S : Serves X aes k x.plan) (R : Drives r x) (c i : Usize) (hc : c.val < x.plan.checks.val.length)
    (hi : i.val < (checkOf x.plan c.val).folds.val.length) {x'} (e : x.weigh c.val i.val = .ok x') :
    run.after.Run.begin_ring r c i ⦃ r' => Drives r' x' ∧ x'.plan = x.plan ⦄ := by
  have M := umax W
  have C := R.coins
  have e1 := R.fixed.1
  unfold run.after.Run.begin_ring
  unfold Online.weigh at e
  refine spec_bind (e1 ▸ check_at c hc) ?_
  rintro _ rfl
  refine spec_bind (e1 ▸ folds_at i hi) ?_
  rintro _ rfl
  generalize e2 : r.coins = a, e3 : x.coins = b at C e
  cases C with
  | none => cases halts_pure.1 e; exact (spec_ok _).2 ⟨R, rfl⟩
  | @some st t G =>
    dsimp only at e ⊢
    have d : (foldsAt r.plan c.val i.val).weighed = r.done ↔ (foldsAt x.plan c.val i.val).weighed.val = x.done := by
      rw [← R.view.2.2.1, e1]; exact ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩
    split
    · rename_i y
      rw [if_pos (d.1 y)] at e
      obtain ⟨⟨w1, w2⟩, e⟩ := need_bind.1 e
      obtain ⟨⟨σ, j⟩, hb, e⟩ := draws_bind.1 e
      cases halts_pure.1 e
      rw [e1]
      step with (S.checks _ (check_mem hc) _ (folds_mem hi) r.store x.mem R.store).1 st t.1 t.2 r.without σ j w1 G hb as ⟨c1, s1, h1, G1⟩
      have len := R.pending.1.2.length_eq
      rw [cap_eq] at w2
      step with enter_spec (n := ⟨c, i, c1⟩) (a := ⟨c.val, i.val, 0, σ⟩) R.pending.1 (by omega) ⟨rfl, rfl, hc, hi, h1⟩ as ⟨v, hv⟩
      refine ⟨⟨rfl, R.fixed.2⟩, R.view, R.store, .some G1, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names, ⟨hv, ?_⟩, R.seals⟩
      have := List.length_eq_length_filter_add (l := x.pending) fun u => decide (u.Before ⟨c.val, i.val, 0, σ⟩)
      simp only [List.length_append, List.length_cons, cap_eq, decide_not]
      omega
    · rename_i y
      rw [if_neg fun z => y (d.2 z)] at e
      cases halts_pure.1 e
      exact (spec_ok _).2 ⟨R, rfl⟩

theorem begin_check_spec (W : Words64) (S : Serves X aes k x.plan) (R : Drives r x) (c : Usize) (hc : c.val < x.plan.checks.val.length) {x'}
    (e : (List.range (checkOf x.plan c.val).folds.val.length).foldlM (fun (z : Online) i => z.weigh c.val i) x = .ok x') :
    run.after.Run.begin_check r c ⦃ r' => Drives r' x' ∧ x'.plan = x.plan ⦄ := by
  unfold run.after.Run.begin_check run.after.Run.begin_check_loop
  refine spec_bind (R.fixed.1 ▸ check_at c hc) ?_
  rintro _ rfl
  refine run_loop _ (fun r i => run.after.Run.begin_ring r c i) (fun _ _ => rfl) _ _ (fun r y => Drives r y ∧ y.plan = x.plan) _
    (by simp [R.fixed.1]) ?_ ⟨R, rfl⟩ e
  rintro r y i hi y' ⟨R', ey⟩ e'
  rw [List.getElem_range] at e'
  exact spec_mono (begin_ring_spec W (ey ▸ S) R' c i (ey ▸ hc) (by simpa [ey] using hi) e') fun r' h => ⟨h.1, h.2.trans ey⟩

theorem with_handed {m : Mem} (R : Drives r { x with mem := m }) {p d v} {a : alloc.vec.Vec store.Data} {ring count}
    (hp : HasRoom x.plan p ring count) (hd : IsVec (deg x.plan) 1 ring count d v) (e : a.val = r.store.handed.val.set p d)
    {l : alloc.vec.Vec run.after.Active} (el : l.val = r.active.val) :
    Drives { r with store := { r.store with handed := a }, active := l } { x with mem := { m with handed := update m.handed p v } } :=
  ⟨R.fixed, R.view, R.store.set_handed (by rw [show _ = ring from hp.2.1, show _ = count from hp.2.2]; exact hd) e, R.coins, R.waiting, R.tables,
    R.panels, R.bounds, R.unused, R.names, el ▸ R.pending, R.seals⟩

theorem item_at (R : Drives r x) (i : Usize) (hi : i.val < x.pending.length) :
    ∃ h : i.val < r.active.val.length, Item x.plan r.active.val[i.val] x.pending[i.val] :=
  ⟨R.pending.1.2.length_eq ▸ hi, R.pending.1.2.get _ hi⟩

theorem level_active_spec (h : Running x.plan) (S : Serves X aes k x.plan) {m m' : Mem} (R : Drives r { x with mem := m }) (i : Usize)
    (hi : i.val < x.pending.length) (f : Folds) (ef : f = x.pending[i.val].folds x.plan) (w : f.weighed.val ≤ x.done)
    (e : (if x.done - f.weighed.val < f.levels.val.length then do
        need (x.pending[i.val].level = x.done - f.weighed.val ∧ Check.GroupsThere x.plan f m (x.done - f.weighed.val))
        pure { m with
          handed := update m.handed (nats f.levels.val)[x.done - f.weighed.val]! (Check.values x.plan f m (x.done - f.weighed.val) x.pending[i.val].claim) }
      else pure m : Halts Mem) = .ok m') :
    run.after.Run.level_active r i ⦃ r' => Drives r' { x with mem := m' } ⦄ := by
  obtain ⟨hv, c⟩ := item_at R i hi
  have e1 : r.plan = x.plan := R.fixed.1
  have e2 : r.done.val = x.done := R.view.2.2.1
  have ok' := c.ok h
  unfold run.after.Run.level_active
  step as ⟨u, back, hu, hback⟩
  rw [← hu] at c
  have same : (back u).val = r.active.val := by rw [hback, hu]; simp
  refine spec_bind (e1 ▸ c.check) ?_
  rintro _ rfl
  refine spec_bind (e1 ▸ c.ring) ?_
  rintro _ rfl
  dsimp only at c ok'
  rw [e1, ← ef]
  rw [← ef] at ok'
  step as ⟨l, hl⟩
  rw [e2] at hl
  rw [← hl] at e
  split
  · rename_i d
    have d : l.val < f.levels.val.length := by simpa using d
    rw [if_pos d] at e
    obtain ⟨⟨w1, w2⟩, e⟩ := need_bind.1 e
    cases halts_pure.1 e
    have law := ((ef ▸ c.serves S) r.store m R.store).2.1 l u.claim _ (ok'.2.2.1 ▸ d) (by rw [← w1, ef]; exact c.2.2.2.2) w2
    step with law.1 as ⟨v, c1, hc, hv⟩
    subst hc
    step as ⟨p, hp⟩
    have room := ok'.2.2.2.1 l.val (ok'.2.2.1 ▸ d)
    have ep : (nats f.levels.val)[l.val]! = p.val := by simp [nats, d, hp]
    rw [ep] at room ⊢
    have := R.store.handed.1
    have := room.1
    step as ⟨_, back1, _, e⟩
    have := with_handed R room hv (a := back1 v) (by rw [e]; exact alloc.vec.Vec.set_val_eq ..) same
    rwa [e1] at this
  · rename_i d
    have d : ¬ l.val < f.levels.val.length := by simpa using d
    rw [if_neg d] at e
    cases halts_pure.1 e
    exact (spec_ok _).2 ⟨⟨rfl, R.fixed.2⟩, R.view, R.store, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names,
      same ▸ R.pending, R.seals⟩

theorem left_active_spec (W : Words64) (h : Running x.plan) (S : Serves X aes k x.plan) {m m' : Mem} (R : Drives r { x with mem := m })
    (i : Usize) (hi : i.val < x.pending.length) (f : Folds) (ef : f = x.pending[i.val].folds x.plan)
    (e : (f.last.elim (pure m) fun a => if (step x.plan a.2.val).round.val = x.done + 1 then do
        need (x.pending[i.val].level = f.blocks.val.length)
        pure { m with handed := update m.handed a.2.val (Check.left x.plan m x.pending[i.val].claim) }
      else pure m : Halts Mem) = .ok m') :
    run.after.Run.left_active r i ⦃ r' => Drives r' { x with mem := m' } ⦄ := by
  have M := umax W
  obtain ⟨hv, c⟩ := item_at R i hi
  have e1 : r.plan = x.plan := R.fixed.1
  have e2 : r.done.val = x.done := R.view.2.2.1
  have ok' := c.ok h
  have b1 : x.done ≤ rounds x.plan := R.bounds.2
  have b2 := h.lengths.2.2.1
  rw [cap_eq] at b2
  unfold run.after.Run.left_active
  step as ⟨u, hu⟩
  rw [← hu] at c
  refine spec_bind (e1 ▸ c.check) ?_
  rintro _ rfl
  refine spec_bind (e1 ▸ c.ring) ?_
  rintro _ rfl
  dsimp only at c ok'
  rw [e1, ← ef]
  rw [← ef] at ok'
  rcases el : f.last with _ | ⟨a, p⟩
  · rw [el] at e
    cases halts_pure.1 e
    exact (spec_ok _).2 R
  rw [el] at e
  obtain ⟨ne, room⟩ := ok'.2.2.2.2.1 _ el
  dsimp only [Option.elim] at e room ⊢
  step with round_spec x.plan p room.1 as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have d : i1 = i2 ↔ (step x.plan p.val).round.val = x.done + 1 := by
    rw [← h1, ← e2, ← h2]; exact ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩
  split
  · rename_i y
    rw [if_pos (d.1 y)] at e
    obtain ⟨w1, e⟩ := need_bind.1 e
    cases halts_pure.1 e
    have law := ((ef ▸ c.serves S) r.store m R.store).2.2 u.claim _ (by rw [← w1, ef]; exact c.2.2.2.2)
    step with law.1 ne as ⟨v, hv⟩
    have := R.store.handed.1
    have := room.1
    step as ⟨_, back1, _, e⟩
    have := with_handed R room hv (a := back1 v) (by rw [e]; exact alloc.vec.Vec.set_val_eq ..) rfl
    rwa [e1] at this
  · rename_i y
    rw [if_neg fun z => y (d.2 z)] at e
    cases halts_pure.1 e
    exact (spec_ok _).2 R

theorem prepare_active_spec (W : Words64) (h : Running x.plan) (S : Serves X aes k x.plan) (R : Drives r x) {x'} (e : x.prepare = .ok x') :
    run.after.Run.prepare_active r ⦃ r' => Drives r' x' ⦄ := by
  unfold Online.prepare at e
  obtain ⟨y, e1, e⟩ := halts_bind.1 e
  obtain ⟨m, e2, e⟩ := halts_bind.1 e
  cases halts_pure.1 e
  unfold run.after.Run.prepare_active run.after.Run.prepare_active_loop0 run.after.Run.prepare_active_loop1
  refine spec_bind (run_loop _ run.after.Run.begin_check (fun _ _ => rfl) _ _ (fun r z => Drives r z ∧ z.plan = x.plan) _
    (by simp [R.fixed.1]) ?_ ⟨R, rfl⟩ e1) fun r1 ⟨R1, ey⟩ => ?_
  · rintro r z i hi z' ⟨R', ez⟩ e'
    rw [List.getElem_range, ← ez] at e'
    exact spec_mono (begin_check_spec W (ez ▸ S) R' i (by simpa [ez] using hi) e') fun r' h => ⟨h.1, h.2.trans ez⟩
  · rw [← ey] at h S
    refine run_loop _ (fun r i => run.after.Run.level_active r i >>= fun u => run.after.Run.left_active u i) (fun it r => ?_) _ _
      (fun r m => Drives r { y with mem := m }) _ (by simpa using R1.pending.1.2.length_eq) ?_ R1 e2
    · simp only [run.after.Run.prepare_active_loop1.body, bind_assoc_eq]; rfl
    · intro r m i hi m' R' e'
      unfold Online.handIn at e'
      obtain ⟨w, e'⟩ := need_bind.1 e'
      dsimp only at e'
      split at e'
      · rename_i d
        obtain ⟨w1, e'⟩ := need_bind.1 e'
        exact spec_bind (level_active_spec h S R' i hi _ rfl w ((if_pos d).trans (need_bind.2 ⟨w1, rfl⟩))) fun r2 R2 =>
          left_active_spec W h S R2 i hi _ rfl e'
      · rename_i d
        exact spec_bind (level_active_spec h S R' i hi _ rfl w ((if_neg d).trans rfl)) fun r2 R2 => left_active_spec W h S R2 i hi _ rfl e'

/-- A batch has no check of a run. -/
theorem prepare_active_plain (hc : r.plan.checks.val = []) (ha : r.active.val = []) : run.after.Run.prepare_active r = ok r := by
  have key : run.after.Run.prepare_active r ⦃ r' => r' = r ⦄ := by
    unfold run.after.Run.prepare_active run.after.Run.prepare_active_loop0 run.after.Run.prepare_active_loop1
    refine spec_bind (run_loop _ run.after.Run.begin_check (fun _ _ => rfl) ([] : List Unit) (fun (y : Unit) _ => pure y) (fun u _ => u = r) _
      (by simp [hc]) (by simp) (y := ()) (y' := ()) rfl rfl) fun u hu => ?_
    rw [show u = r from hu]
    refine run_loop _ (fun r i => run.after.Run.level_active r i >>= fun u => run.after.Run.left_active u i) (fun it r => ?_) ([] : List Unit)
      (fun (y : Unit) _ => pure y) (fun u _ => u = r) _ (by simp [ha]) (by simp) (y := ()) (y' := ()) rfl rfl
    simp only [run.after.Run.prepare_active_loop1.body, bind_assoc_eq]; rfl
  obtain ⟨_, e, rfl⟩ := spec_imp_exists key
  exact e

end Refine.SeedEngine.Batch.Proof.After
