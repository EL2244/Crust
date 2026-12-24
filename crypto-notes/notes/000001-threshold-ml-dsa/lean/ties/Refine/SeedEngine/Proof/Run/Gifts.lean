import Refine.SeedEngine.Proof.Run.Base
import Refine.SeedEngine.Proof.Parts
import Refine.SeedEngine.Proof.Gr
import Refine.SeedEngine.Proof.Plan.Reduced
/-! # The calls that give values -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Party}
/-- What the caller's calls read. Q holds after each change of the store. -/
structure Staged (Q : run.Run → Party → Prop) (r : run.Run) (x : Party) : Prop extends Core r x where
  stage : r.stage = x.stage
  put : ∀ {s m}, Stands x.plan s m → Q { r with store := s } { x with mem := m }
theorem _root_.Refine.SeedEngine.Batch.Runs.staged (R : Runs r x) : Staged Runs r x := ⟨R.core, R.view.2.1, fun S =>
  ⟨R.fixed, R.view, S, R.link, R.claims, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.seals⟩⟩
namespace Gifts
variable {Q : run.Run → Party → Prop}
section
theorem node_in (R : Staged Q r x) (i : Usize) (h : i.val < x.plan.nodes.val.length) : cell r.plan.nodes i ⦃ n => n = node x.plan i.val ⦄ := by
  rw [R.fixed.1]; exact node_at i h
theorem shown_in (R : Staged Q r x) (i : Usize) (h : i.val < x.plan.publics.val.length) : cell r.plan.publics i ⦃ n => n = shown x.plan i.val ⦄ := by
  rw [R.fixed.1]; exact shown_at i h
theorem put_point (R : Staged Q r x) (i : Usize) (h : i.val < x.plan.nodes.val.length) {d v}
    (hd : IsVec (deg x.plan) (deg x.plan) (node x.plan i.val).ring (node x.plan i.val).count.val d v)
    (hh : ∀ k l, v = .two k l → k = heldBits x.plan i.val := by nofun) : (do
      let (_, back) ← r.store.points.index_mut_usize i
      ok { r with store := { r.store with points := back d } } : Result run.Run) ⦃ r' => Q r' (x.give i.val v) ⦄ := by
  have := R.store.points.1
  step as ⟨_, back, _, e⟩
  exact R.put (R.store.set_point hd (by rw [e]; exact alloc.vec.Vec.set_val_eq ..) hh)
theorem put_value (R : Staged Q r x) (i : Usize) (h : i.val < x.plan.nodes.val.length) {d v}
    (hd : IsVec (deg x.plan) 1 (node x.plan i.val).ring (node x.plan i.val).count.val d v) : (do
      let (_, back) ← r.store.values.index_mut_usize i
      ok { r with store := { r.store with values := back d } } : Result run.Run) ⦃ r' => Q r' (x.enter i.val v) ⦄ := by
  have := R.store.values.1
  step as ⟨_, back, _, e⟩
  exact R.put (R.store.set_value hd (by rw [e]; exact alloc.vec.Vec.set_val_eq ..))
theorem put_public (R : Staged Q r x) (i : Usize) (h : i.val < x.plan.publics.val.length) {d v}
    (hd : IsPublic (deg x.plan) (shown x.plan i.val) d v) : (do
      let (_, back) ← r.store.publics.index_mut_usize i
      ok { r with store := { r.store with publics := back d } } : Result run.Run) ⦃ r' => Q r' (x.show i.val v) ⦄ := by
  have := R.store.publics.1
  step as ⟨_, back, _, e⟩
  exact R.put (R.store.set_public hd (by rw [e]; exact alloc.vec.Vec.set_val_eq ..))
theorem put_handed (R : Staged Q r x) (i : Usize) (h : i.val < x.plan.steps.val.length) {d v}
    (hd : IsVec (deg x.plan) 1 (step x.plan i.val).ring (step x.plan i.val).count.val d v) : (do
      let (_, back) ← r.store.handed.index_mut_usize i
      ok { r with store := { r.store with handed := back d } } : Result run.Run) ⦃ r' => Q r' (x.hand i.val v) ⦄ := by
  have := R.store.handed.1
  step as ⟨_, back, _, e⟩
  exact R.put (R.store.set_handed hd (by rw [e]; exact alloc.vec.Vec.set_val_eq ..))
end
theorem until_spec (R : Staged Q r x) (n : Usize) (g : x.Until n.val) : run.Run.open_until r n ⦃ b => b = true ⦄ := by
  have := R.view.2.1
  have e : r.done ≤ n := by have := g.2; scalar_tac
  unfold run.Run.open_until
  simp only [stageEq_eq, bind_tc_ok, R.stage]
  rcases g.1 with c | c <;> simp [c, e]
theorem given_spec (R : Staged Q r x) (i : Usize) {ring c} (g : x.MayGive i.val ring c) : run.Run.impl.given r i ring ⦃ b => b = true ⦄ := by
  obtain ⟨⟨h1, h2, -⟩, h3, h4⟩ := g
  unfold run.Run.impl.given
  rw [R.fixed.1]
  step with node_at i h1 as ⟨n, hn⟩
  simp only [hn, ringEq_eq, h2, h3, bind_tc_ok, decide_true, if_true]
  exact until_spec R _ h4
theorem entered_spec (h : Framed x.plan) (R : Staged Q r x) (i : Usize) {ring c} (g : x.MayEnter i.val ring c) :
    run.Run.entered r i ring ⦃ b => b = true ⦄ := by
  obtain ⟨⟨h1, h2, -⟩, h3, h4⟩ := g
  have := R.toCore.me_lt32 h
  unfold run.Run.entered
  rw [R.fixed.1]
  step with node_at i h1 as ⟨n, hn⟩
  subst hn
  apply spec_bind (Pₘ := fun b => b = true)
  · split at h4 <;> rename_i e <;> first | exact h4.elim | simp only [e]
    iterate 2 exact until_spec R _ h4
    have := h4.1
    step as ⟨a, ha⟩
    exact until_spec R _ (ha ▸ h4.2)
  rintro _ rfl
  simp only [ringEq_eq, h2, bind_tc_ok, decide_true, if_true]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have c := bit_one ha hb
  rw [R.fixed.2.1, show (node x.plan i.val).known.val.testBit x.me = true from h3] at c
  rw [if_pos (UScalar.eq_of_val_eq c)]
  exact (spec_ok _).2 rfl
theorem handed_spec (h : Framed x.plan) (R : Staged Q r x) (i c : Usize) {ring} (g : x.MayHand i.val ring c.val) :
    run.Run.handed r i ring c ⦃ b => b = true ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := g
  have := (h.steps _ h1).2.2.2.1
  unfold run.Run.handed
  rw [R.fixed.1]
  step with step_at i h1 as ⟨s, hs⟩
  subst hs
  apply spec_bind (Pₘ := fun b => b = true)
  · split at h5 <;> rename_i e <;> first | exact h5.elim | simp [e]
  rintro _ rfl
  simp only [ringEq_eq, h2, bind_tc_ok, decide_true, if_true, UScalar.eq_of_val_eq h3]
  step as ⟨a, ha⟩
  exact until_spec R _ (ha ▸ h4)
theorem open_words (l : alloc.vec.Vec U64) : lift (alloc.vec.Vec.deref_mut l) ⦃ s back => s.val = l.val ∧ ∀ u, (back u).val = u.val ⦄ := by
  simp only [lift, alloc.vec.Vec.deref_mut, spec_ok]
  exact ⟨rfl, fun _ => rfl⟩

theorem give_bits_spec (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec U64) (g : x.MayGive i.val .Bit c)
    (hl : l.val.length = deg x.plan * ((c + 63) / 64)) :
    run.Run.give_bits r i l ⦃ r' => Q r' (x.give i.val (.k (lanesOf (deg x.plan) (deg x.plan) c l.val))) ⦄ := by
  have gs := given_spec R i g
  obtain ⟨⟨h1, h2, rfl⟩, -⟩ := g
  have em := R.fixed.2.2.2.2.2.1
  have := l.property
  unfold run.Run.give_bits
  step with node_in R i h1 as ⟨n, hn⟩
  subst hn
  step as ⟨a, ha⟩
  have hw : r.small.m.val * a.val = l.val.length := by rw [em, ha, hl]; rfl
  step as ⟨w, hw⟩
  step with gs as ⟨b, hb⟩
  simp only [hb, massert, if_true, bind_tc_ok]
  rw [if_pos (UScalar.eq_of_val_eq (by rw [vec_len_val]; omega)), bind_tc_ok]
  step with open_words as ⟨s, back, e1, e2⟩
  step with node_in R i h1 as ⟨n, hn⟩
  subst hn
  step with Parts.clear_fill_spec (deg x.plan) _ s _ (e1 ▸ hl) as ⟨u, hu⟩
  refine put_point R i h1 ?_
  exact ⟨h2, by rwa [e2, ← e1]⟩
theorem give_public_spec (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec U64) (hl : l.val.length = (c + 63) / 64) (g : x.MayShow i.val c) :
    run.Run.give_public r i l ⦃ r' => Q r' (x.show i.val (.k (lanesOf (deg x.plan) 1 c l.val))) ⦄ := by
  obtain ⟨⟨h1, h2, rfl, np⟩, h3, h4⟩ := g
  unfold run.Run.give_public
  step with shown_in R i h1 as ⟨n, hn⟩
  subst hn
  step with until_spec R _ h4 as ⟨b, hb⟩
  simp only [hb, massert, if_true, bind_tc_ok]
  step with shown_in R i h1 as ⟨n, hn⟩
  simp only [hn, h3, if_true, bind_tc_ok]
  step with shown_in R i h1 as ⟨n', hn'⟩
  subst hn'
  step as ⟨a, ha⟩
  rw [if_pos (UScalar.eq_of_val_eq (by rw [ha, vec_len_val, hl]; rfl)), bind_tc_ok]
  step with open_words as ⟨s, back, e1, e2⟩
  step with shown_in R i h1 as ⟨n', hn'⟩
  subst hn'
  step with Parts.clear_fill_spec (deg x.plan) 1 s _ (by rw [e1, hl, one_mul]) as ⟨u, hu⟩
  refine put_public R i h1 (IsVec.isPublic ?_ np)
  exact ⟨h2, by rwa [e2, ← e1]⟩
theorem enter_bits_spec (h : Framed x.plan) (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec U64) (hl : l.val.length = (c + 63) / 64)
    (g : x.MayEnter i.val .Bit c) : run.Run.enter_bits r i l ⦃ r' => Q r' (x.enter i.val (.k (lanesOf (deg x.plan) 1 c l.val))) ⦄ := by
  unfold run.Run.enter_bits
  step with entered_spec h R i g as ⟨b, hb⟩
  obtain ⟨⟨h1, h2, rfl⟩, -⟩ := g
  simp only [hb, massert, if_true, bind_tc_ok]
  step with node_in R i h1 as ⟨n, hn⟩
  subst hn
  step as ⟨a, ha⟩
  rw [if_pos (UScalar.eq_of_val_eq (by rw [ha, vec_len_val, hl]; rfl)), bind_tc_ok]
  step with open_words as ⟨s, back, e1, e2⟩
  step with node_in R i h1 as ⟨n, hn⟩
  subst hn
  step with Parts.clear_fill_spec (deg x.plan) 1 s _ (by rw [e1, hl, one_mul]) as ⟨u, hu⟩
  refine put_value R i h1 ?_
  exact ⟨h2, by rwa [e2, ← e1]⟩
theorem enter_residues_spec (h : Framed x.plan) (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec U32) (hl : l.val.length = c) (hr : Red l.val)
    (g : x.MayEnter i.val .Residue c) : run.Run.enter_residues r i l ⦃ r' => Q r' (x.enter i.val (.q (l.val.map res))) ⦄ := by
  unfold run.Run.enter_residues
  step with entered_spec h R i g as ⟨b, hb⟩
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := g
  simp only [hb, massert, if_true, bind_tc_ok]
  step with node_in R i h1 as ⟨n, hn⟩
  rw [if_pos (by simp [UScalar.eq_equiv, hn, hl, h3]), bind_tc_ok]
  simp only [Range.reduced_ok (show InRange .Residue (.Residues l) by simpa [InRange] using hr), bind_tc_ok]
  refine put_value R i h1 ?_
  rw [h2, h3]
  exact ⟨rfl, hl, hr, rfl⟩
theorem give_residues_spec (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec U32) (hl : l.val.length = c) (hr : Red l.val) (g : x.MayGive i.val .Residue c) :
    run.Run.give_residues r i l ⦃ r' => Q r' (x.give i.val (.q (l.val.map res))) ⦄ := by
  unfold run.Run.give_residues
  step with given_spec R i g as ⟨b, hb⟩
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := g
  simp only [hb, massert, if_true, bind_tc_ok]
  step with node_in R i h1 as ⟨n, hn⟩
  rw [if_pos (by simp [UScalar.eq_equiv, hn, hl, h3]), bind_tc_ok]
  step with node_in R i h1 as ⟨n', hn'⟩
  simp only [hn', h2, Range.reduced_ok (show InRange .Residue (.Residues l) by simpa [InRange] using hr), bind_tc_ok]
  refine put_point R i h1 ?_
  rw [h2, h3]
  exact ⟨rfl, hl, hr, rfl⟩
theorem give_primes_spec (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec U64) (g : x.MayGive i.val .P c) (hl : l.val.length = c)
    (hr : RedP l.val) : run.Run.give_primes r i l ⦃ r' => Q r' (x.give i.val (.big (l.val.map resP))) ⦄ := by
  unfold run.Run.give_primes
  step with given_spec R i g as ⟨b, hb⟩
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := g
  simp only [hb, massert, if_true, bind_tc_ok]
  step with node_in R i h1 as ⟨n, hn⟩
  rw [if_pos (by simp [UScalar.eq_equiv, hn, hl, h3]), bind_tc_ok]
  simp only [Range.reduced_ok (show InRange .P (.Wide l) by simpa [InRange] using hr), bind_tc_ok]
  refine put_point R i h1 ?_
  rw [h2, h3]
  exact ⟨rfl, hl, hr, rfl⟩
theorem give_large_spec (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec U64) (g : x.MayGive i.val .Large c) (hl : l.val.length = c)
    (hr : Large.RedP l.val) : run.Run.give_large r i l ⦃ r' => Q r' (x.give i.val (.large (l.val.map Large.resP))) ⦄ := by
  unfold run.Run.give_large
  step with given_spec R i g as ⟨b, hb⟩
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := g
  simp only [hb, massert, if_true, bind_tc_ok]
  step with node_in R i h1 as ⟨n, hn⟩
  rw [if_pos (by simp [UScalar.eq_equiv, hn, hl, h3]), bind_tc_ok]
  simp only [Range.reduced_ok (show InRange .Large (.Wide l) by simpa [InRange] using hr), bind_tc_ok]
  refine put_point R i h1 ?_
  rw [h2, h3]
  exact ⟨rfl, hl, hr, rfl⟩
theorem give_wide_spec (h : Framed x.plan) (cb : checkBits x.plan ≤ 41) (one : ∀ k, .L k ∈ checkRings x.plan → checkBits x.plan = k.val)
    (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec U64) (n : Usize) (g : x.MayGive i.val (.Z n) c)
    (hl : l.val.length = deg x.plan * c) : run.Run.give_wide r i l ⦃ r' => Q r' (x.give i.val
      (.two (held x.plan n.val) (pointsZ (deg x.plan) (held x.plan n.val) (deg x.plan) c l.val))) ⦄ := by
  have gs := given_spec R i g
  obtain ⟨⟨h1, h2, rfl⟩, h3, -⟩ := g
  obtain ⟨n1, n2⟩ := RingOk.bits (.inl (h2 ▸ (h.nodes _ h1).1))
  have em := R.fixed.2.2.2.2.2.1
  have big : l.val.length ≤ Usize.max := l.property
  have d := h.deg_bounds
  have hb : n.val ≤ held x.plan n.val ∧ held x.plan n.val ≤ 41 := by unfold held; split <;> omega
  unfold run.Run.give_wide
  step with node_in R i h1 as ⟨a, ha⟩
  subst ha
  simp only [h2]
  refine spec_bind gs fun b e => ?_
  simp only [e, massert, if_true, bind_tc_ok]
  refine spec_bind (Usize.mul_spec (x := r.small.m) (y := (node x.plan i.val).count) (by rw [em, ← hl]; exact big)) fun w ew => ?_
  rw [if_pos (by simp [UScalar.eq_equiv, ew, hl, em]), bind_tc_ok]
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (held_of r.plan n (R.fixed.1 ▸ one)) fun k ek => ?_
  rw [R.fixed.1] at ek
  refine spec_bind (lifts_holds.1 _ k (by omega)) fun u eu => ?_
  have eu : nats u.val = (nats l.val).map (· % 2 ^ held x.plan n.val) := ek ▸ eu
  have lu : u.val.length = l.val.length := by simpa using congrArg List.length eu
  refine put_point R i h1 (d := .Wide ⟨u⟩) ?_ ?_
  · refine ⟨⟨n, h2, n1, hb.1, hb.2, by omega⟩, lu.trans hl, fun y hy => ?_, List.map_congr_left fun j hj => along_congr _ fun e he => ?_⟩
    · have : y.val ∈ nats u.val := List.mem_map_of_mem (show y ∈ u.val from hy)
      obtain ⟨z, -, ez⟩ := List.mem_map.1 (eu ▸ this)
      exact ez ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    · have lt : e * (node x.plan i.val).count.val + j < (nats l.val).length := by
        have := Nat.mul_le_mul_right (node x.plan i.val).count.val (Nat.succ_le_of_lt he)
        have := List.mem_range.1 hj
        rw [nats_length, hl]; rw [Nat.succ_mul] at *; omega
      show (((nats u.val)[_]! : ℕ) : Lam _) = _
      rw [eu, getElem!_pos (List.map _ _) _ (by simpa using lt), List.getElem_map, cast_mod_pow (two_pow_L le_rfl), getElem!_pos (nats l.val) _ lt]
  · rintro _ _ ⟨⟩
    rw [heldBits, h2]
    exact (if_neg fun ⟨_, _, e, _⟩ => by rw [h3] at e; cases e).symm
theorem give_shorts_spec (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec U32) (hl : l.val.length = c) (g : x.MayGive i.val .Short c)
    (hr : RedS l.val) : run.Run.give_residues r i l ⦃ r' => Q r' (x.give i.val (.ten (l.val.map resS))) ⦄ := by
  have gs := given_spec R i g
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := g
  have no : run.Run.impl.given r i .Residue ⦃ b => b = false ⦄ := by
    unfold run.Run.impl.given
    step with node_in R i h1 as ⟨n, hn⟩
    simp [hn, ringEq_eq, h2]
  unfold run.Run.give_residues
  step with no as ⟨b, hb⟩
  simp only [hb, Bool.false_eq_true, if_false, bind_assoc_eq]
  step with gs as ⟨b, hb⟩
  simp only [hb, massert, if_true, bind_tc_ok]
  step with node_in R i h1 as ⟨n, hn⟩
  rw [if_pos (by simp [UScalar.eq_equiv, hn, hl, h3]), bind_tc_ok]
  step with node_in R i h1 as ⟨n', hn'⟩
  simp only [hn', h2, Range.reduced_ok (show InRange .Short (.Residues l) by simpa [InRange] using hr), bind_tc_ok]
  refine put_point R i h1 ?_
  rw [h2, h3]
  exact ⟨rfl, hl, hr, rfl⟩
theorem give_picks_spec (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec U32) (hl : l.val.length = c) (g : x.MayPick i.val c) :
    run.Run.give_picks r i l ⦃ r' => Q r' (x.show i.val (.lanes (nats l.val))) ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := g
  unfold run.Run.give_picks
  step with shown_in R i h1 as ⟨n, hn⟩
  subst hn
  step with until_spec R _ h4 as ⟨b, hb⟩
  simp only [hb, h2.1, massert, if_true, bind_tc_ok]
  rw [if_pos (by simp [UScalar.eq_equiv, hl, h3]), bind_tc_ok]
  exact put_public R i h1 (isPublic_picks h2 (hl.trans h3.symm))
theorem give_p_spec (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec fp.P) (hl : l.val.length = c) (hr : RedPs l.val)
    (g : x.MayGive i.val .P26 c) : run.Run.give_p r i l ⦃ r' => Q r' (x.give i.val (.p26 (elsP l.val))) ⦄ := by
  unfold run.Run.give_p
  step with given_spec R i g as ⟨b, hb⟩
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := g
  simp only [hb, massert, if_true, bind_tc_ok]
  step with node_in R i h1 as ⟨n, hn⟩
  rw [if_pos (by simp [UScalar.eq_equiv, hn, hl, h3]), bind_tc_ok]
  simp only [Range.reduced_ok (show InRange .P26 (.P l) by simpa [InRange] using hr), bind_tc_ok]
  refine put_point R i h1 ?_
  rw [h2, h3]
  exact ⟨rfl, hl, hr, rfl⟩
theorem give_k_spec (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec k.K) (hl : l.val.length = c) (g : x.MayGive i.val .K c) :
    run.Run.give_k r i l ⦃ r' => Q r' (x.give i.val (.k (elsK l.val))) ⦄ := by
  unfold run.Run.give_k
  step with given_spec R i g as ⟨b, hb⟩
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := g
  simp only [hb, massert, if_true, bind_tc_ok]
  step with node_in R i h1 as ⟨n, hn⟩
  rw [if_pos (by simp [UScalar.eq_equiv, hn, hl, h3]), bind_tc_ok]
  refine put_point R i h1 ?_
  rw [h2, h3]
  exact ⟨rfl, hl, rfl⟩
theorem give_f_spec (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec fq.F) (hl : l.val.length = c) (hr : RedF l.val) (g : x.MayGive i.val .F c) :
    run.Run.give_f r i l ⦃ r' => Q r' (x.give i.val (.f (elsF l.val))) ⦄ := by
  unfold run.Run.give_f
  step with given_spec R i g as ⟨b, hb⟩
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := g
  simp only [hb, massert, if_true, bind_tc_ok]
  step with node_in R i h1 as ⟨n, hn⟩
  rw [if_pos (by simp [UScalar.eq_equiv, hn, hl, h3]), bind_tc_ok]
  simp only [Range.reduced_ok (show InRange .F (.F l) by simpa [InRange] using hr), bind_tc_ok]
  refine put_point R i h1 ?_
  rw [h2, h3]
  exact ⟨rfl, hl, hr, rfl⟩
theorem hand_residues_spec (h : Framed x.plan) (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec U32) (hl : l.val.length = c) (hr : Red l.val)
    (g : x.MayHand i.val .Residue c) : run.Run.hand_residues r i l ⦃ r' => Q r' (x.hand i.val (.q (l.val.map res))) ⦄ := by
  unfold run.Run.hand_residues
  step with handed_spec h R i l.len (by simpa [hl] using g) as ⟨b, hb⟩
  obtain ⟨h1, h2, h3, -⟩ := g
  simp only [hb, massert, if_true, bind_tc_ok]
  simp only [Range.reduced_ok (show InRange .Residue (.Residues l) by simpa [InRange] using hr), bind_tc_ok]
  refine put_handed R i h1 ?_
  rw [h2, h3]
  exact ⟨rfl, hl, hr, rfl⟩
theorem hand_k_spec (h : Framed x.plan) (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec k.K) (hl : l.val.length = c)
    (g : x.MayHand i.val .K c) : run.Run.hand_k r i l ⦃ r' => Q r' (x.hand i.val (.k (elsK l.val))) ⦄ := by
  unfold run.Run.hand_k
  step with handed_spec h R i l.len (by simpa [hl] using g) as ⟨b, hb⟩
  obtain ⟨h1, h2, h3, -⟩ := g
  simp only [hb, massert, if_true, bind_tc_ok]
  refine put_handed R i h1 ?_
  rw [h2, h3]
  exact ⟨rfl, hl, rfl⟩
theorem hand_f_spec (h : Framed x.plan) (R : Staged Q r x) (i : Usize) {c} (l : alloc.vec.Vec fq.F) (hl : l.val.length = c) (hr : RedF l.val)
    (g : x.MayHand i.val .F c) : run.Run.hand_f r i l ⦃ r' => Q r' (x.hand i.val (.f (elsF l.val))) ⦄ := by
  unfold run.Run.hand_f
  step with handed_spec h R i l.len (by simpa [hl] using g) as ⟨b, hb⟩
  obtain ⟨h1, h2, h3, -⟩ := g
  simp only [hb, massert, if_true, bind_tc_ok]
  simp only [Range.reduced_ok (show InRange .F (.F l) by simpa [InRange] using hr), bind_tc_ok]
  refine put_handed R i h1 ?_
  rw [h2, h3]
  exact ⟨rfl, hl, hr, rfl⟩
theorem factors_loop (P : Plan) (i : Usize) (l : alloc.vec.Vec (alloc.vec.Vec U32)) (hi : i.val < P.factors.val.length) (hl : l.val.length = 9)
    (h : ∀ a ∈ l.val, a.val.length = (P.factors.val[i.val]!).val ∧ Red a.val) :
    run.Run.give_factors_loop0 ⟨0#usize, SUMS⟩ P i l ⦃ p => p = P ⦄ := by
  unfold run.Run.give_factors_loop0
  refine span_scan stepsSize _ (fun _ => True) _ _ _ trivial ?_ ?_
  · intro t it it' _ ht e _
    have ht : t.val < l.val.length := by simpa [hl] using ht
    obtain ⟨h1, h2⟩ := h _ (List.getElem_mem ht)
    simp only [run.Run.give_factors_loop0.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step with cell_spec _ i hi as ⟨n, hn⟩
    step as ⟨v', hv'⟩
    apply spec_bind (Pₘ := fun b => b = false)
    · unfold run.Run.give_factors_loop0_loop0
      refine index_loop _ (fun _ b => b = false) _ _ _ _ (by simp) (by simp [UScalar.eq_equiv, hv, h1, hn]) ?_ ?_
      · rintro j jt jt' _ hj e' rfl
        have hj : j.val < l.val[t.val].val.length := by simpa [hv'] using hj
        simp only [run.Run.give_factors_loop0_loop0.body, e', bind_tc_ok]
        step as ⟨u, hu⟩
        subst hu
        step as ⟨y, hy⟩
        have := h2 _ (List.getElem_mem hj)
        simpa [mldsa.ring.Q, hy, q] using this
      · rintro jt jt' _ e' rfl
        simp [run.Run.give_factors_loop0_loop0.body, e']
    rintro _ rfl
    simp [massert]
  · intro it it' e _
    simp [run.Run.give_factors_loop0.body, e]
theorem no_powers {P s y} (L : IsLinked P s y) (h : y.coin = none) : s.powers = none := by
  obtain ⟨_, _, _, _ | _⟩ := s
  · rfl
  · exact False.elim (h ▸ L.2.2.2 :)
theorem give_factors_spec (W : Words64) (h : RunOk x.plan) (R : Runs r x) (i : Usize) (l : alloc.vec.Vec (alloc.vec.Vec U32))
    (g : x.MayWeigh i.val (l.val.map (nats ·.val))) :
    run.Run.give_factors r (.Given i) l ⦃ r' => Runs r' (x.giveFactors i.val (l.val.map (nats ·.val))) ⦄ := by
  obtain ⟨h1, ⟨k, hk, h2⟩, h3, h4, h5⟩ := g
  have ed := R.view.2.2.1
  unfold run.Run.give_factors
  step with until_spec R.staged r.done (ed ▸ h1) as ⟨b, hb⟩
  simp only [hb, massert, if_true, bind_tc_ok]
  have ep := R.fixed.1
  step with weights_ready_spec r.plan (fun l hl => by have := h.readers.2.2.1 l (ep ▸ hl); rw [cap_eq] at this; rw [umax W]; omega) as ⟨o, ho⟩
  have eo : o = some r.done := by
    rw [ep, show x.plan.link = some k from hk] at ho
    obtain ⟨a, rfl, -⟩ := Option.map_eq_some_iff.1 ho
    exact congrArg some (UScalar.eq_of_val_eq (by simp only [Option.map_some, Option.some.injEq] at ho; omega))
  step with core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec core.cmp.PartialEqUsize (fun _ _ => by simp) as ⟨b', hb'⟩
  simp only [hb', eo, decide_true, if_true, bind_tc_ok]
  obtain ⟨L, L'⟩ := R.link
  obtain ⟨P, me, setup, rid, g, stage, done, mem, link, claims, coins, kept, lists, waiting, print, sum⟩ := x
  cases e : r.link with
  | none =>
    rw [e] at L
    cases L
    exact (spec_ok _).2 R
  | some s =>
    rw [e] at L
    cases L with | @some _ y L =>
    obtain ⟨a1, a2, a3⟩ := L' y rfl
    have nc : y.coin = none := Option.not_isSome_iff_eq_none.1 fun c => absurd (h2 ▸ a3 c k hk) (by omega)
    have np := no_powers L nc
    obtain ⟨b1, b2, b3, -⟩ := L
    have ll : l.val.length = 9 := by simpa using h4
    have lf : s.factors.val.length = P.factors.val.length := by rw [← a2, ← b2]; simp [nats3]
    dsimp only at *
    subst ep
    rw [if_pos (UScalar.eq_of_val_eq (by simp [ll])), bind_tc_ok]
    step with factors_loop r.plan i l h3 ll (fun a ha => by
      have := h5 _ (List.mem_map_of_mem ha)
      exact ⟨by simpa using this.1, fun u hu => this.2 _ (List.mem_map_of_mem hu)⟩) as ⟨p, hp⟩
    step as ⟨_, back, _, eb⟩
    refine ⟨⟨hp, R.fixed.2⟩, R.view, R.store, ⟨.some ⟨b1, by simp [eb, nats3, ← b2, List.map_set], ⟨fun a ha => ?_, b3.2⟩, ?_⟩, ?_⟩,
      R.claims, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.seals⟩
    · rcases List.mem_or_eq_of_mem_set ha with ha | rfl
      · exact b3.1 a ha
      · exact fun b hb => (h5 b hb).2
    · rw [nc, np]
      exact trivial
    · rintro _ ⟨⟩
      exact ⟨a1, List.length_set.trans a2, a3⟩
end Gifts

open Gifts in
theorem gifts_on {r x} (h : Regular x.plan) (R' : Runs r x) (last : ∀ (i : Usize) (l : alloc.vec.Vec (alloc.vec.Vec U32)),
    x.MayWeigh i.val (l.val.map (nats ·.val)) → run.Run.give_factors r (.Given i) l ⦃ r' => Runs r' (x.giveFactors i.val (l.val.map (nats ·.val))) ⦄) :
    GiftsOn r x := fun i _ => have R := R'.staged
  ⟨fun l => ⟨give_bits_spec R i l, fun hl => ⟨give_public_spec R i l hl, enter_bits_spec h R i l hl⟩,
      give_wide_spec h (checkBits_le _ h) (fun _ => bits_of_fold _ h) R i l, give_primes_spec R i l, give_large_spec R i l⟩,
    fun l hl hr => ⟨give_residues_spec R i l hl hr, enter_residues_spec h R i l hl hr, hand_residues_spec h R i l hl hr⟩,
    fun l hl => ⟨give_shorts_spec R i l hl, give_picks_spec R i l hl⟩, give_p_spec R i,
    fun l hl => ⟨give_k_spec R i l hl, hand_k_spec h R i l hl⟩,
    fun l hl hr => ⟨give_f_spec R i l hl hr, hand_f_spec h R i l hl hr⟩, last i⟩
theorem takesGifts_holds : TakesGifts := fun W _ _ h R => gifts_on h.plain.toRegular R (Gifts.give_factors_spec W h R)

end Refine.SeedEngine.Batch.Proof
