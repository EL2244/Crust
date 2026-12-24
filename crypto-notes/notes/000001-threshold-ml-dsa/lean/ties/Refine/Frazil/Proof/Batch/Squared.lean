import Refine.Frazil.Proof.Batch.Parts
import Refine.Frazil.Proof.Tables.Adders
import Refine.Frazil.Proof.Tables.Levers.Shaped
/-! # Nonces on shared coins and on half integers follow their scripts -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical ControlFlow
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Kits Layout Builder)
open frazil.tables (Table Constants Terms)
open seed_engine.program (Plan Program Wire Public)
open Script Tables Tables.Proof Refine.Frazil.Proof
variable {p : Profile} {k : Constants} {o : Order}

abbrev laneCalls := Builder.Insts.FrazilTablesLeversLanesPublicWire
theorem wide_eq : Tables.wide laneCalls = lanesOf := by
  unfold Tables.wide lanesOf
  rw [show laneCalls.GatesInst = builder from rfl, calls_eq]
  dsimp only
  refine congr (congr (congrArg _ (funext₂ fun l b => ?_)) (funext₂ fun x b => ?_)) (funext₂ fun x e => funext fun b => ?_)
  · simp only [Builder.Insts.FrazilTablesLeversLanesPublicWire.join, call, map_eq_pure_bind]; rfl
  · simp only [Builder.Insts.FrazilTablesLeversLanesPublicWire.open, linear_eq, bind_tc_ok, call, opens, set_self, word_zero, map_eq_pure_bind]; rfl
  · simp only [Builder.Insts.FrazilTablesLeversLanesPublicWire.times, call, map_eq_pure_bind]; rfl
theorem deeper_facts (p : Profile) : ∃ D, tables.levers.tables p.row (decide (Pulls p 1)) = ok D ∧
    ∀ a < 2, D.val[a]! = deeper p a ∧ FitDeeper (deeper p a) (4 + a) (52 + 12 * a) ∧ other (deeper p a).cells 0 = 0 := by
  obtain ⟨D, e, h⟩ := spec_imp_exists (deeper_shaped p.row (decide (Pulls p 1)))
  have x : ∃ D, tables.levers.tables p.row (decide (Pulls p 1)) = ok D := ⟨D, e⟩
  have c : x.choose = D := ok_injective (x.choose_spec.symm.trans e)
  refine ⟨D, e, fun a ha => ?_⟩
  have l : a < D.val.length := by rw [D.property]; exact ha
  have := h a ha D.val[a] (List.getElem?_eq_getElem l)
  rw [deeper, dif_pos x, c, getElem!_pos D.val a l]
  exact ⟨rfl, this.1, this.2.1⟩
/-- In each written table of rows one cell 0 holds the magnitude 0. -/
theorem zeroed (hk : tables.constants p.row = ok k) {a : ℕ} (ha : a < 2) :
    Zeroed (nats (k.rows.val[a]!).val) (3 + a) ((k.cells.val[a]!).bits.val + 1) := by
  have of {r₁ r₂ : List U8} {c₁ c₂ : ℕ × List (U64 × U8)} (e1 : k.rows.val.map (·.val) = [r₁, r₂]) (e2 : k.cells.val.map read = [c₁, c₂])
      (z : Zeroed (nats r₁) 3 (c₁.1 + 1) ∧ Zeroed (nats r₂) 4 (c₂.1 + 1)) :
      Zeroed (nats (k.rows.val[a]!).val) (3 + a) ((k.cells.val[a]!).bits.val + 1) := by
    obtain ⟨x, l, ex, rfl, e3⟩ := List.map_eq_cons_iff.1 e1
    obtain ⟨y, rfl, rfl⟩ := List.map_eq_singleton_iff.1 e3
    obtain ⟨u, l, eu, rfl, e4⟩ := List.map_eq_cons_iff.1 e2
    obtain ⟨v, rfl, rfl⟩ := List.map_eq_singleton_iff.1 e4
    rw [ex, eu]
    interval_cases a
    exacts [z.1, z.2]
  unfold Zeroed at of
  cases e : p.row <;> rw [e] at hk
  · have := Tables.Proof.three_spec; rw [show tables.data.three = ok k from hk, spec_ok] at this; exact of this.1 this.2.1 (by decide +kernel)
  · have := Tables.Proof.two_spec; rw [show tables.data.two = ok k from hk, spec_ok] at this; exact of this.1 this.2.1 (by decide +kernel)
  · have := Tables.Proof.small_spec; rw [show tables.data.small = ok k from hk, spec_ok] at this; exact of this.1 this.2.1 (by decide +kernel)
theorem width_eq (a : Usize) (ha : a.val < 2) : batch.levers.width a ⦃ r => r.val = 4 + a.val ⦄ := by
  unfold batch.levers.width; step*
theorem ring_less (a : Usize) (ha : a.val < 2) : batch.levers.ring p a ⦃ r => r.val = ringBits p a.val - half p ∧ 16 ≤ r.val ∧ r.val ≤ 18 ⦄ := by
  unfold batch.levers.ring
  step with ring_spec p a ha as ⟨n, hn⟩
  simp only [pulls_half, bind_tc_ok, lift]
  have e : (UScalar.cast_fromBool .Usize (decide (Pulls p 1))).val = half p := by unfold half; split <;> simp [*]
  have r : 17 ≤ (rowOf p).n ∧ (rowOf p).n ≤ 18 := by unfold rowOf; cases p.row <;> simp [MoulinTables.Row.n]
  unfold ringBits at *
  step as ⟨x, hx⟩
  omega

/-- The numbers of the sources of part a. -/
def Sourced (p : Profile) (k : Constants) (short : Bool) (a : ℕ) (x : List Wire × List Wire) : Prop :=
  if ¬ Pulls p 0 then x.1.length = 4 + a + (k.cells.val[a]!).bits.val else if short then x.1.length = 4 + a + (deeper p a).cells.bits.val
  else 4 + a + 15 ≤ x.1.length ∧ x.1.length ≤ 4 + a + 16 ∧ x.2.length = 4 + a + (52 + 12 * a) - 18
theorem sources_sim (hk : tables.constants p.row = ok k) (b : Builder) (short : Bool) (a lanes : Usize) (ha : a.val < 2) (hl : lanes.val < 2 ^ 20) :
    Sim (batch.levers.Builder.fair b p short a lanes) (sourcesOf p k short a.val lanes.val b) fun x s =>
      x.1.val.map (·.val) = [s.1.1, s.1.2] ∧ x.2 = s.2 ∧ Sourced p k short a.val s.1 := by
  obtain ⟨D, e, hD⟩ := deeper_facts p
  obtain ⟨d1, d2, -⟩ := hD _ ha
  have := (cell_facts (shaped hk) ha).1.bits
  have := d2.le
  have := d2.sizes
  have := big
  unfold batch.levers.Builder.fair sourcesOf Sourced
  simp only [pulls_shared, pulls_half, bind_tc_ok, e, hk]
  by_cases c : Pulls p 0
  · simp only [c, decide_true, if_true, not_true, if_false]
    cases short
    · simp only [Bool.false_eq_true, if_false, run_bind, run_map]
      refine .step (array_at _ a ha) fun T hT => .step (own_bits_spec (hT ▸ d1 ▸ d2)) fun n hn => ?_
      rw [hT, d1] at hn
      rw [← hn]
      refine .bind' (fair_sim b n lanes) ?_
      rintro ⟨own, b1⟩ ⟨_, _⟩ ⟨rfl, l1, rfl⟩
      refine .step (array_at _ a ha) fun T hT => .step (coin_bits_spec (hT ▸ d1 ▸ d2)) fun m hm => ?_
      refine .step (P := fun x => x.val = 5 * lanes.val) (by
        have : tables.levers.COINS.val * lanes.val ≤ Usize.max := by rw [coins_val]; omega
        step as ⟨x, hx⟩; rw [hx, coins_val]) fun x hx => ?_
      refine .step (P := fun y => y.val = 5 * lanes.val / 64) (by have := group_val; step as ⟨y, hy⟩; rw [hy, hx, this]) fun y hy => ?_
      rw [← hy, show 4 + a.val + (deeper p a.val).cells.bits.val - 17 = m.val by omega]
      refine .bind' (fair_sim b1 m y) ?_
      rintro ⟨coins, b2⟩ ⟨_, _⟩ ⟨rfl, l2, rfl⟩
      dsimp only at l1 l2
      exact .ret ⟨by simp, rfl, by simp only [List.map_id]; split_ifs at hn <;> omega⟩
    · simp only [if_true, run_map]
      refine .step (width_eq a ha) fun w hw => .step (array_at _ a ha) fun T hT => ?_
      rw [d1] at hT
      refine .step (P := fun n => n.val = 4 + a.val + (deeper p a.val).cells.bits.val) (by subst hT; step*) fun n hn => ?_
      rw [← hn]
      refine .bind' (fair_sim b n lanes) ?_
      rintro ⟨own, b1⟩ ⟨_, _⟩ ⟨rfl, l1, rfl⟩
      exact .ret ⟨by simp, rfl, by simpa using l1⟩
  · simp only [c, decide_false, Bool.false_eq_true, if_false, not_false_eq_true, if_true, run_map]
    refine .step (width_eq a ha) fun w hw => .step (array_at _ a ha) fun T hT => ?_
    refine .step (P := fun n => n.val = 4 + a.val + (k.cells.val[a.val]!).bits.val) (by subst hT; step*) fun n hn => ?_
    rw [← hn]
    refine .bind' (fair_sim b n lanes) ?_
    rintro ⟨own, b1⟩ ⟨_, _⟩ ⟨rfl, l1, rfl⟩
    exact .ret ⟨by simp, rfl, by simpa using l1⟩

theorem two_at {α : Type} (v : Array (alloc.vec.Vec α) 2#usize) {x y : List α} (h : v.val.map (·.val) = [x, y]) :
    Array.index_usize v 0#usize ⦃ r => r.val = x ⦄ ∧ Array.index_usize v 1#usize ⦃ r => r.val = y ⦄ := by
  obtain ⟨a, l, e, rfl, h'⟩ := List.map_eq_cons_iff.1 h
  obtain ⟨b, rfl, rfl⟩ := List.map_eq_singleton_iff.1 h'
  exact ⟨spec_mono (array_at v _ (by simp)) fun r hr => by rw [hr, e]; rfl, spec_mono (array_at v _ (by simp)) fun r hr => by rw [hr, e]; rfl⟩
theorem forms_sim (hk : tables.constants p.row = ok k) (b : Builder) (short : Bool) (a : Usize) (ha : a.val < 2)
    (fair : Array (alloc.vec.Vec Wire) 2#usize) {x : List Wire × List Wire} (hx : fair.val.map (·.val) = [x.1, x.2]) (h : Sourced p k short a.val x) :
    Sim (batch.levers.Builder.forms b p short a fair) (magnitudes p k short a.val x b) (Made (4 + a.val) fun t => short = false → t.one = false) := by
  obtain ⟨D, e, hD⟩ := deeper_facts p
  obtain ⟨d1, d2, -⟩ := hD _ ha
  obtain ⟨f0, f1⟩ := two_at fair hx
  unfold batch.levers.Builder.forms magnitudes
  unfold Sourced at h
  simp only [pulls_shared, pulls_half, bind_tc_ok, e]
  by_cases c : Pulls p 0
  · simp only [c, decide_true, if_true, not_true, if_false] at h ⊢
    refine .step (width_eq a ha) fun w hw => ?_
    cases short
    · simp only [Bool.false_eq_true, if_false, run_bind] at h ⊢
      refine .step f0 fun v hv => .step (P := fun y => y = x.1[0]!) (by
        have : 0 < v.val.length := by rw [hv]; omega
        step as ⟨y, e⟩; rw [e, index_eq, hv]) fun y hy => ?_
      rw [← hy]
      simp only [call, Functor.map_map]
      refine .bind' (map_sim _ _) ?_
      rintro n _ rfl
      refine .step (P := fun g => g.val = n.val / 64) (by have := group_val; step as ⟨g, hg⟩; rw [hg, this]) fun g hg => ?_
      refine .step (array_at _ a ha) fun T hT => .step f0 fun v1 h1 => .step f1 fun v2 h2 => ?_
      have := shared_sim laneCalls b g (by have := n.hmax; rw [hg]; scalar_tac) d2 v1.deref v2.deref (by rw [dval, h1]; omega) (by rw [dval, h1]; omega)
        (by rw [dval, h2]; omega)
      rw [wide_eq, dval, dval, h1, h2, hg] at this
      rw [hT, d1]
      exact this.mono fun _ _ r => ⟨r.1, fun t m => ⟨(r.2 t m).1, fun _ => (r.2 t m).2⟩⟩
    · simp only [if_true] at h ⊢
      refine .step (array_at _ a ha) fun T hT => .step (digits_spec w (by omega)) fun f hf => .step f0 fun v1 h1 => ?_
      refine .step (P := fun s => s.val = x.1.take w.val) (by
        have : w.val ≤ v1.length := by simp only [alloc.vec.Vec.length, h1]; omega
        step as ⟨s, e, _⟩; simp [e, h1, List.slice]) fun s1 e1 => .step f0 fun v2 h2 => ?_
      refine .step (P := fun s => s.val = x.1.drop w.val) (by
        have : w.val ≤ v2.length := by simp only [alloc.vec.Vec.length, h2]; omega
        step as ⟨s, e, _⟩; simp [e, h2]) fun s2 e2 => ?_
      rw [hT, d1, ← hw]
      exact (digit_forms_sim b _ w f s1 s2 (hw ▸ d2.cells) (by omega) e1 e2 hf).mono fun _ _ r => ⟨r.1, fun t m => ⟨(r.2 t m).1, nofun⟩⟩
  · simp only [c, decide_false, Bool.false_eq_true, if_false, not_false_eq_true, if_true] at h ⊢
    refine .step f0 fun v hv => ?_
    have := magnitude_sim hk b short a ha v.deref (by rw [dval, hv, h])
    rw [dval, hv] at this
    exact this.mono fun _ _ r => ⟨r.1, fun t m => ⟨(r.2 t m).1, fun s => (r.2 t m).2 s (zeroed hk ha)⟩⟩

/-- The lifts, the round and what adders read and open, in one state. -/
def Parted (x : (alloc.vec.Vec Lift × Usize) × Builder × batch.levers.Added) (s : ((List Lift × ℕ) × batch.levers.Added) × Builder) : Prop :=
  x.1.1.val = s.1.1.1 ∧ x.1.2.val = s.1.1.2 ∧ x.2.1 = s.2 ∧ x.2.2 = s.1.2
theorem squared_sim (hk : tables.constants p.row = ok k) (b : Builder) (a lanes : Usize) (ha : a.val < 2) (hl : lanes.val < 2 ^ 20) (w : U64) :
    Sim (batch.levers.Builder.squared b p (o.short, a) lanes w ⟨vector [], vector []⟩) (squared p k o a.val lanes.val b) fun x s =>
      Parted x s ∧ s.1.1.1.length = 5 + a.val ∧ s.1.2 = ⟨vector [], vector []⟩ := by
  have := half_le p
  unfold batch.levers.Builder.squared squared
  simp only [uncurry_apply_pair, run_bind, run_map]
  refine .bind' (sources_sim hk b o.short a lanes ha hl) ?_
  rintro ⟨fair, b1⟩ ⟨x, _⟩ ⟨h1, rfl, h2⟩
  simp only [uncurry_apply_pair]
  refine .step (width_eq a ha) fun n hn => .step rule_SIGN fun i _ => ?_
  simp only [holds_eq, bind_tc_ok, lift]
  refine .step (ring_less a ha) fun r hr => ?_
  rw [← hr.1, ← hn]
  refine .bind' (lifts_sim b1 r n lanes (by omega)) ?_
  rintro ⟨lifts, b2⟩ ⟨_, _⟩ ⟨h3, l2, rfl⟩
  obtain rfl : lifts.val = _ := by simpa using h3
  refine .step (ring_less a ha) fun r' hr' => ?_
  simp only [pulls_half, bind_tc_ok]
  have e : (UScalar.cast_fromBool .Usize (decide (Pulls p 1))).val = half p := by unfold half; split <;> simp [*]
  have le : n.val * half p ≤ 5 := by rw [hn]; nlinarith
  refine .step (P := fun x => x.val = n.val * half p) (spec_mono (Usize.mul_spec (by rw [e]; scalar_tac)) fun x hx => by rw [hx, e]) fun i4 h4 => ?_
  refine .step (Usize.sub_spec (x := r') (y := i4) (by omega)) fun i5 h5 => ?_
  refine .step (P := fun x => x.val = i5.val) (spec_mono (Usize.sub_spec (by simp)) fun x hx => by simpa using hx.1) fun i6 h6 => ?_
  rw [show r.val - half p * n.val = i6.val by rw [Nat.mul_comm]; omega]
  refine .bind' (lift_sim b2 i6 lanes) ?_
  rintro ⟨sign, b3⟩ _ rfl
  dsimp only at l2
  refine .step (alloc.vec.Vec.push_spec lifts sign (by scalar_tac)) fun all hall => ?_
  refine .bind' (forms_sim hk b3 o.short a ha fair h1 h2) ?_
  rintro ⟨sums, b4⟩ ⟨_, _⟩ ⟨⟨rfl, l4, rfl⟩, h4⟩
  refine .step (alloc.vec.Vec.index_usize_spec all n (by simp [hall]; omega)) fun l hl => ?_
  obtain rfl : l = sign := by simp [hl, hall, ← l2]
  refine .bind' (call_sim rfl) ?_
  rintro ⟨s, c1⟩ _ rfl
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine .bind' (under_sim (pre := []) (post := []) _ sums (some s) all.slice 0#usize (fun t ht => ⟨(h4 t ht).1, fun _ => by simp⟩)
    (by rw [List.nil_append, List.append_nil]; exact hall) rfl (by dsimp only at l4; simp; omega)) ?_
  rintro ⟨r, b5, out⟩ s ⟨e1, e2, e3, e4⟩
  exact .ret ⟨⟨by simpa using e3, e1, e2, rfl⟩, by rw [e4]; simp; omega, rfl⟩

end Refine.Frazil.Batch
