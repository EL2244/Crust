import Refine.GlazeEngine.Proof.Order
import Refine.GlazeEngine.Proof.PlaceLists
/-! # src/place.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_mpc glaze_engine
open _root_.Moulin (Fp)
open Refine.MoulinUnaided.Prog.Pl
open Refine.MoulinUnaided.Prog (LayoutIs placesOf layout_new layout_clone)
open Refine.MoulinUnaided.Wire (Wide)
open _root_.Glaze.Game.OnEngine
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh
open Site

variable [X : glaze_engine.Ext] {r : Request} {pl : place.Placement}
omit X in
theorem Site.small (h : Fits r) : r.n * r.A ≤ 2883584 := by
  obtain ⟨-, hn, hc, -⟩ := h
  rw [cts, r.span_all] at hc
  obtain ⟨m, e⟩ : ∃ m, r.n = m + 1 := ⟨r.n - 1, by omega⟩
  simp only [Request.groups, Kind.units, e, Nat.add_sub_cancel] at hc
  rw [e, Nat.succ_mul]; omega
omit X in
theorem Site.rows_eq : (kinds r 1).map (·.1) = rowPairs (r.groups .row) ∧ runs (kinds r 1) = [] := by
  have e : (kinds r 1).map (·.1) = rowPairs (r.groups .row) := by
    simp only [kinds, groups, group, rowPairs, Kind.all, Kind.pairs, List.take, List.flatMap_singleton, List.map_flatMap, List.map_map,
      (r.first_eq _).1]; rfl
  refine ⟨e, List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_⟩
  obtain ⟨a, h⟩ := mem_runs.1 hy
  have := List.mem_map_of_mem (f := (·.1)) (List.mem_of_getElem? h)
  simp only [e, rowPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at this
  obtain ⟨_, -, _, -, _⟩ := this
  omega
theorem new_spec (_ : Wide) (A n : Usize) (far : Fp) : place.Placement.new A n ⦃ o =>
    (o.isSome ↔ Fits ⟨n.val, A.val, far⟩) ∧ ∀ pl ∈ o, PlacementIs ⟨n.val, A.val, far⟩ pl ⦄ := by
  generalize hr : (⟨n.val, A.val, far⟩ : Request) = r
  obtain ⟨ha, hn⟩ : A.val = r.A ∧ n.val = r.n := hr ▸ ⟨rfl, rfl⟩
  have no (h : ¬ Fits r) : (ok none : Result (Option place.Placement)) ⦃ o => (o.isSome ↔ Fits r) ∧ ∀ pl ∈ o, PlacementIs r pl ⦄ :=
    (spec_ok _).2 ⟨by simpa using h, nofun⟩
  have cap0 : Array.index_usize place.CAPS 0#usize ⦃ x => x.val = 176 ⦄ := spec_mono (array_at _ (by decide)) fun _ e => by rw [e]; unfold place.CAPS; rfl
  have cap1 : Array.index_usize place.CAPS 1#usize ⦃ x => x.val = 192 ⦄ := spec_mono (array_at _ (by decide)) fun _ e => by rw [e]; unfold place.CAPS; rfl
  unfold place.Placement.new
  refine spec_bind cap0 fun c hc => spec_bind (mul_is (n := 2883584) (by rw [hc, slots_val]) (by norm_num)) fun m hm => ?_
  refine ite_spec (fun c => no fun h => by have := h.1; scalar_tac) fun pos => ite_spec (fun c => no fun h => by have := h.2.1; scalar_tac) fun three => ?_
  have pos : 0 < r.A := by scalar_tac
  have three : 3 ≤ r.n := by scalar_tac
  refine ite_spec (fun c => no fun h => ?_) fun le => spec_bind (div_is ha pos) fun d hd => ite_spec (fun c => no fun h => ?_) fun most => ?_
  · have := small h; have := Nat.le_mul_of_pos_left r.A (show 0 < r.n by omega); scalar_tac
  · have c : d.val < n.val := c
    rw [hd, hm, hn, Nat.div_lt_iff_lt_mul pos] at c
    exact (small h).not_gt c
  have most : r.n * r.A ≤ 2883584 := (Nat.le_div_iff_mul_le pos).1 (by rw [← hm, ← hd, ← hn]; exact not_lt.1 most)
  have two : 2 * r.A ≤ 2883584 := units_le most three .row
  refine spec_bind (mul_is (n := 2 * r.A) (by rw [ha]; rfl) (by omega)) fun a ea => spec_bind (ceil_is slots_val (by decide)) fun s hs => ?_
  replace hs : s.val = r.groups .row := by simp only [hs, ea, Request.groups, Kind.units]; omega
  have rows : 0 < r.groups .row ∧ r.groups .row ≤ 352 := by simp only [Request.groups, Kind.units]; omega
  refine spec_bind (alloc.vec.from_elem_spec _ _ s rfl) fun v hv => ?_
  refine spec_bind (stacks_new rows.2 (by simp [nats, alloc.vec.Vec.deref, hv.1, hs, masks_val])) fun S hS => ?_
  refine spec_bind (stacks_ciphertexts hS rows.1) fun a' ha' => ?_
  refine spec_bind (counts_spec ha hn three most (by simp [ha', startAt, Request.span, Kind.all, Kind.width, mul_comm])) ?_
  rintro ⟨f, g, at'⟩ ⟨hf, hat⟩
  dsimp only at hf hat
  refine spec_bind cap0 fun c hc => ite_spec (fun c => no fun h => by have := h.2.2.1; scalar_tac) fun top => ?_
  have top : cts r ≤ 176 := by scalar_tac
  refine spec_bind (stacks_pairs hS) fun ps hp => spec_bind (lists_spec ha hn three most hf top ⟨hp.trans rows_eq.1.symm, by simp [rows_eq.2]⟩) ?_
  rintro ⟨ps, os⟩ ⟨h1, h2⟩
  rw [kinds_pairs] at h1
  have len : ps.val.length = r.pairs.length := by rw [← h1, twos_len]
  refine spec_bind cap1 fun c hc => ite_spec (fun c => no fun h => by have := h.2.2.2; scalar_tac) fun few => ?_
  have fits : Fits r := ⟨pos, three, top, by scalar_tac⟩
  have same : placesOf (cts r) os.val = shownAt r := by
    have := congrArg (List.flatMap fun y : ℕ × ℕ × ℕ => List.range' (16384 * (cts r + y.1) + y.2.1) (y.2.2 - y.2.1)) h2
    simp only [List.flatMap_map, Nat.add_zero, Nat.sub_zero] at this
    rw [← opened_eq fits, placesOf, opened, this]
  have dp : ps.deref.val = ps.val := by simp [alloc.vec.Vec.deref]
  have dv : os.deref.val = os.val := by simp [alloc.vec.Vec.deref]
  dsimp only at h1 h2
  rw [← dp] at h1
  rw [← dv] at same h2
  refine spec_bind (layout_new (cts := cts r) (pairs := r.pairs) (ps := ps.deref) (runs := os.deref) hat ⟨by omega, by have := fits.2.2.2; omega⟩ h1
    Request.nodup_pairs (fun x hx => Request.pairs_lt hx) (fun x hx => ?_) (same ▸ shown_rises :)) fun L ⟨l1, l2, l3⟩ => ?_
  · obtain ⟨y, hy, e⟩ := List.mem_map.1 (h2 ▸ List.mem_map_of_mem (f := fun y : Usize × core.ops.range.Range Usize => (y.1.val, y.2.start.val, y.2.end.val)) hx)
    simp only [Prod.mk.injEq] at e
    have := run_range hy
    exact ⟨e.1 ▸ this.1, by omega, by omega⟩
  refine (spec_ok _).2 ⟨by simpa using fits, fun pl e => ?_⟩
  cases e
  exact ⟨fits, ha, hn, same ▸ l1, by rw [l2]; unfold place.TOSSES; rfl, by rw [l3]; rfl, hS.first, hS.masks,
    nats_of (by simp) fun i hi => (hf i hi).1, nats_of (by simp) fun i hi => (hf i hi).2⟩
theorem places : Places := fun w A n far => spec_mono (new_spec w A n far) fun _ h => ⟨h.1, fun pl e => let p := h.2 pl e
  ⟨⟨p.layout.cts_eq, p.layout.pairs_eq, p.layout.ranges, p.tosses⟩, UScalar.eq_of_val_eq p.attempts⟩⟩
theorem clone_eq (pl : place.Placement) : place.Placement.Insts.CoreCloneClone.clone pl = ok pl := by
  have a (x : Std.Array Usize 4#usize) : core.array.CloneArray.clone core.clone.CloneUsize x = ok x := by
    obtain ⟨s, hs, e⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneUsize x fun _ _ => rfl)
    exact e ▸ hs
  unfold place.Placement.Insts.CoreCloneClone.clone
  simp only [Std.lift, bind_tc_ok, stacks_clone, a, layout_clone, core.clone.impls.CloneUsize.clone]

/-! ## Sites -/
omit X in
theorem Site.unit_spec {s : place.Sign} {n : Usize} (h3 : 3 ≤ n.val) (few : n.val < 2 ^ 30) (hs : signOf s ∈ signs n.val) :
    place.unit_of s n ⦃ x => (kindOf x.1, x.2.1.val, x.2.2.val) = (signOf s).unit n.val ⦄ := by
  rcases s with i | i <;> simp only [signOf, bit_mem_signs, index_mem_signs] at hs <;> simp only [place.unit_of, signOf, Sign.unit]
  · refine spec_bind (add_is (n := i.val + 2) rfl (by omega)) fun a ha => ite_spec (fun c => ?_) fun c => ?_
    · exact (spec_ok _).2 (if_pos (ha ▸ c)).symm
    · have c : ¬ i.val + 2 < n.val := ha ▸ c
      refine spec_bind (add_is (n := i.val + 2) rfl (by omega)) fun b hb => spec_bind (sub_is (n := i.val + 2 - n.val) (by omega)) fun d hd => ?_
      exact (spec_ok _).2 (by rw [if_neg c, hd]; rfl)
  · refine ite_spec (fun c => (spec_ok _).2 (if_pos c).symm) fun c => ?_
    have c : ¬ i.val < 3 := c
    rw [if_neg c]
    split
    · exact spec_bind (sub_is (n := n.val - 2) (by simp; omega)) fun d hd => (spec_ok _).2 (by rw [if_pos ‹_›, hd]; rfl)
    · have : i.val ≠ 3 := ‹_›
      exact spec_bind (sub_is (n := i.val - 4) (by simp; omega)) fun d hd => (spec_ok _).2 (by rw [if_neg this, hd]; rfl)
variable (h : PlacementIs r pl) {k : Usize} (hk : k.val < r.A)
include h hk
/-- The place of a value x in a group of signs. -/
theorem Site.at_spec {x : Fresh} (hx : x.Used r.n) {κ : place.Kind} {u off : Usize} (e : x.unit r.n = (kindOf κ, u.val, off.val)) :
    (do let i ← κ.units pl.chain; let j ← k * i; let v ← j + u; let c ← place.Placement.kind_index κ; pl.at c v off) ⦃ a =>
      a.val = addr r k.val x ⦄ := by
  have three := h.fits.2.1
  have top := h.fits.2.2.1
  obtain ⟨hu, ho, -⟩ := hx.unit three
  have lt := Request.place_lt three hk hx
  have := units_le (small h.fits) three (kindOf κ)
  simp only [addr, Request.place, e] at hu ho lt ⊢
  have := Nat.mul_le_mul_left ((kindOf κ).units r.n) (show k.val + 1 ≤ r.A from hk)
  rw [Nat.mul_succ, mul_comm _ k.val] at this
  rw [first_add] at lt ⊢
  unfold cts at top
  refine spec_bind (units_spec κ (by rw [h.chain]; omega)) fun i hi => ?_
  refine spec_bind (mul_is (n := k.val * (kindOf κ).units r.n) (by rw [hi, h.chain]) (by omega)) fun j hj => ?_
  refine spec_bind (add_is (n := k.val * (kindOf κ).units r.n + u.val) (by rw [hj]) (by omega)) fun v hv => spec_bind (index_spec κ) fun c ⟨c4, hc⟩ => ?_
  rw [← hv] at lt ⊢
  have first : pl.first.val[c.val]!.val = r.first (kindOf κ) 0 := hc ▸ nats_at (f := fun i => r.first (kindAt i) 0) (n := 4) h.first c4
  unfold place.Placement.at
  refine spec_bind (div_is slots_val (by decide)) fun g hg => spec_bind (rem_is slots_val (by decide)) fun s hs => ?_
  refine spec_bind (array_at _ c4) fun a ea => spec_bind (kinds_at c4) fun κ' hκ => spec_bind (width_spec κ') fun w hw => ?_
  refine spec_bind (mul_is (n := v.val / 16384 * (kindOf κ).width) (by rw [hg, hw, hκ, hc]) (by omega)) fun b hb => ?_
  refine spec_bind (add_is (n := r.first (kindOf κ) 0 + v.val / 16384 * (kindOf κ).width) (by rw [ea, first, hb]) (by omega)) fun d hd => ?_
  refine spec_bind (add_is (n := d.val + off.val) rfl (by omega)) fun y hy => ?_
  refine spec_bind (mul_is (n := 16384 * y.val) (by rw [slots_val]) (by omega)) fun z hz => add_is (by omega) (by omega)
omit hk in
theorem Site.short : 3 ≤ pl.chain.val ∧ pl.chain.val < 2 ^ 30 := by
  have := small h.fits; have := Nat.le_mul_of_pos_right r.n h.fits.1; have := h.fits.2.1
  rw [h.chain]; omega
theorem sign_spec {s : place.Sign} (hs : signOf s ∈ signs r.n) : pl.sign s k ⦃ a => a.val = addr r k.val (source (signOf s)) ⦄ := by
  unfold place.Placement.sign
  refine spec_bind (unit_spec (short h).1 (short h).2 (h.chain ▸ hs)) ?_
  rintro ⟨κ, u, off⟩ e
  exact at_spec h hk (x := source _) hs (h.chain ▸ e.symm)
theorem twin_spec {s : place.Sign} {j : Usize} (hs : (twin (signOf s) j.val).Used r.n) :
    pl.twin s j k ⦃ a => a.val = addr r k.val (twin (signOf s) j.val) ⦄ := by
  have sg : signOf s ∈ signs r.n := by rcases s with i | i <;> simp [signOf, Fresh.Used] at hs ⊢ <;> omega
  obtain ⟨⟨κ, u, o⟩, eu, e⟩ := spec_imp_exists (unit_spec (short h).1 (short h).2 (h.chain ▸ sg))
  rw [h.chain] at e
  have fin {off : Usize} (e' : off.val = if signOf s = index 2 then 3 else 1 + j.val) := at_spec h hk hs (κ := κ) (u := u) (off := off)
    (by rw [Fresh.unit, ← e, e'])
  have cases : κ = .One ∧ j.val = 0 ∧ signOf s ≠ index 2 ∨ κ = .Base ∧ j.val = 0 ∧ s = .Index 2#usize ∨
      κ = .Five ∧ j.val < 5 ∧ signOf s ≠ index 2 := by
    rcases s with i | i <;> simp only [signOf, Fresh.Used, Sign.unit] at hs e ⊢
    · rw [if_pos hs.1] at e
      cases κ <;> simp_all [kindOf]
    · obtain ⟨c | c, j0⟩ | ⟨c, c', j5⟩ := hs
      · obtain rfl : i = 2#usize := UScalar.eq_of_val_eq c
        cases κ <;> simp_all [kindOf]
      · cases κ <;> simp_all [kindOf]
      · rw [if_neg (by omega), if_neg (by omega)] at e
        cases κ <;> simp_all [kindOf]; omega
  unfold place.Placement.twin place.twins
  simp only [eu, bind_tc_ok, Std.uncurry_apply_pair]
  obtain ⟨rfl, j0, ne⟩ | ⟨rfl, j0, rfl⟩ | ⟨rfl, j5, ne⟩ := cases
  · simp only [bind_tc_ok]
    refine spec_bind (assert_ok (by scalar_tac)) fun _ _ => ?_
    simpa only [bind_tc_ok] using fin (off := 1#usize) (by rw [if_neg ne, j0]; rfl)
  · have one : place.Sign.Insts.CoreCmpPartialEqSign.eq (.Index 2#usize) (.Index 2#usize) = ok true := by
      simp [place.Sign.Insts.CoreCmpPartialEqSign.eq, Std.lift]
    simp only [one, bind_tc_ok]
    refine spec_bind (assert_ok (show j.val < _ by simp [j0])) fun _ _ => ?_
    simpa only [bind_tc_ok] using fin (off := 3#usize) (if_pos rfl).symm
  · simp only [bind_tc_ok]
    refine spec_bind (assert_ok (by scalar_tac)) fun _ _ => ?_
    obtain ⟨off, eo, ho⟩ := spec_imp_exists (add_is (x := 1#usize) (y := j) (n := 1 + j.val) rfl (by omega))
    simpa only [eo, bind_tc_ok] using fin (off := off) (by rw [if_neg ne, ho])
theorem Site.row_spec (b : Bool) {β : Type} {f : Usize → Result β} {Q : β → Prop}
    (H : StacksAre (r.groups .row) pl.stacks → ∀ v : Usize, v.val = k.val * 2 + b.toNat → v.val / 16384 < r.groups .row → f v ⦃ Q ⦄) :
    (do let i ← 2#usize * k; let j ← lift (UScalar.cast_fromBool .Usize b); let v ← i + j; f v) ⦃ Q ⦄ := by
  have two : 2 * r.A ≤ 2883584 := units_le (small h.fits) h.fits.2.1 .row
  have hb : (UScalar.cast_fromBool .Usize b).val = b.toNat := by simp
  have : b.toNat ≤ 1 := Bool.toNat_le b
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (mul_is (n := k.val * 2) (mul_comm ..) (by omega)) fun i hi => ?_
  refine spec_bind (add_is (n := k.val * 2 + b.toNat) (by rw [hi, hb]) (by omega)) fun v hv => ?_
  exact H ⟨by simp only [Request.groups, Kind.units]; omega, h.starts, h.masks⟩ v hv (by simp only [Request.groups, Kind.units]; omega)
theorem key_spec (later : Bool) {l : Usize} (hl : l.val < 3) : pl.key k later l ⦃ a => a.val = addr r k.val (key later l.val) ⦄ :=
  row_spec h hk later fun S v hv lt => spec_mono (stacks_key S lt (by omega)) fun a e => by
    simp only [addr, Request.place, Fresh.unit, Kind.units, (r.first_eq _).1, e, hv]
theorem mask_spec {v : Usize} (hv : v.val < 5) : pl.mask k v ⦃ a => a.1.val = addr r k.val (mask v.val) ∧ a.2 = decide (3 ≤ v.val) ⦄ := by
  have e : decide (v ≥ mac.MASKS) = decide (3 ≤ v.val) := decide_eq_decide.2 (by rw [← masks_val]; rfl)
  refine row_spec h hk (decide (v ≥ mac.MASKS)) fun S y hy lt => spec_bind (rem_is masks_val (by decide)) fun g hg => ?_
  refine spec_bind (stacks_mask S lt (by omega)) fun a ea => (spec_ok _).2 ⟨?_, e⟩
  have : (decide (3 ≤ v.val)).toNat = v.val / 3 := by by_cases c : 3 ≤ v.val <;> simp [c] <;> omega
  simp only [addr, Request.place, Fresh.unit, Kind.units, (r.first_eq _).1, ea, hy, hg, e, this]
end Refine.GlazeEngine.Prog
