import Refine.GlazeJoined.Proof.Gates.Order
import Refine.GlazeJoined.Proof.Gates.PlaceLists
/-! # src/place.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.JoinedGates.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_mpc glaze_joined
open _root_.Moulin (Fp)
open Refine.MoulinUnaided.Prog.Pl
open Refine.MoulinUnaided.Prog (LayoutIs placesOf layout_new layout_clone)
open Refine.MoulinUnaided.Wire (Wide)
open _root_.Glaze.Game.Joined.OnEngine
open _root_.Glaze.Game.Joined.OnEngine.Sign _root_.Glaze.Game.Joined.OnEngine.Fresh
open Site

variable [X : glaze_joined.Ext] {r : Request} {pl : place.Placement}
omit X in
theorem Site.small (h : Fits r) : r.n * r.A ≤ 2883584 := by
  obtain ⟨-, hn, hc, -⟩ := h
  rw [cts, r.span_all] at hc
  obtain ⟨m, e⟩ : ∃ m, r.n = m + 1 := ⟨r.n - 1, by omega⟩
  simp only [Request.groups, Kind.units, e, Nat.add_sub_cancel] at hc
  rw [e, Nat.succ_mul]; omega
omit X in
theorem Site.three_way {α : Type} {c : Usize} {x : Result (Option α)} {P : Option α → Prop} (no : c.val ≠ 64 → c.val ≠ 128 → P none)
    (yes : c.val = 64 ∨ c.val = 128 → x ⦃ P ⦄) : (if c != 128#usize then if c != 64#usize then ok none else x else x) ⦃ P ⦄ := by
  split_ifs with a b
  · exact (spec_ok _).2 (no (by scalar_tac) (by scalar_tac))
  · exact yes (by scalar_tac)
  · exact yes (by scalar_tac)
theorem new_spec (_ : Wide) (G n comb : Usize) (far : Fp) : place.Placement.new G n comb ⦃ o =>
    (o.isSome ↔ Fits ⟨n.val, G.val, far, comb.val ≠ 64⟩ ∧ (comb.val = 64 ∨ comb.val = 128)) ∧
      ∀ pl ∈ o, PlacementIs ⟨n.val, G.val, far, comb.val ≠ 64⟩ pl ⦄ := by
  generalize hr : (⟨n.val, G.val, far, comb.val ≠ 64⟩ : Request) = r
  obtain ⟨hG, hn, hw⟩ : 4 * G.val = r.A ∧ n.val = r.n ∧ decide (comb.val ≠ 64) = r.w := hr ▸ ⟨rfl, rfl, rfl⟩
  have no (h : ¬ Fits r) : (ok none : Result (Option place.Placement)) ⦃ o =>
      (o.isSome ↔ Fits r ∧ (comb.val = 64 ∨ comb.val = 128)) ∧ ∀ pl ∈ o, PlacementIs r pl ⦄ := (spec_ok _).2 ⟨by simp [h], nofun⟩
  have cap0 : Array.index_usize place.CAPS 0#usize ⦃ x => x.val = 176 ⦄ := spec_mono (array_at _ (by decide)) fun _ e => by rw [e]; unfold place.CAPS; rfl
  have cap1 : Array.index_usize place.CAPS 1#usize ⦃ x => x.val = 192 ⦄ := spec_mono (array_at _ (by decide)) fun _ e => by rw [e]; unfold place.CAPS; rfl
  have e2 : @place.Placement.new_loop2 = @place.Placement.new_loop0 := rfl
  have e3 : @place.Placement.new_loop3 = @place.Placement.new_loop1 := rfl
  unfold place.Placement.new
  rw [e2, e3]
  refine spec_bind cap0 fun c hc => spec_bind (mul_is (n := 2883584) (by rw [hc, slots_val]) (by norm_num)) fun m hm => ?_
  refine ite_spec (fun c => no fun h => by have := h.1; scalar_tac) fun pos => ?_
  have pos : 0 < G.val := by scalar_tac
  refine ite_spec (fun c => no fun h => ?_) fun le => ite_spec (fun c => no fun h => by have := h.2.1; scalar_tac) fun three => ?_
  · have := small h; have := Nat.le_mul_of_pos_left r.A (show 0 < r.n by have := h.2.1; omega); scalar_tac
  have three : 3 ≤ r.n := by scalar_tac
  refine spec_bind (div_is rfl pos) fun d hd => ite_spec (fun c => no fun h => ?_) fun most => three_way (fun a b => ⟨by simp [a, b], nofun⟩) fun cb => ?_
  · have c : d.val < n.val := c
    rw [hd, hm, hn, Nat.div_lt_iff_lt_mul pos] at c
    have := small h
    rw [← hG, Nat.mul_left_comm] at this; omega
  have most : r.n * r.A ≤ 11534336 := by
    have := (Nat.le_div_iff_mul_le pos).1 (show r.n ≤ 2883584 / G.val by rw [← hm, ← hd, ← hn]; exact not_lt.1 most)
    rw [← hG, Nat.mul_left_comm]; omega
  have two : 1 * r.A ≤ 11534336 := units_le (w := r.w) most three .plain
  have top23 : r.n ≤ 11534336 := (Nat.le_mul_of_pos_right _ (by omega)).trans most
  have wide : (UScalar.cast_fromBool .Usize (comb = 128#usize)).val = r.w.toNat := by
    rw [← hw]; rcases cb with e | e <;> simp [e, UScalar.eq_equiv]
  have w1 := r.w.toNat_le
  refine spec_bind (mul_is (n := r.A) hG (by omega)) fun A hA => ?_
  simp only [Std.lift, bind_tc_ok]
  generalize UScalar.cast_fromBool .Usize (comb = 128#usize) = w at wide ⊢
  refine spec_bind (sub_is (n := r.n - 1) (by simp; omega)) fun i2 h2 => spec_bind (mul_is (n := 2 * r.w.toNat) (by rw [wide]; rfl) (by omega)) fun i3 h3 => ?_
  refine spec_bind (add_is (n := 3 + 2 * r.w.toNat) (by rw [h3]; rfl) (by omega)) fun i4 h4 => spec_bind (ceil_is slots_val (by decide)) fun s hs => ?_
  generalize ha : (Array.make 5#usize _ _ : Shape) = a
  have sh : ShapeIs r a := fun i hi => by subst ha; interval_cases i <;> exact ⟨rfl, by first | rfl | assumption, by first | rfl | assumption⟩
  refine spec_bind (counts_spec sh hA three most (by simp [hs, hA, startAt, Request.span, Kind.all, Kind.width, Request.groups, Kind.units])) ?_
  rintro ⟨f, at'⟩ ⟨hf, hat⟩
  dsimp only at hf hat
  refine spec_bind cap0 fun c hc => ite_spec (fun c => no fun h => by have := h.2.2.1; scalar_tac) fun top => ?_
  have top : cts r ≤ 176 := by scalar_tac
  refine spec_bind (lists_spec sh hA three most hf top (by rw [kinds_one]; exact ⟨rfl, rfl⟩)) ?_
  rintro ⟨ps, os⟩ ⟨h1, h2⟩
  rw [kinds_pairs] at h1
  have len : ps.val.length = r.pairs.length := by rw [← h1, twos_len]
  refine spec_bind cap1 fun c hc => ite_spec (fun c => no fun h => by have := h.2.2.2; scalar_tac) fun few => ?_
  have fits : Fits r := ⟨by omega, three, top, by scalar_tac⟩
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
  refine spec_bind (add_is (n := 6 + r.w.toNat) (by rw [wide]; rfl) (by omega)) fun ix hix => (spec_ok _).2 ⟨by simp [fits, cb], fun pl e => ?_⟩
  cases e
  exact ⟨fits, hA, hn, hix, same ▸ l1, by rw [l2]; unfold place.TOSSES; rfl, by rw [l3]; rfl, sh, hf⟩
theorem places : Places := fun w G n comb far hn => spec_mono (new_spec w G n comb far) fun _ h => ⟨h.1.trans (and_congr_left fun _ =>
  ⟨fun f => ⟨Nat.pos_of_mul_pos_left f.1, f.2.1, hn, f.2.2⟩, fun f => ⟨Nat.mul_pos (by decide) f.1, f.2.1, f.2.2.2⟩⟩), fun pl e => let p := h.2 pl e
  ⟨p.layout.cts_eq, p.layout.pairs_eq, p.layout.ranges, p.tosses⟩⟩
theorem clone_eq (pl : place.Placement) : place.Placement.Insts.CoreCloneClone.clone pl = ok pl := by
  have a {α : Type} {n : Usize} (I : core.clone.Clone α) (hI : ∀ y, I.clone y = ok y) (x : Std.Array α n) : core.array.CloneArray.clone I x = ok x := by
    obtain ⟨s, hs, e⟩ := spec_imp_exists (core.array.CloneArray.clone_spec I x fun _ _ => hI _)
    exact e ▸ hs
  have b := a (n := 5#usize) (core.clone.CloneArray 3#usize core.clone.CloneUsize) (a core.clone.CloneUsize fun _ => rfl)
  unfold place.Placement.Insts.CoreCloneClone.clone
  simp only [Std.lift, bind_tc_ok, b, a core.clone.CloneUsize fun _ => rfl, layout_clone, core.clone.impls.CloneUsize.clone]

/-! ## Sites -/
variable (h : PlacementIs r pl)
include h
theorem Site.short : 3 ≤ pl.chain.val ∧ pl.chain.val < 2 ^ 30 := by
  have := small h.fits; have := Nat.le_mul_of_pos_right r.n h.fits.1; have := h.fits.2.1
  rw [h.chain]; omega
theorem Site.unit_spec {s : place.Sign} (hs : signOf s ∈ signs r.n r.w) :
    pl.unit_of s ⦃ x => x.1.val < 5 ∧ (kindAt x.1.val, x.2.1.val, x.2.2.val) = unitOf r.n (signOf s) ⦄ := by
  obtain ⟨h3, few⟩ := short h
  rw [← h.chain] at hs ⊢
  rcases s with i | i <;> simp only [signOf, bit_mem_signs, index_mem_signs] at hs <;>
    simp only [place.Placement.unit_of, signOf, unitOf, place.ONE, place.PAIR, place.BASE, place.UPPER, place.FOUR]
  · refine spec_bind (add_is (n := i.val + 2) rfl (by omega)) fun a ha => ite_spec (fun c => ?_) fun c => ?_
    · exact (spec_ok _).2 ⟨by simp, (if_pos (ha ▸ c)).symm⟩
    · have c : ¬ i.val + 2 < pl.chain.val := ha ▸ c
      refine spec_bind (add_is (n := i.val + 2) rfl (by omega)) fun b hb => spec_bind (sub_is (n := i.val + 2 - pl.chain.val) (by omega)) fun d hd => ?_
      exact (spec_ok _).2 ⟨by simp, by rw [if_neg c, hd]; rfl⟩
  · refine ite_spec (fun c => (spec_ok _).2 ⟨by simp, (if_pos c).symm⟩) fun c => ?_
    have c : ¬ i.val < 3 := c
    rw [if_neg c]
    split
    · exact spec_bind (sub_is (n := pl.chain.val - 2) (by simp; omega)) fun d hd => (spec_ok _).2 ⟨by simp, by rw [if_pos ‹_›, hd]; rfl⟩
    · have : i.val ≠ 3 := ‹_›
      rw [if_neg this]
      refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨by simp, (if_neg c).symm⟩
      exact spec_bind (sub_is (n := i.val - 4) (by simp; omega)) fun d hd => (spec_ok _).2 ⟨by simp, by rw [if_pos (show i.val < 6 from c), hd]; rfl⟩
theorem twins_spec {s : place.Sign} (hs : signOf s ∈ signs r.n r.w) : pl.twins s ⦃ x => let u := unitOf r.n (signOf s)
    x.val = if u.2.2 + 1 = sourcesOf u.1 then twinsOf r.w u.1 else 0 ⦄ := by
  have o := (Fresh.Used.unit h.fits.2.1 (x := source _) hs).2.1
  unfold place.Placement.twins
  refine spec_bind (unit_spec h hs) ?_
  rintro ⟨κ, u, off⟩ ⟨k5, e⟩
  dsimp only at k5 e
  have := (kind_facts r.w _ k5).2.1
  simp only [Fresh.unit, ← e] at o ⊢
  refine spec_bind (add_is (n := off.val + 1) rfl (by omega)) fun i hi => shape_at k5 (by decide) (ite_spec (fun c => ?_) fun c => (spec_ok _).2 ?_)
  · rw [if_pos (by rw [← hi, ← (h.shape _ k5).1]; exact congrArg _ c), ← (h.shape _ k5).2.1]
    exact spec_bind (array_at _ k5) fun x ex => spec_mono (array_at x (by decide)) fun _ ey => by rw [ey, ex]; rfl
  · exact (if_neg fun q => c (UScalar.eq_of_val_eq (by rw [hi, q, ← (h.shape _ k5).1]; rfl))).symm
variable {k : Usize} (hk : k.val < r.A)
include hk
/-- The place of a value x in a group of signs. -/
theorem Site.at_spec {x : Fresh} (hx : x.Used r.n r.w) {κ u off : Usize} (k5 : κ.val < 5) (e : x.unit r.n = (kindAt κ.val, u.val, off.val)) :
    pl.at κ u k off ⦃ a => a.val = addr r k.val x ⦄ := by
  have three := h.fits.2.1
  have top := h.fits.2.2.1
  obtain ⟨hu, ho, -⟩ := hx.unit three
  have lt := Request.place_lt three hk hx
  have := units_le (w := r.w) ((small h.fits).trans (by norm_num)) three (kindAt κ.val)
  obtain ⟨w0, w1, -⟩ := kind_facts r.w _ k5
  obtain ⟨e0, e1, e2⟩ := h.shape _ k5
  simp only [addr, Request.place, e] at hu ho lt ⊢
  have := Nat.mul_le_mul_left ((kindAt κ.val).units r.n r.w) (show k.val + 1 ≤ r.A from hk)
  rw [Nat.mul_succ, mul_comm _ k.val] at this
  rw [first_add] at lt ⊢
  unfold cts at top
  unfold place.Placement.at
  refine shape_at k5 (by decide) (spec_bind (mul_is (n := k.val * (kindAt κ.val).units r.n r.w) (by rw [← e2]; rfl) (by omega)) fun j hj => ?_)
  refine spec_bind (add_is (n := k.val * (kindAt κ.val).units r.n r.w + u.val) (by rw [hj]) (by omega)) fun v hv => ?_
  rw [← hv] at lt ⊢
  refine spec_bind (array_at _ k5) fun a ea => spec_bind (div_is slots_val (by decide)) fun g hg => shape_at k5 (by decide) (shape_at k5 (by decide) ?_)
  refine spec_bind (add_is (n := (kindAt κ.val).width r.w) (by rw [← w0, ← e0, ← e1]; rfl) (by omega)) fun w hw => ?_
  refine spec_bind (mul_is (n := v.val / 16384 * (kindAt κ.val).width r.w) (by rw [hg, hw]) (by omega)) fun b hb => ?_
  refine spec_bind (add_is (n := r.first (kindAt κ.val) 0 + v.val / 16384 * (kindAt κ.val).width r.w) (by rw [ea, h.first _ k5, hb]) (by omega)) fun d hd => ?_
  refine spec_bind (add_is (n := d.val + off.val) rfl (by omega)) fun y hy => ?_
  refine spec_bind (mul_is (n := 16384 * y.val) (by rw [slots_val]) (by omega)) fun z hz => ?_
  exact spec_bind (rem_is slots_val (by decide)) fun s hs => add_is (by omega) (by omega)
theorem sign_spec {s : place.Sign} (hs : signOf s ∈ signs r.n r.w) : pl.sign s k ⦃ a => a.val = addr r k.val (source (signOf s)) ⦄ := by
  unfold place.Placement.sign
  refine spec_bind (unit_spec h hs) ?_
  rintro ⟨κ, u, off⟩ ⟨k5, e⟩
  exact at_spec h hk (x := source _) hs k5 e.symm
theorem twin_spec {s : place.Sign} {j : Usize} (hs : (twin (signOf s) j.val).Used r.n r.w) :
    pl.twin s j k ⦃ a => a.val = addr r k.val (twin (signOf s) j.val) ⦄ := by
  have w1 := r.w.toNat_le
  have sg : signOf s ∈ signs r.n r.w := by rcases s with i | i <;> simp only [signOf, Fresh.Used, bit_mem_signs, index_mem_signs] at hs ⊢ <;> omega
  have facts : let u := unitOf r.n (signOf s); u.2.2 + 1 = sourcesOf u.1 ∧ j.val < twinsOf r.w u.1 ∧
      sourcesOf u.1 + j.val = if signOf s = index 2 then 3 else 1 + j.val := by
    generalize signOf s = t at hs
    rcases t with i | i <;> simp only [Fresh.Used] at hs
    · simp [unitOf, hs, sourcesOf, twinsOf]
    · obtain ⟨rfl | rfl, e⟩ | ⟨rfl | rfl, e⟩ | ⟨rfl, e', e⟩ := hs <;> simp [unitOf, sourcesOf, twinsOf] <;> omega
  unfold place.Placement.twin
  refine spec_bind (twins_spec h sg) fun i hi => spec_bind (assert_ok (show j.val < i.val by rw [hi, if_pos facts.1]; exact facts.2.1)) fun _ _ => ?_
  refine spec_bind (unit_spec h sg) ?_
  rintro ⟨κ, u, off⟩ ⟨k5, e⟩
  rw [← e] at facts
  refine shape_at k5 (by decide) (spec_bind (add_is (n := sourcesOf (kindAt κ.val) + j.val) (by rw [← (h.shape _ k5).1]; rfl) ?_) fun o ho => ?_)
  · have := kind_facts r.w _ k5; have := facts.2.1; dsimp only at *; omega
  · exact at_spec h hk hs k5 (by rw [Fresh.unit, ← e, ho]; exact congrArg (fun z => (_, _, z)) facts.2.2.symm)
omit X h hk in
theorem addr_mask (k : ℕ) : addr r k mask = k := by
  simp only [addr, Request.place, Fresh.unit, Kind.units, (r.first_eq _).1]; omega
end Refine.JoinedGates.Prog
