import Refine.Frazil.Proof.Profile.Flags
import Refine.SeedEngine.Proof.Small.Field
import Rust.Frazil.Funs.Rule
/-! # The calls that read a profile, and the rules -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile Form)
open frazil.items (Order)
open Refine.SeedEngine.Proof
open Refine.SeedEngine.Large (P)
variable {p : Profile}

/-! ## Rules and constants -/
@[step] theorem holds_spec (a b : U64) : rule.holds a b ⦃ r => r = true ⦄ := by simp [rule.holds]
theorem holds_eq (a b : U64) : rule.holds a b = ok true := rfl
@[step] theorem rule_ALL_SETS : rule.ALL_SETS ⦃ _ => True ⦄ := by unfold rule.ALL_SETS; step*
@[step] theorem rule_SIZES : rule.SIZES ⦃ _ => True ⦄ := by unfold rule.SIZES; step*
@[step] theorem rule_DISTINCT : rule.DISTINCT ⦃ _ => True ⦄ := by unfold rule.DISTINCT; step*
@[step] theorem rule_SHOWING : rule.SHOWING ⦃ _ => True ⦄ := by unfold rule.SHOWING; step*
@[step] theorem rule_FORGET : rule.FORGET ⦃ _ => True ⦄ := by unfold rule.FORGET; step*
@[step] theorem rule_REJECT_KEY : rule.REJECT_KEY ⦃ _ => True ⦄ := by unfold rule.REJECT_KEY; step*
@[step] theorem rule_KEEPER_KEY : rule.KEEPER_KEY ⦃ _ => True ⦄ := by unfold rule.KEEPER_KEY; step*
@[step] theorem rule_KIT_MARK : rule.KIT_MARK ⦃ _ => True ⦄ := by unfold rule.KIT_MARK; step*
@[step] theorem rule_DIGEST : rule.DIGEST ⦃ _ => True ⦄ := by unfold rule.DIGEST; step*
@[step] theorem rule_POSITION : rule.POSITION ⦃ _ => True ⦄ := by unfold rule.POSITION; step*
@[step] theorem rule_HIDDEN_COIN : rule.HIDDEN_COIN ⦃ _ => True ⦄ := by unfold rule.HIDDEN_COIN; step*
@[step] theorem rule_COMMIT_ONCE : rule.COMMIT_ONCE ⦃ _ => True ⦄ := by unfold rule.COMMIT_ONCE; step*
@[step] theorem rule_COVERS : rule.COVERS ⦃ _ => True ⦄ := by unfold rule.COVERS; step*
@[step] theorem rule_OTHER_COVERS : rule.OTHER_COVERS ⦃ _ => True ⦄ := by unfold rule.OTHER_COVERS; step*
@[step] theorem rule_ROW_NUMBER : rule.ROW_NUMBER ⦃ _ => True ⦄ := by unfold rule.ROW_NUMBER; step*
@[step] theorem rule_GAMMA : rule.GAMMA ⦃ _ => True ⦄ := by unfold rule.GAMMA; step*
@[step] theorem rule_FREE : rule.FREE ⦃ _ => True ⦄ := by unfold rule.FREE; step*
@[step] theorem rule_FAIR_ROUNDING : rule.FAIR_ROUNDING ⦃ _ => True ⦄ := by unfold rule.FAIR_ROUNDING; step*
@[step] theorem rule_SIGNED_FORM : rule.SIGNED_FORM ⦃ _ => True ⦄ := by unfold rule.SIGNED_FORM; step*
@[step] theorem rule_SENDERS : rule.SENDERS ⦃ _ => True ⦄ := by unfold rule.SENDERS; step*
@[step] theorem rule_SECOND_MU : rule.SECOND_MU ⦃ _ => True ⦄ := by unfold rule.SECOND_MU; step*
@[step] theorem rule_MOVE_BODY : rule.MOVE_BODY ⦃ _ => True ⦄ := by unfold rule.MOVE_BODY; step*
@[step] theorem rule_MOVE_BOUND : rule.MOVE_BOUND ⦃ _ => True ⦄ := by unfold rule.MOVE_BOUND; step*
@[step] theorem rule_SIGN : rule.SIGN ⦃ _ => True ⦄ := by unfold rule.SIGN; step*
@[simp] theorem PROFILE_BYTES_val : profile.PROFILE_BYTES.val = 5 := by simp [profile.PROFILE_BYTES]
@[simp] theorem CIRCLE_val : profile.CIRCLE.val = 22 := by simp [profile.CIRCLE]
@[simp] theorem GAMMA_val : profile.GAMMA.val = 128 := by simp [profile.GAMMA]
@[simp] theorem BOTH_val : profile.BOTH.val = 2816 := by simp [profile.BOTH]
@[simp] theorem MOST_POSITIONS_val : profile.MOST_POSITIONS.val = 16 := by simp [profile.MOST_POSITIONS]
@[simp] theorem LABEL_val : items.LABEL.val = 52 := by simp [items.LABEL]
theorem PLACES_val : profile.PLACES.val = [1280#usize, 1536#usize] := by simp [profile.PLACES]
theorem MOST_val : items.MOST.val = [128#usize, 512#usize, 128#usize] := by simp [items.MOST]
theorem places_spec (a : Usize) (ha : a.val < 2) : Array.index_usize profile.PLACES a ⦃ r => r.val = places a.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr]
  have : a.val = 0 ∨ a.val = 1 := by omega
  rcases this with e | e <;> simp [PLACES_val, e, places]
theorem places_le (a : ℕ) : 1280 ≤ places a ∧ places a ≤ 1536 := by unfold places; split_ifs <;> omega
theorem largeP_spec : seed_engine.large.P ⦃ r => r.val = P ⦄ := by
  unfold seed_engine.large.P; step*

/-! ## Tests of equality and copies -/
theorem form_eq (a b : Form) : profile.Form.Insts.CoreCmpPartialEqForm.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [profile.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, profile.Form.read_discriminant]
theorem row_eq (a b : profile.Row) : profile.Row.Insts.CoreCmpPartialEqRow.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [profile.Row.Insts.CoreCmpPartialEqRow.eq, read_discriminant, profile.Row.read_discriminant]
theorem seeds_eq (a b : profile.Seeds) : profile.Seeds.Insts.CoreCmpPartialEqSeeds.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [profile.Seeds.Insts.CoreCmpPartialEqSeeds.eq, read_discriminant, profile.Seeds.read_discriminant]
theorem fixed_eq (p : Profile) : Profile.fixed p = ok (decide (Fixed p)) := by
  unfold Profile.fixed; rw [seeds_eq]; congr
theorem fixed_loose (h : Loose p) : Profile.fixed p = ok false := by rw [fixed_eq, decide_eq_false h.loose]
@[step] theorem fixed_spec (p : Profile) : Profile.fixed p ⦃ r => (r = true ↔ Fixed p) ⦄ := by simp [fixed_eq]
theorem late_all (p : Profile) : Profile.impl.late p ⦃ r => r.val = late p ⦄ := by
  unfold Profile.impl.late late; rw [fixed_eq, bind_tc_ok]; split_ifs <;> simp_all
theorem late_loose (h : Loose p) : Profile.impl.late p = ok p.f := by unfold Profile.impl.late; simp [fixed_loose h]
theorem late_on (h : Loose p) : Profile.impl.late p ⦃ r => r = p.f ⦄ := by simp [late_loose h]
theorem signs_loose (h : Loose p) (j : Usize) : Profile.signs p j = ok true := by unfold Profile.signs; simp [fixed_loose h]
@[step] theorem form_eq_spec (a b : Form) : profile.Form.Insts.CoreCmpPartialEqForm.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by simp [form_eq]
@[step] theorem row_eq_spec (a b : profile.Row) : profile.Row.Insts.CoreCmpPartialEqRow.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by simp [row_eq]
theorem three_spec (p : Profile) : profile.Form.Insts.CoreCmpPartialEqForm.eq p.form .Three ⦃ r => (r = true ↔ Three p) ⦄ := form_eq_spec _ _
theorem two_spec (p : Profile) : profile.Form.Insts.CoreCmpPartialEqForm.eq p.form .Two ⦃ r => (r = true ↔ ¬ Three p) ⦄ :=
  spec_mono (form_eq_spec _ _) fun _ h => h.trans not_three.symm
@[step] theorem profile_clone_spec (p : Profile) : Profile.Insts.CoreCloneClone.clone p ⦃ r => r = p ⦄ := by simp [Profile.Insts.CoreCloneClone.clone]
@[step] theorem order_clone_spec (o : Order) : Order.Insts.CoreCloneClone.clone o ⦃ r => r = o ⦄ := by simp [Order.Insts.CoreCloneClone.clone]

/-! ## Numbers -/
@[step] theorem fits_spec (p : Profile) (t : seed_engine.keys.Terms) : Profile.fits p t ⦃ r => (r = true ↔ Serves t p) ⦄ := by
  obtain ⟨x, y, h, e, e'⟩ : ∃ x y, (x || y) = true ∧ seed_engine.keys.Long.Insts.CoreCmpPartialEqLong.eq t.long .Aes = ok x ∧
      seed_engine.keys.Long.Insts.CoreCmpPartialEqLong.eq t.long .Keccak = ok y := by
    cases t.long <;> simp [seed_engine.keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, seed_engine.keys.Long.read_discriminant]
  unfold Profile.fits Serves
  rw [e, e', bind_tc_ok, bind_tc_ok, if_pos h]
  split_ifs <;> simp_all
theorem all_on (h : Tabled p) : Profile.all p ⦃ r => r.val = everyone p ⦄ := by
  have := h.sizes
  have b : 2 ^ p.n.val ≤ 2 ^ 25 := Nat.pow_le_pow_right two_pos (by omega)
  have := Nat.two_pow_pos p.n.val
  unfold Profile.all everyone
  step as ⟨i, hi⟩
  have : i.val = 2 ^ p.n.val := by rw [hi, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
  step*
theorem folds_on (h : Tabled p) : Profile.folds p ⦃ r => (r = true ↔ Folds p) ⦄ := by
  have := h.sizes
  unfold Profile.folds Folds; step*
theorem small_on (h : Tabled p) : Profile.small p ⦃ e => IsSmall e (deg p) ⦄ := by
  have := h.sizes
  unfold Profile.small deg
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  exact spec_mono (of_spec j) fun _ e => by rwa [hj, hi] at e
theorem slot_on (s : Usize) (h : Tabled p) (hs : s.val < p.slots.val) :
    Profile.slot p s ⦃ r => r.val = slotAt p s.val ∧ IsE (deg p) r (slotK p s.val) ⦄ := by
  have := h.sizes; have := h.degree.2
  have key : ∀ r : U8, r.val = slotAt p s.val → r.val = slotAt p s.val ∧ IsE (deg p) r (slotK p s.val) := fun r e =>
    ⟨e, by rw [e, slotAt]; split_ifs <;> omega, by rw [e, slotK]⟩
  unfold Profile.slot
  split
  · rw [spec_ok]; exact key _ (by simp_all [slotAt])
  · step as ⟨i, hi⟩
    exact key _ (by rw [slotAt, if_neg (by scalar_tac)]; scalar_tac)
@[step] theorem ring_spec (p : Profile) (a : Usize) (ha : a.val < 2) : Profile.ring p a ⦃ r => r.val = ringBits p a.val ⦄ := by
  have plain : ∀ q : Profile, ¬ Pulls q 1 → Profile.ring q a ⦃ r => r.val = (rowOf q).n - a.val ∧ r.val ≤ 18 ⦄ := fun q c => by
    rw [Profile.ring, pulls_half, decide_eq_false c, row_eq]
    unfold rowOf
    cases q.row <;> simp only [MoulinTables.Row.n, bind_tc_ok, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false] <;> step* <;> constructor <;> scalar_tac
  unfold ringBits half
  by_cases c : Pulls p 1
  · rw [Profile.ring, pulls_half, decide_eq_true c, if_pos c]
    simp only [bind_tc_ok, if_true, levers.Profile.with_levers]
    step with plain { p with levers := 0#u8 } (pulls_none rfl 1) as ⟨i, hi, _⟩
    step as ⟨j, hj⟩
    rw [hj, hi]; rfl
  · rw [if_neg c]; exact spec_mono (plain p c) fun _ e => e.1
@[step] theorem scale_spec (p : Profile) (a : Usize) : Profile.scale p a ⦃ r => r.val = scaleOf p a.val ⦄ := by
  unfold Profile.scale scaleOf rowOf MoulinTables.Row.k₁
  cases p.row <;> simp only [MoulinTables.Row.k₂, bind_tc_ok] <;> step* <;> rw [if_neg (by scalar_tac)] <;> rfl
theorem spreads_on (h : Tabled p) : Profile.spreads p ⦃ r => (r = true ↔ Spreads p) ⦄ := by
  unfold Profile.spreads Spreads
  step with folds_on h as ⟨b, hb⟩
  split <;> simp_all
theorem held_on (h : Tabled p) : Profile.held p ⦃ r => r.val = heldBits p ⦄ := by
  unfold Profile.held heldBits
  step with folds_on h as ⟨b, hb⟩
  split
  · rw [if_pos (hb.1 ‹_›)]; exact (spec_ok _).2 CIRCLE_val
  · rw [if_neg fun c => ‹¬ _› (hb.2 c)]; exact ring_spec _ _ (by simp)
@[step] theorem factor_spec (p : Profile) : Profile.factor p ⦃ r => r.val = (rowOf p).gain ⦄ := by
  have := scale_le p
  unfold Profile.factor
  step as ⟨i, hi⟩
  have hi : i.val = scaleOf p 0 := hi
  step*
  rw [(gain_eq p).1]; scalar_tac
@[step] theorem cell_bits_spec (p : Profile) : Profile.cell_bits p ⦃ r => 2 ^ r.val = cells p ∧ 4 ≤ r.val ∧ r.val ≤ 7 ⦄ := by
  unfold Profile.cell_bits cells rowOf; cases p.row <;> simp [MoulinTables.Row.cells]
@[step] theorem cells_spec (p : Profile) : Profile.cells p ⦃ r => r.val = cells p ⦄ := by
  unfold Profile.cells
  step as ⟨i, h1, h2, h3⟩
  have := cells_mem p
  have := usize_big
  have : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨r, hr⟩
  rw [hr, Nat.one_shiftLeft, h1, Nat.mod_eq_of_lt (by scalar_tac)]
@[step] theorem ahead_spec (p : Profile) : Profile.ahead p ⦃ r => r.val = (rowOf p).k₀ ⦄ := by
  unfold Profile.ahead rowOf; rw [row_eq]; cases p.row <;> simp [MoulinTables.Row.k₀]
theorem sets_on (h : Tabled p) : Profile.sets p ⦃ r => r.val = setCount p ⦄ := by
  have := h.sizes
  have big := usize_big
  have all : Profile.sets_loop ⟨0#usize, p.f⟩ p.n 1#usize ⦃ r => r.val = p.n.val.choose p.f.val ⦄ := by
    unfold Profile.sets_loop
    refine index_loop _ (fun k (x : Usize) => x.val = p.n.val.choose k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' x hi e hx
      have b : p.n.val.choose i.val * (p.n.val - i.val) ≤ 40000000 :=
        (by decide +kernel : ∀ n ≤ 25, ∀ i < 10, n.choose i * (n - i) ≤ 40000000) _ (by omega) _ (by scalar_tac)
      simp only [Profile.sets_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step with Usize.mul_spec (x := x) (y := a) (by rw [hx, ha]; omega) as ⟨b, hb⟩
      step as ⟨c, hc⟩
      step as ⟨d, hd⟩
      exact ⟨_, rfl, by rw [hd, hb, hc, hx, ha, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]⟩
    · intro it it' x e hx
      simp only [Profile.sets_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx⟩
  unfold Profile.sets setCount
  step with all as ⟨a, ha⟩
  cases p.seeds
  · exact (spec_ok _).2 ha
  all_goals (dsimp only; split <;> rw [spec_ok] <;> split_ifs <;> first | rfl | simp_all)
theorem primes_on (h : Tabled p) : Profile.primes p ⦃ r => nats r.val = primes p ⦄ := by
  have big := usize_big
  have : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  unfold Profile.primes primes
  step with sets_on h as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hb : b.val = 2 ^ 15 := by rw [hb, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)]
  split <;> rw [spec_ok] <;> split_ifs <;> first | rfl | scalar_tac
theorem modulus_on (h : Tabled p) : Profile.modulus p ⦃ r => r.val = m₀ p ⦄ := by
  unfold Profile.modulus m₀
  step with primes_on h as ⟨a, ha⟩
  step with three_spec as ⟨b, hb⟩
  split
  · rw [if_pos (hb.1 ‹_›)]; exact largeP_spec
  · rw [if_neg (fun e => by simp_all)]
    have hl : a.val.length = 5 := a.property
    have e : ∀ i (hi : i < a.val.length), (a.val[i]).val = (primes p)[i]! := fun i hi => by
      rw [← ha]; simp [nats, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have k : (primes p)[0]! * (primes p)[1]! * (primes p)[2]! * (primes p)[3]! * (primes p)[4]! = M₀ p ∧ ∀ i < 5, (primes p)[i]! < 64 := by
      rcases primes_mem p with ⟨-, x, y⟩ | ⟨-, x, y⟩ <;> rw [x, y] <;> decide
    have m1 := Nat.mul_lt_mul'' (k.2 0 (by omega)) (k.2 1 (by omega))
    have m2 := Nat.mul_lt_mul'' m1 (k.2 2 (by omega))
    have m3 := Nat.mul_lt_mul'' m2 (k.2 3 (by omega))
    have m4 := Nat.mul_lt_mul'' m3 (k.2 4 (by omega))
    have c : ∀ x : U32, (UScalar.cast .U64 x).val = x.val := fun x => by scalar_tac
    step as ⟨x0, h0⟩
    step as ⟨y0, g0⟩
    replace g0 : y0.val = (primes p)[0]! := by rw [g0, c, h0]; exact e _ _
    step as ⟨x1, h1⟩
    step as ⟨y1, g1⟩
    replace g1 : y1.val = (primes p)[1]! := by rw [g1, c, h1]; exact e _ _
    step with U64.mul_spec (x := y0) (y := y1) (by rw [g0, g1]; scalar_tac) as ⟨z1, f1⟩
    step as ⟨x2, h2⟩
    step as ⟨y2, g2⟩
    replace g2 : y2.val = (primes p)[2]! := by rw [g2, c, h2]; exact e _ _
    step with U64.mul_spec (x := z1) (y := y2) (by rw [f1, g0, g1, g2]; scalar_tac) as ⟨z2, f2⟩
    step as ⟨x3, h3⟩
    step as ⟨y3, g3⟩
    replace g3 : y3.val = (primes p)[3]! := by rw [g3, c, h3]; exact e _ _
    step with U64.mul_spec (x := z2) (y := y3) (by rw [f2, f1, g0, g1, g2, g3]; scalar_tac) as ⟨z3, f3⟩
    step as ⟨x4, h4⟩
    step as ⟨y4, g4⟩
    replace g4 : y4.val = (primes p)[4]! := by rw [g4, c, h4]; exact e _ _
    step with U64.mul_spec (x := z3) (y := y4) (by rw [f3, f2, f1, g0, g1, g2, g3, g4]; scalar_tac) as ⟨z4, f4⟩
    rw [f4, f3, f2, f1, g0, g1, g2, g3, g4, k.1]
theorem lanes_on (h : Tabled p) : Profile.lanes p ⦃ r => r.val = lanes p ⦄ := by
  have := h.late_eq
  unfold Profile.lanes lanes
  step with late_all as ⟨a, ha⟩
  step*
theorem stored_lanes_on (h : Tabled p) : Profile.stored_lanes p ⦃ r => r.val = storedLanes p ⦄ := by
  unfold Profile.stored_lanes storedLanes
  rw [fixed_eq, bind_tc_ok]
  by_cases c : Fixed p
  · simp [c]
  · simpa [c] using lanes_on h
theorem bundles_on (h : Tabled p) : Profile.bundles p ⦃ r => r.val = bundles p ⦄ := by
  have := h.lanes_le
  unfold Profile.bundles bundles
  step with places_spec as ⟨i, hi⟩
  step with lanes_on h as ⟨l, hl⟩
  step as ⟨r, hr⟩
  rw [hr, hi, hl]; rfl
theorem wide_ceil_spec (x y : U128) (hy : 0 < y.val) : core.num.U128.div_ceil x y ⦃ r => r.val = ceilDiv x.val y.val ⦄ := by
  exact Rust.roundUp_spec x y hy
theorem first_cell_on (d : U64) (h : Tabled p) (hd : d.val < P) :
    Profile.first_cell p d ⦃ r => r.val = firstCell p d.val ∧ r.val < cells p ⦄ := by
  have hl := h.digits_le.2.2
  have hc := cells_mem p
  have hP := P_eq
  unfold Profile.first_cell firstCell
  step with largeP_spec as ⟨i, hi⟩
  step as ⟨w, hw⟩
  have hw : w.val = P := by scalar_tac
  step as ⟨c, hc'⟩
  step as ⟨g, hg⟩
  have hg : g.val = cells p := by have := usize_small; scalar_tac
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have hy : y.val = 2 ^ 40 * d.val := by
    rw [hy, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; scalar_tac)]; scalar_tac
  step as ⟨l, hl'⟩
  have hl' : l.val = p.level.val := by scalar_tac
  have b1 : l.val * w.val < 2 ^ 39 * 2 ^ 49 := Nat.mul_lt_mul'' (by omega) (by omega)
  step as ⟨z, hz⟩
  step as ⟨s, hs⟩
  have b2 : g.val * s.val ≤ 128 * 2 ^ 90 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨t, ht⟩
  step as ⟨u, hu⟩
  have hu : u.val = 2 ^ 40 * P := by
    rw [hu, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; scalar_tac)]; scalar_tac
  step with wide_ceil_spec as ⟨v, hv⟩
  have : g.val ≠ 0 := by omega
  step as ⟨r, hr⟩
  have lt : r.val < cells p := by rw [hr, hg]; exact Nat.mod_lt _ (by omega)
  have := usize_big
  have e : (UScalar.cast .Usize r).val = r.val := by
    have : r.val < 128 + 1 := by omega
    clear * - this
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    exact this.trans_le (by rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e])
  rw [e]
  exact ⟨by rw [hr, hv, ht, hu, hs, hz, hy, hg, hl', hw], lt⟩

/-! ## Arcs -/
theorem arc_on (a c : Usize) (h : Tabled p) (hb : a.val + c.val ≤ Usize.max) : Profile.arc p a c ⦃ r => r.val = arc p a.val c.val ⦄ := by
  have := h.sizes
  unfold Profile.arc Profile.arc_loop
  refine index_loop _ (fun k (x : U32) => x.val = arc p a.val k) _ _ _ _ (by simp) (by simp [arc_zero]) ?_ ?_
  · intro i it it' x hi e hx
    unfold Profile.arc_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    have lt : k.val < 25 := by rw [hk]; exact (Nat.mod_lt _ (by omega)).trans_le (by omega)
    step as ⟨b, hb⟩
    have hb : b.val = 2 ^ k.val := by
      rw [hb, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      exact (Nat.pow_lt_pow_right one_lt_two lt).trans (by simp [U32.size, U32.numBits])
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [arc_succ (by omega), ho, UScalar.val_or, hx, hb, hk, hj]⟩
  · intro it it' x e hx
    unfold Profile.arc_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem piece_on (a k : Usize) (h : Tabled p) (ha : a.val < 2) (hk : 1536 * (k.val + 1) ≤ Usize.max) :
    Profile.piece p a k ⦃ x y => x.val = cut p (places a.val) k.val ∧ y.val = cut p (places a.val) (k.val + 1) ⦄ := by
  have := h.sizes
  have := places_le a.val
  have b : places a.val * (k.val + 1) ≤ 1536 * (k.val + 1) := Nat.mul_le_mul_right _ (by omega)
  have b' : places a.val * k.val ≤ 1536 * (k.val + 1) := Nat.mul_le_mul (by omega) (by omega)
  unfold Profile.piece cut
  step with places_spec as ⟨i, hi⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step with places_spec as ⟨j, hj⟩
  step as ⟨z, hz⟩
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  exact ⟨by rw [hy, hx, hi], by rw [hv, hu, hz, hj]⟩
theorem bit_val {U a b : U32} {j : ℕ} (ha : a.val = U.val >>> j) (hb : b.val = (a &&& 1#u32).val) : b.val = (U.val.testBit j).toNat := by
  rw [hb, UScalar.val_and, ha]
  show U.val >>> j &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
@[step] theorem rising_spec (U : U32) : seed_engine.program.members U ⦃ r => nats r.val = rising U.val ⦄ := by
  unfold seed_engine.program.members seed_engine.program.members_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range k).filter U.val.testBit) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' v hj e hv
    have hj : j.val < 32 := hj
    have hl : v.val.length ≤ j.val := by rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp)
    simp only [seed_engine.program.members_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have c := bit_val ha hb
    split <;> rename_i d
    · have : U.val.testBit j.val = true := by
        have : b.val = 1 := by rw [d]; rfl
        cases g : U.val.testBit j.val <;> simp_all
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, nats_append, hv]; simp [List.range_succ, List.filter_append, this, nats]⟩
    · have : U.val.testBit j.val = false := by
        cases g : U.val.testBit j.val
        · rfl
        · exact absurd (UScalar.eq_of_val_eq (by rw [c, g]; rfl)) d
      exact (spec_ok _).2 ⟨_, rfl, by simp [hv, List.range_succ, List.filter_append, this]⟩
  · intro it it' v e hv
    simp only [seed_engine.program.members_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem testBit_arcIn (U a c j : ℕ) : (arcIn U a c).testBit j = decide (∃ i < c, (rising U)[(a + i) % (rising U).length]! = j) := by
  rw [arcIn, testBit_sum]; simp
theorem arcIn_succ (U a c : ℕ) : arcIn U a (c + 1) = arcIn U a c ||| 2 ^ (rising U)[(a + c) % (rising U).length]! := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_or, testBit_arcIn, testBit_arcIn, Nat.testBit_two_pow, ← Bool.decide_or, decide_eq_decide]
  constructor
  · rintro ⟨i, hi, e⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with x | rfl
    · exact .inl ⟨i, x, e⟩
    · exact .inr e
  · rintro (⟨i, hi, e⟩ | e)
    · exact ⟨i, by omega, e⟩
    · exact ⟨c, by omega, e⟩
theorem rising_pos {U : ℕ} (h : U ≠ 0) (hU : U < 2 ^ 32) : 0 < (rising U).length := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
  refine List.length_pos_of_mem (a := j) (mem_rising.2 ⟨?_, hj⟩)
  by_contra c
  rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at hj
  cases hj
/-- An arc among the members of a set. -/
theorem arc_in_on (U : U32) (a c : Usize) (hb : a.val + c.val ≤ Usize.max) (hU : c.val ≠ 0 → U.val ≠ 0) :
    Profile.arc_in U a c ⦃ r => r.val = arcIn U.val a.val c.val ⦄ := by
  unfold Profile.arc_in Profile.arc_in_loop
  step as ⟨l, hl⟩
  have len : l.val.length = (rising U.val).length := by rw [← hl, nats_length]
  have same : (if l.val.isEmpty then ok 0#usize else ok c : Result Usize) = ok c := by
    split <;> rename_i e
    · by_contra z
      have := rising_pos (hU fun k => z (congrArg ok (UScalar.eq_of_val_eq k.symm))) (by scalar_tac)
      rw [← len, List.isEmpty_iff.1 e] at this
      cases this
    · rfl
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, same]
  refine index_loop _ (fun k (x : U32) => x.val = arcIn U.val a.val k) _ _ _ _ (by simp) (by simp [arcIn]) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < c.val := hi
    have pos := rising_pos (hU (by omega)) (by scalar_tac)
    simp only [Profile.arc_in_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    have lt : k.val < l.val.length := by rw [hk]; exact Nat.mod_lt _ (by simp; omega)
    step as ⟨m, hm⟩
    have em : m.val = (rising U.val)[(a.val + i.val) % (rising U.val).length]! := by
      rw [← len, ← hj, show j.val % l.val.length = k.val by rw [hk]; simp, ← hl, hm]
      simp [nats, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem lt]
    have m32 : m.val < 32 := by
      rw [em, getElem!_pos (rising U.val) _ (Nat.mod_lt _ pos)]; exact (mem_rising.1 (List.getElem_mem _)).1
    step as ⟨b, hb⟩
    have hb : b.val = 2 ^ m.val := by
      rw [hb, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      exact (Nat.pow_lt_pow_right one_lt_two m32).trans_le (by simp [U32.size, U32.numBits])
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [arcIn_succ, ho, UScalar.val_or, hx, hb, em]⟩
  · intro it it' x e hx
    simp only [Profile.arc_in_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem arc_in_zero (a c : Usize) : Profile.arc_in 0#u32 a c ⦃ r => r.val = 0 ⦄ := by
  unfold Profile.arc_in Profile.arc_in_loop
  step as ⟨l, hl⟩
  have none : l.val = [] := List.map_eq_nil_iff.1 (hl.trans (by decide))
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, none, List.isEmpty_nil, if_true]
  refine index_loop _ (fun _ (x : U32) => x.val = 0) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp at hi) fun it it' x e hx => ?_
  simp only [Profile.arc_in_loop.body, e, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem arcIn_everyone (h : Tabled p) (a c : ℕ) : arcIn (everyone p) a c = arc p a c := by
  have := h.sizes
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [testBit_arcIn, testBit_arc, rising_everyone (by omega), List.length_range, decide_eq_decide]
  have e : ∀ i, (List.range p.n.val)[(a + i) % p.n.val]! = (a + i) % p.n.val := fun i => by
    rw [getElem!_pos _ _ (by simpa using Nat.mod_lt _ (by omega))]; simp
  simp only [e]
  exact ⟨fun ⟨i, hi, x⟩ => ⟨x ▸ Nat.mod_lt _ (by omega), i, hi, x⟩, fun x => x.2⟩
theorem panel_on (a x k : Usize) (h : Loose p) (ha : a.val < 2) (hb : x.val + k.val + 32 ≤ Usize.max) :
    Profile.panel p a x k ⦃ r => r.val = panel p a.val x.val k.val ⦄ := by
  have := h.sizes
  have := h.panels_le _ ha
  unfold Profile.panel panel
  rw [if_neg h.loose]
  simp only [fixed_loose h, bind_tc_ok, Bool.false_eq_true, if_false]
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  have hc : c.val = panelSize p a.val := by
    have := p.panels.property
    rw [hc, panelSize]; simp [nats, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show a.val < p.panels.val.length by scalar_tac)]
  exact spec_mono (arc_on i c h (by omega)) fun _ e => by rw [e, hi, hc]
theorem everyone_pos (h : Tabled p) : everyone p ≠ 0 := by
  have := h.sizes
  have : 2 ^ 1 ≤ 2 ^ p.n.val := Nat.pow_le_pow_right two_pos (by omega)
  unfold everyone; omega
theorem garblers_on (τ a : Usize) (h : Loose p) (hb : τ.val + 11 * a.val + 32 ≤ Usize.max) :
    Profile.garblers p τ a ⦃ r => r.val = garblers p τ.val a.val ⦄ := by
  have := h.sizes
  have b : a.val * (p.f.val + 1) ≤ a.val * 11 := Nat.mul_le_mul_left _ (by omega)
  unfold Profile.garblers garblers
  rw [if_neg h.loose]
  simp only [fixed_loose h, late_loose h, bind_tc_ok, Bool.false_eq_true, if_false, bind_assoc, uncurry_apply_pair]
  step with all_on h.toTabled as ⟨U, hU⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨c, hc⟩
  exact spec_mono (arc_in_on U k c (by rw [hk, hj, hi]; omega) fun _ => hU ▸ everyone_pos h) fun _ e => by
    rw [e, hU, arcIn_everyone h, hk, hj, hi, hc]
theorem row_panel_on (τ a : Usize) (h : Loose p) (hb : τ.val + 11 * a.val + 32 ≤ Usize.max) :
    Profile.row_panel p τ a ⦃ r => r.val = rowPanel p τ.val a.val ⦄ := by
  have := h.sizes
  have b : a.val * (p.f.val + 1) ≤ a.val * 11 := Nat.mul_le_mul_left _ (by omega)
  unfold Profile.row_panel rowPanel
  rw [if_neg h.loose]
  simp only [fixed_loose h, late_loose h, bind_tc_ok, Bool.false_eq_true, if_false, bind_assoc, uncurry_apply_pair]
  step with all_on h.toTabled as ⟨U, hU⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨d, hd⟩
  step as ⟨c, hc⟩
  exact spec_mono (arc_in_on U k c (by rw [hk, hj, hi]; omega) fun _ => hU ▸ everyone_pos h) fun _ e => by
    rw [e, hU, arcIn_everyone h, hk, hj, hi, hc, hd]

/-! ## The body of a request -/
@[step] theorem made_kits_spec (o : Order) (p : Profile) : Order.made_kits o p ⦃ r => r.val = madeKits p o ⦄ := by
  unfold Order.made_kits madeKits
  step with three_spec as ⟨b, hb⟩
  split <;> simp_all
theorem in_slot_on (count s : Usize) (h : Tabled p) (hc : count.val + 32 ≤ Usize.max) (hs : s.val < p.slots.val) :
    items.in_slot count p.slots s ⦃ r => r.val = inSlot p count.val s.val ⦄ := by
  have := h.sizes
  unfold items.in_slot inSlot
  step*
theorem order_fits_on (o : Order) (h : Tabled p) : Order.fits o p ⦃ r => (r = true ↔ Admits p o) ⦄ := by
  have := usize_big
  have m0 : Array.index_usize items.MOST 0#usize = ok 128#usize := by simp [Array.index_usize, MOST_val]
  have m1 : Array.index_usize items.MOST 1#usize = ok 512#usize := by simp [Array.index_usize, MOST_val]
  have m2 : Array.index_usize items.MOST 2#usize = ok 128#usize := by simp [Array.index_usize, MOST_val]
  obtain ⟨s, es, hs⟩ := spec_imp_exists (spreads_on h)
  have hs : s = decide (Spreads p) := by rw [Bool.eq_iff_iff, hs]; simp
  subst hs
  unfold Order.fits Admits
  simp only [m0, m1, m2, form_eq, es, bind_tc_ok, Three]
  by_cases c1 : o.attempts ≤ 128#usize <;> by_cases c2 : o.kits ≤ 512#usize <;> by_cases c3 : o.coins ≤ 128#usize <;>
    by_cases c4 : Spreads p <;> rcases (show p.form = .Three ∨ p.form = .Two by cases p.form <;> simp) with e | e <;>
    simp only [e, c1, c2, c3, c4, reduceCtorEq, decide_true, decide_false, if_true, if_false, bind_tc_ok, Bool.false_eq_true] <;>
    split <;> simp only [bind_tc_ok, Bool.false_eq_true, if_true, if_false, spec_ok] <;> (try step*) <;> (try simp_all) <;> scalar_tac

/-! ## The same calls on the eleven rows -/
@[step] theorem late_spec (h : Listed p) : Profile.impl.late p ⦃ r => r = p.f ⦄ := late_on h
@[step] theorem signs_spec (j : Usize) (h : Listed p) : Profile.signs p j ⦃ r => r = true ⦄ := by simp [signs_loose h.toLoose]
@[step] theorem spreads_spec (h : Listed p) : Profile.spreads p ⦃ r => r = false ⦄ :=
  spec_mono (spreads_on h) fun _ e => Bool.eq_false_iff.2 fun c => h.flat (e.1 c)
@[step] theorem all_spec (h : Listed p) : Profile.all p ⦃ r => r.val = everyone p ⦄ := all_on h
@[step] theorem folds_spec (h : Listed p) : Profile.folds p ⦃ r => (r = true ↔ Folds p) ⦄ := folds_on h
@[step] theorem small_spec (h : Listed p) : Profile.small p ⦃ e => IsSmall e (deg p) ⦄ := small_on h
@[step] theorem slot_spec (s : Usize) (h : Listed p) (hs : s.val < p.slots.val) :
    Profile.slot p s ⦃ r => r.val = slotAt p s.val ∧ IsE (deg p) r (slotK p s.val) ⦄ := slot_on s h hs
@[step] theorem held_spec (h : Listed p) : Profile.held p ⦃ r => r.val = heldBits p ⦄ := held_on h
@[step] theorem primes_spec (h : Listed p) : Profile.primes p ⦃ r => nats r.val = primes p ⦄ := primes_on h
@[step] theorem modulus_spec (h : Listed p) : Profile.modulus p ⦃ r => r.val = m₀ p ⦄ := modulus_on h
@[step] theorem lanes_spec (h : Listed p) : Profile.lanes p ⦃ r => r.val = lanes p ⦄ := lanes_on h
@[step] theorem stored_lanes_spec (h : Listed p) : Profile.stored_lanes p ⦃ r => r.val = lanes p ⦄ := h.stored ▸ stored_lanes_on h
@[step] theorem bundles_spec (h : Listed p) : Profile.bundles p ⦃ r => r.val = bundles p ⦄ := bundles_on h
@[step] theorem first_cell_spec (d : U64) (h : Listed p) (hd : d.val < P) :
    Profile.first_cell p d ⦃ r => r.val = firstCell p d.val ∧ r.val < cells p ⦄ := first_cell_on d h hd
@[step] theorem arc_spec (a c : Usize) (h : Listed p) (hb : a.val + c.val ≤ Usize.max) :
    Profile.arc p a c ⦃ r => r.val = arc p a.val c.val ⦄ := arc_on a c h hb
@[step] theorem piece_spec (a k : Usize) (h : Listed p) (ha : a.val < 2) (hk : 1536 * (k.val + 1) ≤ Usize.max) :
    Profile.piece p a k ⦃ x y => x.val = cut p (places a.val) k.val ∧ y.val = cut p (places a.val) (k.val + 1) ⦄ := piece_on a k h ha hk
@[step] theorem panel_spec (a x k : Usize) (h : Listed p) (ha : a.val < 2) (hb : x.val + k.val + 32 ≤ Usize.max) :
    Profile.panel p a x k ⦃ r => r.val = panel p a.val x.val k.val ⦄ := panel_on a x k h ha hb
@[step] theorem garblers_spec (τ a : Usize) (h : Listed p) (hb : τ.val + 11 * a.val + 32 ≤ Usize.max) :
    Profile.garblers p τ a ⦃ r => r.val = garblers p τ.val a.val ⦄ := garblers_on τ a h hb
@[step] theorem row_panel_spec (τ a : Usize) (h : Listed p) (hb : τ.val + 11 * a.val + 32 ≤ Usize.max) :
    Profile.row_panel p τ a ⦃ r => r.val = rowPanel p τ.val a.val ⦄ := row_panel_on τ a h hb
@[step] theorem in_slot_spec (count s : Usize) (h : Listed p) (hc : count.val + 32 ≤ Usize.max) (hs : s.val < p.slots.val) :
    items.in_slot count p.slots s ⦃ r => r.val = inSlot p count.val s.val ⦄ := in_slot_on count s h hc hs
@[step] theorem order_fits_spec (o : Order) (h : Listed p) : Order.fits o p ⦃ r => (r = true ↔ Admits p o) ⦄ := order_fits_on o h

/-! ## Bytes -/
theorem le_mod (n x : ℕ) : le n (x % 256 ^ n) = le n x := by
  refine List.map_congr_left fun i hi => Fin.ext ?_
  have hi := List.mem_range.1 hi
  simp only [Fin.val_ofNat]
  rw [show 256 ^ n = 256 ^ i * (256 * 256 ^ (n - i - 1)) by rw [← pow_succ', ← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_mod]
theorem cast8 (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, ← le_mod 1 x.val]; congr 1; scalar_tac
theorem cast16 (x : Usize) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 x)).val = le 2 x.val := by
  rw [u16_to_le, ← le_mod 2 x.val]; congr 1; scalar_tac
@[step] theorem order_encode_spec (o : Order) : Order.encode o ⦃ r => bytes r.val = orderBytes o ∧ r.val.length = 8 ⦄ := by
  have := usize_big
  unfold Order.encode
  simp only [lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun a ha => ?_
  have la : a.val.length = 2 := by simp [ha]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun b hb => ?_
  have lb : b.val.length = 4 := by simp [hb, la]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun c hc => ?_
  have lc : c.val.length = 6 := by simp [hc, lb]
  refine spec_mono (extend_spec _ _ (by simp; omega)) fun d hd => ?_
  refine ⟨?_, by simp [hd, lc]⟩
  rw [hd, hc, hb, ha]
  simp only [bytes_append, to_slice_val, cast16, with_capacity_val, List.nil_append, orderBytes, ← cast8]
  cases o.short <;> simp [le] <;> rfl

end Refine.Frazil.Proof
