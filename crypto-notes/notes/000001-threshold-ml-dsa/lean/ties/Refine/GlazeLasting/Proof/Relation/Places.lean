import Refine.GlazeLasting.Statement.Relation
import Refine.GlazeJoined.Proof.Laws
import Refine.GlazeJoined.Proof.Soft
/-! # Entries, ranges and the test on a statement -/
noncomputable section
namespace Refine.GlazeLasting.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset ControlFlow
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open glaze_proof.field (Fp)
open Glaze.Argument hiding bits Checks climb combined digest Digest distinct entry HashersIs laterPlaces layer LayoutIs leafDigest leafPlaces leafValues offsets Opens part Placed point SetupIs Shaped ShapeIs turned verify
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Rel Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs

theorem places_val : relation.at.KAPPA.val = 0 ∧ relation.at.HELD.val = 810 ∧ relation.at.PAD.val = 128 ∧ relation.at.RADIUS.val = 129 ∧
    relation.at.SECOND.val = 130 ∧ relation.at.PHI.val = 131 ∧ relation.at.E.val = 263 ∧ relation.at.LAST.val = 259 ∧ relation.at.N1.val = 260 ∧
    relation.at.TOP.val = 261 ∧ relation.at.FIRST.val = 262 ∧ relation.at.A.val = 338 ∧ relation.at.MU.val = 264 ∧ relation.at.Y.val = 268 ∧
    glaze_joined.short.DIM.val = 257 ∧ relation.at.BITS.val = 595 ∧ relation.LEAF.val = 264 ∧ relation.LATER.val = 133 ∧ relation.SHELL.val = 1 ∧
    relation.at.END.val = 2096 ∧ relation.FACTORS.val = 131 ∧ relation.PAIRED.val = 6 ∧ relation.SQUARED.val = 13 := by
  simp [relation.at.KAPPA, relation.at.HELD, relation.at.PAD, relation.at.RADIUS, relation.at.SECOND, relation.at.PHI, relation.at.E, relation.at.LAST,
    relation.at.N1, relation.at.TOP, relation.at.FIRST, relation.at.A, relation.at.MU, relation.at.Y, glaze_joined.short.DIM, relation.at.BITS, relation.LEAF,
    relation.LATER, relation.SHELL, relation.at.END, relation.FACTORS, relation.PAIRED, relation.SQUARED]
theorem test_eq : relation.TEST = glaze_joined.form.NARROW.test := by unfold relation.TEST; rfl
theorem test_rows : relation.TEST.rows.val = 70 ∧ relation.TEST.z_bits.val = 26 := by rw [test_eq]; exact ⟨narrow_is.test.1, narrow_is.test.2.2.2.1⟩
theorem constants : relation.ROOTS = ok 224#usize ∧ relation.LAST_ROW = ok 352#usize ∧ relation.LINKS = ok 356#usize ∧ relation.TESTS = ok 360#usize ∧
    relation.HATS = ok 430#usize ∧ relation.DIGITS = ok 558#usize ∧ relation.CONSTRAINTS = ok 1844#usize ∧ relation.BITS = ok 215#usize ∧
    relation.NORMED = ok 215#usize := by
  have add : ∀ (a b c : Usize), a.val + b.val = c.val → a + b = ok c := fun a b c e => by
    obtain ⟨z, hz, hv⟩ := spec_imp_exists (Usize.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (i := z) (j := c) (by omega)]
  have sub : ∀ (a b c : Usize), a.val = b.val + c.val → a - b = ok c := fun a b c e => by
    obtain ⟨z, hz, hv⟩ := spec_imp_exists (Usize.sub_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (i := z) (j := c) (by omega)]
  obtain ⟨-, ph, -, -, -, -, -, -, -, -, -, -, -, -, -, pb, -, -, -, pe, -⟩ := places_val
  have z : relation.BITS = ok 215#usize := by unfold relation.BITS; exact sub _ _ _ (by rw [ph, pb]; rfl)
  have y : relation.NORMED = ok 215#usize := by unfold relation.NORMED; exact z
  have a : relation.ROOTS = ok 224#usize := by unfold relation.ROOTS; rw [y, bind_tc_ok]; exact add _ _ _ rfl
  have b : relation.LAST_ROW = ok 352#usize := by unfold relation.LAST_ROW; rw [a, bind_tc_ok]; exact add _ _ _ rfl
  have c : relation.LINKS = ok 356#usize := by unfold relation.LINKS; rw [b, bind_tc_ok]; exact add _ _ _ rfl
  have d : relation.TESTS = ok 360#usize := by unfold relation.TESTS; rw [c, bind_tc_ok]; exact add _ _ _ rfl
  have e : relation.HATS = ok 430#usize := by unfold relation.HATS; rw [d, bind_tc_ok]; exact add _ _ _ (by rw [test_rows.1]; rfl)
  have f : relation.DIGITS = ok 558#usize := by unfold relation.DIGITS; rw [e, bind_tc_ok]; exact add _ _ _ rfl
  refine ⟨a, b, c, d, e, f, ?_, z, y⟩
  unfold relation.CONSTRAINTS
  rw [f, bind_tc_ok, add _ _ 2654#usize (by rw [pe]; rfl), bind_tc_ok]
  exact sub _ _ _ (by rw [ph]; rfl)

/-! ## Calls whose code is that of glaze-joined -/
theorem residues_eq : relation.residues = glaze_joined.relation.residues := rfl
theorem at_roots_eq : relation.at_roots = glaze_joined.relation.at_roots := rfl
theorem back_from_roots_eq : relation.back_from_roots = glaze_joined.relation.back_from_roots := rfl
theorem whole_eq : relation.whole = glaze_joined.relation.whole := rfl
theorem add_columns_eq : relation.add_columns = glaze_joined.relation.add_columns := rfl
theorem equal_eq : relation.equal = glaze_joined.relation.equal := rfl
theorem rotate_eq : relation.rotate = glaze_joined.relation.rotate := rfl
theorem back_eq : relation.back = glaze_joined.relation.back := rfl
theorem with_mask_eq : relation.with_mask = glaze_joined.relation.with_mask := rfl
theorem groups_eq : relation.GROUPS = glaze_joined.relation.GROUPS := by unfold relation.GROUPS glaze_joined.relation.GROUPS; rfl
theorem first_bit_eq : relation.first_bit = glaze_joined.relation.first_bit := by
  unfold relation.first_bit relation.first_bit_loop relation.first_bit_loop.body; rw [groups_eq]; rfl
theorem group_spec (k : Usize) (h : k.val < 9) : Array.index_usize relation.GROUPS k ⦃ r => r.val = [17, 63, 13, 13, 17, 17, 22, 20, 33][k.val]! ⦄ :=
  groups_eq ▸ GlazeJoined.Rel.group_spec k h
theorem first_bit_spec' (k : Usize) (h : k.val ≤ 9) :
    relation.first_bit k ⦃ r => r.val = [0, 17, 80, 93, 106, 123, 140, 162, 182, 215][k.val]! ⦄ := first_bit_eq ▸ GlazeJoined.Rel.first_bit_spec' k h

/-! ## Entries -/
theorem leaf_entries : ∀ i < 264, leafEntries[i]! = if i < 257 then 338 + i else if i = 257 then 262 else if i = 258 then 130 else 263 + i - 259 := by
  decide +kernel
theorem later_entries : ∀ i < 133, laterEntries[i]! = if i < 128 then 131 + i else [128, 129, 259, 260, 261][i - 128]! := by decide +kernel
theorem leaf_entry_spec (i : Usize) (h : i.val < 264) : relation.leaf_entry i ⦃ r => r.val = leafEntries[i.val]! ∧ r.val < 595 ⦄ := by
  unfold relation.leaf_entry
  obtain ⟨-, -, -, -, p1, -, p2, -, -, -, p3, p4, p5, -⟩ := places_val
  have q := leaf_entries _ h
  generalize leafEntries[i.val]! = x at q ⊢
  rw [if_pos (show 0#usize ≤ i by scalar_tac)]
  split
  · step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac)] at q; scalar_tac
  · rw [if_neg (by scalar_tac)] at q
    split
    · rw [if_pos (by assumption)] at q; simp [p3, q]
    · rw [if_neg (by omega), if_pos (by assumption)] at q; simp [p1, q]
    · rw [if_neg (by assumption), if_neg (by assumption)] at q
      step as ⟨a, ha⟩
      step as ⟨r, hr⟩
      scalar_tac
theorem later_entry_spec (i : Usize) (h : i.val < 133) : relation.later_entry i ⦃ r => r.val = laterEntries[i.val]! ∧ r.val < 595 ⦄ := by
  unfold relation.later_entry
  obtain ⟨-, -, p1, p2, -, p3, -, p4, p5, p6, -⟩ := places_val
  have q := later_entries _ h
  generalize laterEntries[i.val]! = x at q ⊢
  split
  · step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac)] at q; scalar_tac
  · step as ⟨a, ha⟩
    step as ⟨r, hr⟩
    rw [if_neg (by scalar_tac), show i.val - 128 = a.val by scalar_tac] at q
    have b : a.val < 5 := by scalar_tac
    have hr' : r = [relation.at.PAD, relation.at.RADIUS, relation.at.LAST, relation.at.N1, relation.at.TOP][a.val]! := by
      rw [hr, getElem!_pos [relation.at.PAD, relation.at.RADIUS, relation.at.LAST, relation.at.N1, relation.at.TOP] _ b]; rfl
    clear hr
    generalize a.val = k at b q hr'
    interval_cases k <;> simp [*]
theorem digits_spec (t : Usize) (h : t.val < 128) : relation.digits t ⦃ r => r.1.val = (reach t.val).1 + 806 ∧ r.2.1.val = (reach t.val).2.1 ∧
    r.2.2.val = (reach t.val).2.2 ⦄ := by
  unfold relation.digits reach
  have f := places_val.2.1
  split
  · step as ⟨b, hb⟩
    rw [if_pos (by scalar_tac), hb]; simp [relation.BOUNDS, f]
  · step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨e, he⟩
    rw [if_neg (by scalar_tac), he]
    simp only [relation.BOUNDS]
    exact ⟨by scalar_tac, rfl, by simp⟩
theorem well_formed_spec' (s : relation.Statement) : relation.well_formed s ⦃ b => b = true ↔ (input s).Formed ⦄ := by
  unfold relation.well_formed relation.well_formed_loop
  have d := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sh : ∀ k : ℕ, k < 63 → ∀ y : I32, y.val = k → (1#i64 <<< y : Result I64) ⦃ r => r.val = 2 ^ k ⦄ := fun k hk y hy => by
    step as ⟨r, hr⟩
    rw [hr, show y.val.toNat = k by simp [hy]]
    simp only [I64.size, I64.numBits, IScalarTy.numBits]
    interval_cases k <;> decide +kernel
  have mb : relation.MOST_B.val = 45200 := by simp [relation.MOST_B]
  have mn : relation.MOST_N1.val = 1120700 := by simp [relation.MOST_N1]
  step as ⟨n, hn⟩
  rw [d] at hn
  refine spec_bind (Pₘ := fun x : Bool => x = true ↔ s.rotation.length = 257 * 257 ∧ s.shifts.val[0]!.val < 32 ∧ s.shifts.val[1]!.val < 32) ?_ fun b0 h0 => ?_
  · split
    · step as ⟨x, hx⟩
      split
      · step as ⟨y, hy⟩
        simp_all <;> scalar_tac
      · simp_all <;> scalar_tac
    · simp_all <;> scalar_tac
  refine spec_bind (Pₘ := fun x : Bool => x = true ↔ 0 < s.numbers.m0.val ∧ s.numbers.m0.val < 2 ^ 7 ∧ 0 ≤ s.numbers.m1.val ∧
    s.numbers.m1.val < 2 ^ 11 ∧ 0 < s.numbers.b.val ∧ s.numbers.b.val ≤ 45200) ?_ fun b1 h1 => ?_
  · split
    · step with sh 7 (by norm_num) 7#i32 rfl as ⟨x, hx⟩
      split
      · split
        · step with sh 11 (by norm_num) 11#i32 rfl as ⟨y, hy⟩
          split
          · split <;> simp only [spec_ok, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> scalar_tac
          · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
        · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
      · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
    · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
  step with sh 40 (by norm_num) 40#i32 rfl as ⟨x, hx⟩
  step as ⟨y, hy⟩
  refine spec_bind (Pₘ := fun x : Bool => x = true ↔ |s.numbers.constant.val| < 2 ^ 40) ?_ fun b2 h2 => ?_
  · rw [abs_lt]
    split
    · step with sh 40 (by norm_num) 40#i32 rfl as ⟨z, hz⟩
      scalar_tac
    · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
  refine spec_bind (Pₘ := fun x : Bool => x = true ↔ 0 < s.numbers.slack.val ∧ s.numbers.slack.val < 2 ^ 32 ∧ 0 < s.numbers.n1.val ∧
    s.numbers.n1.val ≤ 1120700) ?_ fun b3 h3 => ?_
  · split
    · step with sh 32 (by norm_num) 32#i32 rfl as ⟨z, hz⟩
      split
      · split <;> simp only [spec_ok, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> scalar_tac
      · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
    · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
  refine spec_mono (all_loop _ (fun j => |s.c.val[j]!.val| ≤ 1) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' x _ hi e
    have hi : i.val < 256 := hi
    simp only [relation.well_formed_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have q : s.c.val[i.val]! = u := by rw [hu, getElem!_pos s.c.val _ (by simpa using hi)]
    rw [q, abs_le]
    split
    · step as ⟨u', hu'⟩
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, hu', ← hu]
      exact and_congr_right fun _ => by scalar_tac
    · simp only [bind_tc_ok, spec_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.and_false, Bool.false_eq_true, false_iff]; scalar_tac
  · intro it it' x e
    simp [relation.well_formed_loop.body, e]
  · have c : (∀ j, (0#usize).val ≤ j → j < (256#usize).val → |s.c.val[j]!.val| ≤ 1) ↔ ∀ x ∈ ip s.c, |x| ≤ 1 := by
      refine ⟨fun h x m => ?_, fun h j _ hj => h _ ?_⟩
      · obtain ⟨j, rfl⟩ := Vector.mem_ofFn.1 m
        exact h j (Nat.zero_le _) j.2
      · exact Vector.mem_ofFn.2 ⟨⟨j, hj⟩, rfl⟩
    rw [hr, c]
    simp only [Bool.and_eq_true, h0, h1, h2, h3, Merged.Input.Formed, input, ints_length, and_assoc]
/-- The numbers of a statement that is well formed. -/
theorem formed_numbers {s : relation.Statement} (hf : (input s).Formed) :
    (0 < s.numbers.n1.val ∧ s.numbers.n1.val < 2 ^ 32 ∧ 0 < s.numbers.slack.val ∧ s.numbers.slack.val < 2 ^ 32) ∧
    s.shifts.val[0]!.val < 32 ∧ s.shifts.val[1]!.val < 32 ∧ |s.numbers.m0.val| < 2 ^ 32 ∧ |s.numbers.m1.val| < 2 ^ 32 ∧
    (0 < s.numbers.b.val ∧ s.numbers.b.val ≤ 45200) ∧ |s.numbers.constant.val| < 2 ^ 40 ∧ s.rotation.val.length = 257 * 257 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, -⟩ := hf
  simp only [input, ints_length] at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  refine ⟨by omega, f2, f3, ?_, ?_, ⟨f8, f9⟩, f10, f1⟩ <;> rw [abs_lt] <;> omega
def reachOf (n : relation.Numbers) (k : ℕ) : ℕ :=
  if k = 6 then (2 * n.n1.val).toNat else if k = 8 then (2 * n.slack.val).toNat else 2 ^ countOf k - 1
theorem reach_spec (n : relation.Numbers) (hn : 0 < n.n1.val ∧ n.n1.val < 2 ^ 32 ∧ 0 < n.slack.val ∧ n.slack.val < 2 ^ 32) (k : Usize) (hk : k.val < 9 ∧ k.val ≠ 1) :
    relation.reach n k ⦃ r => r.val = reachOf n k.val ∧ r.val < 2 ^ 40 ⦄ := by
  unfold relation.reach reachOf
  split
  · step as ⟨x, hx⟩
    have : (x.val : ℤ) = n.n1.val := by rw [hx, IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
    step as ⟨y, hy⟩
    rw [if_pos (by assumption)]; omega
  · step as ⟨x, hx⟩
    have : (x.val : ℤ) = n.slack.val := by rw [hx, IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
    step as ⟨y, hy⟩
    rw [if_neg (by omega), if_pos (by assumption)]; omega
  · rw [if_neg (by assumption), if_neg (by assumption)]
    step with group_spec k hk.1 as ⟨c, hc⟩
    have : ∀ j < 9, j ≠ 1 → countOf j ≤ 33 := by decide
    have b : c.val ≤ 33 := hc ▸ this _ hk.1 hk.2
    step as ⟨x, hx⟩
    have p : 2 ^ c.val ≤ 2 ^ 33 := Nat.pow_le_pow_right (by norm_num) b
    have : x.val = 2 ^ c.val := by rw [hx, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega
    have := Nat.one_le_two_pow (n := c.val)
    step as ⟨y, hy⟩
    rw [countOf, ← hc]; omega
theorem add_range_spec (on : Slice Fp) (B : ℕ → F) (h : Has on.val 215 B) (n : relation.Numbers)
    (hn : 0 < n.n1.val ∧ n.n1.val < 2 ^ 32 ∧ 0 < n.slack.val ∧ n.slack.val < 2 ^ 32) (k : Usize) (hk : k.val < 9 ∧ k.val ≠ 1) (g : Fp) (hg : Canon g) :
    relation.add_range on n k g ⦃ r => Has r.val 215 (B + spreadOn (firstOf k.val) (countOf k.val) (reachOf n k.val) (fp g)) ⦄ := by
  unfold relation.add_range relation.add_range_loop
  step with group_spec k hk.1 as ⟨c, hc⟩
  have : ∀ j < 9, j ≠ 1 → countOf j ≤ 33 ∧ firstOf j + countOf j ≤ 215 := by decide
  obtain ⟨b1, b2⟩ := this _ hk.1 hk.2
  rw [spreadOn, show countOf k.val = c.val from hc.symm] at *
  refine bump_loop (fun v : Slice Fp => v.val) _ _ B _ _ _ on h ?_ ?_
  · intro i it it' v f hi e hv
    simp only [relation.add_range_loop.body, e, bind_tc_ok]
    step with first_bit_spec' k (by omega) as ⟨a, ha⟩
    have ha : a.val = firstOf k.val := ha
    step as ⟨p, hp⟩
    step with slice_at v p hv (by omega) as ⟨u, back, o⟩
    have := o.canon
    step with reach_spec n hn k hk as ⟨R, hR, hR'⟩
    step with weight_spec R i hR' (by omega) as ⟨x, hx⟩
    step as ⟨f1, c1, v1⟩
    step as ⟨f2, c2, v2⟩
    step as ⟨f3, c3, v3⟩
    exact ⟨_, rfl, by rw [← ha, ← hp]; exact o.bump f3 _ c3 (by rw [v3, v2, v1, hx, hR])⟩
  · intro it it' v e
    simp [relation.add_range_loop.body, e]

end Refine.GlazeLasting.Rel
