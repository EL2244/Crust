import Refine.GlazeJoined.Proof.Sent
import Refine.GlazeJoined.Proof.Relation.Has
/-! # Places, ranges and the test on a statement -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument

theorem rows_of {l L} (h : LayoutIs l L) : (L.rows = 70 ∨ L.rows = 82) ∧ L.block.rows = 49 ∧ L.key.rows = 76 ∧ L.pairs.length = 49 - (L.bits / 17 - 32) ∧
    (L.block.hash = 48 ∨ L.block.hash = 64) ∧ L.key.hash = L.block.hash := by
  rcases h.known with rfl | rfl <;> decide
theorem bits_at_spec' {l L} (h : LayoutIs l L) : relation.bits_at l ⦃ r => r.val = L.bits ⦄ := by
  unfold relation.bits_at
  have : l.test.rows.val ≤ 82 := by have := h.test.1; have := (rows_of h).1; omega
  have y : relation.at.Y.val = 533 := by simp [relation.at.Y]
  step as ⟨r, hr⟩
  rw [hr, y, h.test.1]; rfl
theorem end_spec' {l L} (h : LayoutIs l L) : relation.end l ⦃ r => r.val = 833 ⦄ := by
  unfold relation.end
  have a := h.block.rows; have b := h.block.width; have := (rows_of h).2.1
  step as ⟨r, hr⟩
  rw [hr, a, b, this]
theorem key_end_spec' {l L} (h : LayoutIs l L) : keyblock.end l ⦃ r => r.val = 1292 ⦄ := by
  unfold keyblock.end
  have a := h.key.rows; have b := h.key.width; have := (rows_of h).2.2.1
  step as ⟨r, hr⟩
  rw [hr, a, b, this]
theorem places_val : relation.at.KAPPA.val = 0 ∧ relation.at.NU.val = 128 ∧ relation.at.PAD.val = 132 ∧ relation.at.RADIUS.val = 133 ∧
    relation.at.SECOND.val = 134 ∧ relation.at.PHI.val = 136 ∧ relation.at.E.val = 264 ∧ relation.at.LAST.val = 268 ∧ relation.at.N1.val = 269 ∧
    relation.at.TOP.val = 270 ∧ relation.at.FIRST.val = 271 ∧ relation.at.A.val = 272 ∧ relation.at.MU.val = 529 ∧ relation.at.Y.val = 533 ∧
    short.DIM.val = 257 ∧ relation.BITS.val = 215 ∧ relation.LEAF.val = 267 ∧ relation.LATER.val = 133 ∧ relation.SHELL.val = 1 ∧
    relation.NORMED.val = 215 := by
  simp [relation.at.KAPPA, relation.at.NU, relation.at.PAD, relation.at.RADIUS, relation.at.SECOND, relation.at.PHI, relation.at.E, relation.at.LAST,
    relation.at.N1, relation.at.TOP, relation.at.FIRST, relation.at.A, relation.at.MU, relation.at.Y, short.DIM, relation.BITS, relation.LEAF,
    relation.LATER, relation.SHELL, relation.NORMED]
theorem leaf_places : ∀ i < 267, leafPlaces[i]! = if i < 257 then 272 + i else if i = 257 then 271 else if i = 258 then 134 else
    if i < 263 then 264 + i - 259 else 529 + i - 263 := by decide +kernel
theorem later_places : ∀ i < 133, laterPlaces[i]! = if i < 128 then 136 + i else [132, 133, 268, 269, 270][i - 128]! := by decide +kernel
theorem leaf_place_spec' (i : Usize) (h : i.val < 267) : relation.leaf_place i ⦃ r => r.val = leafPlaces[i.val]! ∧ r.val < 533 ⦄ := by
  unfold relation.leaf_place
  obtain ⟨-, -, -, -, p1, -, p2, -, -, -, p3, p4, p5, -⟩ := places_val
  have q := leaf_places _ h
  generalize leafPlaces[i.val]! = x at q ⊢
  rw [if_pos (show 0#usize ≤ i by scalar_tac)]
  split
  · step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac)] at q; scalar_tac
  · rw [if_neg (by scalar_tac)] at q
    split
    · rw [if_pos (by assumption)] at q; simp [p3, q]
    · rw [if_neg (by omega), if_pos (by assumption)] at q; simp [p1, q]
    · rw [if_neg (by assumption), if_neg (by assumption)] at q
      rw [if_pos (show 259#usize ≤ i by scalar_tac)]
      split
      · step as ⟨a, ha⟩
        step as ⟨r, hr⟩
        rw [if_pos (by scalar_tac)] at q; scalar_tac
      · step as ⟨a, ha⟩
        step as ⟨r, hr⟩
        rw [if_neg (by scalar_tac)] at q; scalar_tac
theorem later_place_spec' (i : Usize) (h : i.val < 133) : relation.later_place i ⦃ r => r.val = laterPlaces[i.val]! ∧ r.val < 533 ⦄ := by
  unfold relation.later_place
  obtain ⟨-, -, p1, p2, -, p3, -, p4, p5, p6, -⟩ := places_val
  have q := later_places _ h
  generalize laterPlaces[i.val]! = x at q ⊢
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
theorem groups_val : nats relation.GROUPS.val = [17, 63, 13, 13, 17, 17, 22, 20, 33] := by simp [relation.GROUPS, nats]
theorem group_spec (k : Usize) (h : k.val < 9) : Array.index_usize relation.GROUPS k ⦃ r => r.val = [17, 63, 13, 13, 17, 17, 22, 20, 33][k.val]! ⦄ := by
  step as ⟨r, hr⟩
  rw [← groups_val, hr, nats, getElem!_pos (List.map _ _) _ (by simpa using h)]; simp
theorem first_bit_spec' (k : Usize) (h : k.val ≤ 9) :
    relation.first_bit k ⦃ r => r.val = [0, 17, 80, 93, 106, 123, 140, 162, 182, 215][k.val]! ⦄ := by
  unfold relation.first_bit relation.first_bit_loop
  have step1 : ∀ j < 9, [0, 17, 80, 93, 106, 123, 140, 162, 182, 215][j]! + [17, 63, 13, 13, 17, 17, 22, 20, 33][j]! =
    [0, 17, 80, 93, 106, 123, 140, 162, 182, 215][j + 1]! ∧ [0, 17, 80, 93, 106, 123, 140, 162, 182, 215][j + 1]! ≤ 215 := by decide
  refine index_loop _ (fun j (x : Usize) => x.val = [0, 17, 80, 93, 106, 123, 140, 162, 182, 215][j]!) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' x hi e hx
    simp only [relation.first_bit_loop.body, e, bind_tc_ok]
    obtain ⟨s1, s2⟩ := step1 i.val (by omega)
    step with group_spec i (by omega) as ⟨g, hg⟩
    step as ⟨y, hy⟩
    exact ⟨y, rfl, by omega⟩
  · intro it it' x e hx
    simp only [relation.first_bit_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, hx⟩
theorem constants : relation.ROOTS = ok 224#usize ∧ relation.LAST_ROW = ok 352#usize ∧ relation.LINKS = ok 356#usize ∧
    relation.TIES = ok 360#usize ∧ relation.TESTS = ok 364#usize := by
  have add : ∀ (a b c : Usize), a.val + b.val = c.val → a + b = ok c := fun a b c e => by
    obtain ⟨z, hz, hv⟩ := spec_imp_exists (Usize.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (i := z) (j := c) (by omega)]
  have a : relation.ROOTS = ok 224#usize := by unfold relation.ROOTS; exact add _ _ _ (by rw [places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl)
  have b : relation.LAST_ROW = ok 352#usize := by unfold relation.LAST_ROW; rw [a, bind_tc_ok]; exact add _ _ _ rfl
  have c : relation.LINKS = ok 356#usize := by unfold relation.LINKS; rw [b, bind_tc_ok]; exact add _ _ _ rfl
  have d : relation.TIES = ok 360#usize := by unfold relation.TIES; rw [c, bind_tc_ok]; exact add _ _ _ rfl
  exact ⟨a, b, c, d, by unfold relation.TESTS; rw [d, bind_tc_ok]; exact add _ _ _ rfl⟩
theorem places_spec' (t : Usize) (h : t.val < 128) : keyblock.places t ⦃ r =>
    (r.1.val, r.2.1.val, r.2.2.val) = ((reach t.val).1, (reach t.val).2.1, ((reach t.val).2.2 : ℤ)) ⦄ := by
  unfold keyblock.places reach
  have f : keyblock.FIRST.val = 4 := by simp [keyblock.FIRST]
  split
  · step as ⟨b, hb⟩
    rw [if_pos (by scalar_tac), hb]; simp [keyblock.BOUNDS, f]
  · step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨e, he⟩
    rw [if_neg (by scalar_tac), he]
    simp only [keyblock.BOUNDS]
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
    simp only [Bool.and_eq_true, h0, h1, h2, h3, Input.Formed, input, numbersOf, ints_length, and_assoc]

end Refine.GlazeJoined.Rel
