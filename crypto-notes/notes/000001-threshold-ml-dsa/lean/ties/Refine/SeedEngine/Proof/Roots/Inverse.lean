import Refine.SeedEngine.Proof.Roots.Logs
import Refine.SeedEngine.Proof.Roots.Powers
/-! # Inverses of square roots, and the test of cubes -/
noncomputable section
namespace Refine.SeedEngine.Proof.Roots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine

theorem or_bit {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a ||| b ≤ 1 ∧ (a ||| b = 1 ↔ a = 1 ∨ b = 1) := by
  interval_cases a <;> interval_cases b <;> decide
theorem sign_spec {a b c : U32} {v w : Fq} (ha : IsQ a v) (hb : IsQ b w) (hc : c.val = 4190208) :
    (if b > c then mldsa.ring.Q - a else ok a) ⦃ r => v ≠ 0 → IsQ r (if 4190208 < w.val then -v else v) ⦄ := by
  have hq := Q_val
  have l : a.val < 8380417 := ha.1
  rw [← isQ_val hb, ← hc]
  split
  · rename_i t
    rw [if_pos (nums.1 _ _ |>.1 t)]
    step as ⟨r, hr⟩
    have z : v ≠ 0 := ‹_›
    have : a.val ≠ 0 := fun e => z (ha.2 ▸ (res_zero ha.1).2 e)
    refine ⟨by show _ < 8380417; omega, eq_neg_of_add_eq_zero_left ?_⟩
    rw [← ha.2, res, res, ← Nat.cast_add, show r.val + a.val = q by show _ = 8380417; omega, ZMod.natCast_self]
  · rename_i t
    rw [if_neg fun u => t (nums.1 _ _ |>.2 u), spec_ok]
    exact fun _ => ha

theorem inverse_loop_spec (x : Slice U32) (hx : Red x.val) (t : roots.Logs) (ht : Table 8192 t.powers.val t.slots.val)
    (v : alloc.vec.Vec U32) (hv : Each (· ^ 511) x.val v.val) :
    roots.inverse_roots_loop ⟨0#usize, x.len⟩ x t v 0#usize ⦃ r => r.1.val.length = x.val.length ∧
      (r.2.val = 1 ↔ ∃ j < x.val.length, ¬ IsSquare (res x.val[j]!)) ∧
      ∀ j < x.val.length, IsSquare (res x.val[j]!) → IsQ r.1.val[j]! (Ring.inverse (root (res x.val[j]!))) ⦄ := by
  unfold roots.inverse_roots_loop
  refine index_loop _ (fun k s => s.1.val.length = x.val.length ∧ s.2.val ≤ 1 ∧ (s.2.val = 1 ↔ ∃ j < k, ¬ IsSquare (res x.val[j]!)) ∧
    (∀ j, k ≤ j → j < x.val.length → IsQ s.1.val[j]! (res x.val[j]! ^ 511)) ∧
    ∀ j < k, IsSquare (res x.val[j]!) → IsQ s.1.val[j]! (Ring.inverse (root (res x.val[j]!)))) _ _ _ _ (by simp)
    ⟨hv.1, by simp, by simp, fun j _ hj => hv.2 j hj, fun j hj => by simp at hj⟩ ?_ ?_
  · rintro i it it' ⟨w, odd⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have hi : i.val < x.val.length := by simpa using hi
    have hi' : i.val < w.val.length := by omega
    have y := red_get hx hi
    have u := h4 _ le_rfl hi
    simp only [roots.inverse_roots_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, sget x i hi, vget w i hi', vmut w i hi', lift]
    split
    · rename_i z
      have z : res x.val[i.val]! ≠ 0 := fun c => (bne_val ..).1 z ((res_zero y.1).1 c)
      obtain ⟨j, hj, ej⟩ := member z
      refine spec_bind (mulq u u) fun a ha => spec_bind (mulq y ha) fun b hb => ?_
      refine spec_bind (of_spec t b ht hj (ej ▸ hb)) fun l ⟨l1, l2⟩ => ?_
      rw [ej] at l2
      step as ⟨m, hm⟩
      step as ⟨n, hn⟩
      step as ⟨n1, hn1⟩
      step as ⟨n2, hn2⟩
      have en : n2.val = (8192 - l.val / 2) % 8192 := by omega
      have lt : n2.val < 8192 := by omega
      have p := ht.pow _ lt
      simp only [vget' t.powers n2 (by rw [ht.len]; exact lt), bind_tc_ok]
      rw [en] at p
      rw [en]
      refine spec_bind (mulq u p) fun c hc => spec_bind (mulq y hc) fun d hd => ?_
      have hq := Q_val
      step as ⟨g, hg⟩
      refine spec_bind (sign_spec hc hd (by omega)) fun s hs => ?_
      obtain ⟨o1, o2⟩ := or_bit h2 (show m.val ≤ 1 by omega)
      have sq : m.val = 1 ↔ ¬ IsSquare (res x.val[i.val]!) :=
        ⟨fun a b => by have := even_of_square z b l2; omega, fun a => by
          by_contra c; exact a (square_of (inverts (by omega) l1 l2))⟩
      refine (spec_ok ..).2 ⟨_, rfl, by simpa using h1, by dsimp only; rwa [UScalar.val_or], ?_, fun k k1 k2 => ?_, fun k k1 k2 => ?_⟩
      · dsimp only
        rw [UScalar.val_or, o2, h3, sq, upto_succ]
      · dsimp only
        rw [alloc.vec.Vec.set_val_eq, set_other _ (by omega)]; exact h4 k (by omega) k2
      · dsimp only
        rw [alloc.vec.Vec.set_val_eq]
        rcases Nat.lt_succ_iff_lt_or_eq.1 k1 with c | rfl
        · rw [set_other _ (by omega)]; exact h5 k c k2
        · have inv := inverts (even_of_square z k2 l2) l1 l2
          rw [set_same hi', inverse_root inv]
          exact hs fun c => by rw [c, zero_mul, zero_mul] at inv; exact zero_ne_one inv
    · rename_i z
      have z : res x.val[i.val]! = 0 := (res_zero y.1).2 (not_not.1 fun c => z ((bne_val ..).2 c))
      refine (spec_ok ..).2 ⟨_, rfl, h1, h2, ?_, fun k k1 k2 => h4 k (by omega) k2, fun k k1 k2 => ?_⟩
      · rw [h3, upto_succ, z]; simp
      · rcases Nat.lt_succ_iff_lt_or_eq.1 k1 with c | rfl
        · exact h5 k c k2
        · rw [z] at u ⊢; rwa [inverse_root_zero]
  · rintro it it' ⟨w, odd⟩ e ⟨h1, -, h3, -, h5⟩
    simp only [roots.inverse_roots_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, by simpa using h3, by simpa using h5⟩

theorem inverse_roots_spec (x : Slice U32) (hx : Red x.val) : roots.inverse_roots x ⦃ r => match r with
    | .Ok v => (¬ ∃ y ∈ nats x.val, ¬ IsSquare (y : Fq)) ∧ Each (fun y => Ring.inverse (root y)) x.val v.val
    | .Err e => e = .Test ∧ ∃ y ∈ nats x.val, ¬ IsSquare (y : Fq) ⦄ := by
  unfold roots.inverse_roots
  refine spec_bind new_spec fun t ht => ?_
  refine spec_bind (powers_spec x hx 511#u32 9 (by norm_num) (by norm_num) (by decide) (by decide)) fun v hv => ?_
  refine spec_bind (inverse_loop_spec x hx t ht v hv) ?_
  rintro ⟨w, odd⟩ ⟨h1, h2, h3⟩
  have m := mem_nats x.val fun y => ¬ IsSquare (y : Fq)
  simp only [Std.uncurry_apply_pair]
  split
  · rename_i c
    exact (spec_ok ..).2 ⟨rfl, m.2 (h2.1 ((eq_val ..).1 c))⟩
  · rename_i c
    have n : ¬ ∃ j < x.val.length, ¬ IsSquare (res x.val[j]!) := fun u => c ((eq_val ..).2 (h2.2 u))
    exact (spec_ok ..).2 ⟨fun u => n (m.1 u), h1, fun j hj => h3 j hj (not_not.1 fun u => n ⟨j, hj, u⟩)⟩

theorem cubes_spec (x : Slice U32) (hx : Red x.val) (v : alloc.vec.Vec U32) (hv : Each (· ^ 6518101) x.val v.val) :
    roots.thirds_loop0 ⟨0#usize, x.len⟩ x v false ⦃ r => (r = true ↔ ∃ y ∈ nats x.val, ¬ IsCube (y : Fq)) ⦄ := by
  unfold roots.thirds_loop0
  refine index_loop _ (fun k s => s = true ↔ ∃ j < k, ¬ IsCube (res x.val[j]!)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e h
    have hi : i.val < x.val.length := by simpa using hi
    have y := red_get hx hi
    have u := hv.2 _ hi
    simp only [roots.thirds_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, sget x i hi, vget v i (hv.1 ▸ hi)]
    refine spec_bind (mulq u u) fun a ha => spec_bind (mulq u ha) fun b hb => ?_
    have B : (if x.val[i.val]! != 0#u32 then (do let c ← mldsa.ring.mul b x.val[i.val]!; ok (c != 1#u32)) else ok false)
        ⦃ r => (r = true ↔ ¬ IsCube (res x.val[i.val]!)) ⦄ := by
      split
      · rename_i z
        have z : res x.val[i.val]! ≠ 0 := fun c => (bne_val ..).1 z ((res_zero y.1).1 c)
        refine spec_bind (mulq hb y) fun c hc => (spec_ok ..).2 ?_
        rw [bne_val, ← cube_test z, isQ_val hc, ← ZMod.val_eq_one (by norm_num)]
        rfl
      · rename_i z
        have z : res x.val[i.val]! = 0 := (res_zero y.1).2 (not_not.1 fun c => z ((bne_val ..).2 c))
        rw [spec_ok, z]
        exact ⟨fun c => absurd c (by simp), fun c => absurd ⟨0, by norm_num⟩ c⟩
    refine spec_bind B fun r hr => (spec_ok ..).2 ⟨_, rfl, ?_⟩
    rw [Bool.or_eq_true, h, hr, upto_succ]
  · intro it it' s e h
    simp only [roots.thirds_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [h, mem_nats, Slice.len_val]; rfl⟩

end Refine.SeedEngine.Proof.Roots
