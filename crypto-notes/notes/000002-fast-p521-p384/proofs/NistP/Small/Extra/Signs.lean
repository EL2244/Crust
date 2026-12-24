import NistP.Small.Extra.Eight
/-! # Eight signatures -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real Ideal RTree)
set_option exponentiation.threshold 600
variable {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ} (k : K.Of C R)
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R
include k

section
variable {b : Bytes} (e : ι 1 = values b) (l : b.length = 8 * C.bytes) (v : ∀ i < 8, 0 < beNat (part C.bytes b i) ∧ beNat (part C.bytes b i) < C.n)
include e l v
theorem nonce_real {i} (h : i < 8) : nonce (S) K i = [beNat (part C.bytes b i)] := by rw [nonce, item_real k e l h, held_real ((v i h).2.trans C.n_lt_p)]

theorem product_real : ∀ i < 8, ∃ a < C.n, (a : C.S) ≠ 0 ∧ product (S) K i = [a] ∧
    ∀ c : ℕ, product (S) K (i - 1) = [c] → (a : C.S) * (if i = 0 then 1 else R) = (if i = 0 then 1 else (c : C.S)) * beNat (part C.bytes b i)
  | 0, h => ⟨_, (v 0 h).2, (Curve.natCast_S_ne_zero_iff (v 0 h).2).2 (v 0 h).1, nonce_real k e l v h, by simp⟩
  | i + 1, h => by
    obtain ⟨a, -, a0, ea, -⟩ := product_real i (by omega)
    refine ⟨_, ZMod.val_lt ((a : C.S) * (beNat (part C.bytes b (i + 1)) : C.S) / R), ?_, by rw [product, ea, nonce_real k e l v h, wmul_real], fun c hc => ?_⟩
    · rw [ZMod.natCast_zmod_val]; exact div_ne_zero (mul_ne_zero a0 ((Curve.natCast_S_ne_zero_iff (v _ h).2).2 (v _ h).1)) k.ne
    · obtain rfl : a = c := by simpa using ea.symm.trans hc
      simpa using mont k.ne _ _

theorem rest_real : ∀ j < 8, ∃ h < C.n, rest (S) K j = [h] ∧ ∀ a : ℕ, product (S) K (7 - j) = [a] → (h : C.S) * a = R
  | 0, _ => by
    obtain ⟨a, la, a0, ea, -⟩ := product_real k e l v 7 (by decide)
    have := k.small
    have w := ZMod.val_lt (R / 2 / (a : C.S))
    refine ⟨_, Nat.mod_lt ((R / 2 / (a : C.S)).val + (R / 2 / (a : C.S)).val) C.n_prime.pos, ?_, fun c hc => ?_⟩
    · rw [rest, halfInverse, allNonces, ea, num_real, num_real, add_real, add_zero, Nat.mod_eq_of_lt (a := a) (by omega), k.n, invn_real, add_real, reduce_real, k.n, Nat.mod_eq_of_lt (b := 2 ^ 576) (by omega)]
    · obtain rfl : a = c := by simpa using ea.symm.trans hc
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]; field_simp [two_S]; ring
  | j + 1, h => by
    obtain ⟨u, -, eu, z⟩ := rest_real j (by omega)
    obtain ⟨a, -, a0, ea, y⟩ := product_real k e l v (7 - j) (by omega)
    refine ⟨_, ZMod.val_lt ((u : C.S) * (beNat (part C.bytes b (7 - j)) : C.S) / R), by rw [rest, eu, nonce_real k e l v (by omega), wmul_real], fun c hc => ?_⟩
    have := y c hc
    rw [if_neg (by omega), if_neg (by omega)] at this
    apply mul_right_cancel₀ k.ne
    linear_combination (c : C.S) * mont k.ne (u : C.S) (beNat (part C.bytes b (7 - j))) - u * this + R * z a ea
end

/-- STATUS: for eight keys and nonces in range, EIGHT_SIGNATURES gives the eight signatures, or status 1 and zeros if one of the nonces gives none. -/
theorem signs8_real (hc : HasComb K 1 ι C.G) {a b : Bytes} {e : ℕ → ℕ} (e0 : ι 0 = values a) (e1 : ι 1 = values b) (e2 : ∀ i < 8, ι (50 + i) = [e i] ∧ e i < C.n)
    (la : a.length = 8 * C.bytes) (lb : b.length = 8 * C.bytes) (va : ∀ i < 8, 0 < beNat (part C.bytes a i) ∧ beNat (part C.bytes a i) < C.n)
    (vb : ∀ i < 8, 0 < beNat (part C.bytes b i) ∧ beNat (part C.bytes b i) < C.n) :
    ∃ out, (signs8 (S) K).Holds (D) out ∧
      ((∃ r σ : ℕ → ℕ, (∀ i < 8, r i < C.n ∧ σ i < C.n ∧ C.EcdsaSigns (beNat (part C.bytes a i)) (beNat (part C.bytes b i)) (e i) (r i) (σ i)) ∧
          out = [0] :: shown (eight.flatMap fun i => beBytes C.bytes (r i) ++ beBytes C.bytes (σ i))) ∨
        out = [1] :: .replicate (16 * C.bytes) [0] ∧ ¬ ∀ i < 8, ∃ r σ, C.EcdsaSigns (beNat (part C.bytes a i)) (beNat (part C.bytes b i)) (e i) r σ) := by
  have hR := k.ne
  have sm := k.small
  have pos := C.n_prime.pos
  have p2 := C.p_lt_two_n
  have np := C.n_lt_p
  obtain ⟨n, gd, E, x, y, aff, es, ei⟩ := sums8_real k false hc e1 lb vb
  generalize hX : (fun i => (xs8 (S) (sums8 (S) K 1) (inverses (S) K (unders (S) (sums8 (S) K 1) false))).getD i ((S).num 0)) = X
  have one (i) (hi : i < 8) : (∀ z ∈ signNeeds (S) K (X i) i, (D).pre z.1 z.2) ∧ ∃ σ < C.n, reduce (S) K (X i) = [(x i).val % C.n] ∧ s8 (S) K (X i) i = [σ] ∧
      (σ : C.S) = (beNat (part C.bytes b i) : C.S)⁻¹ * (e i + ((x i).val % C.n : ℕ) * beNat (part C.bytes a i)) := by
    have ex : X i = [(x i).val] := by
      subst hX; beta_reduce
      rw [ei, xs8, es, List.zipWith_map, List.zipWith_self, List.getD_eq_getElem _ _ (by simpa [eight] using hi)]
      simp only [eight, List.getElem_map, List.getElem_range, get_real, ops_real, show ∀ a b, (ops C).mul a b = a * b from fun _ _ => rfl]
      simp [(aff i hi).1]
    obtain ⟨P, lP, P0, eP, hP⟩ := product_real k e1 lb vb i hi
    obtain ⟨Q, lQ, Q0, eQ, -⟩ := product_real k e1 lb vb (i - 1) (by omega)
    obtain ⟨h, lh, eh, hh⟩ := rest_real k e1 lb vb (7 - i) (by omega)
    have m0 := hP Q eQ
    have m1 := hh P (by rwa [show 7 - (7 - i) = i by omega])
    have i2 : (S).get ((S).cast ((S).inp (50 + i))) = [e i] := by rw [inp_real, (e2 i hi).1, cast_real, get_real, ZMod.val_natCast, Nat.mod_eq_of_lt ((e2 i hi).2.trans np)]
    simp only [signNeeds, s8, b8, a8, dr8, ex, eP, eQ, eh, i2, item_real k e0 la hi, item_real k e1 lb hi, nonce_real k e1 lb vb hi, num_real, wmul_real, reduce_real, add_real, k.n, held_real (lQ.trans np)]
    set dr := ((beNat (part C.bytes a i) : C.S) * K.rr / R).val
    set r := (x i).val % C.n
    set u := ((dr : C.S) * r / R).val
    have lu : u < C.n := ZMod.val_lt _
    have le := (e2 i hi).2
    have lr : r < C.n := Nat.mod_lt _ pos
    rw [Nat.mod_eq_of_lt (show u + e i < 2 ^ 576 by omega)]
    have m5 : (dr : C.S) = R * beNat (part C.bytes a i) := by apply mul_right_cancel₀ hR; rw [mont hR, k.rr.2]; ring
    have m6 : (u : C.S) = r * beNat (part C.bytes a i) := by apply mul_right_cancel₀ hR; rw [mont hR, m5]; ring
    have kz := (Curve.natCast_S_ne_zero_iff (vb i hi).2).2 (vb i hi).1
    have lx := ZMod.val_lt (x i)
    have la' := Nat.mod_lt (u + e i) pos
    obtain ⟨t, lt, et, ht⟩ : ∃ t < C.n, (if i = 0 then [(u + e i) % C.n] else [((((u + e i) % C.n : ℕ) : C.S) * Q / R).val]) = [t] ∧
        (t : C.S) * (if i = 0 then 1 else R) = (u + e i) * (if i = 0 then 1 else (Q : C.S)) := by
      split
      · exact ⟨_, la', rfl, by simp⟩
      · exact ⟨_, ZMod.val_lt _, rfl, by rw [mont hR]; simp⟩
    simp only [et, wmul_real]
    refine ⟨?_, _, ZMod.val_lt _, trivial, rfl, ?_⟩
    · simp only [List.forall_mem_cons, pre_mul, pre_reduce, pre_set, true_and]
      exact ⟨(vb i hi).2.trans np, ⟨lQ, (vb i hi).2⟩, lP.trans np, ⟨(va i hi).2, k.rr.1⟩, by omega, lr.trans np, ⟨ZMod.val_lt _, lr⟩, by omega, ⟨la', lQ⟩, ⟨lt, lh⟩, (ZMod.val_lt _).trans np, ⟨lh, (vb i hi).2⟩, by simp⟩
    · have m3 := mont hR (t : C.S) h
      have c0 : (if i = 0 then (1 : C.S) else R) ≠ 0 := by split <;> simp [hR]
      rw [eq_inv_mul_iff_mul_eq₀ kz, ← m6]
      apply mul_right_cancel₀ (mul_ne_zero hR (mul_ne_zero c0 P0))
      generalize (if i = 0 then (1 : C.S) else R) = c at *
      generalize (if i = 0 then (1 : C.S) else Q) = q at *
      linear_combination (beNat (part C.bytes b i) : C.S) * c * P * m3 + beNat (part C.bytes b i) * c * t * m1 + beNat (part C.bytes b i) * R * ht - (u + e i) * R * m0
  choose! σ lσ er eσ hσ using fun i hi => (one i hi).2
  have lr (i) : (x i).val % C.n < C.n := Nat.mod_lt _ pos
  have xm (i) (hi : i < 8) : C.XModN ((beNat (part C.bytes b i) : C.S) • C.G) ((x i).val % C.n : ℕ) := ⟨_, _, (aff i hi).2, by rw [ZMod.natCast_mod]⟩
  have ep : (eight.flatMap fun i => [held (S) (reduce (S) K (X i)), held (S) (s8 (S) K (X i) i)]) = eight.flatMap fun i => [[(x i).val % C.n], [σ i]] := List.flatMap_congr fun i hi => by
    rw [er i (mem_eight.1 hi), eσ i (mem_eight.1 hi), held_real ((lr i).trans np), held_real ((lσ i (mem_eight.1 hi)).trans np)]
  have ec : (eight.reverse.flatMap fun i => [item (S) K 0 i, reduce (S) K (X i), s8 (S) K (X i) i]) = (eight.reverse.flatMap fun i => [beNat (part C.bytes a i), (x i).val % C.n, σ i]).map ([·]) := by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun i hi => by have hi := mem_eight.1 (List.mem_reverse.1 hi); rw [item_real k e0 la hi, er i hi, eσ i hi]; rfl
  have iff : (∀ z ∈ eight.reverse.flatMap fun i => [beNat (part C.bytes a i), (x i).val % C.n, σ i], 0 < z ∧ z < K.n) ↔ ∀ i < 8, 0 < (x i).val % C.n ∧ 0 < σ i := by
    simp only [List.forall_mem_flatMap, List.mem_reverse, mem_eight, List.forall_mem_cons, k.n]
    exact forall₂_congr fun i hi => by simp [va i hi, lr i, lσ i hi]
  have o : ones ≠ 0 := by decide
  obtain ⟨P, lP, -, eP, -⟩ := product_real k e1 lb vb 7 (by decide)
  simp only [signs8, signing, congrFun hX, gd, ep, ec, checks_real, iff]
  refine ⟨_, ⟨?_, rfl⟩, ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons]
    refine ⟨⟨⟨?_, stored_real k (by split <;> simp) _⟩, n⟩, fun i hi => (one i (mem_eight.1 hi)).1⟩
    have w := ZMod.val_lt (R / 2 / (P : C.S))
    simp only [halfInverse, allNonces, eP, num_real, k.n, add_real, add_zero, Nat.mod_eq_of_lt (show P < 2 ^ 576 by omega), invn_real, pre_inverse, pre_reduce]
    exact ⟨⟨.inl trivial, lP⟩, by rw [Nat.mod_eq_of_lt (by omega)]; omega, by simp⟩
  split <;> rename_i c
  · refine .inl ⟨fun i => (x i).val % C.n, σ, fun i hi => ⟨lr i, lσ i hi, xm i hi, hσ i hi, (Curve.natCast_S_ne_zero_iff (lr i)).2 (c i hi).1, (Curve.natCast_S_ne_zero_iff (lσ i hi)).2 (c i hi).2⟩, ?_⟩
    simp [status_real, o, List.flatMap_assoc, bytes_real, shown, List.map_flatMap, k.size]
  · refine .inr ⟨?_, fun all => c fun i hi => ?_⟩
    · simp only [status_real, if_true, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, bytes_real, k.size, shown, zeros, List.map_replicate, List.cons.injEq, true_and]
      simp [eight, List.range_succ]; omega
    · obtain ⟨r', σ', ⟨x', y', a', e'⟩, e3, r0, s0⟩ := all i hi
      obtain ⟨x2, y2, a2, e4⟩ := xm i hi
      obtain rfl : r' = ((x i).val % C.n : ℕ) := by rw [← e', ← e4, (a'.unique a2).1]
      exact ⟨(Curve.natCast_S_ne_zero_iff (lr i)).1 r0, (Curve.natCast_S_ne_zero_iff (lσ i hi)).1 (by rw [hσ i hi, ← e3]; exact s0)⟩

/-- STATUS: the run that reads eight digests leaves their first bytes, as numbers modulo n. -/
theorem digests8_real {n} {h : Bytes} (e : ι 0 = values h) (l : h.length = 8 * n) (lt : ∀ i < 8, beNat ((part n h i).take C.bytes) < 2 * C.n) :
    (digests8 (S) K n).Holds (D) ([0] :: eight.map fun i => [beNat ((part n h i).take C.bytes) % C.n]) := by
  have d (i) (hi : i ∈ eight) : digestAt (S) n (min n K.size) i = [beNat ((part n h i).take C.bytes)] := by
    have := mem_eight.1 hi
    rw [digestAt, loadAt_real e (by rw [l]; have := Nat.min_le_left n K.size; nlinarith), part, List.take_take, k.size, min_comm]
  have m (a) : a % C.n < C.p := (Nat.mod_lt _ C.n_prime.pos).trans C.n_lt_p
  refine ⟨?_, ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons]
    exact ⟨fine_real, fun i hi => by rw [d i hi, num_real, reduce_real, k.n]; exact ⟨lt i (mem_eight.1 hi), m _, by simp⟩⟩
  · rw [all_real, status_real, if_neg (by decide)]
    exact congrArg _ (List.map_congr_left fun i hi => by simp only [d i hi, reduce_real, k.n, held_real (m _)]).symm

end NistP.Small
