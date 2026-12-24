import NistP.Small.Comb
import NistP.Small.Methods.Digit
import NistP.SmallBase.Math.ChainsAll
/-! # ECDH by a method -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real Ideal RTree)
set_option exponentiation.threshold 600
variable {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

/-- The inputs describe the tables of P for the method, at a scale F whose square and cube are inputs 24 and 25, and the numbers of the method. -/
def HasWindows (K : Consts) (ι : ℕ → List ℕ) (P : C.Point) : Prop :=
  ∃ F t, F ≠ 0 ∧ K.chain.Tabled F P t ∧ Describes K.chain.tables ι t ∧ Paired ι 24 (F ^ 2, F ^ 3) ∧ ι 11 = [K.extra 0] ∧ ι 16 = [K.extra 1] ∧ ι 17 = [K.extra 2]
/-- r lists the entries of these tables in the order of windowPlaces, then F² and F³. -/
def Windowed (K : Consts) (P : C.Point) (r : List (List ℕ)) : Prop :=
  ∃ (F : C.F) (l : List (C.F × C.F)), F ≠ 0 ∧ List.Forall₂ (fun x q => Over F (K.chain.entry P x.1 x.2) q) (windowPlaces K) l ∧ r = [0] :: listed (l ++ [(F ^ 2, F ^ 3)])

omit rt in
theorem odd_y {Q : C.Point} {x y} (a : IsAff Q x y) : 2 * y ≠ 0 := fun c => by
  have := (C.zsmul_eq_zero_iff a.ne_zero 2).1 (show (2 : ℤ) • Q = 0 by rw [two_zsmul]; exact a.add_self_eq_zero_iff.2 c)
  have := Int.le_of_dvd two_pos this
  have := n_odd (C := C); have := C.n_prime.two_le; omega

theorem digitIn_real (u lo top : ℕ) : digitIn (S) [u] lo top =
    [digitAt 1 (lo % 64) (top - lo / 64 * 64) (u / 2 ^ (lo / 64 * 64) % 2 ^ (64 * (top / 64 - lo / 64 + 1))) 0] := rfl

theorem found_real {n t} (d : Describes (C := C) n ι t) {l : List (ℕ × ℕ)} (h : ∀ x ∈ l, x.1 < n ∧ x.2 / 2 < (t.getD x.1 []).length) :
    points (S) K (l.map fun x => (x.1, [x.2])) = l.map (fun x => (ops C).entry (t.getD x.1 []) x.2) ∧ ∀ x ∈ found (S) K (l.map fun x => (x.1, [x.2])), (D).pre x.1 x.2 := by
  have all (x) (m : x ∈ l) := look_real (R := R) (K := K) d (h x m).1 (h x m).2
  refine ⟨by simp only [points, List.map_map]; exact List.map_congr_left fun x m => List.head_eq_of_cons_eq (all x m).1, ?_⟩
  simp only [found, List.flatMap_map, List.forall_mem_flatMap]
  exact fun x m y hy => (all x m).2 y (by simpa [found] using hy)

variable (k : K.Of C R) (z : K.method ≠ 0)
include k z

theorem Consts.Of.sound : K.chain.Sound := by
  have := (k.method z).1.1
  rw [Consts.chain, List.getD_eq_getElem _ _ (show _ < 10 by omega)]
  exact Chain.all_sound _ (List.getElem_mem _)

theorem Consts.Of.places : (windowPlaces K).length = 32 ∧ 32 / K.chain.tables = 2 ^ (K.chain.teeth - 1) ∧ ∀ m < K.chain.tables, ∀ e < 2 ^ (K.chain.teeth - 1), (m, e) ∈ windowPlaces K := by
  have w := (k.method z).1.2.2.1
  unfold windowPlaces
  split at w <;> rename_i g
  · rw [if_pos g, g, w.1]; decide +kernel
  · rw [if_neg g]; exact ⟨by simp [Chain.places], by rcases w.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> rfl, w.all⟩

theorem windowPicks_real (i0 : ι 11 = [K.extra 0]) {a} (ha : a < C.n) : windowPicks (S) K [a] = ((List.range (K.chain.tables * K.chain.columns C.bits)).map fun i =>
    (i / K.chain.columns C.bits, K.chain.digit C.bits (a + K.chain.offset C) (i / K.chain.columns C.bits) (i % K.chain.columns C.bits))).map fun x => (x.1, [x.2]) := by
  obtain ⟨-, r, -, e, lt, -⟩ := (k.method z).1
  have τ := r.2.2.2.2.1
  simp only [windowPicks, k.bits, inp_real, i0, add_real, e, Nat.mod_eq_of_lt (show a + K.chain.offset C < 2 ^ 576 by omega), List.map_map, digitIn_real]
  refine List.map_congr_left fun i _ => congrArg (fun d => (i / K.chain.columns C.bits, [d])) ?_
  generalize hp : K.chain.place .. = p
  rw [show p + K.chain.teeth - 1 - p / 64 * 64 = p % 64 + K.chain.teeth - 1 by omega]
  subst hp; rw [mul_comm _ 64]; exact digitAt_words _ (by omega) (by omega)

theorem choice_real (i1 : ι 16 = [K.extra 1]) (i2 : ι 17 = [K.extra 2]) (s : K.chain.selected) {a} (ha : a < C.n) :
    Expect.choice (S) K [a] = [(0, if (a : C.S) ^ 2 = (K.chain.bad C : C.S) ^ 2 then 1 else 0), (0, 0)].map (fun x => (x.1, [x.2])) ∧ ∃ v, squared (S) K [a] = [v] ∧ v < 2 * C.n := by
  obtain ⟨⟨-, -, -, -, -, e⟩, q⟩ := k.method z
  obtain ⟨le, e, lt⟩ := e s
  have w := ZMod.val_lt ((a : C.S) * (a : C.S) / R)
  have sq : squared (S) K [a] = [((a : C.S) * (a : C.S) / R).val + K.extra 1] := by
    simp only [squared, num_real, inp_real, i1, add_real, add_zero, Nat.mod_eq_of_lt (show a < 2 ^ 576 by omega), wmul_real]; rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, _, sq, by omega⟩
  have iff : (((a : C.S) * (a : C.S) / R).val + K.extra 1) % C.n = 0 ↔ (a : C.S) ^ 2 = (K.chain.bad C : C.S) ^ 2 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ← mul_left_inj' k.ne, add_mul, div_mul_cancel₀ _ k.ne, zero_mul]
    exact ⟨fun h => by linear_combination h - q s, fun h => by linear_combination h + q s⟩
  simp only [Expect.choice, s, if_true, sq, reduce_real, k.n, num_real, inp_real, i2, add_real, digitIn_real, e, ← iff, List.map_cons, List.map_nil]
  have := Nat.mod_lt (((a : C.S) * (a : C.S) / R).val + K.extra 1) C.n_prime.pos
  generalize _ % C.n = v at *
  refine congrArg₂ (fun x y => [(0, [x]), (0, y)]) ?_ rfl
  have bit : ((v + (2 ^ 540 - 1)) % 2 ^ 576 / 2 ^ 512 % 2 ^ 64).testBit 28 = decide (v ≠ 0) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]; omega
  simp only [digitAt, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, bit, Shape.index]
  by_cases c : v = 0 <;> simp [c]

theorem windowed_real {P : C.Point} (hP : P ≠ 0) (hc : HasWindows K ι P) {a} (ha : a < C.n) (h0 : a ≠ 0) :
    (∀ x ∈ found (S) K (windowPicks (S) K [a] ++ Expect.choice (S) K [a]), (D).pre x.1 x.2) ∧ ∃ x y E : C.F, E ≠ 0 ∧ IsAff ((2 * a : C.S) • P) x y ∧ windowed (S) K [a] = (x * E, E) := by
  obtain ⟨F, t, hF, ht, d, sc, i0, i1, i2⟩ := hc
  have r := (k.method z).1.2.1
  have g : 0 < K.chain.tables := by have := r.1; omega
  obtain ⟨p1, p2⟩ := found_real (R := R) (K := K) d (l := (List.range (K.chain.tables * K.chain.columns C.bits)).map fun i =>
    (i / K.chain.columns C.bits, K.chain.digit C.bits (a + K.chain.offset C) (i / K.chain.columns C.bits) (i % K.chain.columns C.bits))) (List.forall_mem_map.2 fun i hi =>
      have lt := Nat.div_lt_of_lt_mul (mul_comm K.chain.tables _ ▸ List.mem_range.1 hi); ⟨lt, (r.entry ht lt _ _).1⟩)
  replace p1 := p1.trans (List.map_map.trans (show _ = K.chain.rows C t (a + K.chain.offset C) from rfl))
  have ap (l m) : found (S) K (l ++ m) = found (S) K l ++ found (S) K m := List.flatMap_append
  simp only [windowed, windowPicks_real k z i0 ha, p1, pair_real sc, ops_real, k.bits, ap, List.forall_mem_append]
  by_cases s : K.chain.selected
  · have len : 0 < (t.getD 0 []).length := by rw [(ht 0 g).1]; positivity
    obtain ⟨x, y, aff, e⟩ := (ht 0 g).2 0 len
    obtain ⟨q1, q2⟩ := found_real (R := R) (K := K) d (l := [(0, if (a : C.S) ^ 2 = (K.chain.bad C : C.S) ^ 2 then 1 else 0), (0, 0)]) (by
      simp only [List.forall_mem_cons]; exact ⟨⟨g, by split <;> simpa using len⟩, ⟨g, len⟩, nofun⟩)
    rw [(choice_real k z i1 i2 s ha).1, q1]
    refine ⟨⟨p2, q2⟩, r.window_sum hP hF (k.sound z) ht (Nat.pos_of_ne_zero h0) ha (n := ((ops C).entry (t.getD 0 []) 0).2) ?_ ?_⟩
    · simp only [Ops.entry, Nat.zero_div, List.getD_eq_getElem _ _ len, e, Nat.zero_mod, zero_ne_one, if_false]
      exact mul_ne_zero (odd_y aff) (pow_ne_zero _ hF)
    · simp only [s, true_and, Ops.nth, List.map_cons, List.getD_cons_zero]; split <;> simp [Ops.entry, Ops.neg, ops, ringOps]
  · obtain ⟨x, y, E, E0, aff, e⟩ := r.window_sum hP hF (k.sound z) ht (Nat.pos_of_ne_zero h0) ha (n := 1) (s := 1) one_ne_zero (by simp [s])
    refine ⟨⟨p2, by simp [Expect.choice, s, found]⟩, x, y, E, E0, aff, Eq.trans ?_ e⟩
    simp only [Ops.windowSum, s, Bool.false_eq_true, if_false, ops]

/-- STATUS: for a scalar in range, ECDH by a method gives the abscissa of the multiple. -/
theorem byMethod_real {P : C.Point} (hP : P ≠ 0) (hc : HasWindows K ι P) {b : Bytes} (e : ι 0 = values b) (l : b.length = C.bytes) (h0 : 0 < beNat b) (h1 : beNat b < C.n) :
    ∃ x y : C.F, IsAff ((beNat b : C.S) • P) x y ∧ (byMethod (S) K).Holds (D) ([0] :: shown (beBytes C.bytes x.val)) := by
  obtain ⟨q, nz⟩ := halved k h0 h1 (mont k.ne (beNat b) K.half)
  obtain ⟨n, x, y, E, E0, aff, m⟩ := windowed_real k z hP hc (ZMod.val_lt _) nz
  refine ⟨x, y, q ▸ aff, ?_⟩
  have o : ones ≠ 0 := by decide
  have gd : f (S) "check" [[ones], [E.val], [C.p]] = [ones] := congrArg ([·]) (if_pos ⟨Nat.pos_of_ne_zero fun c => E0 ((ZMod.val_eq_zero _).1 c), ZMod.val_lt _⟩)
  simp only [byMethod, load_real e (l.trans k.size.symm), num_real, all_real, check_real, wmul_real, k.n, k.p, h0, h1, and_self, if_true, m, get_real, gd, bytes_real, status_real, if_neg o, k.size,
    inverse_real k.p, set_real, ZMod.natCast_zmod_val, ops_real, show (ops C).mul (x * E) E⁻¹ = x from mul_inv_cancel_right₀ E0 x]
  refine ⟨?_, rfl⟩
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨by simp [pre_mul, pre_status, pre_store, pre_inverse, pre_set, h1, k.half.1, ZMod.val_lt], ?_⟩, opening_real⟩, n⟩
  split; swap; · simp
  obtain ⟨_, _, -, -, -, -, -, i1, i2⟩ := hc
  obtain ⟨v, ev, lt⟩ := (choice_real k z i1 i2 ‹_› (ZMod.val_lt ((beNat b : C.S) * (K.half : C.S) / R))).2
  have := ZMod.val_lt ((beNat b : C.S) * (K.half : C.S) / R)
  have := k.small.1
  simp only [ev, add_real, add_zero, List.forall_mem_cons, pre_mul, pre_reduce]
  exact ⟨⟨trivial, by rw [Nat.mod_eq_of_lt (by omega)]; omega, by omega⟩, lt, nofun⟩

/-- STATUS: the program for the tables of a method gives all entries at one scale. -/
theorem windowTables_real {P : C.Point} (hP : P ≠ 0) {σ η t H : C.F} (e : Opened K P σ η t H) (e0 : Paired ι 40 (σ, η)) (e1 : Paired ι 42 (t, H)) (hF : Factor C ι 2) :
    ∃ r, (windowTables (S) K).Holds (D) r ∧ Windowed K P r := by
  obtain ⟨f, ef, f0, f1⟩ := hF le_rfl
  have fz : (f : C.F) ≠ 0 := fun e => absurd (Nat.le_of_dvd f0 ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by omega)
  suffices ∃ F : C.F, F ≠ 0 ∧ List.Forall₂ (fun x q => Over F (K.chain.entry P x.1 x.2) q) (windowPlaces K) (tablesOf (S) K [σ, η, t, H]).1 ∧ (tablesOf (S) K [σ, η, t, H]).2 = (F ^ 2, F ^ 3) by
    obtain ⟨F, a, b, c⟩ := this
    refine ⟨_, ⟨List.forall_mem_cons.2 ⟨by simp [inp_real, ef, pre_set, f1], fine_real⟩, rfl⟩, F, _, a, b, ?_⟩
    simp only [all_real, status_real, if_neg (show ones ≠ 0 by decide), List.map_cons, List.map_nil, inp_real, e0.1, e0.2, e1.1, e1.2, cast_real, ZMod.natCast_zmod_val, c]; rfl
  have w := (k.method z).1.2.2.1
  unfold Opened at e
  simp only [tablesOf, windowPlaces, inp_real, ef, set_real, k.bits, List.getD_cons_zero, List.getD_cons_succ]
  split at w <;> rename_i g <;> simp only [g, if_true, if_false]
  · have six {r : List (C.F × C.F) × (C.F × C.F) × C.F × C.F} : (∃ Z, Z ≠ 0 ∧ List.Forall₂ (fun e q => Over Z (entryOf six P (0, e)) q) sixPlaces r.1 ∧ Over Z (2 • P) r.2.1 ∧ r.2.2 = (Z ^ 2, Z ^ 3)) →
        ∃ F : C.F, F ≠ 0 ∧ List.Forall₂ (fun x q => Over F (K.chain.entry P x.1 x.2) q) (sixPlaces.map (0, ·)) r.1 ∧ r.2.2 = (F ^ 2, F ^ 3) := fun ⟨Z, a, b, _, c⟩ =>
      ⟨Z, a, List.forall₂_map_left_iff.2 (b.imp fun e q o => (K.chain.entry_six w.1 P e).symm ▸ o), c⟩
    split at e <;> rename_i c
    · rw [if_pos c]; exact six (onceComb_six w.2 hP e fz)
    · rw [if_neg c]; exact six (windowComb_spec w.2 hP e fz)
  · split at e <;> rename_i c
    · rw [if_pos c]; exact windowTables_spec w hP e fz
    · obtain ⟨x, y, a, q⟩ := e
      obtain ⟨_, _, _, _, e', h⟩ := entry6_spec a
      obtain ⟨rfl, rfl⟩ : σ = x ∧ η = y + y := by simpa [two_mul] using q
      rw [if_neg c, ops_real, e']; exact windowTables_spec w hP h fz

end NistP.Small
