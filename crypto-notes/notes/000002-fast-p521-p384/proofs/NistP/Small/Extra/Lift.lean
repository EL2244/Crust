import NistP.Small.Check.ExtraLift
import NistP.Small.Comb
import NistP.Small.Verify
import NistP.Protocol.Encoding
import NistP.Spec.P384
import NistP.Spec.P521
/-! # Points from their x -/
namespace NistP.Small
open NistP.SmallBase NistP.SmallBase.Trace

/-- The exponent of root -/
def rootExp (bits : ℕ) : ℕ := if bits = 521 then 2 ^ 519 else (((2 ^ 255 - 1) * 2 ^ 33 + (2 ^ 32 - 1)) * 2 ^ 64 + 1) * 2 ^ 30
def Rooted (C : Curve) : Prop := rootExp C.bits = (C.p + 1) / 4
theorem rooted384 : Rooted P384 := by unfold Rooted; decide +kernel
theorem rooted521 : Rooted P521 := by unfold Rooted; decide +kernel

set_option exponentiation.threshold 600
variable {C : Curve}

theorem squared_eq : ∀ k (a : C.F), (ops C).squared k a = a ^ 2 ^ k
  | 0, a => by simp [Ops.squared]
  | k + 1, a => by rw [Ops.squared, squared_eq k, show (ops C).mul a a = a ^ 2 from (sq a).symm, ← pow_mul, ← pow_succ']
theorem squares_eq (a : C.F) (i k j : ℕ) : (ops C).squares (a ^ i) k (a ^ j) = a ^ (i * 2 ^ k + j) := by
  rw [Ops.squares, squared_eq, pow_add, pow_mul]; rfl
theorem root_eq (n) (a : C.F) : (ops C).root n a = a ^ rootExp n := by
  unfold Ops.root rootExp
  split
  · exact squared_eq ..
  · conv_lhs => rw [← pow_one a]
    simp only [squares_eq, squared_eq, ← pow_mul]
    congr 1
theorem cubic_eq (x : C.F) : (ops C).cubic (4 * C.b) x = 4 * Curve.rhs x := by simp only [Ops.cubic, Ops.triple, Ops.dbl, ops, ringOps, Curve.rhs]; ring

theorem squares_zero {a b : C.F} : a * a + b * b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun e => ?_, fun ⟨x, y⟩ => by simp [x, y]⟩
  by_cases z : b = 0
  · simpa [z] using e
  · exact absurd C.p_mod_four (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' z (show a ^ 2 = -b ^ 2 by linear_combination e))

theorem allZero_iff : ∀ (k) (v : List C.F), v ≠ [] → v.length ≤ k + 1 → ((ops C).allZero k v = 0 ↔ ∀ a ∈ v, a = 0)
  | 0, [a], _, _ => by simp [Ops.allZero]
  | 0, _ :: _ :: _, _, l => by simp at l
  | k + 1, v, ne, l => by
    simp only [Ops.allZero]
    split <;> rename_i c
    · match v, ne, c with | [a], _, _ => simp
    have zip : ∀ (u w : List C.F), u.length = w.length → ((∀ a ∈ List.zipWith (fun a b => (ops C).add ((ops C).mul a a) ((ops C).mul b b)) u w, a = 0) ↔ (∀ a ∈ u, a = 0) ∧ ∀ a ∈ w, a = 0) := by
      intro u
      induction u with
      | nil => intro w e; obtain rfl := List.length_eq_zero_iff.1 e.symm; simp
      | cons a u ih =>
        rintro (_ | ⟨b, w⟩) e
        · simp at e
        · rw [List.zipWith_cons_cons, List.forall_mem_cons, ih w (by simpa using e)]
          simp only [List.forall_mem_cons, show ∀ a b : C.F, (ops C).add ((ops C).mul a a) ((ops C).mul b b) = a * a + b * b from fun _ _ => rfl, squares_zero]
          exact and_and_and_comm
    rw [allZero_iff k _ (List.ne_nil_of_length_pos (by simp; omega)) (by simp; omega), List.forall_mem_append, zip _ _ (by simp; omega)]
    have e : v = v.take (v.length / 2) ++ (v.take (v.length - v.length / 2)).drop (v.length / 2) ++ v.drop (v.length - v.length / 2) := by
      conv_lhs => rw [← List.take_append_drop (v.length - v.length / 2) v, ← List.take_append_drop (v.length / 2) (v.take _), List.take_take, min_eq_left (by omega)]
    conv_rhs => rw [e]
    simp only [List.forall_mem_append]; tauto

/-- What lift finds for the x in xs: off is zero exactly if all are those of points, and then the ys belong to them. -/
def Found (C : Curve) (xs : List C.F) (off : C.F) (ys : List C.F) : Prop :=
  ys.length = xs.length ∧ (off = 0 ↔ ∀ x ∈ xs, IsSquare (Curve.rhs x)) ∧ (off = 0 → List.Forall₂ (fun x y => y ^ 2 = Curve.rhs x) xs ys)

theorem lifted_spec (r : Rooted C) {half : C.F} (h : 2 * half = 1) {xs : List C.F} (ne : xs ≠ []) :
    Found C xs ((ops C).lifted C.bits (4 * C.b) half xs).1 ((ops C).lifted C.bits (4 * C.b) half xs).2 := by
  have pw (a : C.F) : (ops C).root C.bits a = Curve.sqrtCand a := by rw [root_eq, r, Curve.sqrtCand]
  have one (x : C.F) : Curve.sqrtCand (4 * Curve.rhs x) * Curve.sqrtCand (4 * Curve.rhs x) - 4 * Curve.rhs x = 0 ↔ IsSquare (Curve.rhs x) := by
    rw [sub_eq_zero, ← sq, Curve.sqrtCand_sq_eq_iff]
    exact ⟨fun ⟨s, e⟩ => ⟨s * half, by linear_combination half ^ 2 * e - Curve.rhs x * (2 * half + 1) * h⟩, fun ⟨s, e⟩ => ⟨2 * s, by rw [e]; ring⟩⟩
  have off : ((ops C).lifted C.bits (4 * C.b) half xs).1 = 0 ↔ ∀ x ∈ xs, IsSquare (Curve.rhs x) := by
    simp only [Ops.lifted, List.map_map, Function.comp_def, cubic_eq, pw]
    rw [allZero_iff _ _ (by simpa) (by simp), List.forall_mem_map]
    exact forall₂_congr fun x _ => one x
  refine ⟨by simp [Ops.lifted], off, fun z => ?_⟩
  simp only [Ops.lifted, List.map_map, Function.comp_def, cubic_eq, pw, List.forall₂_map_right_iff, List.forall₂_same]
  intro x hx
  have := (one x).2 (off.1 z x hx)
  show (_ * half) ^ 2 = _
  linear_combination half ^ 2 * this + Curve.rhs x * (2 * half + 1) * h

/-- The sign that gives y the parity of the tag -/
theorem signed_spec {half : ℕ} (lt : half < C.p) (h : 2 * (half : C.F) = 1) {y : C.F} (y0 : y ≠ 0) {t : ℕ} (ht : 1 < t ∧ t < 4) :
    let v := (ops C).signed half (5 : ℕ) y ((y * half).val % half : ℕ) t
    v ^ 2 = y ^ 2 ∧ v.val % 2 = t % 2 := by
  have p4 := C.p_mod_four
  have e : 2 * half = C.p + 1 := by
    have : (2 * half) % C.p = 1 % C.p := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by exact_mod_cast h)
    rw [Nat.mod_eq_of_lt C.p_prime.one_lt] at this
    by_cases c : 2 * half < C.p
    · rw [Nat.mod_eq_of_lt c] at this; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  have l := ZMod.val_lt (y * (half : C.F))
  have yv : y.val = 2 * (y * (half : C.F)).val % C.p := by rw [← ZMod.val_natCast]; congr 1; push_cast; rw [ZMod.natCast_zmod_val]; linear_combination -y * h
  have n := Curve.val_neg_parity y0
  have cast := ZMod.natCast_zmod_val (y * (half : C.F))
  generalize (y * (half : C.F)).val = a at l yv cast
  have s (u : C.F) (b) (eu : (ops C).signed half (5 : ℕ) y (a % half : ℕ) t = u) (hu : (u = y ∧ b = y.val % 2) ∨ (u = -y ∧ b = (-y).val % 2)) (hb : b = t % 2) :
      (ops C).signed half (5 : ℕ) y (a % half : ℕ) t ^ 2 = y ^ 2 ∧ ((ops C).signed half (5 : ℕ) y (a % half : ℕ) t).val % 2 = t % 2 := by
    rw [eu, ← hb]; rcases hu with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> simp [e]
  by_cases c : a < half
  · rw [Nat.mod_eq_of_lt (by omega)] at yv
    obtain rfl | rfl : t = 2 ∨ t = 3 := by omega
    · exact s y _ (by simp only [Nat.mod_eq_of_lt c, cast, Ops.signed, Ops.dbl, ops, ringOps]; push_cast; ring) (.inl ⟨rfl, rfl⟩) (by omega)
    · exact s (-y) _ (by simp only [Nat.mod_eq_of_lt c, cast, Ops.signed, Ops.dbl, ops, ringOps]; push_cast; ring) (.inr ⟨rfl, rfl⟩) (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at yv
    have r : ((a % half : ℕ) : C.F) = y * half - half := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega), cast]
    obtain rfl | rfl : t = 2 ∨ t = 3 := by omega
    · exact s (-y) _ (by simp only [r, Ops.signed, Ops.dbl, ops, ringOps]; push_cast; linear_combination -2 * y * h) (.inr ⟨rfl, rfl⟩) (by omega)
    · exact s y _ (by simp only [r, Ops.signed, Ops.dbl, ops, ringOps]; push_cast; linear_combination 2 * y * h) (.inl ⟨rfl, rfl⟩) (by omega)

theorem decodes {t : UInt8} {b : Bytes} (l : b.length = C.bytes) (lt : beNat b < C.p) :
    ((C.decodeC (t :: b)).isSome ↔ (1 < t.toNat ∧ t.toNat < 4) ∧ IsSquare (Curve.rhs (beNat b : C.F))) ∧
    ∀ y : C.F, 1 < t.toNat ∧ t.toNat < 4 → y ^ 2 = Curve.rhs (beNat b : C.F) → y.val % 2 = t.toNat % 2 →
      C.encodeXY ((C.decodeC (t :: b)).getD 0) = beBytes C.bytes (beNat b) ++ beBytes C.bytes y.val := by
  have back : beBytes C.bytes (beNat b) = b := l ▸ beBytes_beNat b
  have one (y : C.F) (ht : 1 < t.toNat ∧ t.toNat < 4) (e : y ^ 2 = Curve.rhs (beNat b : C.F)) (o : y.val % 2 = t.toNat % 2) : ∃ P, IsAff P (beNat b : C.F) y ∧ C.decodeC (t :: b) = some P := by
    obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn (C := C) e
    refine ⟨P, hP, Curve.decodeC_eq_some_iff.2 ⟨hP.ne_zero, ?_⟩⟩
    rw [Curve.encodeC_of_isAff hP, ZMod.val_cast_of_lt lt, back, o]
    congr 1
    apply UInt8.toNat_inj.1
    split <;> simp <;> omega
  refine ⟨⟨fun h => ?_, fun ⟨ht, s, e⟩ => ?_⟩, fun y ht e o => ?_⟩
  · obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨z, e⟩ := Curve.decodeC_eq_some_iff.1 hP
    obtain ⟨x, y, i⟩ := exists_isAff z
    rw [Curve.encodeC_of_isAff i, List.cons.injEq] at e
    refine ⟨by rw [e.1]; split <;> decide, (Curve.exists_point_iff _).1 ⟨P, y, ?_⟩⟩
    rwa [e.2, beNat_beBytes (Curve.val_lt_bytes x), ZMod.natCast_zmod_val]
  · obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn (C := C) (x := beNat b) (y := s) ((sq s).trans e.symm)
    have n := Curve.val_neg_parity (Curve.y_ne_zero hP)
    by_cases o : s.val % 2 = t.toNat % 2
    · obtain ⟨_, -, d⟩ := one s ht ((sq s).trans e.symm) o; simp [d]
    · obtain ⟨_, -, d⟩ := one (-s) ht (by rw [neg_sq, sq, e]) (by omega); simp [d]
  · obtain ⟨P, i, d⟩ := one y ht e o
    rw [d, Option.getD_some, Curve.encodeXY_of_isAff i, ZMod.val_cast_of_lt lt]

namespace Lift
/-- The inputs from 60 on are compressed points, with x below p. -/
def Packed (C : Curve) (ι : ℕ → List ℕ) (bs : List Bytes) : Prop := ∀ i (h : i < bs.length), ι (60 + i) = values bs[i] ∧ bs[i].length = C.bytes + 1 ∧ beNat bs[i].tail < C.p
/-- All points, or the status 1 and zeros if a string is not that of a point -/
def Lifts (C : Curve) (bs : List Bytes) (r : List (List ℕ)) : Prop :=
  if ∀ b ∈ bs, (C.decodeC b).isSome then r = [0] :: shown (bs.flatMap fun b => C.encodeXY ((C.decodeC b).getD 0)) else r = [1] :: .replicate (2 * C.bytes * bs.length) [0]

variable [Routines] {R : C.S} {ι : ℕ → List ℕ} {K : Consts}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

/-- u gives the bytes of the strings bs. -/
def Spells (u : ℕ → ℕ → List ℕ) (bs : List Bytes) : Prop := ∀ i (h : i < bs.length) j (l : j < bs[i].length), u i j = [bs[i][j].toNat]
variable {u : ℕ → ℕ → List ℕ}
theorem tag_real {i} {t : UInt8} (e : u i 0 = [t.toNat]) : tag (S) u i = [t.toNat] := by
  show [[u i 0].flatten.foldl (256 * · + ·) 0] = _
  simp [e]
theorem abscissa_real (K : Consts) {i} {b : Bytes} (e : ∀ j (l : j < b.length), u i (1 + j) = [b[j].toNat]) : abscissa (S) b.length u i = [beNat b] := by
  have := load_real (R := R) (K := { K with size := b.length }) (ι := fun _ => values b) (h := 0) rfl rfl
  rw [← this, abscissa, Expect.load, List.range'_eq_map_range, List.map_map]
  refine congrArg (f (S) "load") (List.map_congr_left fun j hj => ?_)
  show u i (1 + j) = ((values b).map ([·])).getD j []
  simp [e j (List.mem_range.1 hj), values, List.mem_range.1 hj]
theorem check_real (ok a m : ℕ) : f (S) "check" [[ok], [a], [m]] = [if 0 < a ∧ a < m then ok else 0] := rfl
theorem add_real (a b : ℕ) : f (S) "add" [[a], [b]] = [(a + b) % 2 ^ 576] := rfl
theorem two_real : two (S) = [2] := by rw [two, num_real, add_real, Nat.mod_eq_of_lt (by norm_num)]
theorem four_real : four (S) = [4] := by rw [four, two_real, add_real, Nat.mod_eq_of_lt (by norm_num)]
theorem five_real : five (S) = [5] := by rw [five, four_real, num_real, add_real, Nat.mod_eq_of_lt (by norm_num)]
theorem tags_real {t : ℕ → ℕ} : ∀ n, (∀ i < n, tag (S) u i = [t i]) → tags (S) u n = [if ∀ i < n, 1 < t i ∧ t i < 4 then ones else 0]
  | 0, _ => by simp [tags, num_real, ones]
  | n + 1, h => by
    rw [tags, tags_real n fun i hi => h i (by omega), h n (by omega), num_real, check_real, four_real, check_real]
    simp only [Nat.forall_lt_succ_right]
    split_ifs <;> first | rfl | omega | tauto

theorem treeOn_real (k : K.Of C R) (r : Rooted C) {bs : List Bytes} (ne : bs ≠ []) (sp : Spells u bs) (h : ∀ i (h : i < bs.length), bs[i].length = C.bytes + 1 ∧ beNat bs[i].tail < C.p) :
    ∃ v, (treeOn (S) K.size K.bits K.halfY [(4 * C.b : C.F).val] u bs.length).Holds (D) v ∧ Lifts C bs v := by
  let t (i : ℕ) := (bs.getD i []).headD 0
  let x (i : ℕ) := (bs.getD i []).tail
  have at' (i) (hi : i < bs.length) : bs[i] = t i :: x i ∧ (x i).length = C.bytes ∧ beNat (x i) < C.p := by
    obtain ⟨a, b⟩ := h i hi
    simp only [t, x, List.getD_eq_getElem _ _ hi]
    generalize bs[i] = c at a b
    cases c <;> simp_all
  have tg (i) (hi : i < bs.length) : tag (S) u i = [(t i).toNat] := tag_real ((sp i hi 0 (by rw [(h i hi).1]; omega)).trans (by simp [(at' i hi).1]))
  have ab (i) (hi : i < bs.length) : abscissa (S) K.size u i = [beNat (x i)] := by rw [k.size, ← (at' i hi).2.1]; exact abscissa_real K fun j l => (sp i hi (1 + j) (by rw [(h i hi).1, ← (at' i hi).2.1]; omega)).trans (by simp [(at' i hi).1, add_comm 1])
  have ag (i) (hi : i < bs.length) : again (S) K.size u i = [beNat (x i)] := by rw [again, ab i hi]; exact congrArg ([·]) (ZMod.val_cast_of_lt (at' i hi).2.2)
  obtain ⟨len, off, sq⟩ := lifted_spec r k.halfY.2 (xs := (List.range bs.length).map fun i => (beNat (x i) : C.F)) (by simpa)
  have fd : found (S) K.size K.bits K.halfY [(4 * C.b : C.F).val] u bs.length = (ops C).lifted C.bits (4 * C.b) K.halfY ((List.range bs.length).map fun i => (beNat (x i) : C.F)) := by
    rw [found, k.bits, List.map_congr_left fun i hi => congrArg (set (S)) (ab i (List.mem_range.1 hi))]
    exact congrArg (fun b => (ops C).lifted C.bits b K.halfY _) (ZMod.natCast_zmod_val _)
  simp only [treeOn, fd]
  generalize (ops C).lifted _ _ _ _ = w at len off sq
  simp only [List.length_map, List.length_range, List.forall_mem_map, List.mem_range] at len off
  have small : C.p < 2 ^ 576 - 1 := by
    have := k.small.1; have := C.n_lower; have := C.p_upper; have := C.bits_large
    have : 2 ^ C.bits = 2 * 2 ^ (C.bits - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have ok : f (S) "check" [tags (S) u bs.length, f (S) "add" [(S).get w.1, (S).num 1], two (S)] = [if ∀ b ∈ bs, (C.decodeC b).isSome then ones else 0] := by
    have l := ZMod.val_lt w.1
    rw [tags_real _ tg, show f (S) "add" [(S).get w.1, (S).num 1] = [(w.1.val + 1) % 2 ^ 576] from rfl, Nat.mod_eq_of_lt (by omega), two_real, check_real, ← ite_and]
    congr 2
    rw [show (0 < w.1.val + 1 ∧ w.1.val + 1 < 2) = (w.1 = 0) by rw [← ZMod.val_eq_zero]; ext; omega, off, List.forall_mem_iff_forall_getElem, eq_iff_iff]
    refine ⟨fun c i hi => ?_, fun c => ?_⟩
    · rw [(at' i hi).1]; exact (decodes (at' i hi).2.1 (at' i hi).2.2).1.2 ⟨c.2 i hi, c.1 i hi⟩
    · have c (i hi) := (decodes (at' i hi).2.1 (at' i hi).2.2).1.1 ((at' i hi).1 ▸ c i hi)
      exact ⟨fun i hi => (c i hi).2, fun i hi => (c i hi).1⟩
  rw [ok]
  have mem {y i} (m : (y, i) ∈ w.2.zipIdx) : ∃ hi : i < bs.length, y = w.2[i] := by
    obtain ⟨a, b⟩ := List.mem_zipIdx' m; exact ⟨len ▸ a, b⟩
  have half : C.p < 2 * K.halfY := by
    by_contra c
    have : (2 * K.halfY) % C.p = 1 % C.p := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by exact_mod_cast k.halfY.2)
    have p4 := C.p_mod_four
    rw [Nat.mod_eq_of_lt C.p_prime.one_lt, Nat.mod_eq_of_lt (by omega)] at this; omega
  have big := k.small.2.1
  refine ⟨_, ⟨List.forall_mem_append.2 ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · simp only [List.forall_mem_cons, num_real, five_real, pre_set, pre_status, ZMod.val_lt, k.halfY.1, true_and, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨by omega, by omega, by omega, by split <;> simp⟩
  · simp only [List.forall_mem_flatMap]
    rintro ⟨y, i⟩ m
    obtain ⟨hi, -⟩ := mem m
    have := (t i).toNat_lt
    have l := ZMod.val_lt (y * (K.halfY : C.F))
    have md : (y * (K.halfY : C.F)).val % K.halfY < C.p := (Nat.mod_le ..).trans_lt l
    simp only [List.forall_mem_cons, ab i hi, ag i hi, tg i hi, pre_set, pre_store, (at' i hi).2.2, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and]
    exact ⟨by omega, l.trans half, md, by split <;> simp, by split <;> simp⟩
  have by' (ok a) : bytes (S) K.size [ok] [a] = shown (if ok = 0 then zeros K.size else beBytes K.size a) := bytes_real ok a
  have od (y i) : ordinate (S) K.halfY u y i = [_] := rfl
  unfold Lifts
  split <;> rename_i c
  · rw [show f (S) "status" [[ones]] = [0] from rfl, shown, List.map_flatMap]
    congr 1
    have z : w.1 = 0 := off.2 fun i hi => ((decodes (at' i hi).2.1 (at' i hi).2.2).1.1 ((at' i hi).1 ▸ c _ (List.getElem_mem hi))).2
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.ext_getElem (by simp [len]) fun i h1 hi => ?_
    have hi : i < bs.length := by simpa using hi
    have d := decodes (t := t i) (at' i hi).2.1 (at' i hi).2.2
    have tt := (d.1.1 ((at' i hi).1 ▸ c _ (List.getElem_mem hi))).1
    have q : w.2[i] ^ 2 = Curve.rhs (beNat (x i) : C.F) := by simpa using (sq z).get (i := i) (by simpa) (len ▸ hi)
    obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn (C := C) q
    obtain ⟨s1, s2⟩ := signed_spec k.halfY.1 k.halfY.2 (Curve.y_ne_zero hP) tt
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, (at' i hi).1, d.2 _ tt (s1.trans q) s2, List.map_append, ag i hi, ordinate, five_real, tg i hi, get_real, by', if_neg (show ones ≠ 0 by decide)]
    simp only [k.size]; rfl
  · rw [show f (S) "status" [[0]] = [1] from rfl]
    congr 1
    refine List.eq_replicate_iff.2 ⟨?_, fun b hb => ?_⟩
    · simp only [List.length_flatMap, bytes, List.length_append, List.length_map, List.length_range, List.map_const', List.sum_replicate_nat, List.length_zipIdx, len, k.size]; ring
    · obtain ⟨⟨y, i⟩, m, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨hi, -⟩ := mem m
      simp only [ag i hi, od, by', if_true, shown, zeros, List.mem_append, List.mem_map, List.mem_replicate, or_self] at hb
      obtain ⟨_, ⟨-, rfl⟩, rfl⟩ := hb; rfl

/-- STATUS: LIFT gives the points of n compressed strings, or fails if one is not that of a point. -/
theorem tree_real (k : K.Of C R) (r : Rooted C) {bs : List Bytes} (ne : bs ≠ []) (h : Packed C ι bs) (e : ι 13 = [(4 * C.b : C.F).val]) :
    ∃ v, (tree (S) K.size K.bits K.halfY bs.length).Holds (D) v ∧ Lifts C bs v := by
  rw [tree, inp_real, e]
  refine treeOn_real k r ne (fun i hi j l => ?_) fun i hi => (h i hi).2
  show ((ι (60 + i)).map ([·])).getD j [] = _
  simp [(h i hi).1, values, l]

/-- What LIFT for n points promises -/
def Says (C : Curve) (ι : ℕ → List ℕ) (n : ℕ) (r : List (List ℕ)) : Prop :=
  ∀ bs : List Bytes, bs.length = n → Rooted C → Packed C ι bs → ι 13 = [(4 * C.b : C.F).val] → Lifts C bs r

theorem promised (k : K.Of C R) {n} (n0 : 0 < n) (hn : n ≤ 40) (r) (m : ¬ Says C ι n r) {ι' : ℕ → List ℕ} (s : ∀ i < 100, ι' i = ι i) :
    ∃ v, (tree (real C.p (D) ι') K.size K.bits K.halfY n).Holds (D) v ∧ Says C ι n v := by
  have g (bs : List Bytes) (l : bs.length = n) (r : Rooted C) (p : Packed C ι bs) (e : ι 13 = [(4 * C.b : C.F).val]) :=
    l ▸ tree_real (ι := ι') k r (List.ne_nil_of_length_pos (by omega)) (fun i hi => by rw [s _ (by omega)]; exact p i hi) ((s 13 (by decide)).trans e)
  simp only [Says, not_forall] at m
  obtain ⟨bs, l, a, b, c, -⟩ := m
  obtain ⟨v, t, -⟩ := g bs l a b c
  refine ⟨v, t, fun bs l a b c => ?_⟩
  obtain ⟨v', t', z⟩ := g bs l a b c
  exact (t'.2.symm.trans t.2 :) ▸ z
end Lift

end NistP.Small
