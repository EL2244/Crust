import NistP.GoSmall.Trace.Link.Base
import NistP.GoSmall.Words.DerModel
/-! # The primitives on numbers and bytes -/
namespace NistP.GoSmall.Trace.Link
open Isa NistP.GoSmall.Words
set_option exponentiation.threshold 600
variable {F : Forms} {lanes : Bool} {C : Curve} {h : Pair C F} {R : C.S} {Q : C.Point} {sh : Sums} {Φ : Call → St (impl h lanes) → Option (St (impl h lanes))}

theorem meets_isZero {a f} (B : Behaves Φ ⟨"words.isZero", [.dat a], f, 1⟩ ⟨.isZero, [.words (.dat a)], [], 1, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"words.isZero", [.dat a], f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K _ _ => ⟨trivial, fun res r l _ j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  by_cases c : ∃ n, ι a = [n]
  · obtain ⟨n, e⟩ := c
    obtain ⟨x, lt⟩ := number K (a := .dat a) (by simp) rfl e
    simp only [Rel.holds, Rel.flat, List.map, In.read, x, List.flatten_cons, List.flatten_nil, List.append_nil, length_nine, val_nine lt, forall_const] at r
    simp only [List.map, Arg.ideal, e, gives, r, List.getElem_cons_zero, List.getD_cons_zero]
    split <;> exact num_is (by decide)
  · simp only [List.map, Arg.ideal]; junk

theorem meets_inRange {m a f} (B : Behaves Φ ⟨"modulus.inRange", [.const m, .dat a], f, 1⟩ ⟨.inRange m, [.words (.dat a)], [], 1, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"modulus.inRange", [.const m, .dat a], f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K _ _ => ⟨trivial, fun res r l _ j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  by_cases c : ∃ n, ι a = [n]
  · obtain ⟨n, e⟩ := c
    obtain ⟨x, lt⟩ := number K (a := .dat a) (by simp) rfl e
    simp only [Rel.holds, Rel.flat, List.map, In.read, x, List.flatten_cons, List.flatten_nil, List.append_nil, length_nine, val_nine lt, forall_const] at r
    simp only [List.map, Arg.ideal, e, gives, r, List.getElem_cons_zero, List.getD_cons_zero]
    split <;> exact num_is (by decide)
  · simp only [List.map, Arg.ideal]; junk

theorem meets_sum {a b f} (sb : Small b) (B : Behaves Φ ⟨"words.add", [.dat a, b], f, 1⟩ ⟨.sum, [.words (.dat a), .words b], [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"words.add", [.dat a, b], f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K _ _ => ⟨trivial, fun res r l _ j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  by_cases c : ∃ n k, ι a = [n] ∧ b.ideal ι = [k]
  · obtain ⟨n, k, e, e'⟩ := c
    obtain ⟨x, lt⟩ := number K (a := .dat a) (by simp) rfl e
    obtain ⟨x', lt'⟩ := number K (a := b) (by simp) sb e'
    simp only [Rel.holds, Rel.flat, List.map, In.read, x, x', List.flatten_cons, List.flatten_nil, List.append_nil] at r
    have := r _ _ rfl (length_nine _) (length_nine _)
    simp only [List.map, e', ideal_dat, ideal_const, e, gives, List.getElem_cons_zero, List.getD_cons_zero]
    exact nine_is this.1 (by rw [this.2, val_nine lt, val_nine lt'])
  · simp only [List.map]; rw [show Arg.ideal ι (.dat a) = ι a from rfl]; junk

theorem meets_reduce {m a f} (B : Behaves Φ ⟨"modulus.reduce", [.const m, .dat a], f, 1⟩ ⟨.reduce m, [.words (.dat a)], [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"modulus.reduce", [.const m, .dat a], f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K p _ => ⟨trivial, fun res r l _ j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  by_cases c : ∃ n, ι a = [n]
  · obtain ⟨n, e⟩ := c
    obtain ⟨x, lt⟩ := number K (a := .dat a) (by simp) rfl e
    simp only [List.map, Arg.ideal, e, asks] at p
    simp only [Rel.holds, Rel.flat, List.map, In.read, x, List.flatten_cons, List.flatten_nil, List.append_nil, length_nine, val_nine lt, forall_const] at r
    simp only [List.map, Arg.ideal, e, gives, List.getElem_cons_zero, List.getD_cons_zero]
    exact nine_is (r p).1 (r p).2
  · simp only [List.map, Arg.ideal]; junk

theorem two_ne_S : (2 : C.S) ≠ 0 := fun e => by
  have h : C.n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 C.n).1 (by exact_mod_cast e)
  have := Nat.le_of_dvd (by decide) h
  have := SmallBase.n_odd (C := C); have := C.n_prime.two_le; omega

theorem meets_product (hR : R = 2 ^ (64 * F.words)) {m a b f} (sb : Small b)
    (B : Behaves Φ ⟨"modulus.mul", [.const m, .dat a, b], f, 1⟩ ⟨.product, [.words (.dat a), .words b], [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"modulus.mul", [.const m, .dat a, b], f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K p _ => ⟨trivial, fun res r l _ j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  by_cases c : ∃ n k, ι a = [n] ∧ b.ideal ι = [k]
  · obtain ⟨n, k, e, e'⟩ := c
    obtain ⟨x, lt⟩ := number K (a := .dat a) (by simp) rfl e
    obtain ⟨x', lt'⟩ := number K (a := b) (by simp) sb e'
    simp only [List.map, e', ideal_dat, ideal_const, e, asks] at p
    simp only [Rel.holds, Rel.flat, List.map, In.read, x, x', List.flatten_cons, List.flatten_nil, List.append_nil] at r
    have := r _ _ rfl (length_nine _) (length_nine _)
    simp only [val_nine lt, val_nine lt'] at this
    obtain ⟨t1, t2, t3⟩ := this (p.1 ▸ p.2.1) (p.1 ▸ p.2.2)
    simp only [List.map, e', ideal_dat, ideal_const, e, gives, List.getElem_cons_zero, List.getD_cons_zero]
    refine nine_is t1 ?_
    rw [← ZMod.val_cast_of_lt t2, hR]
    exact congrArg ZMod.val (eq_div_of_mul_eq (pow_ne_zero _ two_ne_S) t3)
  · simp only [List.map]; rw [show Arg.ideal ι (.dat a) = ι a from rfl]; junk

theorem meets_inverse (hR : R = 2 ^ (64 * F.words)) (w0 : 0 < F.words) {name m a i f u s} (hn : name = "modulus.inverseGeneric" ∨ name = "modulus.inverseByUnits")
    (B : Behaves Φ ⟨name, [.const m, .dat a, .int i], f, 1⟩ ⟨.inverse m (if m = C.n then 2 ^ (64 * F.words - 1) else 1) u s, [.words (.dat a)], [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨name, [.const m, .dat a, .int i], f, 1⟩ := by
  refine meets_as "modulus.inverse" (by simp only [List.mem_cons]; tauto) (if_pos hn) one_pos B fun ι mem env K p _ => ⟨trivial, fun res r l _ j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  by_cases c : ∃ n, ι a = [n]
  · obtain ⟨n, e⟩ := c
    obtain ⟨x, lt⟩ := number K (a := .dat a) (by simp) rfl e
    simp only [List.map, Arg.ideal, e, asks] at p
    simp only [Rel.holds, Rel.flat, List.map, In.read, x, List.flatten_cons, List.flatten_nil, List.append_nil, length_nine, val_nine lt, forall_const] at r
    obtain ⟨t1, t2, t3⟩ := r p.2
    simp only [List.map, Arg.ideal, e, gives, List.getElem_cons_zero, List.getD_cons_zero]
    refine nine_is t1 ?_
    rw [← ZMod.val_cast_of_lt t2, t3]
    split
    · subst m
      refine congrArg ZMod.val ?_
      rw [hR, show 64 * F.words = (64 * F.words - 1) + 1 by omega, pow_succ, mul_div_cancel_right₀ _ two_ne_S, div_eq_mul_inv]; push_cast; rfl
    · obtain rfl := p.1.resolve_left ‹_›
      exact congrArg ZMod.val (by simp)
  · simp only [List.map, Arg.ideal]; junk

theorem meets_setBytes {a f} (B : Behaves Φ ⟨"words.setBytes", [.dat a], f, 1⟩ ⟨.setBytes C.bytes, [.bytes (.dat a)], [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"words.setBytes", [.dat a], f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K p _ => ?_
  simp only [List.map, Arg.ideal, asks] at p
  have e := (is_bytes (K a (by simp)) p.1).1
  refine ⟨by simp [Rel.pre, In.read, value, byteWords, ← e, p.2], fun res r l _ j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  simp only [Rel.holds, Rel.flat, List.map, In.read, value, ← e, List.flatten_cons, List.flatten_nil, List.append_nil] at r
  exact nine_is (r _ p.2 rfl).1 (r _ p.2 rfl).2

theorem meets_leftmost {a f} (B : Behaves Φ ⟨"curve.leftmost", [.dat a], f, 1⟩ ⟨.leftmost, [.bytes (.dat a)], [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"curve.leftmost", [.dat a], f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K p _ => ?_
  simp only [List.map, Arg.ideal, asks] at p
  have e := (is_bytes (K a (by simp)) p.1).1
  refine ⟨by simpa [Rel.pre, In.read, value, byteWords, ← e] using p.2, fun res r l _ j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  simp only [Rel.holds, Rel.flat, List.map, In.read, value, ← e, List.flatten_cons, List.flatten_nil, List.append_nil] at r
  have := r _ (by simp [byteWords]) rfl
  exact nine_is this.1 this.2

theorem singles : ∀ {res : List (List W)}, (∀ x ∈ res, x.length = 1) → ∀ j (h : j < res.length), val 64 res[j] = (res.flatten.getD j 0).toNat ∧ val 64 res[j] < 2 ^ 576
  | [w] :: _, _, 0, _ => ⟨by simp [val], by have := w.isLt; simp [val]; omega⟩
  | [_] :: r, l, j + 1, h => by simpa using singles (res := r) (fun x hx => l x (List.mem_cons_of_mem _ hx)) j (by simpa using h)
  | [] :: _, l, _, _ | (_ :: _ :: _) :: _, l, _, _ => by simpa using l _ List.mem_cons_self

theorem meets_fillBytes {a n f} (n0 : 0 < n) (B : Behaves Φ ⟨"words.fillBytes", [.dat a, .int (.ofNat n)], f, n⟩ ⟨.fillBytes n, [.words (.dat a)], [], 1, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"words.fillBytes", [.dat a, .int (.ofNat n)], f, n⟩ := by
  refine meets_data (by simp) n0 B fun ι mem env K _ _ => ⟨trivial, fun res r l w j hj => ?_⟩
  by_cases c : ∃ n, ι a = [n]
  · obtain ⟨v, e⟩ := c
    obtain ⟨x, lt⟩ := number K (a := .dat a) (by simp) rfl e
    simp only [Rel.holds, Rel.flat, List.map, In.read, x, List.flatten_cons, List.flatten_nil, List.append_nil, val_nine lt] at r
    obtain ⟨s1, s2⟩ := singles (fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; simpa using w i hi) j hj
    have jn : j < (beBytes n v).length := by simpa [← l] using hj
    refine num_is' ?_ s2
    have := (beBytes n v)[j].toNat_lt
    simp [Arg.ideal, e, gives, s1, r, byteWords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem jn]
  · simp only [List.map, Arg.ideal]; junk

theorem meets_digits {x y z u m k f} (n0 : 0 < x)
    (B : Behaves Φ ⟨"shape.digits", [.int (.ofNat x), .int (.ofNat y), .int (.ofNat z), .int (.ofNat x), .dat u, .int (.ofNat m), .int (.ofNat k)], f, x⟩ ⟨.digits ⟨x, y, z, 0, 0⟩ m k, [.words (.dat u)], [], 1, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"shape.digits", [.int (.ofNat x), .int (.ofNat y), .int (.ofNat z), .int (.ofNat x), .dat u, .int (.ofNat m), .int (.ofNat k)], f, x⟩ := by
  refine meets_data (by simp) n0 B fun ι mem env K _ _ => ⟨trivial, fun res r l w j hj => ?_⟩
  by_cases c : ∃ n, ι u = [n]
  · obtain ⟨v, e⟩ := c
    obtain ⟨x', lt⟩ := number K (a := .dat u) (by simp) rfl e
    simp only [Rel.holds, Rel.flat, List.map, In.read, x', List.flatten_cons, List.flatten_nil, List.append_nil, val_nine lt] at r
    obtain ⟨s1, s2⟩ := singles (fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; simpa using w i hi) j hj
    refine num_is' ?_ s2
    have q := congrArg (·.getD j 0) r
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (l ▸ hj), Option.map_some, Option.getD_some] at q s1
    simp only [List.map, Arg.ideal, e, gives, Int.toNat, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (l ▸ hj), Option.map_some, Option.getD_some, s1, ← q]
    cases res.flatten[j]? <;> rfl
  · simp only [List.map, Arg.ideal]; junk

theorem meets_half {a b f} (sb : Small b) (B : Behaves Φ ⟨"words.halve", [.dat a, b], f, 1⟩ ⟨.half, [.words (.dat a), .words b], [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"words.halve", [.dat a, b], f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K _ _ => ⟨trivial, fun res r l _ j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  by_cases c : ∃ n k, ι a = [n] ∧ b.ideal ι = [k]
  · obtain ⟨n, k, e, e'⟩ := c
    obtain ⟨x, lt⟩ := number K (a := .dat a) (by simp) rfl e
    obtain ⟨x', lt'⟩ := number K (a := b) (by simp) sb e'
    simp only [Rel.holds, Rel.flat, List.map, In.read, x, x', List.flatten_cons, List.flatten_nil, List.append_nil] at r
    have := r _ _ rfl (length_nine _) (length_nine _)
    simp only [List.map, e', ideal_dat, ideal_const, e, gives, List.getElem_cons_zero, List.getD_cons_zero]
    exact nine_is this.1 (by rw [this.2, val_nine lt, val_nine lt'])
  · simp only [List.map]; rw [show Arg.ideal ι (.dat a) = ι a from rfl]; junk

theorem meets_veil {a f} (B : Behaves Φ ⟨"limbs.setWords", [.dat a], f, 1⟩ ⟨.veil, [.words (.dat a)], [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"limbs.setWords", [.dat a], f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K _ _ => ⟨trivial, fun res r l w j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  by_cases c : ∃ n, ι a = [n]
  · obtain ⟨n, e⟩ := c
    obtain ⟨x, lt⟩ := number K (a := .dat a) (by simp) rfl e
    simp only [Rel.holds, Rel.flat, List.map, In.read, x, List.flatten_cons, List.flatten_nil, List.append_nil, val_nine lt] at r
    simp only [List.map, Arg.ideal, e, gives, List.getElem_cons_zero, List.getD_cons_zero]
    exact nine_is (by simp [r, veilWords]) (r ▸ rfl)
  · simp only [List.map, Arg.ideal]; junk

theorem meets_unveil {a f} (B : Behaves Φ ⟨"words.setLimbs", [.dat a], f, 1⟩ ⟨.unveil, [.words (.dat a)], [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"words.setLimbs", [.dat a], f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K p _ => ⟨trivial, fun res r l w j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  by_cases c : ∃ n, ι a = [n]
  · obtain ⟨n, e⟩ := c
    obtain ⟨x, lt⟩ := number K (a := .dat a) (by simp) rfl e
    simp only [List.map, Arg.ideal, e, asks] at p
    obtain ⟨v, hv, rfl⟩ := p
    simp only [Rel.holds, Rel.flat, List.map, In.read, x, List.flatten_cons, List.flatten_nil, List.append_nil] at r
    have := r v hv (val_mod _ _ (by simp [length_nine, veilWords]) (val_nine lt))
    simp only [List.map, Arg.ideal, e, gives, List.getElem_cons_zero, List.getD_cons_zero, unveil hv]
    exact nine_is this.1 this.2
  · simp only [List.map, Arg.ideal]; junk

theorem meets_diff {a b f} (sm : Small b) (B : Behaves Φ ⟨"words.sub", [.dat a, b], f, 2⟩ ⟨.diff, [.words (.dat a), .words b], [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"words.sub", [.dat a, b], f, 2⟩ := by
  refine meets_data (by simp) two_pos B fun ι mem env K _ _ => ⟨trivial, fun res r l w j hj => ?_⟩
  obtain ⟨y, z, rfl⟩ := List.length_eq_two.1 l
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 (w 1 (by simp))
  by_cases c : ∃ n m, ι a = [n] ∧ b.ideal ι = [m]
  · obtain ⟨n, m, e, e'⟩ := c
    obtain ⟨x, lt⟩ := number K (a := .dat a) (by simp) rfl e
    obtain ⟨x', lt'⟩ := number K (a := b) (by simp) sm e'
    simp only [Rel.holds, Rel.flat, List.map, In.read, x, x', List.flatten_cons, List.flatten_nil, List.append_nil] at r
    obtain ⟨u, k, e1, lu, e2, e3⟩ := r _ _ rfl (length_nine _) (length_nine _)
    obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' e1 rfl
    simp only [val_nine lt, val_nine lt'] at e2 e3
    have := val_lt y
    simp only [List.map, ideal_dat, e, e', gives]
    match j, hj with
    | 0, _ => exact nine_is lu (by rw [lu] at this; rw [e2] at e3; split at e3 <;> simp at e3 <;> omega)
    | 1, _ => exact num_is' (by rw [e2]; split <;> rfl) (by rw [e2]; split <;> simp [val])
  · simp only [List.map, ideal_dat]; junk

theorem meets_leftmost' {n r f} (n0 : 0 < n) (l : r.length = n) (sm : r.all (fun | .dat _ => true | .const b => b < 256 | _ => false))
    (hb : 2 ≤ C.bytes ∧ C.bytes ≤ 128) (B : Behaves Φ ⟨"curve.leftmost", .items n :: r, f, 1⟩ ⟨.leftmost, r.map .word, [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"curve.leftmost", .items n :: r, f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K p _ => ?_
  obtain ⟨a, r, rfl⟩ := List.exists_cons_of_length_pos (l ▸ n0)
  simp only [List.map_cons, asks] at p
  have x : (((a :: r).map In.word).map (·.read mem env)).flatten = byteWords (((a :: r).map (·.ideal ι)).map fun b => .ofNat (b.headD 0)) := by
    simp only [List.map_map, byteWords, Function.comp_def, In.read, ← List.flatMap_def, List.flatMap_singleton', ← List.map_eq_flatMap]
    refine List.map_congr_left fun b hb => ?_
    obtain ⟨k, lt, e⟩ := p.2.2 _ (List.mem_map_of_mem (f := (·.ideal ι)) hb)
    have := List.all_eq_true.1 sm b hb
    rw [(number K (List.mem_cons_of_mem _ hb) (by cases b <;> first | rfl | exact decide_eq_true ((of_decide_eq_true this).trans (by decide)) | cases this) e).1, e]
    simp [Nat.mod_eq_of_lt lt]
  have len : (byteWords (((a :: r).map (·.ideal ι)).map fun b => .ofNat (b.headD 0))).length = C.bytes := by simpa [byteWords] using p.2.1
  refine ⟨by simp only [Rel.pre, x, len]; omega, fun res q l _ j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  simp only [Rel.holds, Rel.flat, x, List.flatten_cons, List.flatten_nil, List.append_nil] at q
  have := q _ (by simp [byteWords]) rfl
  exact nine_is this.1 this.2

theorem meets_setBytes' {n r f} (n0 : 0 < n) (l : r.length = n) (sm : r.all (fun | .dat _ => true | .const b => b < 256 | _ => false))
    (B : Behaves Φ ⟨"words.setBytes", .items n :: r, f, 1⟩ ⟨.setBytes n, r.map .word, [], 9, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"words.setBytes", .items n :: r, f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K p _ => ?_
  obtain ⟨a, r, rfl⟩ := List.exists_cons_of_length_pos (l ▸ n0)
  simp only [List.map_cons, asks] at p
  have x : (((a :: r).map In.word).map (·.read mem env)).flatten = byteWords (((a :: r).map (·.ideal ι)).map fun b => .ofNat (b.headD 0)) := by
    simp only [List.map_map, byteWords, Function.comp_def, In.read, ← List.flatMap_def, List.flatMap_singleton', ← List.map_eq_flatMap]
    refine List.map_congr_left fun b hb => ?_
    obtain ⟨k, lt, e⟩ := p.2.2 _ (List.mem_map_of_mem (f := (·.ideal ι)) hb)
    have := List.all_eq_true.1 sm b hb
    rw [(number K (List.mem_cons_of_mem _ hb) (by cases b <;> first | rfl | exact decide_eq_true ((of_decide_eq_true this).trans (by decide)) | cases this) e).1, e]
    simp [Nat.mod_eq_of_lt lt]
  have len : (byteWords (((a :: r).map (·.ideal ι)).map fun b => .ofNat (b.headD 0))).length = n := by simpa [byteWords] using l
  refine ⟨by simp only [Rel.pre, x, len], fun res q l _ j hj => ?_⟩
  obtain ⟨y, rfl⟩ := one_res l
  obtain rfl : j = 0 := by simpa using hj
  simp only [Rel.holds, Rel.flat, x, List.flatten_cons, List.flatten_nil, List.append_nil] at q
  have := q _ (by simpa [byteWords] using len) rfl
  exact nine_is this.1 this.2

theorem meets_touch {t len n r e f} (hr : r.getLast? = some (.int (.ofNat e))) (lt : len < 2 ^ 32) (sm : r.all small) {u}
    (B : Behaves Φ ⟨"touch", .tab t 0 len :: .items n :: r, f, 1⟩ ⟨.touch e u (len / e), .table t 0 len :: r.dropLast.map .word, [], 1, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"touch", .tab t 0 len :: .items n :: r, f, 1⟩ := by
  refine meets_data (by simp) one_pos B fun ι mem env K p nd => ⟨?_, fun _ _ _ _ _ _ => by rw [List.map_cons, List.map_cons, gives] <;> first | exact is_junk _ | simp⟩
  have hl := nd (by decide) t 0 len (by simp)
  simp only [List.map_cons, asks, Arg.ideal, List.getLast?_map, hr, Option.map_some, Option.some.injEq, List.cons.injEq, and_true, exists_eq_left', ← List.map_dropLast,
    List.forall_mem_map, List.getD_eq_getElem?_getD, hl, Option.getD_some] at p
  obtain ⟨p1, p2, p3⟩ := p
  simp only [Rel.pre, List.map_cons, List.drop_succ_cons, List.drop_zero, List.map_map, List.forall_mem_flatten, List.forall_mem_map, Function.comp, In.read, List.forall_mem_singleton]
  intro d hd
  obtain ⟨k, e1, le⟩ := p3 d hd
  have m := List.mem_of_mem_dropLast hd
  rw [(number K (by simp [m]) (List.all_eq_true.1 sm d m) e1).1]
  have : k / 2 + 1 ≤ len := (Nat.le_mul_of_pos_left _ p2).trans le
  have : k / 2 + 1 ≤ len / e := (Nat.le_div_iff_mul_le p2).2 (mul_comm e _ ▸ le)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem meets_op {name a b f} (hn : name ∈ ["==", "!=", "&", "|", ">>", "<<", "+", "^", "word"]) (sa : Small a) (sb : Small b)
    (B : ∀ s d, plain s.mem ⟨name, [a, b], f, 1⟩ ([a, b].map (value s.env)) = some d → Φ ⟨name, [a, b], f, 1⟩ s = some ⟨s.mem, fun i => if i = f then d else s.env i⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨name, [a, b], f, 1⟩ := by
  refine meets_plain (by simp only [List.mem_cons] at hn ⊢; tauto) B fun ι mem env K p => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  by_cases c : ∃ n k, a.ideal ι = [n] ∧ b.ideal ι = [k]
  · obtain ⟨n, k, e, e'⟩ := c
    obtain ⟨x, lt⟩ := number K (a := a) (by simp) sa e
    obtain ⟨x', lt'⟩ := number K (a := b) (by simp) sb e'
    simp only [List.map, e, e'] at p ⊢
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [plain, x, x', gives, List.getD_cons_zero]
    · exact ⟨_, rfl, num_is (by split <;> decide)⟩
    · exact ⟨_, rfl, num_is (by split <;> decide)⟩
    · exact ⟨_, rfl, num_is (Nat.and_le_left.trans_lt lt)⟩
    · exact ⟨_, rfl, num_is (Nat.or_lt_two_pow lt lt')⟩
    · exact ⟨_, rfl, num_is ((Nat.shiftRight_le ..).trans_lt lt)⟩
    · exact ⟨_, rfl, num_is ((Nat.mod_lt _ (by decide)).trans (by decide))⟩
    · exact ⟨_, rfl, is_junk _⟩
    · exact ⟨_, rfl, num_is (Nat.xor_lt_two_pow lt lt')⟩
    · exact ⟨_, if_pos p, num_is ((Nat.mod_lt _ (by decide)).trans (by decide))⟩
  · simp only [List.map] at p ⊢
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 8 exact ⟨_, rfl, by junk⟩
    rw [asks] at p <;> simp_all

theorem meets_unary {name a f} (hn : name ∈ ["uint64", "-uint64", "uint8", "len"])
    (B : ∀ s d, plain s.mem ⟨name, [.dat a], f, 1⟩ ([.dat a].map (value s.env)) = some d → Φ ⟨name, [.dat a], f, 1⟩ s = some ⟨s.mem, fun i => if i = f then d else s.env i⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨name, [.dat a], f, 1⟩ := by
  refine meets_plain (by simp only [List.mem_cons] at hn ⊢; tauto) B fun ι mem env K p => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  have k := K a (by simp)
  rcases hn with rfl | rfl | rfl | rfl <;> refine ⟨_, rfl, ?_⟩ <;> simp only [List.map, Arg.ideal] at p ⊢
  · exact k
  iterate 2
    by_cases c : ∃ n, ι a = [n]
    · obtain ⟨n, e⟩ := c
      rw [(number K (a := .dat a) (by simp) rfl e).1, e]
      exact num_is ((Nat.mod_lt _ (by decide)).trans (by decide))
    · junk
  · obtain ⟨e, l⟩ := is_bytes k p
    exact num_is' (by rw [gives, e]; rfl) (l.trans (by decide))

theorem read_bytes {args ι mem env} {x : List Arg} (K : Known F C.p lanes args ι env) (m : x ⊆ args) (s : x.all byte) (p : ∀ b ∈ x.map (·.ideal ι), ∃ n < 256, b = [n]) :
    x.map (fun a => UInt8.ofNat (value env a).number) = single (x.map (·.ideal ι)) ∧ ((x.map In.word).map (·.read mem env)).flatten = byteWords (single (x.map (·.ideal ι))) := by
  have k (b) (hb : b ∈ x) : ∃ n < 256, b.ideal ι = [n] ∧ (value env b).number = n := by
    obtain ⟨k, lt, e⟩ := p _ (List.mem_map_of_mem (f := (·.ideal ι)) hb)
    have := List.all_eq_true.1 s b hb
    exact ⟨k, lt, e, (number K (m hb) (by cases b <;> first | rfl | exact decide_eq_true ((of_decide_eq_true this).trans (by decide)) | cases this) e).1⟩
  simp only [single, List.map_map, byteWords, Function.comp_def, In.read, ← List.flatMap_def, List.flatMap_singleton', ← List.map_eq_flatMap]
  constructor <;> refine List.map_congr_left fun b hb => ?_ <;> obtain ⟨n, lt, e, e'⟩ := k b hb <;> simp [e, e', Nat.mod_eq_of_lt lt]

theorem meets_bytes {n l f} (lt : n < 2 ^ 63) (e : l.length = n) (s : l.all byte)
    (B : ∀ s d, plain s.mem ⟨"bytes", .items n :: l, f, 1⟩ ((.items n :: l).map (value s.env)) = some d → Φ ⟨"bytes", .items n :: l, f, 1⟩ s = some ⟨s.mem, fun i => if i = f then d else s.env i⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"bytes", .items n :: l, f, 1⟩ :=
  meets_plain (by simp) B fun ι mem env K p => ⟨_, rfl, by
    rw [List.map_map, Function.comp_def, (read_bytes (mem := mem) K (List.subset_cons_self ..) s p.2).1]; exact ⟨rfl, by simpa [single, e] using lt⟩⟩

theorem length_filled {n} {y : Bytes} (l : y.length ≤ n) : (filledWords n y).length = n + 1 := by simp [filledWords, byteWords, NistP.zeros]; omega
theorem signature_fits {n} {d : Bytes} (l : d.length = 2 * n) (h : n ≤ 66) : (Der.signature (beNat (d.take n)) (beNat (d.drop n))).length ≤ 2 * n + 9 :=
  Words.Der.length_signature ((beNat_lt _).trans_eq (by rw [List.length_take_of_le (by omega)])) ((beNat_lt _).trans_eq (by rw [List.length_drop]; congr 1; omega)) h

theorem filled_is {n} {y : Bytes} (l : y.length ≤ n) (lt : n < 2 ^ 63) {res : List (List W)} (e : res.flatten = filledWords n y) (w : ∀ j (h : j < res.length), res[j].length = if j = 0 then 1 else 1)
    (ln : res.length = n + 1) (j) (hj : j < res.length) : is F C.p lanes (.num (val 64 res[j])) ((filled n y).getD j []) := by
  obtain ⟨s1, s2⟩ := singles (fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; simpa using w i hi) j hj
  refine num_is' ?_ s2
  have lz : (y ++ NistP.zeros (n - y.length)).length = n := by simp [NistP.zeros]; omega
  rw [s1, e, filled, filledWords, byteWords]
  generalize y ++ NistP.zeros (n - y.length) = z at lz
  rcases Nat.lt_or_ge j n with c | c
  · have := (z[j]'(lz ▸ c)).toNat_lt
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, lz, c]
  · obtain rfl : j = n := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, lz]; omega

theorem meets_readDER {r a f} (hb : C.bytes ≤ 66) (e : List.drop (2 * C.bytes) r = [.dat a])
    (B : Behaves Φ ⟨"readDER", .items (2 * C.bytes) :: r, f, 2 * C.bytes + 1⟩ ⟨.readDER C.bytes, [.bytes (.dat a)], [], 1, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"readDER", .items (2 * C.bytes) :: r, f, 2 * C.bytes + 1⟩ := by
  refine meets_data (by simp) (Nat.succ_pos _) B fun ι mem env K p _ => ?_
  have last : ((Arg.items (2 * C.bytes) :: r).map (·.ideal ι)).getLastD [] = ι a := by rw [← List.take_append_drop (2 * C.bytes) r, e, ← List.cons_append, List.map_append]; exact List.getLastD_concat
  simp only [asks, gives, last] at p ⊢
  obtain ⟨b, l⟩ := is_bytes (K a (.inl (List.mem_cons_of_mem _ (List.mem_of_mem_drop (e ▸ List.mem_singleton_self _))))) p
  simp only [Rel.pre, Rel.holds, Rel.flat, List.map, In.read, List.flatten_cons, List.flatten_nil, List.append_nil, value, b]
  exact ⟨by simpa [byteWords] using l, fun res q ln w => filled_is (by unfold Der.raw; split <;> simp [two_mul]) (by omega) (q _ rfl) w ln⟩

theorem meets_writeDER {r k x f} (hb : C.bytes ≤ 66) (e : List.drop (2 * C.bytes + 9) r = .items k :: x) (l : x.length = 2 * C.bytes) (s : x.all byte)
    (B : Behaves Φ ⟨"writeDER", .items (2 * C.bytes + 9) :: r, f, 2 * C.bytes + 9 + 1⟩ ⟨.writeDER C.bytes, x.map .word, [], 1, []⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"writeDER", .items (2 * C.bytes + 9) :: r, f, 2 * C.bytes + 9 + 1⟩ := by
  refine meets_data (by simp) (Nat.succ_pos _) B fun ι mem env K p _ => ?_
  have rest : ((Arg.items (2 * C.bytes + 9) :: r).map (·.ideal ι)).drop (2 * C.bytes + 11) = x.map (·.ideal ι) := by
    rw [← List.map_drop, show 2 * C.bytes + 11 = 2 * C.bytes + 9 + 1 + 1 from rfl, List.drop_succ_cons, ← List.tail_drop, e]; rfl
  simp only [asks, gives, rest] at p ⊢
  have y := (read_bytes (mem := mem) K (fun _ m => List.mem_cons_of_mem _ (List.mem_of_mem_drop (e ▸ List.mem_cons_of_mem _ m))) s p).2
  have ls : (single (x.map (·.ideal ι))).length = 2 * C.bytes := by simp [single, l]
  simp only [Rel.pre, Rel.holds, Rel.flat, y]
  exact ⟨by simpa [byteWords] using ls, fun res q ln w => filled_is (signature_fits ls hb) (by omega) (q _ ls rfl) w ln⟩

theorem meets_cut {a i j f} (si : Small i) (sj : Small j)
    (B : ∀ s d, plain s.mem ⟨"cut", [.dat a, i, j], f, 1⟩ ([.dat a, i, j].map (value s.env)) = some d → Φ ⟨"cut", [.dat a, i, j], f, 1⟩ s = some ⟨s.mem, fun i => if i = f then d else s.env i⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"cut", [.dat a, i, j], f, 1⟩ := by
  refine meets_plain (by simp) B fun ι mem env K p => ?_
  simp only [List.map, ideal_dat] at p ⊢
  by_cases c : ∃ n k, i.ideal ι = [n] ∧ j.ideal ι = [k]
  · obtain ⟨n, k, e, e'⟩ := c
    rw [e, e'] at p ⊢
    obtain ⟨b, l⟩ := is_bytes (K a (by simp)) p.1
    simp only [plain, (number K (a := i) (by simp) si e).1, (number K (a := j) (by simp) sj e').1, gives, List.getD_cons_zero, b]
    exact ⟨_, if_pos (by have := p.2; rwa [b] at this), rfl, by rw [List.length_drop]; exact ((Nat.sub_le ..).trans (List.length_take_le' ..)).trans_lt l⟩
  · rw [asks] at p <;> simp_all

theorem meets_byte {a i f} (lt : i < 2 ^ 63)
    (B : ∀ s d, plain s.mem ⟨"byte", [.dat a, .int (.ofNat i)], f, 1⟩ ([.dat a, .int (.ofNat i)].map (value s.env)) = some d → Φ ⟨"byte", [.dat a, .int (.ofNat i)], f, 1⟩ s = some ⟨s.mem, fun j => if j = f then d else s.env j⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"byte", [.dat a, .int (.ofNat i)], f, 1⟩ := by
  refine meets_plain (by simp) B fun ι mem env K p => ?_
  simp only [List.map, Arg.ideal, Int.toNat, asks] at p ⊢
  obtain ⟨b, -⟩ := is_bytes (K a (by simp)) p.1
  have l : i < (env a).asBytes.length := by have := p.2; rw [b] at this; simpa [unbytes, bytes] using this
  refine ⟨.num (env a).asBytes[i].toNat, by simp [plain, value, Data.number, l], num_is' ?_ ((UInt8.toNat_lt _).trans (by decide))⟩
  have e : ι a = bytes (env a).asBytes := by
    have k := K a (by simp); have := p.1
    generalize ι a = d at *; generalize env a = x at *
    rcases d with _ | ⟨u, _ | ⟨v, d⟩⟩ <;> cases this <;> cases x <;> simp_all [is, Data.asBytes, bytes]
  rw [e]; simp [gives, bytes, add_comm 2, l]

theorem meets_length {args f}
    (B : ∀ s d, plain s.mem ⟨"length", args, f, 1⟩ (args.map (value s.env)) = some d → Φ ⟨"length", args, f, 1⟩ s = some ⟨s.mem, fun i => if i = f then d else s.env i⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ ⟨"length", args, f, 1⟩ :=
  meets_plain (by simp) B fun ι mem env K p => ⟨_, rfl, by rw [gives] <;> first | exact is_junk _ | simp⟩

end NistP.GoSmall.Trace.Link
