import Refine.SeedEngine.Proof.Honest.Curve
import Refine.SeedEngine.Proof.Terms
/-! # Vectors that fill a ring and a count -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- One plane holds the bits. -/
theorem plane_one {m : ℕ} {y : K} : (∃ a < 2 ^ 1, inE m a = y) ↔ ∃ b, y = bitK b := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · exact ⟨false, by simp [inE]⟩
    · exact ⟨true, by simp [inE]⟩
  · rintro ⟨b, rfl⟩
    cases b
    · exact ⟨0, by norm_num, by simp [inE]⟩
    · exact ⟨1, by norm_num, by simp [inE]⟩
theorem getD_zip {R : Type} [Zero R] (f : R → R → R) (h0 : f 0 0 = 0) {a b : List R} (h : a.length = b.length) (i : ℕ) :
    (List.zipWith f a b).getD i 0 = f (a.getD i 0) (b.getD i 0) := by
  by_cases c : i < a.length
  · rw [List.getD_eq_getElem _ _ (by simpa [← h] using c), List.getD_eq_getElem _ _ c, List.getD_eq_getElem _ _ (h ▸ c), List.getElem_zipWith]
  · rw [List.getD_eq_default _ _ (by simpa [← h] using c), List.getD_eq_default _ _ (not_lt.1 c), List.getD_eq_default _ _ (h ▸ not_lt.1 c), h0]
theorem getD_map0 {R S : Type} [Zero R] [Zero S] (f : R → S) (h0 : f 0 = 0) (a : List R) (i : ℕ) : (a.map f).getD i 0 = f (a.getD i 0) := by
  rw [← h0, List.getD_map]
theorem mem_zip {R : Type} {f : R → R → R} {a b : List R} {y : R} (h : y ∈ List.zipWith f a b) : ∃ u ∈ a, ∃ w ∈ b, y = f u w := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨_, List.getElem_mem _, _, List.getElem_mem _, List.getElem_zipWith⟩
theorem list_ext {R : Type} [Zero R] {a b : List R} {c : ℕ} (ha : a.length = c) (hb : b.length = c) (h : ∀ i < c, a.getD i 0 = b.getD i 0) :
    a = b :=
  List.ext_getElem (ha.trans hb.symm) fun i h1 h2 => by
    have := h i (ha ▸ h1)
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

namespace Vec.Fills
variable {m planes : ℕ} {ring : Ring} {c : ℕ} {v w : Vec}
/-- The four shapes of a vector that fills. -/
theorem cases (h : v.Fills m planes ring c) :
    (ring = .Bit ∧ ∃ l, v = .k l ∧ l.length = c ∧ ∀ y ∈ l, ∃ a < 2 ^ planes, inE m a = y) ∨ (ring = .Residue ∧ ∃ l, v = .q l ∧ l.length = c) ∨
      (ring = .K ∧ ∃ l, v = .k l ∧ l.length = c) ∨ (ring = .F ∧ ∃ l, v = .f l ∧ l.length = c) := by
  cases v with
  | k l =>
    obtain ⟨a, b | b⟩ := h
    · exact .inr (.inr (.inl ⟨b, l, rfl, a⟩))
    · exact .inl ⟨b.1, l, rfl, a, b.2⟩
  | f l => exact .inr (.inr (.inr ⟨h.2, l, rfl, h.1⟩))
  | q l => exact .inr (.inl ⟨h.2, l, rfl, h.1⟩)
  | _ => exact h.elim
theorem bit (h : v.Fills m planes .Bit c) : ∃ l, v = .k l ∧ l.length = c ∧ ∀ y ∈ l, ∃ a < 2 ^ planes, inE m a = y := by
  rcases h.cases with h | h | h | h
  exacts [h.2, (nomatch h.1), (nomatch h.1), (nomatch h.1)]
theorem residue (h : v.Fills m planes .Residue c) : ∃ l, v = .q l ∧ l.length = c := by
  rcases h.cases with h | h | h | h
  exacts [(nomatch h.1), h.2, (nomatch h.1), (nomatch h.1)]
theorem wholeK (h : v.Fills m planes .K c) : ∃ l, v = .k l ∧ l.length = c := by
  rcases h.cases with h | h | h | h
  exacts [(nomatch h.1), (nomatch h.1), h.2, (nomatch h.1)]
theorem wholeF (h : v.Fills m planes .F c) : ∃ l, v = .f l ∧ l.length = c := by
  rcases h.cases with h | h | h | h
  exacts [(nomatch h.1), (nomatch h.1), (nomatch h.1), h.2]
theorem has (h : v.Fills m planes ring c) : PlainRing ring ∧ v.Has ring c := by
  rcases h.cases with ⟨rfl, l, rfl, a, -⟩ | ⟨rfl, l, rfl, a⟩ | ⟨rfl, l, rfl, a⟩ | ⟨rfl, l, rfl, a⟩
  exacts [⟨.inl rfl, rfl, a⟩, ⟨.inr (.inl rfl), rfl, a⟩, ⟨.inr (.inr (.inl rfl)), rfl, a⟩, ⟨.inr (.inr (.inr rfl)), rfl, a⟩]
theorem there (h : v.Fills m planes ring c) : v.There := h.has.2.there
/-- A vector of the right shape fills, if its lanes lie in the planes. -/
theorem of_has (hr : PlainRing ring) (h : v.Has ring c) (hb : ring = .Bit → ∀ y ∈ v.ks, ∃ a < 2 ^ planes, inE m a = y) :
    v.Fills m planes ring c := by
  rcases hr with rfl | rfl | rfl | rfl <;> obtain ⟨a, b⟩ := h <;> rw [a]
  exacts [⟨b, .inr ⟨rfl, hb rfl⟩⟩, ⟨b, rfl⟩, ⟨b, .inl rfl⟩, ⟨b, rfl⟩]
theorem lanes (h : v.Fills m planes .Bit c) : ∀ y ∈ v.ks, ∃ a < 2 ^ planes, inE m a = y := by
  obtain ⟨l, rfl, -, b⟩ := h.bit
  exact b
theorem up (hm : Degree m) (h : v.Fills m 1 ring c) : v.Fills m m ring c :=
  of_has h.has.1 h.has.2 fun e y hy => by
    subst e
    obtain ⟨b, rfl⟩ := plane_one.1 (h.lanes y hy)
    exact Lies.bit hm b
/-- Sums, negatives and products stay, for bits (one plane) and for points (m planes). -/
theorem add (_hm : Degree m) (_hp : planes = 1 ∨ planes = m) (h : v.Fills m planes ring c) (h' : w.Fills m planes ring c) :
    (v.add w).Fills m planes ring c :=
  of_has h.has.1 (h.has.2.add h'.has.2) fun e y hy => by
    subst e
    obtain ⟨l, rfl, -, a⟩ := h.bit
    obtain ⟨l', rfl, -, a'⟩ := h'.bit
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_zip hy
    obtain ⟨s, hs, rfl⟩ := a u hu
    obtain ⟨t, ht, rfl⟩ := a' z hz
    exact ⟨s ^^^ t, Nat.xor_lt_two_pow hs ht, digits_xor _ s t⟩
theorem neg (h : v.Fills m planes ring c) : v.neg.Fills m planes ring c :=
  of_has h.has.1 h.has.2.neg fun e y hy => by
    subst e
    obtain ⟨l, rfl, -, a⟩ := h.bit
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    rw [negK]
    exact a u hu
theorem sub (hm : Degree m) (hp : planes = 1 ∨ planes = m) (h : v.Fills m planes ring c) (h' : w.Fills m planes ring c) :
    (v.sub w).Fills m planes ring c := h.add hm hp h'.neg
theorem move (hm : Degree m) (hp : planes = 1 ∨ planes = m) (b : Bool) (h : v.Fills m planes ring c) (h' : w.Fills m planes ring c) :
    (v.move b w).Fills m planes ring c := by
  cases b
  exacts [h.sub hm hp h', h.add hm hp h']
theorem mul (hm : Degree m) (hp : planes = 1 ∨ planes = m) (h : v.Fills m planes ring c) (h' : w.Fills m planes ring c) :
    (v.mul w).Fills m planes ring c :=
  of_has h.has.1 (h.has.2.mul h'.has.2) fun e y hy => by
    subst e
    obtain ⟨l, rfl, -, a⟩ := h.bit
    obtain ⟨l', rfl, -, a'⟩ := h'.bit
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_zip hy
    rcases hp with rfl | rfl
    · obtain ⟨s, rfl⟩ := plane_one.1 (a u hu)
      obtain ⟨t, rfl⟩ := plane_one.1 (a' z hz)
      exact plane_one.2 ⟨_, (bitK_and s t).symm⟩
    · exact Lies.mul hm (a u hu) (a' z hz)
theorem zero (m planes : ℕ) (hr : PlainRing ring) (c : ℕ) : (Vec.zero ring c).Fills m planes ring c :=
  of_has hr (Vec.has_zero ring c) fun e y hy => by
    subst e
    obtain rfl := List.eq_of_mem_replicate hy
    exact ⟨0, by positivity, digits_zero _⟩
theorem bitsOf (m c n : ℕ) : (bitsOf c n).Fills m 1 .Bit c :=
  ⟨by simp, .inr ⟨rfl, fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact plane_one.2 ⟨_, rfl⟩⟩⟩
/-- A vector of bits is the bits of a number. -/
theorem exists_number (h : v.Fills m 1 .Bit c) : ∃ n < 2 ^ c, v = Batch.bitsOf c n := by
  obtain ⟨l, rfl, rfl, a⟩ := h.bit
  refine ⟨Nat.ofBits fun i : Fin l.length => decide (l[i] = 1), Nat.ofBits_lt_two_pow _, congrArg Vec.k (List.ext_getElem (by simp) fun i h1 h2 => ?_)⟩
  rw [List.getElem_map, List.getElem_range, Nat.testBit_ofBits_lt _ _ h1]
  obtain ⟨b, e⟩ := plane_one.1 (a _ (List.getElem_mem h1))
  simp only [Fin.getElem_fin, e]
  cases b <;> simp
theorem decode_encode (hm : Degree m) (h : v.Fills m 1 ring c) : decode ring c (encode m ring v) = some v := by
  rcases h.has.1 with rfl | rfl | rfl | rfl
  · obtain ⟨a, lt, rfl⟩ := h.exists_number
    have n : number (le ((c + 7) / 8) a) = a := by
      rw [number_le, Nat.mod_eq_of_lt]
      rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
      exact lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [encode_bits hm lt]
    simp only [decode, unpackBits, n, le_length, lt, and_self, if_true, Option.map_some]
  · obtain ⟨l, rfl, rfl⟩ := h.residue
    have := Codes.unpackQ_pack (l := l.map ZMod.val) fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact ZMod.val_lt y
    rw [List.length_map] at this
    simp only [decode, encode, Vec.qs, this, Option.map_some, Codes.residuesOf_eq, List.map_map]
    congr 2
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun x _ => ZMod.natCast_zmod_val x
  · obtain ⟨l, rfl, rfl⟩ := h.wholeK
    have n : (l.flatMap kBytes).length = 32 * l.length := by rw [length_flatMap Batch.kBytes_length]
    simp only [decode, encode, Vec.ks, n, if_true]
    refine congrArg (fun z => some (Vec.k z)) (List.ext_getElem (by simp) fun i h1 h2 => ?_)
    rw [List.getElem_map, List.getElem_range, List.flatMap_def, Codes.chunk_flatten (n := 32) (fun y hy => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact Batch.kBytes_length z) (by simpa using h2), List.getElem_map, Terms.kOf_kBytes]
  · obtain ⟨l, rfl, rfl⟩ := h.wholeF
    have hl : (l.flatMap fCoeffs).length = 11 * l.length := length_flatMap (fun y => (fCoeffs_spec y).1) l
    have hq : ∀ x ∈ l.flatMap fCoeffs, x < SeedEngine.q := fun x hx => by
      obtain ⟨y, -, hx⟩ := List.mem_flatMap.1 hx
      exact (fCoeffs_spec y).2.1 x hx
    have e : Codes.ofWords true l.length (l.flatMap fCoeffs) = .f l := by
      rw [Codes.ofWords, if_pos rfl]
      refine congrArg Vec.f (List.ext_getElem (by simp) fun i h1 h2 => ?_)
      rw [List.getElem_map, List.getElem_range, List.flatMap_def, Codes.chunk_flatten (n := 11) (fun y hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact (fCoeffs_spec z).1) (by simpa using h2), List.getElem_map, (fCoeffs_spec _).2.2]
    rw [← e, Codes.encode_F m hl hq, Codes.decode_F, Codes.unpackRing_packRing (by simpa using hl) hq, Option.map_some]
theorem encode_length (h : v.Fills m planes ring c) : (encode m ring v).length = ringBytes ring c := h.has.2.encode_length h.has.1
theorem of_decode (m : ℕ) (hr : PlainRing ring) {b : Bytes} (h : decode ring c b = some v) : v.Fills m 1 ring c :=
  of_has hr (has_of_decode hr h) fun e => by
    subst e
    obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (bitsOf m c n).lanes
theorem many_length {t} : ∀ {n i l j}, manyBelowQ t n i = some (l, j) → l.length = n
  | 0, _, _, _, h => by cases h; rfl
  | n + 1, i, l, j, h => by
    obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, e, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    rw [List.length_cons, many_length (l := b.1) (j := b.2) e]
theorem of_nextVec (m : ℕ) (hr : PlainRing ring) {t i j} (h : nextVec t i ring c = some (v, j)) : v.Fills m 1 ring c := by
  rcases hr with rfl | rfl | rfl | rfl
  · cases h; exact bitsOf m c _
  · obtain ⟨a, e, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    rw [Codes.residuesOf_eq]
    exact ⟨by rw [List.length_map, many_length (l := a.1) (j := a.2) e], rfl⟩
  · cases h; exact ⟨by simp, .inl rfl⟩
  · obtain ⟨a, e, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact ⟨by simp, rfl⟩
/-- Two vectors of one ring and count are equal if all lanes are. -/
theorem ext {planes' : ℕ} (h : v.Fills m planes ring c) (h' : w.Fills m planes' ring c) (ek : ∀ i < c, v.ks.getD i 0 = w.ks.getD i 0)
    (ef : ∀ i < c, v.fs.getD i 0 = w.fs.getD i 0) (eq : ∀ i < c, v.qs.getD i 0 = w.qs.getD i 0) : v = w := by
  rcases h.has.1 with rfl | rfl | rfl | rfl <;> obtain ⟨a, b⟩ := h.has.2 <;> obtain ⟨a', b'⟩ := h'.has.2 <;> rw [a, a']
  exacts [congrArg _ (list_ext b b' ek), congrArg _ (list_ext b b' eq), congrArg _ (list_ext b b' ek), congrArg _ (list_ext b b' ef)]
/-- The lanes of sums, negatives and products. -/
theorem add_at {planes' : ℕ} (h : v.Fills m planes ring c) (h' : w.Fills m planes' ring c) (i : ℕ) :
    (v.add w).ks.getD i 0 = v.ks.getD i 0 + w.ks.getD i 0 ∧ (v.add w).fs.getD i 0 = v.fs.getD i 0 + w.fs.getD i 0 ∧
      (v.add w).qs.getD i 0 = v.qs.getD i 0 + w.qs.getD i 0 := by
  rcases h.has.1 with rfl | rfl | rfl | rfl <;> obtain ⟨a, b⟩ := h.has.2 <;> obtain ⟨a', b'⟩ := h'.has.2 <;> rw [a, a'] <;>
    simp only [Vec.add, Vec.ks, Vec.fs, Vec.qs, List.getD_nil, add_zero, and_true, true_and] <;>
    exact getD_zip _ (add_zero _) (b.trans b'.symm) i
theorem mul_at {planes' : ℕ} (h : v.Fills m planes ring c) (h' : w.Fills m planes' ring c) (i : ℕ) :
    (v.mul w).ks.getD i 0 = v.ks.getD i 0 * w.ks.getD i 0 ∧ (v.mul w).fs.getD i 0 = v.fs.getD i 0 * w.fs.getD i 0 ∧
      (v.mul w).qs.getD i 0 = v.qs.getD i 0 * w.qs.getD i 0 := by
  rcases h.has.1 with rfl | rfl | rfl | rfl <;> obtain ⟨a, b⟩ := h.has.2 <;> obtain ⟨a', b'⟩ := h'.has.2 <;> rw [a, a'] <;>
    simp only [Vec.mul, Vec.ks, Vec.fs, Vec.qs, List.getD_nil, mul_zero, and_true, true_and] <;>
    exact getD_zip _ (mul_zero _) (b.trans b'.symm) i
theorem _root_.Refine.SeedEngine.Batch.Vec.neg_at (v : Vec) (i : ℕ) :
    v.neg.ks.getD i 0 = -v.ks.getD i 0 ∧ v.neg.fs.getD i 0 = -v.fs.getD i 0 ∧ v.neg.qs.getD i 0 = -v.qs.getD i 0 := by
  rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> simp only [Vec.neg, Vec.ks, Vec.fs, Vec.qs, List.getD_nil, neg_zero, and_true, true_and, and_self] <;>
    exact getD_map0 _ neg_zero _ i
theorem _root_.Refine.SeedEngine.Batch.Vec.zero_at (ring : Ring) (c i : ℕ) :
    (Vec.zero ring c).ks.getD i 0 = 0 ∧ (Vec.zero ring c).fs.getD i 0 = 0 ∧ (Vec.zero ring c).qs.getD i 0 = 0 := by
  have z : ∀ {R : Type} [Zero R], (List.replicate c (0 : R)).getD i 0 = 0 := by
    intro R _
    by_cases h : i < c <;> simp [List.getD_eq_getElem?_getD, h]
  cases ring <;> simp only [Vec.zero, Vec.ks, Vec.fs, Vec.qs, List.getD_nil, z, and_self]
theorem _root_.Refine.SeedEngine.Batch.Vec.scale_at (v : Vec) (a : Weights) (i : ℕ) :
    (v.scale a).ks.getD i 0 = a.k * v.ks.getD i 0 ∧ (v.scale a).fs.getD i 0 = inF a.q * v.fs.getD i 0 ∧
      (v.scale a).qs.getD i 0 = a.q * v.qs.getD i 0 := by
  rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> simp only [Vec.scale, Vec.ks, Vec.fs, Vec.qs, List.getD_nil, mul_zero, and_true, true_and, and_self] <;>
    exact getD_map0 _ (mul_zero _) _ i
theorem sub_at {planes' : ℕ} (h : v.Fills m planes ring c) (h' : w.Fills m planes' ring c) (i : ℕ) :
    (v.sub w).ks.getD i 0 = v.ks.getD i 0 - w.ks.getD i 0 ∧ (v.sub w).fs.getD i 0 = v.fs.getD i 0 - w.fs.getD i 0 ∧
      (v.sub w).qs.getD i 0 = v.qs.getD i 0 - w.qs.getD i 0 := by
  obtain ⟨a, b, e⟩ := h.add_at h'.neg i
  obtain ⟨a', b', e'⟩ := w.neg_at i
  simp only [Vec.sub, a, b, e, a', b', e', sub_eq_add_neg, and_self]
end Vec.Fills

end Refine.SeedEngine.Batch
