import Aggregate.High.Proof.Layers
import Aggregate.Inner.Proof.Unpack.All
import Aggregate.Trees.Proof.Descent
import Aggregate.Trees.Statement.Good
open Aggregate.Iop.Fidelity Aggregate.Iop.KeyLists

/-! # Good tables decode, and the controls -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Form Digest.Family Aggregate.Tree.Rec Aggregate.Descent
open Aggregate.Iop.KeyLists (Lst addr)
open Fips204 (real expandA ml65)

section Planes
variable {d : ℕ → ℕ} {L : ℕ → BitVec 64} {start π x l : ℕ}
theorem plane_eq (e : ℕ) (hπ : π % 4 = 0) (hl : l / 4 = x % 16)
    (h : L (16 * ((π + e) / 4) + x / 16) = .ofNat 64 (d (start + 16 * (e / 4) + x / 16))) :
    Decode.plane L (π + e) x = ((d (start + 16 * (e / 4) + x / 16)).testBit (4 * (l / 4) + e % 4)).toNat := by
  rw [Decode.plane, h, BitVec.getLsbD_ofNat, hl, show (π + e) % 4 = e % 4 by omega, decide_eq_true (by omega), Bool.true_and]
  cases (d _).testBit _ <;> rfl
theorem bits_eq {n k : ℕ} {f : ℕ → Bool} (h : ∀ e < n, Decode.plane L (π + (k + e)) x = (f e).toNat) :
    Decode.bits L (π + k) n x = number n f := by
  rw [Decode.bits, number, Nat.cast_sum]
  exact sum_congr rfl fun e he => by rw [add_assoc, h e (mem_range.1 he)]; push_cast; ring
end Planes

theorem sum_parts (d : ℕ → ℕ) {p x : ℕ} (hp : p < 16) (hx : x < 256) :
    let y (a : ℕ) : ℤ := sumOf d (.ofNat _ (a + 4 * p + x / 64)) (.ofNat _ (4 * (x % 16) + x / 16 % 4))
    Decode.Y1 (blocks d p) x = y 0 ∧ Decode.Z (blocks d p) 2 x = y 64 ∧ Decode.Z (blocks d p) 4 x = if p < 11 then y 128 else 0 := by
  have l4 : (4 * (x % 16) + x / 16 % 4) / 4 = x % 16 := by omega
  have up (e : ℕ) (he : e < 32) := plane_eq (d := d) (L := blocks d p) (start := 128 * p) (π := 28) (x := x) e rfl l4 (by
    rw [blocks, Top.clearAt, if_pos (by simp only [mem_Icc]; omega), Option.elim_some]
    congr 2; omega)
  have low (h : p < 11) (e : ℕ) (he : e < 20) := plane_eq (d := d) (L := blocks d p) (start := 2048 + 80 * p) (π := 80) (x := x)
    e rfl l4 (by
      rw [blocks, Top.clearAt, if_neg (by simp only [mem_Icc]; omega), if_pos ⟨by simp only [mem_Icc]; omega, h⟩,
        Option.elim_some]
      congr 2; omega)
  have lane : (4 * (x % 16) + x / 16 % 4) % 64 = 4 * (x % 16) + x / 16 % 4 := by omega
  have place (s e j : ℕ) (hj : j % 4 = x / 64) :
    s + 16 * (e / 4) + 4 * (j % 4) + (4 * (x % 16) + x / 16 % 4) % 4 = s + 16 * (e / 4) + x / 16 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have m : (0 + 4 * p + x / 64) % 172 = 4 * p + x / 64 := by omega
    simp only [sumOf, Fin.ofNat, m, lane, if_pos (show 4 * p + x / 64 < 64 by omega),
      show (4 * p + x / 64) / 4 = p by omega, place _ _ (4 * p + x / 64) (by omega)]
    rw [Decode.Y1, bits_eq (π := 28) (k := 0) fun e he => (zero_add e).symm ▸ up e (by omega), up 11 (by omega)]
    push_cast; rfl
  · have m : (64 + 4 * p + x / 64) % 172 = 64 + 4 * p + x / 64 := by omega
    simp only [sumOf, Fin.ofNat, m, lane, if_neg (show ¬ 64 + 4 * p + x / 64 < 64 by omega),
      if_pos (show 64 + 4 * p + x / 64 < 128 by omega), show (64 + 4 * p + x / 64) / 4 - 16 = p by omega,
      place _ _ (64 + 4 * p + x / 64) (by omega)]
    rw [Decode.Z, bits_eq (π := 28) (k := 12) fun e he => up (12 + e) (by omega), up 31 (by omega)]
    push_cast; rfl
  · split_ifs with h
    · have m : (128 + 4 * p + x / 64) % 172 = 128 + 4 * p + x / 64 := by omega
      simp only [sumOf, Fin.ofNat, m, lane, if_neg (show ¬ 128 + 4 * p + x / 64 < 64 by omega),
        if_neg (show ¬ 128 + 4 * p + x / 64 < 128 by omega), show (128 + 4 * p + x / 64) / 4 - 32 = p by omega,
        place _ _ (128 + 4 * p + x / 64) (by omega)]
      rw [Decode.Z, bits_eq (π := 80) (k := 0) fun e he => (zero_add e).symm ▸ low h e (by omega), low h 19 (by omega)]
      push_cast; rfl
    · have z (e : ℕ) (he : e < 20) : Decode.plane (blocks d p) (80 + e) x = 0 := by
        rw [Decode.plane, blocks, Top.clearAt, if_neg (by simp only [mem_Icc]; omega), if_neg fun a => h a.2]
        simp
      rw [Decode.Z, Decode.bits, z 19 (by omega), sum_eq_zero fun e he => by rw [z e (by have := mem_range.1 he; omega), mul_zero]]
      rfl

/-- The digest sum of a wrap stands for the digest that the spare slots show. -/
theorem value_eq (d : ℕ → ℕ) : valueOf (sumOf d) = Ring.value (limit := 6048) (blocks d) := by
  ext t g u
  have hu : u.val < 4096 := u.2
  obtain ⟨a, b, c⟩ := sum_parts d (p := u.val % 16) (x := u.val / 16) (by omega) (by omega)
  have rx : ((Decode.RX : ℤ) : ZMod Digest.P) = (Digest.Ω : ℕ) := by rw [show Decode.RX = (Digest.Ω : ℕ) from rfl, Int.cast_natCast]
  simp only [show u.val / 16 / 64 = u.val / 1024 by omega, show u.val / 16 / 16 = u.val / 256 by omega] at a b c
  rcases t with t | t <;> simp only [valueOf, Ring.value, Matrix.of_apply, Digest.Poly.of_apply, Sum.elim_inl, Sum.elim_inr]
  · rw [a, b]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, rx]
  · rw [c]; split_ifs <;> push_cast <;> simp only [rx, mul_zero]

theorem half_values (G : KeyMatrix (ring 6048)) {x : ℕ} (hx : x < 4096) :
    let v : Vals := fun r => .ofNat _ (Streams.values G r).val
    KeyLists.half v 0 x = Ring.upper G x ∧ KeyLists.half v 4096 x = Ring.lower G x := by
  have lt (z : ZMod Digest.P) : z.val % RingPair.P = z.val := Nat.mod_eq_of_lt (ZMod.val_lt z)
  constructor
  · rw [KeyLists.half, dif_pos ⟨hx, by omega⟩]
    simp only [Streams.values, Nat.zero_add, if_pos hx, Fin.val_ofNat, lt, Ring.upper]
  · rw [KeyLists.half, dif_pos ⟨hx, by omega⟩]
    simp only [Streams.values, if_neg (show ¬ 4096 + x < 4096 by omega), Fin.val_ofNat, lt, Ring.lower]
    congr 3
    exact Fin.ext (by simp only [Fin.val_ofNat]; omega)

theorem Proof.goodTable : GoodTable := by
  intro F J f b h o y absent R table c hc u s leaf taken hD hG count no
  have lt : ∀ i ∈ s, u * 2 ^ c.ln + i < o.list.length := fun i hi => by
    have : i < min (2 ^ c.ln) (o.list.length - u * 2 ^ c.ln) := (Decode.dec_unpack _ _ _ _ hD hG i hi).1
    omega
  have small : #s ≤ 6048 := by
    refine (card_filter_le _ _).trans ?_
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp
  have inj : Set.InjOn (u * 2 ^ c.ln + ·) s := fun _ _ _ _ e => Nat.add_left_cancel e
  have op := Ring.opens (limit := 6048) s (fun i => pairOf h.table o.list (u * 2 ^ c.ln + i))
    (fun i => Decode.blk (table (leaf.slot i))) (fun k => Decode.blk (table k)) (blocks (numbers y.run.clear)) R
    (fun π hπ i hi k hk x hx => by
      have := hD.pairs π hπ i hi k hk x hx
      have e := half_values (pairOf h.table o.list (u * 2 ^ c.ln + i)) (x := 16 * x + k) (by omega)
      simp only [shardOf, Decode.part, pairs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (lt i hi),
        Option.map_some, Option.getD_some] at this
      exact ⟨this.1.trans (congrArg (· % _) e.1), this.2.trans (congrArg (· % _) e.2)⟩) hG.2.1 hG.2.2
  obtain ⟨Y, h1, h2⟩ := High.opens_image (p := ring 6048) (M := pairOf h.table o.list) inj op
  have h1 := (congrArg (fun D => Opens (ring 6048) _ _ D Y) (value_eq (numbers y.run.clear))).mpr h1
  have card : #(s.image (u * 2 ^ c.ln + ·)) = y.run.s - 16 := by rw [card_image_of_injOn inj]; omega
  refine no ?_
  have := opened h.trapdoor (pairOf h.table o.list) (((keys o.list).map addr).idxOf? h.place) (fun Y => ∀ j ∈
    ((keys o.list).map addr).idxOf? h.place, Valid (mldsa65 real b) (key o.list j) o.msg
      ((scheme F J f b).unpack (key o.list j) o.msg Y)) _ _ Y (card_image_le.trans small) h1 fun j hj hs j' hj' => by
    obtain rfl : j' = j := Option.some.inj (hj'.symm.trans hj)
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
    have ends := (taken.2.2 (key o.list (u * 2 ^ c.ln + i)) (by rw [key_eq (lt i hi)]; exact List.getElem_mem _)).2.2
    have := High.valid hD hG hi (b := reach real (key o.list (u * 2 ^ c.ln + i)))
      (A := (expandA ml65 real ends.choose _).get ends.choose_spec)
      (by rw [reach, dif_pos ends, Option.some_get]; rfl)
      (by rw [← Built.Std.pkDecode_fst]; funext k m i; exact dif_pos ends)
    show Valid (mldsa65 real b) _ _ (signatureOf _ _ _ (spread (limit := 6048) _))
    rw [h2 i hi, Ring.spread_digits]
    exact this
  rwa [card] at this

theorem Proof.tupleControls : TupleControls := by
  refine ⟨fun K M star valid => ⟨?_, fun d h => absurd h.1 (by simp)⟩, fun M star valid => ⟨fun j _ => if j.val = 128 then 1 else 0, ?_⟩,
    fun K M d ⟨_, _, _, X, _, h, _⟩ => (h ⟨0, mem_singleton_self 0, rfl⟩).2⟩
  · rw [map_zero]
    exact (Descent.join ℕ Spot Digest.P _).1
  · rintro ⟨-, -, -, X, ν, -, hX, hν⟩
    obtain rfl := hX (by simp)
    obtain ⟨lo, hi, e⟩ := hν ⟨0, by decide⟩
    simp only [sum_empty, Nat.cast_zero, zero_mul, add_zero] at lo hi
    rw [le_antisymm hi lo] at e
    have e : (valueOf (fun j _ => if j.val = 128 then 1 else 0) (.inr 0) 0 - down 4096 Digest.P 0 * _) 0 = _ := e
    rw [map_zero, zero_mul, sub_zero] at e
    simp only [valueOf, Matrix.of_apply, Digest.Poly.of_apply, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero,
      Int.cast_zero] at e
    rw [if_pos (by decide), if_pos (by decide), Nat.cast_one, mul_one, ZMod.natCast_eq_zero_iff] at e
    exact absurd (Nat.le_of_dvd (by decide) e) (by decide)

theorem Proof.premiseControls : PremiseControls := fun F J f b => by
  have one {α : Type} (p : PMF α) (E : α → Prop) : pr p E ≤ 1 :=
    (Descent.Proof.pr_mono p (F := fun _ => True) fun _ _ => trivial).trans (by
      simp [pr, PMF.toOuterMeasure_apply])
  let x := middleOf f.entries ⟨0, 0⟩ 0
  refine ⟨⟨(⟨[], 0, Reader.cut [], [], []⟩, .outer x.pub ∅ x.acc [], .middle x (⟨[], ⟨0, 0, fun _ => [], [], .init limbs 0 0⟩,
    .init limbs 0 0⟩, x.acc) false), fun h => ?_⟩, fun h ext j => ⟨fun _ _ _ => one _ _, fun _ _ _ => ?_⟩⟩
  · obtain ⟨y, hy, -⟩ := h.2.2.2.2
    cases hy
  · rw [Pi.zero_apply, add_zero]
    exact Real.sqrt_le_sqrt ((one _ _).trans (le_add_of_nonneg_right (Descent.Proof.pr_nonneg _ _)))

end Aggregate.Tree
