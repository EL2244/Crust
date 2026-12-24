import Refine.Freshet.Witness.Honest.Run
import Refine.Freshet.Proof.Prepare.Lot.Sort
import Refine.RangeKeys.Proof.Honest.Decodes
/-! # What an honest dealing holds -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical Polynomial
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes shuffled bodyOf blend lagrange points inner packedLen numbers)
open Refine.RangeKeys.Honest (Curve Low cut_flatMap length_flatMap map_at)
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! cut_length lagrange_length pack_length)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get)
open Refine.Nilas (label byteList bodyBytes)
open Sharing
variable {R : Run}

theorem cut_ext {α : Type} [Inhabited α] {x y : List α} {a b n : ℕ} (hx : a + n ≤ x.length) (hy : b + n ≤ y.length)
    (h : ∀ k < n, x[a + k]! = y[b + k]!) : cut x a n = cut y b n :=
  list_ext! (by rw [cut_length, cut_length]; omega) fun k hk => by
    have hk : k < n := by rw [cut_length] at hk; omega
    rw [cut_get _ _ _ _ hk, cut_get _ _ _ _ hk, h k hk]
/-- Piece a of pieces that begin at the places off. -/
theorem cut_pieces {α : Type} {f : ℕ → List α} {off : ℕ → ℕ} {n : ℕ} (h0 : off 0 = 0) (hs : ∀ a < n, off (a + 1) = off a + (f a).length) :
    ((List.range n).flatMap f).length = off n ∧
      ∀ a < n, ∀ rest, cut ((List.range n).flatMap f ++ rest) (off a) (off (a + 1) - off a) = f a := by
  have len : ∀ b ≤ n, ((List.range b).flatMap f).length = off b := fun b hb => by
    induction b with
    | zero => simp [h0]
    | succ b ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega), hs b (by omega)]; simp
  refine ⟨len n le_rfl, fun a ha rest => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = a + 1 + k := ⟨n - (a + 1), by omega⟩
  rw [List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc,
    List.append_assoc]
  exact cut_at _ _ _ (len a (by omega)) (by rw [hs a ha]; omega)
theorem body_step (O : Oracles) (g : Group) (sh : Shape) (sid : Bytes) (i a : ℕ) (σ : Bytes) :
    sh.bodyAt g (a + 1) = sh.bodyAt g a + (form O g sh sid i a σ).body.length := by
  have bs : sh.bodyAt g (a + 1) = sh.bodyAt g a + if a < sh.keyLots then 4416 else 192 * g.s.bits := by
    unfold Shape.bodyAt
    by_cases c1 : a + 1 < sh.keyLots
    · rw [if_pos c1, if_pos (by omega), if_pos (by omega)]; omega
    · by_cases c2 : a < sh.keyLots
      · rw [if_neg c1, if_pos c2, if_pos c2, show a + 1 - sh.keyLots = 0 by omega]; omega
      · rw [if_neg c1, if_neg c2, if_neg c2, show a + 1 - sh.keyLots = (a - sh.keyLots) + 1 by omega, mul_add]; omega
  rw [bs, form]
  split
  · simp only [bodyBytes, bitPack_length]
  · simp only [Refine.Nilas.padBytes, bitPack_length]; omega
theorem op_length (O : Oracles) (g : Group) (sh : Shape) (sid : Bytes) (i a : ℕ) (σ : Bytes) : (form O g sh sid i a σ).op.length = 48 := by
  unfold form
  split <;> simp only [draw, List.length_drop, bytesG_length] <;> omega

theorem shared_run (hs : R.g.s.Ok) (i : ℕ) : Shared R.O R.g (R.session i) (R.capsules i).secrets (R.dealing i) :=
  shared_new hs (R.session i) _ (valsG_length ..)
theorem dealing_parts (i : ℕ) : let d := Dealing.new R.O R.g R.sh R.sid i (R.fresh i)
    (R.dealing i).low[0]! = d.low[0]! ∧ (R.dealing i).digests = d.digests ∧ (R.dealing i).back = d.back := by
  intro d
  have l : 0 < d.low.length := Nat.one_pos
  rw [Run.dealing, foldl_addStream _ _ _ l]
  exact ⟨by rw [append_get!, if_pos l], rfl, rfl⟩
theorem low_zero (hs : R.g.s.Ok) (i : ℕ) : R.low i 0 = (R.dealing i).low[0]! := by
  have := blend_at (lowBase_facts hs i).1 (R.dealing i).low (j := 0) (by rw [(lowBase_facts hs i).2]; omega)
  rwa [show (R.g.lowBase i)[0]! = ((0 : ℕ) : Fq) from Nat.cast_zero.symm] at this
theorem low_parts (hs : R.g.s.Ok) (i : ℕ) : R.low i 0 = (R.fresh i).take (R.sh.openingsAt R.g) ++
    (List.range R.sh.keyLots).flatMap (fun a => (R.lot i a).vals) ++
      cut (R.fresh i) (R.sh.openingsAt R.g) (R.sh.low R.g - R.sh.masterAt R.g) := (low_zero hs i).trans (dealing_parts i).1
theorem fresh_length (i : ℕ) : R.sh.openingsAt R.g + 17 ≤ (R.fresh i).length := by
  rw [Run.fresh, valsG_length, Shape.fresh, Shape.openingsAt]; omega

theorem curve_low (hs : R.g.s.Ok) (i : ℕ) : Curve R.g.s.f (R.sh.low R.g) (R.low i) := by
  have h := shared_run hs i
  refine .of_lt (fun l => h.lowAt_length l) fun k hk => ?_
  obtain ⟨L, h1, -, h3⟩ := blend_poly (lowBase_facts hs i).1 (lowBase_facts hs i).2 (R.dealing i).low k
  exact ⟨L, h1, fun l => h3 _ _ _ _ (hk.trans_eq (h.lowRow 0 (by omega)).symm) (Nat.zero_add _)⟩
theorem rows_sum (hs : R.g.s.Ok) (i : ℕ) : Sized (R.rows i) (R.g.s.f + 1) (36 * R.sh.views) ∧ ∀ k < 36 * R.sh.views, ∀ l : ℕ,
    (R.low i l)[R.sh.locksAt R.g + k]! = ∑ e ∈ Finset.range (R.g.s.f + 1), ((R.rows i)[e]!)[k]! * (l : Fq) ^ e := by
  have h := shared_run hs i
  obtain ⟨nd, len⟩ := lowBase_facts hs i
  have l1 : (toCoefficients (R.g.lowBase i)).length = (R.g.lowBase i).length := by simp [toCoefficients]
  refine ⟨⟨by rw [Run.rows, coefficients, List.length_map, l1, len], fun r hr => ?_⟩, fun k hk l => ?_⟩
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hr
    exact blend_length ..
  · obtain ⟨L, h1, h2, h3⟩ := blend_poly nd len (R.dealing i).low (R.sh.locksAt R.g + k)
    rw [Run.low, Dealing.lowAt, h3 _ _ _ _ (by rw [h.lowRow 0 (by omega)]; show _ < R.sh.locksAt R.g + 36 * R.sh.views + 16; omega) (by omega),
      eval_eq_sum_range' (Nat.lt_succ_of_le h1)]
    refine Finset.sum_congr rfl fun e he => ?_
    have he : e < (R.g.lowBase i).length := len ▸ Finset.mem_range.1 he
    rw [Run.rows, coefficients, map_at _ (l1 ▸ he), blend_get _ _ _ hk, ← coeff_eq nd (by omega) he,
      show (toCoefficients (R.g.lowBase i))[e]!.length = (R.g.lowBase i).length by
        rw [toCoefficients, range_map_get _ he, List.length_map, List.length_range]]
    exact congrArg (· * _) (Finset.sum_congr rfl fun j hj => by rw [h2 j (len ▸ Finset.mem_range.1 hj)])
theorem back_parts (i : ℕ) : (R.dealing i).back.length = R.sh.listedAt R.g (R.sh.lots R.g) ∧ ∀ a < R.sh.lots R.g,
    cut (R.dealing i).back (R.sh.bodyAt R.g a) (R.sh.bodyAt R.g (a + 1) - R.sh.bodyAt R.g a) = (R.lot i a).body ∧ (R.sh.keyLots ≤ a →
      cut (R.dealing i).back (R.sh.listedAt R.g a) 48 = listed R.O R.sid i a (R.master i) (R.lot i a).op ∧ (R.lot i a).op.length = 48) := by
  obtain ⟨b1, b2⟩ := cut_pieces (f := fun a => (R.lot i a).body) (off := R.sh.bodyAt R.g) (n := R.sh.lots R.g)
    (by simp [Shape.bodyAt]) fun a _ => body_step ..
  have e : (R.dealing i).back = (List.range (R.sh.lots R.g)).flatMap (fun a => (R.lot i a).body) ++
      (List.range (R.sh.lots R.g - R.sh.keyLots)).flatMap fun b =>
        listed R.O R.sid i (R.sh.keyLots + b) (R.master i) (R.lot i (R.sh.keyLots + b)).op := by
    rw [(dealing_parts i).2.2, Dealing.new, List.range'_eq_map_range, List.flatMap_map]; rfl
  have l : ∀ b < R.sh.lots R.g - R.sh.keyLots,
      (listed R.O R.sid i (R.sh.keyLots + b) (R.master i) (R.lot i (R.sh.keyLots + b)).op).length = 48 := fun b _ => by
    rw [listed, List.length_zipWith, bytesG_length, Run.lot, op_length, min_self]
  refine ⟨by rw [e, List.length_append, b1, flat_length l, Shape.listedAt], fun a ha => ⟨e ▸ b2 a ha _, fun c => ⟨?_, op_length ..⟩⟩⟩
  have := flat_cut l (a := a - R.sh.keyLots) (by omega)
  rw [Nat.add_sub_cancel' c] at this
  rw [← this, e, Shape.listedAt, cut, cut, ← List.drop_drop, List.drop_left' b1]

theorem vectors_all (h : R.Fair) (r : ℕ → Vals) (len : ℕ) (h0 : 0 < len) (hr : ∀ l, (r l).length = len) :
    vectors R.g (R.all fun l => pack (r l)) len = (R.S, R.S.map r) := by
  have e : (R.g.s.parties.filterMap fun l => if l ≤ (R.all fun l => pack (r l)).length then
      (readVals (R.all fun l => pack (r l))[l - 1]! len).toOption.map (l, ·) else none) =
      R.g.s.parties.filterMap fun l => if l ∈ R.S then some (l, r l) else none := List.filterMap_congr fun l hl => by
    rw [Run.all, on_length, if_pos (mem_parties.1 hl).2, on_at _ _ hl]
    split
    · rw [readVals_pack (hr l)]; rfl
    · rw [readVals, Refine.RangeKeys.Spec.unpack, if_neg fun c => by have := c.1; simp only [List.length_nil, packedLen] at this; omega]; rfl
  rw [vectors, e, Refine.RangeKeys.Honest.filterMap_ite (· ∈ R.S), filter_eq h.rising fun _ _ => decide_eq_true_iff, List.unzip_eq_map,
    List.map_map, List.map_map]
  exact Prod.ext (List.map_id' _) rfl
theorem robust_all (h : R.Fair) (r : ℕ → Vals) (len : ℕ) (w : Vals) (c : Curve R.g.s.f len r) (hw : w.length = 2 * len) :
    Refine.RangeKeys.Spec.robust R.S (R.S.map r) R.g.s.f w = some (r 0, []) := by
  obtain ⟨-, s1, s2, s3, s4⟩ := h.sizes
  have r128 : Refine.Nilas.Rising 128 R.S := ⟨h.rising.1, fun p hp => ⟨(h.rising.2 p hp).1, (h.rising.2 p hp).2.trans s4⟩⟩
  choose P hP e using c.2
  have row : ∀ l, r l = (List.range len).map fun k => (P k).eval (l : Fq) := fun l =>
    list_ext! (by simp [c.1]) fun k hk => by rw [range_map_get _ (c.1 l ▸ hk)]; exact e k l
  obtain ⟨v, liars, a, -, b⟩ := Refine.RangeKeys.Bridge.decodes R.S (R.S.map r) R.g.s.f len w P (Finset.range R.S.length) r128
    (List.length_map _) (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; exact c.1 l) hw hP (fun j hj => Finset.mem_range.1 hj)
    (by rw [Finset.card_range]; omega) (by rw [Finset.card_range]; omega)
    fun j hj => by rw [map_at r (Finset.mem_range.1 hj)]; exact row _
  obtain ⟨b1, b2⟩ := b fun j hj c => absurd (Finset.mem_range.2 hj) c
  rw [a, b1, b2, row 0, List.filter_eq_nil_iff.2 fun j hj => by simpa using List.mem_range.1 hj, Nat.cast_zero]
  rfl

theorem values (h : R.Fair) : R.Values := by
  have hs := h.ok
  have tl : ∀ i, ((R.fresh i).take (R.sh.openingsAt R.g)).length = R.sh.openingsAt R.g := fun i => by
    have := fresh_length (R := R) i; rw [List.length_take]; omega
  have vl : ∀ i, ∀ a < R.sh.keyLots, (R.lot i a).vals.length = 17 := fun i a _ => (lot_lengths ..).1
  have seeds : ∀ i, ∀ a < R.sh.lots R.g, cut (R.low i 0) (17 * a) 17 = cut (R.fresh i) (17 * a) 17 := fun i a ha => by
    have o : 17 * a + 17 ≤ R.sh.openingsAt R.g := by unfold Shape.openingsAt; omega
    have := fresh_length (R := R) i
    refine cut_ext (by rw [low_parts hs, List.append_assoc, List.length_append, tl]; omega) (by omega) fun k hk => ?_
    rw [low_parts hs, List.append_assoc, append_get!, if_pos (by rw [tl]; omega), take_get! _ _ _ (by omega)]
  refine ⟨curve_low hs, low_zero hs, seeds, fun i a ha => ?_, fun i => ⟨congrArg seedBytes ?_, ?_⟩,
    fun i l => (shared_run hs i).highAt_length l, fun i a ha k hk => ?_, rows_sum hs, fun i => ⟨(shared_run hs i).digests, fun a ha => ?_⟩,
    back_parts, fun i => ⟨sort_ok h.fits hs _ i, fun hi => Laying.sortAll_get _ (fun _ => rising_mem h.rising) hi⟩,
    robust_all h, vectors_all h⟩
  · rw [low_parts hs, cut_within _ _ _ (tl i) (by rw [flat_length (vl i)]; omega), flat_cut (vl i) ha]
  · have := fresh_length (R := R) i
    have t : 17 ≤ R.sh.low R.g - R.sh.masterAt R.g := by unfold Shape.low Shape.locksAt; omega
    rw [low_parts hs, cut, List.drop_left' (by rw [List.length_append, tl, flat_length (vl i), Shape.masterAt]), cut, List.take_take,
      min_eq_left t, cut]
  · have := fresh_length (R := R) i
    rw [Run.master, Refine.RangeKeys.seedBytes_length, cut_length]; omega
  · have d := shared_run hs i
    obtain ⟨-, -, -, -, -, s1, -, -, dg, -⟩ := hs.sizes
    obtain ⟨L, h1, h2, h3⟩ := blend_poly (highBase_facts hs i).1 (highBase_facts hs i).2 (R.dealing i).high (R.g.s.width * a + k)
    have := Nat.mul_le_mul_left R.g.s.width (Nat.succ_le_of_lt ha)
    rw [Nat.mul_succ] at this
    refine ⟨L, h1, fun l => h3 _ _ _ _ (by rw [d.highRow 0 (by omega)]; show _ < R.g.s.width * R.sh.lots R.g + 10; omega) (Nat.zero_add _),
      fun u hu => ?_⟩
    have e := h2 u (by omega)
    rw [Group.highBase, append_get!, slotPoints_length, if_pos hu, slotPoints, range_map_get _ hu, d.slots _ hu a ha k hk,
      ← low_zero hs, seeds i a ha] at e
    exact e
  · rw [(dealing_parts i).2.1]
    exact flat_cut (f := fun a => (R.lot i a).digest) (fun _ _ => (lot_lengths ..).2) ha

end Refine.Freshet.Prepare.Honest
