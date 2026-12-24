import Refine.SeedEngine.Proof.Plan.Vecs
import Refine.SeedEngine.Proof.Plan.WideCodes
/-! # Vectors and their bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {m planes count : ℕ} {ring : Ring} {d d' : store.Data} {v v' : Vec} {l l' : List U64} {x x' : List K}

theorem length_flatMap {α β : Type} {f : α → List β} {n : ℕ} (h : ∀ a, (f a).length = n) (a : List α) :
    (a.flatMap f).length = n * a.length := by
  induction a with
  | nil => rfl
  | cons y a ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
theorem kBytes_length (y : K) : (kBytes y).length = 32 := by simp [kBytes]
/-- Each element of F has eleven coefficients under q. -/
theorem exists_fOf (y : F) : ∃ a : List ℕ, a.length = 11 ∧ (∀ z ∈ a, z < q) ∧ fOf a = y := by
  let pb := AdjoinRoot.powerBasis' Rings.monic_F
  have hd : pb.dim = 11 := Rings.degree_F
  refine ⟨List.ofFn fun i : Fin pb.dim => (pb.basis.repr y i).val, by simp [hd], fun z hz => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
    exact ZMod.val_lt _
  · conv_rhs => rw [← pb.basis.sum_repr y]
    rw [Rings.fOf_eq, List.length_ofFn, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, pb.coe_basis, Algebra.smul_def, ← Residue.inF_nat, ZMod.natCast_zmod_val]
    rfl
theorem fCoeffs_spec (y : F) : (fCoeffs y).length = 11 ∧ (∀ z ∈ fCoeffs y, z < q) ∧ fOf (fCoeffs y) = y :=
  Classical.epsilon_spec (exists_fOf y)
theorem fBytes_length (y : F) : (fBytes y).length = 32 := by rw [fBytes, Codes.pack_length, (fCoeffs_spec y).1]
theorem Vec.Has.encode_length (h : v.Has ring count) (hr : RingOk ring) : (encode m ring v).length = ringBytes ring count := by
  rcases hr with (rfl | rfl | rfl | rfl) | (⟨k, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl) | rfl | rfl <;> simp only [Vec.Has] at h
  · simp [encode, ringBytes, h.2]
  · simp [encode, ringBytes, h.2]
  · rw [encode, length_flatMap kBytes_length, h.2]; rfl
  · simp only [encode]; rw [length_flatMap fBytes_length, h.2]; rfl
  · simp only [encode, ringBytes, Codes.pack_length, List.length_map, h.2]
  · simp only [encode, ringBytes, Codes.pack_length, length_flatMap fun y => (coordsL_spec y).1, h.2]
    rw [show 256 * count * k.val = 8 * (32 * k.val * count) by ring]; omega
  · simp only [encode, ringBytes, pBytes, Codes.pack_length, List.length_map, h.2]
  · simp only [encode, ringBytes, length_flatMap sixBytes_length, h.2]
  · simp only [encode, ringBytes, Large.pBytes, Codes.pack_length, List.length_map, h.2]
  · simp only [encode, ringBytes, Codes.pack_length, length_flatMap fun y => (Large.sixCoeffs_spec y).1, h.2]
  · simp only [encode, ringBytes, Codes.pack_length, List.length_map, h.2]
  · simp only [encode, ringBytes, Codes.pack_length, length_flatMap fun y => (pCoeffs_spec y).1, h.2]
    omega
theorem has_of_decode {b : Bytes} (hr : RingOk ring) (h : decode ring count b = some v) : v.Has ring count := by
  rcases hr with (rfl | rfl | rfl | rfl) | (⟨k, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl) | rfl | rfl
  · obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, by simp [bitsOf, Vec.ks]⟩
  · obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Codes.residuesOf_eq]
    exact ⟨rfl, by simpa [Vec.qs] using (Codes.unpackQ_some e).2.1⟩
  · simp only [decode] at h
    split at h
    · cases h; exact ⟨rfl, by simp [Vec.ks]⟩
    · cases h
  · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, by simp [Vec.fs]⟩
  · obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Codes.numbersOf_eq]
    exact two_has _ (by simpa using (Codes.unpack_some e).2.1)
  · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact two_has _ (by simp [wholeL])
  · obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 (Codes.decode_P .. ▸ h)
    exact ⟨rfl, by simpa [Vec.ps] using (Codes.unpackP_some e).2.1⟩
  · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, by simp [wholeSix, Vec.sixes]⟩
  · obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 (Codes.decode_Large .. ▸ h)
    exact ⟨rfl, by simpa [Vec.larges] using (Codes.unpackLarge_some e).2.1⟩
  · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, by simp [wholeLarge, Vec.large6s]⟩
  · obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 (Codes.decode_Short .. ▸ h)
    exact ⟨rfl, by simpa [Vec.ss] using (Codes.unpackS_some e).2.1⟩
  · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, by simp [pList, Vec.ts]⟩
theorem residuesOf_nats (a : List U32) : residuesOf (nats a) = .q (a.map res) := by
  rw [Codes.residuesOf_eq, nats, List.map_map]; rfl
/-- The coefficients of elements of F, end to end. -/
theorem ofWords_nats (a : List fq.F) : Codes.ofWords true a.length (nats (a.flatMap (·.val))) = .f (elsF a) := by
  have e : nats (a.flatMap (·.val)) = (a.map fun y => nats y.val).flatten := by
    simp [nats, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def]
  rw [Codes.ofWords, if_pos rfl, e]
  refine congrArg Vec.f (List.ext_getElem (by simp [elsF]) fun i h1 h2 => ?_)
  have hi : i < a.length := by simpa using h1
  rw [List.getElem_map, List.getElem_range, Codes.chunk_flatten (n := 11) (fun y hy => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact Rings.nats_length_F z) (by simpa using hi)]
  simp [elsF, elF]
theorem coeffs_length (a : List fq.F) : (nats (a.flatMap (·.val))).length = 11 * a.length := by
  rw [nats_length, length_flatMap (n := 11) fun y : fq.F => y.property]
theorem coeffs_lt {a : List fq.F} (h : RedF a) : ∀ z ∈ nats (a.flatMap (·.val)), z < q := Rings.nats_lt fun z hz => by
  obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 hz
  exact h y hy z hz
theorem encode_residues {a : List U32} (h : Red a) : encode m .Residue (.q (a.map res)) = pack 23 (nats a) := by
  rw [← residuesOf_nats, Codes.encode_residuesOf m (Rings.nats_lt h)]
theorem encode_bits (hm : Degree m) {n : ℕ} (h : n < 2 ^ count) : encode m .Bit (bitsOf count n) = le ((count + 7) / 8) n := by
  exact Codes.encode_bitsOf hm h
/-- The coefficients of elements of F, end to end, as put_ring writes them. -/
theorem encode_fs {a : List fq.F} (h : RedF a) : encode m .F (.f (elsF a)) = packRing true (nats (a.flatMap (·.val))) := by
  rw [← ofWords_nats, Codes.encode_F m (coeffs_length a) (coeffs_lt h)]
/-- The words of arrays, end to end. -/
theorem nats_flat {ty N} (a : List (Array (UScalar ty) N)) : nats (a.flatMap (·.val)) = (a.map fun y => nats y.val).flatten := by
  simp [nats, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def]
theorem flat_length {ty N} (a : List (Array (UScalar ty) N)) : (nats (a.flatMap (·.val))).length = N.val * a.length := by
  rw [nats_length, length_flatMap (n := N.val) fun y : Array (UScalar ty) N => y.property]
theorem flat_chunk {ty N} (a : List (Array (UScalar ty) N)) {i : ℕ} (hi : i < a.length) :
    ((nats (a.flatMap (·.val))).drop (N.val * i)).take N.val = nats a[i].val := by
  rw [nats_flat, Codes.chunk_flatten (fun y hy => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact (nats_length _).trans z.property) (by simpa using hi), List.getElem_map]
theorem flat_lt {ty N} {a : List (Array (UScalar ty) N)} {w : ℕ} (h : ∀ y ∈ a, ∀ x ∈ y.val, x.val < w) : ∀ z ∈ nats (a.flatMap (·.val)), z < w := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  exact h y hy x hx
theorem nats_lt' {ty} {a : List (UScalar ty)} {w : ℕ} (h : ∀ x ∈ a, x.val < w) : ∀ z ∈ nats a, z < w := fun z hz => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; exact h x hx
theorem pointsZ_one (n : ℕ) (a : List U64) : pointsZ m n 1 a.length a = (nats a).map Nat.cast :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    simp [pointsZ, along, List.getElem?_eq_getElem (show i < (nats a).length by simpa using h2)]
theorem wholeL_nats (n : ℕ) (a : List lam.Lam) : wholeL n a.length (nats (a.flatMap (·.val))) = a.map (elL n) :=
  List.ext_getElem (by simp [wholeL]) fun i h1 h2 => by
    have hi : i < a.length := by simpa using h2
    simp only [wholeL, List.getElem_map, List.getElem_range]
    refine along_congr _ fun c hc => congrArg _ ?_
    show _ = (nats a[i].val)[c]!
    rw [← flat_chunk a hi]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, hc]
theorem wholeSix_nats (a : List prime.Six) : wholeSix a.length (nats (a.flatMap (·.val))) = .six (elsSix a) :=
  congrArg Vec.six (List.ext_getElem (by simp [elsSix]) fun i h1 h2 => by
    have hi : i < a.length := by simpa using h1
    simp only [elsSix, List.getElem_map, List.getElem_range]
    rw [← Codes.sixFrom_take, elSix_eq]
    exact congrArg _ (flat_chunk a hi))
theorem wholeLarge_nats (a : List large.Six) : wholeLarge a.length (nats (a.flatMap (·.val))) = .large6 (Large.elsSix a) :=
  congrArg Vec.large6 (List.ext_getElem (by simp [Large.elsSix]) fun i h1 h2 => by
    have hi : i < a.length := by simpa using h1
    simp only [Large.elsSix, List.getElem_map, List.getElem_range]
    rw [← Codes.largeFrom_take, Large.elSix_eq]
    exact congrArg _ (flat_chunk a hi))
theorem map_resLarge (a : List U64) : a.map Large.resP = (nats a).map Nat.cast := by rw [nats, List.map_map]; rfl
theorem pList_nats (a : List fp.P) : pList a.length (nats (a.flatMap (·.val))) = elsP a :=
  List.ext_getElem (by simp [pList, elsP]) fun i h1 h2 => by
    have hi : i < a.length := by simpa [pList] using h1
    simp only [pList, elsP, List.getElem_map, List.getElem_range]
    exact congrArg _ (flat_chunk a hi)
theorem map_resP (a : List U64) : a.map resP = (nats a).map Nat.cast := by rw [nats, List.map_map]; rfl
theorem map_resS (a : List U32) : a.map resS = (nats a).map Nat.cast := by rw [nats, List.map_map]; rfl
theorem decode_encode (hm : Degree m) (h : IsVec m 1 ring count d v) (t : v.There) : decode ring count (encode m ring v) = some v := by
  rcases (h.has t).1 with (rfl | rfl | rfl | rfl) | (⟨k, rfl | rfl, h1, -⟩ | rfl | rfl | rfl | rfl) | rfl | rfl
  · obtain ⟨a, rfl, e, p⟩ := h.bit t
    obtain ⟨-, lt, e'⟩ := planes_one.1 p
    have n : number (le ((count + 7) / 8) (wide a.val)) = wide a.val := by
      rw [number_le, Nat.mod_eq_of_lt]
      rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
      exact lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [e, e', encode_bits hm lt]
    simp only [decode, unpackBits, n, le_length, lt, and_self, if_true, Option.map_some]
  · obtain ⟨a, rfl, rfl, rfl, r⟩ := h.residue t
    rw [encode_residues r, ← nats_length]
    simp only [decode, Codes.unpackQ_pack (Rings.nats_lt r), Option.map_some, residuesOf_nats]
  · obtain ⟨a, rfl, rfl, rfl⟩ := h.k t
    have n : ((elsK a.val).flatMap kBytes).length = 32 * a.val.length := by rw [length_flatMap kBytes_length]; simp [elsK]
    simp only [decode, encode, Vec.ks, n, if_true]
    refine congrArg (fun z => some (Vec.k z)) (List.ext_getElem (by simp [elsK]) fun i h1 h2 => ?_)
    rw [List.getElem_map, List.getElem_range, List.flatMap_def, Codes.chunk_flatten (n := 32) (fun y hy => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact kBytes_length z) (by simpa using h2), List.getElem_map]
    simp only [elsK, List.getElem_map]
    rw [kBytes_elK, kOf, number_le, Nat.mod_eq_of_lt (by simpa using Rings.wide_lt_K _)]; rfl
  · obtain ⟨a, rfl, rfl, rfl, r⟩ := h.f t
    rw [encode_fs r, Codes.decode_F, Codes.unpackRing_packRing (by simpa using coeffs_length a.val) (coeffs_lt r), Option.map_some,
      ofWords_nats]
  · obtain ⟨a, _, rfl, rfl, ⟨-, -, -, e⟩, l, u⟩ := h.z t
    obtain rfl := e rfl
    obtain rfl : a.val.length = count := by omega
    rw [pointsZ_one, ← Codes.numbersOf_eq, Codes.encode_numbers hm k h1, Codes.map_mod (nats_lt' u), ← nats_length]
    simp only [decode, Codes.unpack_pack (nats_lt' u), Option.map_some]
  · obtain ⟨a, rfl, rfl, -, rfl, u⟩ := h.lam t
    have l : (nats (a.val.flatMap (·.val))).length = 256 * a.val.length := flat_length a.val
    rw [← wholeL_nats, Codes.encode_wholeL k h1 l, Codes.map_mod (flat_lt u)]
    simp only [decode, ← l, Codes.unpack_pack (flat_lt u), Option.map_some]
  · obtain ⟨a, rfl, rfl, rfl, r⟩ := h.p t
    rw [map_resP, Codes.encode_big (natsP_lt r), Codes.decode_P, ← nats_length, Codes.unpackP_pack (natsP_lt r), Option.map_some]
  · obtain ⟨a, rfl, rfl, rfl, r⟩ := h.six t
    have l : (nats (a.val.flatMap (·.val))).length = 6 * a.val.length := flat_length a.val
    rw [← wholeSix_nats, Codes.encode_six l (flat_lt r)]
    simp only [decode, Codes.unpackPrimes_pack (whole := true) l (flat_lt r), Option.map_some]
  · obtain ⟨a, rfl, rfl, rfl, r⟩ := h.large t
    rw [map_resLarge, Codes.encode_large (Large.natsP_lt r), Codes.decode_Large, ← nats_length, Codes.unpackLarge_pack (Large.natsP_lt r),
      Option.map_some]
  · obtain ⟨a, rfl, rfl, rfl, r⟩ := h.large6 t
    have l : (nats (a.val.flatMap (·.val))).length = 6 * a.val.length := flat_length a.val
    rw [← wholeLarge_nats, Codes.encode_large6 l (flat_lt r)]
    simp only [decode, ← l, Codes.unpackLarge_pack (flat_lt r), Option.map_some]
  · obtain ⟨a, rfl, rfl, rfl, r⟩ := h.ten t
    rw [map_resS, Codes.encode_ten (nats_lt' r), Codes.decode_Short, ← nats_length, Codes.unpackS_pack (nats_lt' r), Option.map_some]
  · obtain ⟨a, rfl, rfl, rfl, r⟩ := h.p26 t
    have l : (nats (a.val.flatMap (·.val))).length = 26 * a.val.length := flat_length a.val
    rw [← pList_nats, Codes.encode_p26 l (flat_lt r)]
    simp only [decode, ← l, Codes.unpackS_pack (flat_lt r), Option.map_some]

end Refine.SeedEngine.Batch
