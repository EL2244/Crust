import Fips.Parts
import OnLists.VerifyEq
import Ring.Base
/-! The parts in the form in which proofs compute. -/
namespace MlDsa.Fips
open Standards Standards.Fips204
open Agree.MlDsa hiding zeta
export OnLists (nttInv zeta bitRev8)

section
open OnLists Sig.Encode
theorem counter_one {x : Nat} (h : x < 256) : counter x 1 = [x] := by
  rw [counter, nats, toList_IntegerToBytes]; simp; omega
theorem counter_two {x : Nat} (h : x < 256) : counter x 2 = [x, 0] := by
  rw [counter, nats, toList_IntegerToBytes]; simp [List.range_succ]; omega
theorem bitlen_top {c u : Nat} (hc : c ≠ 0) (h : u < 2 ^ c) : bitlen (2 ^ c - 1 - u + u) = c := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  have := Nat.two_pow_pos e
  rw [bitlen, (Nat.log2_eq_iff (k := e) (by omega)).2 (by omega)]
theorem top_lt (c : Nat) (b : Int) : (b % 2 ^ c).toNat < 2 ^ c := by
  have p : (0 : Int) < 2 ^ c := Int.pow_pos (by decide)
  have := Int.emod_lt_of_pos b p
  have := Int.emod_nonneg b (Int.ne_of_gt p)
  have : ((2 ^ c : Nat) : Int) = 2 ^ c := Int.natCast_pow 2 c
  omega
theorem bitPack_eq : bitPack = Sig.Encode.bitPack := by
  funext c b w
  have l : (Sig.Encode.bitPack c b w).length = 32 * c := length_simpleBitPack ..
  rw [bitPack]
  by_cases hc : c = 0
  · subst hc; exact (List.eq_nil_of_length_eq_zero l).symm
  have e : Sig.Encode.bitPack c ((b % 2 ^ c).toNat : Nat) (fun i => (b % 2 ^ c).toNat - ((b - w i).toNat : Nat)) = Sig.Encode.bitPack c b w :=
    congrArg (simpleBitPack c) (funext fun i => by dsimp only; omega)
  rw [nats_BitPack (bitlen_top hc (top_lt c b)) (f := fun i => (b % 2 ^ c).toNat - ((b - w i).toNat : Nat)) fun j hj => by
    simp only [Vector.getElem_ofFn, Int.sub_sub_self, Int.toNat_natCast, Nat.mod_mod], e, ← l, List.take_length]
theorem field_row (c : Nat) (v : List Nat) (r : Nat) {j : Nat} (hj : j < 256) :
    field c (fit (32 * c) (v.drop (32 * c * r))).toList j = simpleBitUnpack c v (256 * r + j) := Nat.eq_of_testBit_eq fun t => by
  rw [← field_bytes, testBit_field, testBit_field, getD_bytes]
  by_cases h : t < c
  · have a : j * c + t < 256 * c := Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) (Nat.succ_mul j c ▸ Nat.mul_le_mul_right c hj)
    have z : (256 * r + j) * c + t = 8 * (32 * c * r) + (j * c + t) := by grind
    rw [getD_fit _ (by omega), z, Nat.mul_add_div (by decide), Nat.mul_add_mod]
    simp
  · simp [h]
theorem row_eq {a u c : Nat} (e : bitlen (a + u) = c) (v : List Nat) (r : Nat) {j : Nat} (hj : j < 256) :
    (BitUnpack a u (fit _ (v.drop (32 * c * r))))[j] = u - simpleBitUnpack c v (256 * r + j) := by
  subst e; rw [Agree.MlDsa.BitUnpack_eq, Vector.getElem_ofFn, field_row _ _ _ hj]
theorem bitUnpack_eq : bitUnpack = Sig.Encode.bitUnpack := by
  funext c b v i
  rw [bitUnpack, Sig.Encode.bitUnpack]
  split
  · next hc => subst hc; simp [simpleBitUnpack, bitsToInt]
  · next hc => rw [row_eq (bitlen_top hc (top_lt c b)) v _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]; omega
theorem poly_congr {f g : Nat → Int} (h : ∀ j < 256, f j = g j) : poly f = poly g :=
  congrArg Array.ofFn (funext fun j => by rw [h j j.isLt])
variable [ParameterSet]
attribute [local irreducible] poly BitUnpack in
theorem mask_of {c : Nat} {b : Int} (e : bitlen (γ₁ - 1 + γ₁) = c) (hb : (γ₁ : Int) = b) : mask = fun v => poly (Sig.Encode.bitUnpack c b v) := by
  funext v
  have h (j : Nat) (hj : j < 256) : (BitUnpack (γ₁ - 1) γ₁ (fit _ v))[j]! = Sig.Encode.bitUnpack c b v j := by
    have := row_eq e v 0 hj
    rw [Nat.mul_zero, List.drop_zero, Nat.mul_zero, Nat.zero_add] at this
    rw [getElem!_pos _ j hj, this, hb, Sig.Encode.bitUnpack]
  unfold mask
  exact poly_congr h
theorem hat_of {m N c n o : Nat} {b : Int} (sk : List Nat) (hn : n = 32 * c) (h : o + m * n ≤ N) :
    (Vector.ofFn fun i : Fin m => (Vector.ofFn fun j : Fin 256 => b - field c (part (fit N sk).toList (o + n * i) n) j : R)).toList.map
      (fun w => ntt (poly (w[·]!))) =
    (List.range m).map fun i => ntt (poly (Sig.Encode.bitUnpack c b ((sk.drop (o + 32 * c * i)).take (32 * c)))) :=
  List.ext_getElem (by simp) fun i a _ => by
    have hi : i < m := by simpa using a
    have := @piece_le n _ ⟨i, hi⟩
    simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList, Vector.getElem_ofFn]
    refine congrArg _ (poly_congr fun j hj => ?_)
    rw [getElem!_pos _ j hj, Vector.getElem_ofFn, field_fit (by dsimp only at this; omega), Sig.Encode.bitUnpack, hn]
theorem secrets_of (sk : List Nat) : let c := bitlen (η + η)
    let part (c : Nat) (b : Int) (o n : Nat) :=
      (List.range n).map fun i => ntt (poly (Sig.Encode.bitUnpack c b ((sk.drop (o + 32 * c * i)).take (32 * c))))
    secrets sk = (part c η 128 ℓ, part c η (128 + ℓ * (32 * c)) k, part 13 4096 (128 + ℓ * (32 * c) + k * (32 * c)) k) := by
  have l := sk_length
  obtain ⟨-, -, -, a, b, c⟩ := skDecode_eq (fit _ sk)
  rw [secrets]
  dsimp only at a b c ⊢
  have : k * (32 * d) = k * 416 := rfl
  rw [a, b, c, hat_of sk rfl (by omega), hat_of sk rfl (by omega), hat_of (c := 13) sk rfl (by omega)]
theorem nats_sk {ρ K : 𝔹 32} {tr : 𝔹 64} {s₁ s₂ t h} : nats (Fips204.skEncode ρ K tr s₁ s₂ t h).toList = nats ρ.toList ++ nats K.toList ++ nats tr.toList ++
    nats (Vector.ofFn fun i => BitPack s₁[i] η η (h.1 i)).flatten.toList ++ nats (Vector.ofFn fun i => BitPack s₂[i] η η (h.2.1 i)).flatten.toList ++
    nats (Vector.ofFn fun i => BitPack t[i] (2 ^ (d - 1) - 1) (2 ^ (d - 1)) (h.2.2 i)).flatten.toList := by
  simp only [← nats_append, ← Vector.toList_append]
  exact congrArg nats (Vector.toList_cast (h := sk_length.symm))
theorem skEncode_of {ρ K tr : List Nat} (l : ρ.length = 32 ∧ K.length = 32 ∧ tr.length = 64)
    (y : (∀ x ∈ ρ, x < 256) ∧ (∀ x ∈ K, x < 256) ∧ ∀ x ∈ tr, x < 256) {s t : Nat → Nat → Int}
    (hs : ∀ i j, -(η : Int) ≤ s i j ∧ s i j ≤ η) (ht : ∀ i j, -4096 < t i j ∧ t i j ≤ 4096) :
    skEncode ρ K tr s t = ρ ++ K ++ tr ++ (List.range (ℓ + k)).flatMap (fun i => Sig.Encode.bitPack (bitlen (η + η)) η (s i)) ++
      (List.range k).flatMap fun i => Sig.Encode.bitPack 13 4096 (t i) := by
  rw [skEncode, dif_pos ⟨fun i j => by simpa [rows] using hs i j, fun i j => by simpa [rows] using hs _ j, fun i j => by
    have := ht i j
    simp only [rows, Fin.getElem_fin, Vector.getElem_ofFn, show (2 : Int) ^ (d - 1) = 4096 by decide]; omega⟩, nats_sk,
    nats_fit l.1 y.1, nats_fit l.2.1 y.2.1, nats_fit l.2.2 y.2.2, List.range_add, List.flatMap_append, List.flatMap_map, ← List.append_assoc]
  refine congr (congrArg _ (congr (congrArg _ (congrArg _ ?_)) ?_)) ?_ <;> refine nats_flatten _ fun i => ?_
  · exact nats_BitPack rfl fun j hj => by simp only [rows, Fin.getElem_fin, Vector.getElem_ofFn]
  · exact nats_BitPack rfl fun j hj => by simp only [rows, Fin.getElem_fin, Vector.getElem_ofFn]
  · exact nats_BitPack (b := 2 ^ (d - 1)) (by decide +kernel) fun j hj => by simp only [rows, Fin.getElem_fin, Vector.getElem_ofFn]
end
theorem centred_eq (r : Int) : centred r = OnLists.modpm r 8380417 := by rw [centred]; exact OnLists.modPM_eq r q
theorem holds (w : Array Int) : OnLists.Holds w (ring w) := fun j hj => by rw [entry_eq _ _ hj, ring, Vector.getElem_ofFn]
attribute [local irreducible] NTT NTTinv
theorem array_eq {f : Rq} {g : Nat → Int} (h : ∀ j (_ : j < 256), (OnLists.poly g)[j]! = f[j].val) : array f = OnLists.poly g := by
  have s : (array f).size = 256 := by rw [array, Array.size_map, Vector.size_toArray]
  have s' : (OnLists.poly g).size = 256 := by rw [OnLists.poly, Array.size_ofFn]
  generalize OnLists.poly g = p at h s'
  refine Array.ext (s.trans s'.symm) fun j a b => ?_
  rw [← getElem!_pos p j b, h j (s ▸ a)]
  simp only [array, Array.getElem_map, Vector.getElem_toArray]
theorem ntt_poly (w) : ∃ g, OnLists.ntt w = OnLists.poly g := ⟨_, by unfold OnLists.ntt; simp only [List.foldl]; rfl⟩
theorem ntt_eq : ntt = OnLists.ntt := funext fun w => by
  have h := (holds w).ntt
  obtain ⟨g, e⟩ := ntt_poly w
  rw [e] at h ⊢
  rw [ntt]
  refine array_eq fun j hj => ?_
  rw [← entry_eq _ _ hj, ← h j hj, val_cast, OnLists.poly_get _ hj, Int.emod_emod]
attribute [local irreducible] OnLists.poly in
theorem nttInv_eq {w f} (h : OnLists.Holds w f) : array (NTTinv f) = nttInv w := by
  unfold OnLists.nttInv; exact array_eq fun _ hj => h.nttInv hj
attribute [local irreducible] OnLists.poly OnLists.nttInv array
theorem scale_eq (c v) : scale c v = v.map fun a => nttInv (poly fun j => c[j]! * a[j]!) := by
  rw [scale]
  exact List.map_congr_left fun a _ => nttInv_eq (OnLists.holds_poly fun j hj => by simp [MultiplyNTT, ring, mod_mul])
theorem dot_eq {n : Nat} (a b : Fin n → Tq) (f : Nat → Int) {j : Nat} (hj : j < 256) (h : ∀ s : Fin n, f s mod q = (a s)[j] * (b s)[j]) :
    Sig.sumTo n f mod q = ((List.finRange n).foldl (fun w s => AddNTT w (MultiplyNTT (a s) (b s))) 0)[j] :=
  (foldl_finRange (fun t (w : Tq) => w[j] = Sig.sumTo t f mod q) (by rw [Vector.getElem_zero, Sig.sumTo]; decide) fun i w e => by
    rw [Sig.sumTo, mod_add, h, ← e]
    simp only [AddNTT, MultiplyNTT, Fin.getElem_fin, Vector.getElem_ofFn]).symm
theorem map_rows {α β γ : Type} {n : Nat} (g : Fin n → α) (u : α → β) (v : β → γ) (f : Nat → γ) (h : ∀ r : Fin n, v (u (g r)) = f r) :
    ((Vector.ofFn g).map u).toList.map v = (List.range n).map f :=
  List.ext_getElem (by simp) fun i a _ => by simpa using h ⟨i, by simpa using a⟩
theorem times_eq [ParameterSet] (A y) : times A y =
    (List.range k).map fun r => nttInv (poly fun j => Sig.sumTo ℓ fun s => (A[ℓ * r + s]![j]! : Int) * (y.map ntt)[s]![j]!) := by
  unfold times
  dsimp only
  rw [MatrixVectorNTT_eq]
  refine map_rows _ _ _ _ fun r => nttInv_eq (OnLists.holds_poly fun j hj => dot_eq _ _ _ hj fun s => ?_)
  simp only [mod_mul, ring, Fin.getElem_fin, Vector.getElem_ofFn]
end MlDsa.Fips
