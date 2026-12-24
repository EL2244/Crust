import Refine.Nunatak.Statement.Total
/-! # Oracles read off the outside calls

Under Defined, the values that the outside calls return are a choice of Statement/Party's Oracles, and Runs holds of it. -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Wire
open nunatak (Abort)

/-! ## Values from words -/
/-- The words as residues. -/
def ofWords {ty : UScalarTy} (m n : ℕ) (l : List (UScalar ty)) : Fin n → ZMod m := fun i => ((l[i.val]!).val : ZMod m)
theorem below_ofWords {ty : UScalarTy} {m n : ℕ} [NeZero m] {l : List (UScalar ty)} (hl : l.length = n)
    (hv : ∀ x ∈ l, x.val < m) : Below m l (ofWords m n l) := by
  unfold Rust.Below nats ofWords
  refine List.ext_getElem (by simp [hl]) fun i a b => ?_
  simp only [List.getElem_map, List.getElem_ofFn]
  have hi : i < l.length := by simpa using a
  rw [ZMod.val_natCast_of_lt (by simpa [List.getElem!_eq_getElem?_getD, hi] using hv _ (List.getElem_mem hi))]
  simp [List.getElem!_eq_getElem?_getD, hi]
/-- Bytes as a slice, empty if too long. -/
def slc (l : Bytes) : Slice U8 := if h : (unbytes l).length ≤ Usize.max then Slice.from (unbytes l) h else Slice.new U8
theorem slc_bytes (x : Slice U8) : slc (bytes x.val) = x := by
  unfold slc
  rw [dif_pos (by simpa using x.length_ineq)]
  apply Slice.ext
  simp [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse]
def karr (k : Bytes) : Std.Array U8 32#usize := arr 32#usize (fix 32 k)
def sarr (s : Bytes) : Std.Array U8 64#usize := arr 64#usize (fix 64 s)
theorem arr_bytes {N : Usize} (a : Std.Array U8 N) : arr N (fix N.val (bytes a.val)) = a := by
  apply Std.Array.ext
  apply bytes_injective
  rw [bytes_arr, ofFn_fix N.val _ (by simp)]
theorem karr_bytes (k : Std.Array U8 32#usize) : karr (bytes k.val) = k := arr_bytes k
theorem sarr_bytes (s : Std.Array U8 64#usize) : sarr (bytes s.val) = s := arr_bytes s
def u32 (n : ℕ) : U32 := ⟨BitVec.ofNat 32 n⟩
theorem u32_val (n : U32) : u32 n.val = n := by unfold u32; cases n; simp
/-- The value of a call, or a default. -/
def valueOr {α : Type} (d : α) (r : Result α) : α := if h : ∃ a, r = ok a then h.choose else d
theorem valueOr_of {α : Type} {d : α} {r : Result α} {a : α} (h : r = ok a) : valueOr d r = a := by
  unfold valueOr
  rw [dif_pos ⟨a, h⟩]
  exact Result.ok_injective ((⟨a, h⟩ : ∃ a, r = ok a).choose_spec.symm.trans h)

/-! ## The oracles -/
variable [nunatak.Ext]
/-- The oracles that the outside calls give. -/
def oraclesOf : Oracles where
  mac k l d := fix 32 (bytes (valueOr (Std.Array.repeat 32#usize 0#u8) (nunatak.hash.mac (karr k) (slc l) (slc d))).val)
  nonce k s n :=
    let r := valueOr default (nunatak.hash.nonce_piece (karr k) (sarr s) (u32 n))
    fun j => ((8 * (r.1.val[j.val]!).val + (r.2.val[j.val]!).val : ℕ) : ZMod (8 * q))
  attempt k s n :=
    let r := valueOr default (nunatak.hash.attempt_piece (karr k) (sarr s) (u32 n))
    (fun j => Fin.ofNat _ ((r.1.val[j.val]!).val + 171).toNat, fun j => Fin.ofNat _ ((r.2.1.val[j.val]!).val + 9).toNat,
      fun j => Fin.ofNat _ (r.2.2.val[j.val]!).val)
  eta k s n := ofWords 16 _ (valueOr default (nunatak.hash.eta (karr k) (sarr s) (u32 n))).val
  etaKey k s n :=
    let r := valueOr default (nunatak.hash.eta_key (karr k) (sarr s) (u32 n))
    (fieldAt (bytes r.1.val) 0, fieldAt (bytes r.2.val) 0)
  masks k s n :=
    let r := valueOr default (nunatak.hash.tag_masks (karr k) (sarr s) (u32 n))
    (ofWords q 9 r.1.val, ofWords q 9 r.2.val)
  chi k s :=
    let r := (valueOr default (nunatak.hash.chi (karr k) (sarr s))).val
    fun row => (fun i => ((r[2816 * row.val + i.val]!).val : Fq), fun i => ((r[2816 * row.val + 1280 + i.val]!).val : Fq))
  keyMasks k s :=
    let r := (valueOr default (nunatak.hash.key_masks (karr k) (sarr s))).val
    fun j => ofWords q 9 (r[j.val]!).val
  link k s := fix 32 (bytes (valueOr (Std.Array.repeat 32#usize 0#u8) (nunatak.hash.online_mac_key (karr k) (sarr s))).val)

theorem triple_of {α : Type} {f : Result α} {Q P : α → Prop} (h : f ⦃ x => Q x ⦄) (i : ∀ a, f = ok a → Q a → P a) :
    f ⦃ x => P x ⦄ := by
  obtain ⟨a, e, q⟩ := WP.spec_imp_exists h
  rw [e]; simp only [WP.spec_ok]; exact i a e q
theorem triple_ret {α : Type} {f : Result α} {P : α → Prop} (h : Returns f) (i : ∀ a, f = ok a → P a) : f ⦃ x => P x ⦄ := by
  obtain ⟨a, e⟩ := h
  rw [e]; simp only [WP.spec_ok]; exact i a e
theorem fix_bytes32 (a : Std.Array U8 32#usize) : List.ofFn (fix 32 (bytes a.val)) = bytes a.val :=
  ofFn_fix 32 _ (by simp)
theorem ofWords_val {ty : UScalarTy} {m n : ℕ} [NeZero m] {l : List (UScalar ty)} (hl : l.length = n)
    (hv : ∀ x ∈ l, x.val < m) (i : Fin n) : (ofWords m n l i).val = (l[i.val]'(hl ▸ i.isLt)).val := by
  unfold ofWords
  have hi : i.val < l.length := hl ▸ i.isLt
  rw [ZMod.val_natCast_of_lt (by simpa [List.getElem!_eq_getElem?_getD, hi] using hv _ (List.getElem_mem hi))]
  simp [List.getElem!_eq_getElem?_getD, hi]

theorem flatten_rows {α : Type} (m k : ℕ) (g : ℕ → α) :
    (List.ofFn fun r : Fin m => List.ofFn fun j : Fin k => g (k * r.val + j.val)).flatten = List.ofFn fun i : Fin (m * k) => g i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    simp only [Fin.coe_castSucc]
    rw [ih, show (m + 1) * k = m * k + k by ring, List.ofFn_add]
    simp [Fin.val_last, Nat.mul_comm]
theorem rows_split {α : Type} (m a b c : ℕ) (hc : c = a + b) (g : ℕ → α) :
    (List.ofFn fun r : Fin m => List.ofFn (fun i : Fin a => g (c * r.val + i.val)) ++
      List.ofFn fun i : Fin b => g (c * r.val + a + i.val)).flatten = List.ofFn fun i : Fin (m * c) => g i.val := by
  subst hc
  rw [← flatten_rows m (a + b) g]
  congr 2; funext r
  rw [List.ofFn_add]
  simp [Nat.add_assoc]
theorem chi_words {r : alloc.vec.Vec U32} (l : r.val.length = 25344) (v : ∀ x ∈ r.val, x.val < q) :
    nats r.val = chiWords fun row => (fun i : Fin 1280 => ((r.val[2816 * row.val + i.val]!).val : Fq),
      fun i : Fin 1536 => ((r.val[2816 * row.val + 1280 + i.val]!).val : Fq)) := by
  unfold chiWords
  rw [rows_split 9 1280 1536 2816 rfl fun j => (((r.val[j]!).val : Fq)).val]
  refine List.ext_getElem (by rw [nats, List.length_map, l, List.length_ofFn]) fun i x y => ?_
  have hi : i < r.val.length := by rw [nats, List.length_map] at x; exact x
  simp only [nats, List.getElem_map, List.getElem_ofFn]
  rw [ZMod.val_natCast_of_lt] <;>
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact v _ (List.getElem_mem hi)

/-- **The outside calls run as the oracles that they give.** -/
theorem runs_of_defined (D : Defined) : Runs oraclesOf := by
  refine ⟨fun k l d => ?_, fun k s n => ?_, fun k s n => ?_, fun k s n => ?_, fun k s n => ?_, fun k s => ?_,
    fun k s => ?_, fun k s n => ?_, fun k s => ?_⟩
  · refine triple_ret (D.mac k l d) fun a e => ?_
    simp only [oraclesOf, karr_bytes, slc_bytes, valueOr_of e, fix_bytes32]
  · refine triple_of (D.nonce k s n) fun a e ⟨l1, l2, v1, v2⟩ => ?_
    simp only [oraclesOf, karr_bytes, sarr_bytes, u32_val, valueOr_of e]
    have lt (j : Fin 1280) : 8 * (a.1.val[j.val]!).val + (a.2.val[j.val]!).val < 8 * q := by
      have := v1 _ (List.getElem_mem (by rw [l1]; exact j.isLt : j.val < a.1.val.length))
      have := v2 _ (List.getElem_mem (by rw [l2]; exact j.isLt : j.val < a.2.val.length))
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [l1]; exact j.isLt : j.val < a.1.val.length),
        List.getElem?_eq_getElem (by rw [l2]; exact j.isLt : j.val < a.2.val.length), Option.getD_some]
      omega
    refine ⟨List.ext_getElem (by rw [nats, List.length_map, l1, List.length_ofFn]) fun i x y => ?_,
      List.ext_getElem (by rw [nats, List.length_map, l2, List.length_ofFn]) fun i x y => ?_⟩
    · have hi : i < 1280 := by rw [nats, List.length_map, l1] at x; exact x
      simp only [nats, List.getElem_map, List.getElem_ofFn]
      rw [ZMod.val_natCast_of_lt (lt ⟨i, hi⟩)]
      have := v2 _ (List.getElem_mem (by rw [l2]; exact hi : i < a.2.val.length))
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [l2]; exact hi : i < a.2.val.length),
        List.getElem?_eq_getElem (by rw [l1]; exact hi : i < a.1.val.length), Option.getD_some] at this ⊢
      omega
    · have hi : i < 1280 := by rw [nats, List.length_map, l2] at x; exact x
      simp only [nats, List.getElem_map, List.getElem_ofFn, dither]
      rw [ZMod.val_natCast_of_lt (lt ⟨i, hi⟩), ZMod.val_natCast]
      have := v2 _ (List.getElem_mem (by rw [l2]; exact hi : i < a.2.val.length))
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [l2]; exact hi : i < a.2.val.length),
        Option.getD_some] at this ⊢
      omega
  · refine triple_of (D.attempt k s n) fun a e ⟨l1, l2, l3, v1, v2, v3⟩ => ?_
    simp only [oraclesOf, karr_bytes, sarr_bytes, u32_val, valueOr_of e]
    refine ⟨List.ext_getElem (by rw [ints, List.length_map, l1, List.length_ofFn]) fun i x y => ?_,
      List.ext_getElem (by rw [ints, List.length_map, l2, List.length_ofFn]) fun i x y => ?_,
      List.ext_getElem (by rw [nats, List.length_map, l3, List.length_ofFn]) fun i x y => ?_⟩
    · have hi : i < 1280 := by rw [ints, List.length_map, l1] at x; exact x
      have m := v1 _ (List.getElem_mem (by rw [l1]; exact hi : i < a.1.val.length))
      simp only [ints, List.getElem_map, List.getElem_ofFn, maskOf, Fin.val_ofNat,
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [l1]; exact hi : i < a.1.val.length),
        Option.getD_some]
      omega
    · have hi : i < 1536 := by rw [ints, List.length_map, l2] at x; exact x
      have m := v2 _ (List.getElem_mem (by rw [l2]; exact hi : i < a.2.1.val.length))
      simp only [ints, List.getElem_map, List.getElem_ofFn, mask'Of, Fin.val_ofNat,
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [l2]; exact hi : i < a.2.1.val.length),
        Option.getD_some]
      omega
    · have hi : i < 1536 := by rw [nats, List.length_map, l3] at x; exact x
      have m := v3 _ (List.getElem_mem (by rw [l3]; exact hi : i < a.2.2.val.length))
      simp only [nats, List.getElem_map, List.getElem_ofFn, dither'Of, Fin.val_ofNat,
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [l3]; exact hi : i < a.2.2.val.length),
        Option.getD_some]
      omega
  · refine triple_of (D.eta k s n) fun a e ⟨l, v⟩ => ?_
    simp only [oraclesOf, karr_bytes, sarr_bytes, u32_val, valueOr_of e]
    exact below_ofWords l v
  · refine triple_of (D.masks k s n) fun a e ⟨v1, v2⟩ => ?_
    simp only [oraclesOf, karr_bytes, sarr_bytes, u32_val, valueOr_of e]
    exact ⟨below_ofWords (Std.Array.length_eq _) v1, below_ofWords (Std.Array.length_eq _) v2⟩
  · refine triple_of (D.chi k s) fun a e ⟨l, v⟩ => ?_
    simp only [oraclesOf, karr_bytes, sarr_bytes, valueOr_of e, IsChi]
    exact chi_words l v
  · refine triple_of (D.keyMasks k s) fun a e ⟨l, v⟩ => ?_
    simp only [oraclesOf, karr_bytes, sarr_bytes, valueOr_of e]
    refine ⟨l, fun j => below_ofWords (Std.Array.length_eq _) fun x hx => v _ ?_ x hx⟩
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [l]; exact j.isLt : j.val < a.val.length),
      Option.getD_some]
    exact List.getElem_mem _
  · refine triple_ret (D.etaKey k s n) fun a e => ?_
    simp only [oraclesOf, karr_bytes, sarr_bytes, u32_val, valueOr_of e]
  · refine triple_ret (D.link k s) fun a e => ?_
    simp only [oraclesOf, karr_bytes, sarr_bytes, valueOr_of e, fix_bytes32]

end Refine.Nunatak
