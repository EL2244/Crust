import Refine.Stateless.Statement.Calls
import Refine.Stateless.Proof.Tags
import Refine.Nunatak.Proof.Bits
import Fips204.Main
/-! # The shape of stored keys, and the key of the model that they hold -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
open Refine.Nunatak (IsTag RustTag IsKey IsPair bitsAt below_iff ints_iff)

/-- The lengths and ranges of keys that decode. -/
structure Shaped (k : keys.Keys) : Prop where
  me : k.me.val < 4
  key : k.public.set = .MlDsa65 ∧ Mldsa.IsPublic k.public (bytes k.pk.val)
  t0 : k.t0.val.length = 1536 ∧ ∀ i < 1536, -4096 < (k.t0.val[i]!).val ∧ (k.t0.val[i]!).val ≤ 4096
  pieces : ∀ j < 4, j ≠ k.me.val → (k.pieces.val[j]!).val.length = 2816 ∧ ∀ i < 2816, ((k.pieces.val[j]!).val[i]!).val < q
  tags : ∀ j < 4, ∀ g < 4, let u := ((k.key_tags.val[j]!).val[g]!).val
    u = [] ∨ u.length = 2816 ∧ ∀ i < 2816, ∀ r < 9, ((u[i]!).val[r]!).val < q
/-- t1 of the public key and t0 are the two parts of a vector mod q. -/
def Consistent (k : keys.Keys) : Prop := ∀ i < 1536,
  0 ≤ 8192 * (bitsAt 10 (bytes k.pk.val) 32 i : ℤ) + (k.t0.val[i]!).val ∧
    8192 * (bitsAt 10 (bytes k.pk.val) 32 i : ℤ) + (k.t0.val[i]!).val < q

theorem Shaped.pk_length {k : keys.Keys} (h : Shaped k) : k.pk.val.length = 1952 := by
  have := h.key.2.1
  rw [h.key.1, bytes_length] at this
  exact this
theorem t1_bits (k : PK) (i : Fin (6 * 256)) : bitsAt 10 k.encode 32 i = (k.t1 i).val := by
  have := Nunatak.bitsAt_pack (b := 10) (List.ofFn k.rho) [] (fun j => (k.t1 j).val) 32 (by simp) (fun j => (k.t1 j).isLt)
    (by norm_num) i
  simpa [PK.encode_form] using this
theorem parts_of {u : ℕ} {v : ℤ} (hv : -4096 < v ∧ v ≤ 4096) (h : 0 ≤ 8192 * (u : ℤ) + v ∧ 8192 * (u : ℤ) + v < q) :
    let x : Fq := ((8192 * (u : ℤ) + v : ℤ) : Fq)
    modpm x.val 8192 = v ∧ ((x.val - modpm x.val 8192) / 8192).toNat = u := by
  intro x
  have e : (x.val : ℤ) = 8192 * (u : ℤ) + v := by
    simp only [x]
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h.1 h.2
  have m : modpm x.val 8192 = v := by
    simp only [modpm, e]
    split <;> omega
  rw [m, e]
  exact ⟨rfl, by omega⟩
theorem residues {n : ℕ} {l : List U32} (hl : l.length = n) (h : ∀ i < n, (l[i]!).val < q) :
    Rust.Below q l fun i : Fin n => ((l[i.val]!).val : Fq) :=
  below_iff.2 ⟨hl, fun i => (ZMod.val_cast_of_lt (h i i.isLt)).symm⟩
theorem piece_of {l : List U32} (hl : l.length = 2816) (h : ∀ i < 2816, (l[i]!).val < q) :
    IsPiece l (fun i => ((l[i.val]!).val : Fq), fun i => ((l[1280 + i.val]!).val : Fq)) := by
  refine ⟨below_iff.2 ⟨by simp [hl], fun i => ?_⟩, below_iff.2 ⟨by simp [hl], fun i => ?_⟩⟩
  · have := i.isLt
    rw [ZMod.val_cast_of_lt (h _ (by omega))]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show i.val < 1280 by omega)]
  · have := i.isLt
    rw [ZMod.val_cast_of_lt (h _ (by omega))]
    simp [List.getElem!_eq_getElem?_getD]
theorem lasting_of {l : List RustTag} (hl : l.length = 2816) (h : ∀ i < 2816, ∀ r < 9, ((l[i]!).val[r]!).val < q) :
    IsLasting l fun p k r => (((l[256 * place p + k.val]!).val[r.val]!).val : Fq) :=
  ⟨hl, fun p k => residues (by simp) (h _ (by have := place_lt p; omega))⟩
/-- Keys of this shape whose t1 and t0 fit together hold a key of the model, under any MAC. -/
theorem Shaped.holds {k : keys.Keys} (h : Shaped k) (c : Consistent k) (mac : Mac) :
    ∃ (K : Keys) (e : Party), K.Z.mac = mac ∧ HoldsKeys K e k := by
  obtain ⟨s, l, ⟨A, eA, m⟩, rest⟩ := h.key
  have pk := h.pk_length
  have key := h.key.2
  revert A; rw [s]; intro A eA m
  let P := Fips204.toPK (bytes k.pk.val) A
  have enc : P.encode = bytes k.pk.val := Fips204.encode_toPK (by simpa using pk) A
  let t : Vec 6 Fq := fun i => ((8192 * ((P.t1 i).val : ℤ) + (k.t0.val[i.val]!).val : ℤ) : Fq)
  have both (i : Fin (6 * 256)) := parts_of (u := (P.t1 i).val) (h.t0.2 i i.isLt) (by
    have := c i i.isLt
    rwa [← enc, t1_bits] at this)
  have hi : high t = P.t1 := funext fun i => Fin.ext (by
    simp only [high_form, t, (both i).2, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (P.t1 i).isLt)
  have pe : (PK.of (P.rho, Fips204.toMat A) t).encode = bytes k.pk.val := by
    rw [← enc]; simp only [PK.encode_form, PK.of, hi]
  refine ⟨⟨(P.rho, Fips204.toMat A), t, fun j => (fun i => (((k.pieces.val[j.val]!).val[i.val]!).val : Fq),
      fun i => (((k.pieces.val[j.val]!).val[1280 + i.val]!).val : Fq)), fun j => bytes (k.seeds.val[j.val]!).val, k.rules.val,
      fun _ j g p n r => (((((k.key_tags.val[j.val]!).val[g.val]!).val[256 * place p + n.val]!).val[r.val]!).val : Fq),
      ⟨mac, bytes k.kd.val, fun _ => bytes k.cookie.val, fun _ l => bytes (k.pair.val[l]!).val⟩,
      ⟨fun _ l => k.lacks.val[l]!, fun _ l => bytes (k.names.val[l]!).val,
        fun _ j g => decide (((k.key_tags.val[j]!).val[g]!).val ≠ [])⟩⟩, ⟨k.me.val, h.me⟩, rfl,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨⟨s, pe ▸ key, A, m, rfl⟩, ints_iff.2 ⟨h.t0.1, fun i => by rewrite [Common.low_form]; exact (both i).1.symm⟩⟩, fun j hj => ?_,
    fun _ => ⟨rfl, rfl⟩⟩
  have ne : j.val ≠ k.me.val := fun e => hj (Fin.ext e)
  refine ⟨rfl, rfl, piece_of (h.pieces j j.isLt ne).1 (h.pieces j j.isLt ne).2, fun g _ _ => ?_⟩
  dsimp only
  split_ifs with c
  · have t := (h.tags j j.isLt g g.isLt).resolve_left (of_decide_eq_true c)
    exact lasting_of t.1 t.2
  · simpa using c

end Refine.Stateless
