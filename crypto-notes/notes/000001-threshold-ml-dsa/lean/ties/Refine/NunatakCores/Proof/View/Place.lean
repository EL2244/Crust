import Refine.NunatakCores.Statement.View
import Refine.Mldsa.Proof.Basic
/-! # Vectors of polynomials, read by place -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Fips204 (R Rq)
open Refine.Mldsa (Poly vi vq rq ri AllUnder AllRed Under set_get read_spec)

/-- The word at place l. -/
def wordAt (v : List Poly) (l : ℕ) : ℕ := ((v[l / 256]!).val[l % 256]!).val
theorem place_byPlace {α : Type} [Inhabited α] {n l : ℕ} (f : ℕ → α) (h : l < 256 * n) : place (byPlace n f) l = f l := by
  have h1 : l / 256 < n := by omega
  have h2 : l % 256 < 256 := by omega
  rw [place, getElem!_pos (byPlace n f) _ h1, getElem!_pos ((byPlace n f)[l / 256]) _ h2]
  simp only [byPlace, Vector.getElem_ofFn]
  congr 1; omega
theorem byPlace_place {α : Type} [Inhabited α] {n : ℕ} (v : Vector (Vector α 256) n) : byPlace n (place v) = v := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  simp only [byPlace, Vector.getElem_ofFn, place]
  rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega, getElem!_pos v _ hi, getElem!_pos v[i] _ hj]
theorem byPlace_congr {α : Type} {n : ℕ} {f g : ℕ → α} (h : ∀ l < 256 * n, f l = g l) : byPlace n f = byPlace n g := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  simp only [byPlace, Vector.getElem_ofFn]
  exact h _ (by omega)
theorem vq_eq (v : List Poly) (n : ℕ) : vq v n = byPlace n fun l => (wordAt v l : Fq) := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  simp only [byPlace, vq, rq, Vector.getElem_ofFn, wordAt]
  rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
theorem vi_eq (v : List Poly) (n : ℕ) : vi v n = byPlace n fun l => (wordAt v l : ℤ) := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  simp only [byPlace, vi, ri, Vector.getElem_ofFn, wordAt]
  rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
theorem place_vq (v : List Poly) {n l : ℕ} (h : l < 256 * n) : place (vq v n) l = (wordAt v l : Fq) := by rw [vq_eq, place_byPlace _ h]
theorem place_vi (v : List Poly) {n l : ℕ} (h : l < 256 * n) : place (vi v n) l = (wordAt v l : ℤ) := by rw [vi_eq, place_byPlace _ h]
theorem allUnder_iff {m n : ℕ} {v : List Poly} : AllUnder m v n ↔ n ≤ v.length ∧ ∀ l < 256 * n, wordAt v l < m := by
  refine and_congr_right fun _ => ⟨fun h l hl => h _ (by omega) _ (by omega), fun h i hi j hj => ?_⟩
  have := h (256 * i + j) (by omega)
  rwa [wordAt, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at this
theorem place_val {n l : ℕ} {v : List Poly} (h : AllRed v n) (hl : l < 256 * n) : (place (vq v n) l).val = wordAt v l := by
  rw [place_vq _ hl, ZMod.val_natCast, Nat.mod_eq_of_lt ((allUnder_iff.1 h).2 l hl)]
/-- The two reads of place l. -/
theorem read_place {β : Type} {N : Usize} (v : Array Poly N) (l : Usize) (hl : l.val < 256 * N.val) {f : U32 → Result β} {post : β → Prop}
    (hf : ∀ x : U32, x.val = wordAt v.val l.val → f x ⦃ post ⦄) :
    (do let i ← l / 256#usize; let j ← l % 256#usize; let a ← Array.index_usize v i; let x ← Array.index_usize a j; f x) ⦃ post ⦄ := by
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine spec_bind (read_spec v i (by omega)) fun a ha => spec_bind (read_spec a j (by scalar_tac)) fun x hx => hf x ?_
  rw [hx, ha, wordAt, hi, hj]
/-- The write of x at place l. -/
theorem write_place {β : Type} {N : Usize} (v : Array Poly N) (i j : Usize) (l : ℕ) (x : U32) (hl : l < 256 * N.val) (hi : i.val = l / 256)
    (hj : j.val = l % 256) {f : Array Poly N → Result β} {post : β → Prop}
    (hf : ∀ w : Array Poly N, (∀ k, wordAt w.val k = if k = l then x.val else wordAt v.val k) → f w ⦃ post ⦄) :
    (do let (a, back) ← Array.index_mut_usize v i; let b ← Array.update a j x; f (back b)) ⦃ post ⦄ := by
  have hi' : i.val < N.val := by omega
  step as ⟨a, back, ha, hb⟩
  step as ⟨b, eb⟩
  refine hf _ fun k => ?_
  rw [hb, wordAt, set_get v i b _ hi']
  by_cases c : k / 256 = i.val
  · rw [if_pos c, eb, set_get a j x _ (by scalar_tac), wordAt, c, ha, getElem!_pos v.val _ (by simpa using hi')]
    by_cases d : k = l
    · rw [if_pos (by omega), if_pos d]
    · rw [if_neg (by omega), if_neg d]
  · rw [if_neg c, if_neg (by omega), wordAt]
/-- The same write, after its two steps. -/
theorem wordAt_set {N : Usize} {v : Array Poly N} {i j : Usize} {a b : Poly} {back : Poly → Array Poly N} {l : ℕ} {x : U32} (hl : l < 256 * N.val)
    (hi : i.val = l / 256) (hj : j.val = l % 256) {h} (ha : a = v.val[i.val]'h) (hb : back = v.set i) (eb : b = a.set j x) (k : ℕ) :
    wordAt (back b).val k = if k = l then x.val else wordAt v.val k := by
  have hi' : i.val < N.val := by omega
  rw [hb, wordAt, set_get v i b _ hi']
  by_cases c : k / 256 = i.val
  · rw [if_pos c, eb, set_get a j x _ (by scalar_tac), wordAt, c, ha, getElem!_pos v.val _ (by simpa using hi')]
    by_cases d : k = l
    · rw [if_pos (by omega), if_pos d]
    · rw [if_neg (by omega), if_neg d]
  · rw [if_neg c, if_neg (by omega), wordAt]
theorem wordAt_zero (N : Usize) {l : ℕ} (h : l < 256 * N.val) : wordAt (Array.repeat N (Array.repeat 256#usize 0#u32)).val l = 0 := by
  have h1 : l / 256 < N.val := by omega
  have h2 : l % 256 < 256 := by omega
  have one {α : Type} [Inhabited α] (n i : ℕ) (x : α) (h : i < n) : (List.replicate n x)[i]! = x := by simp [h]
  rw [wordAt, Array.repeat_val, one _ _ _ h1, Array.repeat_val, one (256#usize : Usize).val _ _ h2]; rfl
theorem words_ext {N : Usize} {v w : Array Poly N} (h : ∀ l < 256 * N.val, wordAt v.val l = wordAt w.val l) : v = w := by
  have hv : v.val.length = N.val := v.property
  have hw : w.val.length = N.val := w.property
  refine Std.Array.ext _ _ (List.ext_getElem (by omega) fun i h1 h2 => Std.Array.ext _ _ ?_)
  have e1 : (v.val[i]).val.length = 256 := (v.val[i]).property
  have e2 : (w.val[i]).val.length = 256 := (w.val[i]).property
  refine List.ext_getElem (by omega) fun j g1 g2 => ?_
  have := h (256 * i + j) (by omega)
  rw [wordAt, wordAt, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega, getElem!_pos v.val _ h1,
    getElem!_pos w.val _ h2, getElem!_pos (v.val[i]).val _ g1, getElem!_pos (w.val[i]).val _ g2] at this
  exact UScalar.eq_of_val_eq this
/-- On a signed word of 64 bits, the mask 7 keeps the remainder mod 8. -/
theorem i64_and_seven (x : I64) : (x &&& 7#i64).val = x.val % 8 := by
  have ha : (x.bv &&& I64.bv 7#i64).toNat = x.bv.toNat % 2 ^ 3 := by
    rw [BitVec.toNat_and, show (I64.bv 7#i64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hl : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  show (x.bv &&& I64.bv 7#i64).toInt = x.bv.toInt % 8
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [ha]; show _ < 2 ^ 64; omega), ha, BitVec.toInt_eq_toNat_cond]
  show _ = (if 2 * x.bv.toNat < 2 ^ 64 then (x.bv.toNat : ℤ) else x.bv.toNat - (2 ^ 64 : ℕ)) % 8
  split_ifs <;> omega

end Refine.NunatakCores.Proof
