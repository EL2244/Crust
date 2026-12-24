import Refine.GraupelKeygen.Proof.Rounds
import Refine.Graupel.Proof.Fips
import Refine.Graupel.Proof.Weighted
import Fips204.Proof.Pack
import Fips204.Proof.Model
import Refine.Mldsa.Proof.Encode
import Refine.Mldsa.Proof.Round
/-! # src/upload.rs: t, the public key and the low part -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X
open Refine.Mldsa (Red AllRed AllUnder Under rq ri si vq vi centre1 norm1 Written)

theorem below_at {ty : UScalarTy} {m n : ℕ} {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : Below m l x) (i : ℕ) (hi : i < n) :
    l[i]!.val = (x ⟨i, hi⟩).val := Refine.Graupel.nats_get h i hi
/-- Polynomial r of a vector of 1,536 values. -/
theorem row_of {t : Slice U32} {τ : Vec 6 Fq} (ht : Below q t.val τ) (r : ℕ) (hr : r < 6) (a : Mldsa.Poly)
    (ha : a.val = t.val.slice (256 * r) (256 * (r + 1))) :
    Red a ∧ ∀ j : Fin 256, (rq a)[j] = τ (finProdFinEquiv (⟨r, hr⟩, j)) := by
  have hl : t.val.length = 1536 := ht.length
  have g (j : ℕ) (hj : j < 256) : a.val[j]!.val = (τ ⟨256 * r + j, by omega⟩).val := by
    rw [← below_at ht, ha]
    congr 1
    simp_lists [List.slice]
  refine ⟨fun j hj => g j hj ▸ ZMod.val_lt _, fun j => ?_⟩
  simp only [rq, Fin.getElem_fin, Vector.getElem_ofFn, g j j.isLt, ZMod.natCast_zmod_val]
  exact congrArg τ (Fin.ext (by simp [finProdFinEquiv]; omega))
theorem high_val (r : Fq) : ((Fin.ofNat 1024 (((r.val : ℤ) - modpm r.val 8192) / 8192).toNat).val : ℤ) = (Fips204.power2Round r).1 := by
  have := Fips204.power2Round_spec r
  have e : (Fips204.power2Round r).1 = ((r.val : ℤ) - modpm r.val 8192) / 8192 := by rewrite [Fips204.power2Round_fun]; rfl
  simp only [Fin.val_ofNat, ← e]
  omega

theorem public_key_spec (ρ) (t : Slice U32) (τ : Vec 6 Fq) (A : Mat) (ht : Below q t.val τ) :
    upload.public_key ρ t ⦃ y => bytes y.val = (PK.of (fixed 32 ρ.val, A) τ).encode ⦄ := by
  have hl : t.val.length = 1536 := ht.length
  unfold upload.public_key upload.public_key_loop
  refine spec_bind (fill_loop _ (fun r (a : Mldsa.Poly) => Under 1024 a ∧ ∀ hr : r < 6, ∀ j : Fin 256,
    (ri a)[j] = (high τ (finProdFinEquiv (⟨r, hr⟩, j))).val) _ _ _ (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · intro r it it' x _ hr e _ _
    have hr : r.val < 6 := by simpa using hr
    simp only [upload.public_key_loop.body, e, bind_tc_ok]
    step as ⟨s, back, hs, hb⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨s1, h1, l1⟩
    have l0 : s.val.length = 256 := by rw [hs]; exact (Array.repeat 256#usize 0#u32).property
    have : s.length = s1.length := by rw [l1]; show s.val.length = _; omega
    step as ⟨s2, h2⟩
    obtain ⟨red, get⟩ := row_of ht r hr (back s2) (by
      rw [hb, Array.from_slice_val _ _ (by rw [h2]; exact this.symm.trans l0), h2, h1, hi, hi2, hi1])
    step with Mldsa.power2rounds_spec _ red as ⟨a, b, ua, ea, _, _⟩
    step as ⟨z, hz⟩
    refine ⟨a, ua, fun _ j => ?_, by rw [hz]⟩
    rw [ea, Fin.getElem_fin, Vector.getElem_map, ← Fin.getElem_fin, get, ← high_val, high_form]
  · intro it it' x e
    simp [upload.public_key_loop.body, e]
  have hv := fun r (hr : r < 6) => hv.1 r (by simp) (by simpa using hr)
  step as ⟨s, hs⟩
  step as ⟨s1, back, h1, hb⟩
  have len : (Mldsa.par .MlDsa65).pkLen = 1952 := by decide
  have l1 : s1.val.length = 1952 := by scalar_tac
  step with Mldsa.pk_encode_spec .MlDsa65 ρ s s1 ⟨by show 6 ≤ _; scalar_tac, fun i hi => by rw [hs, to_slice_val]; exact (hv i hi).1⟩ (by omega) as ⟨y, hy⟩
  have b : Fips204.bitlen (2 ^ (Fips204.bitlen (q - 1) - Fips204.d) - 1) = 10 := by decide +kernel
  have e : Fips204.pkEncode Fips204.ml65 (bytes ρ.val) (vi s.val 6) = (PK.of (fixed 32 ρ.val, A) τ).encode := by
    rw [PK.encode_form, Fips204.pkEncode, ← Fips204.flatMap_bitPack 10 _ fun i => ((PK.of (fixed 32 ρ.val, A) τ).t1 i).isLt, vi,
      Vector.toList_ofFn, List.ofFn_eq_map (f := fun i : Fin 6 => _), List.flatMap_map]
    refine congrArg₂ _ (ofFn_fixed 32 _ (by simp)).symm (List.flatMap_congr fun i _ => ?_)
    have g := (hv i i.isLt).2 i.isLt
    rw [hs, to_slice_val, Fips204.simpleBitPack_eq _ _ fun j => by rw [b, g j]; simp, b]
    exact congrArg _ (funext fun j => by rw [g j]; simp [Fips204.Ntt.elt, PK.of])
  replace hy : Written y.val s1.val 0 _ := e ▸ hy
  have := hy.length
  rw [hb, Array.from_slice_val _ _ (by simpa [l1] using this)]
  exact hy.whole (by simp only [PK.encode_form, bitPack, List.length_append, List.length_ofFn, l1])

theorem low_range (r : Fq) : -4096 < modpm r.val 8192 ∧ modpm r.val 8192 ≤ 4096 := by unfold modpm; split <;> omega
theorem centre_small (x : ℤ) (h : -4096 < x ∧ x ≤ 4096) : modpm ((x : Fq).val) q = x := by
  have := ZMod.val_intCast (n := q) x
  unfold modpm
  rw [this]
  simp only [q]
  split <;> omega
theorem low_part_spec (t : Slice U32) (τ : Vec 6 Fq) (ht : Below q t.val τ) :
    upload.low_part t ⦃ y => bytes y.val = bitPack 13 fun i => (4096 - low τ i).toNat ⦄ := by
  have hl : t.val.length = 1536 := ht.length
  let F (i : Fin 6) : Bytes := bitPack 13 (Fips204.Ntt.elt (fun i => (4096 - low τ i).toNat) i)
  have lF (i) : (F i).length = 416 := by simp only [F, bitPack, List.length_ofFn]
  unfold upload.low_part upload.low_part_loop
  step as ⟨n, hn⟩
  step as ⟨z, hz⟩
  have lz : z.val.length = 2496 := by rw [hz, List.length_replicate, hn]
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => Written s.val z.val 0 (((List.finRange 6).take k).flatMap F)) _ _ _ _ (Nat.zero_le _)
    (Written.nil _ (Nat.zero_le _)) ?_ ?_
  · intro r it it' x hr e hx
    have hr : r.val < 6 := by simpa using hr
    have lx := hx.length
    simp only [upload.low_part_loop.body, e, bind_tc_ok]
    step as ⟨s, back, hs, hb⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨s1, h1, l1⟩
    have l0 : s.val.length = 256 := by rw [hs]; exact (Array.repeat 256#usize 0#u32).property
    have : s.length = s1.length := by rw [l1]; show s.val.length = _; omega
    step as ⟨s2, h2⟩
    obtain ⟨red, get⟩ := row_of ht r hr (back s2) (by
      rw [hb, Array.from_slice_val _ _ (by rw [h2]; exact this.symm.trans l0), h2, h1, hi, hi2, hi1])
    step with Mldsa.power2rounds_spec _ red as ⟨a, b, _, _, nb, eb⟩
    refine spec_bind (Mldsa.lifted_spec b (lt_of_le_of_lt nb (by norm_num [q]))) fun c ⟨rc, ec⟩ => ?_
    have g (j : Fin 256) : (centre1 (rq c))[j]'j.isLt = low τ (finProdFinEquiv (⟨r, hr⟩, j)) := by
      rw [ec, eb]
      simp only [centre1, Fips204.toRq, Fin.getElem_fin, Vector.getElem_map]
      rw [← Fin.getElem_fin, get, low_form, Fips204.power2Round_form]
      exact centre_small _ (low_range _)
    rw [show lift (alloc.vec.Vec.deref_mut x) = ok (x.slice, fun s => ⟨s⟩) from rfl, bind_tc_ok]
    simp only [Std.uncurry_apply_pair]
    step as ⟨i3, hi3⟩
    step with Mldsa.pack_centred_spec c 4096#u32 13#u32 x.slice i3 (by simp) (by simp) (by simp) rc
      (fun j => by rw [g j, low_form]; have := low_range (τ (finProdFinEquiv (⟨r, hr⟩, j)))
                   exact ⟨by show (4096 : ℤ) - 2 ^ 13 < modpm _ 8192; omega, this.2⟩) (by show _ + 32 * 13 ≤ x.val.length; omega) as ⟨s4, h4⟩
    refine ⟨_, rfl, ?_⟩
    have bl : Fips204.bitlen (2 ^ 13 - 1 - 4096 + 4096) = 13 := by decide +kernel
    have e4 : Fips204.bitPack (centre1 (rq c)) (2 ^ 13 - 1 - 4096) 4096 = F ⟨r, hr⟩ := by
      rw [Fips204.bitPack_eq _ _ _ fun j => by
        rw [bl, g j]; have := low_range (τ (finProdFinEquiv (⟨r, hr⟩, j))); simp only [low_form]; omega, bl]
      exact congrArg _ (funext fun j => by rw [g j]; rfl)
    rw [List.take_add_one, List.flatMap_append, show (List.finRange 6)[r.val]? = some ⟨r, hr⟩ by simp [hr]]
    simp only [Option.toList_some, List.flatMap_singleton]
    refine hx.append (j := i3.val) ?_ ?_
    · rw [← e4]; exact h4
    · rw [Refine.Graupel.flatMap_const_length lF]; simp; scalar_tac
  · intro it it' x e hx
    simp only [upload.low_part_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← Fips204.flatMap_bitPack 13 _ fun i => by have := low_range (τ i); simp only [low_form]; omega]
    rw [List.take_of_length_le (by simp)] at hx
    exact hx.whole (by rw [Refine.Graupel.flatMap_const_length lF]; simp [lz])
end Refine.GraupelKeygen
