-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Oracle
import Refine.FlatRegistered.Proof.Same.Fq
import Refine.Flat.Proof.Sampled
import Refine.Mldsa.Proof.Encode
import Refine.Mldsa.Proof.Ntt
import Rust.FlatVerifyRegistered.Funs.MldsaPlain
/-! # The matrix and the vector of a key -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Aggregate.Oracle Refine.Flat aggregate_flat_verify_registered
open Common (Bytes)
open Fips204 (real ml65 pkDecode)

/-- Value i of the polynomial in row k and column m of a key. Column 5 is the transform of 2^13 t1. -/
def entryOf (pk : Bytes) (k : Fin 6) (m : ℕ) (i : Fin 256) : ZMod 8380417 :=
  if hm : m < 5 then Aggregate.Built.expand (pkDecode ml65 pk).1 k ⟨m, hm⟩ i else Aggregate.Flat.transform
    (fun u => if h : u < 256 then 2 ^ 13 * (pkDecode ml65 pk).2[k.val][u] else 0) i

theorem ntt_point_spec (i : Usize) (hi : i.val < 256) : mldsa.ntt_point i ⦃ r => r.val = (Aggregate.Flat.zeta i.val).val ⦄ := by
  have rev : ∀ n < 256, (BitVec.ofNat 8 n).reverse.toNat = Fips204.bitRev8 n := by decide +kernel
  have e8 : (UScalar.cast .U8 i).bv = BitVec.ofNat 8 i.val := BitVec.eq_of_toNat_eq (UScalar.cast_val_eq .U8 i)
  unfold mldsa.ntt_point core.num.U8.reverse_bits
  simp only [lift, bind_tc_ok]
  generalize hy : (⟨(UScalar.cast .U8 i).bv.reverse⟩ : U8) = y
  have ey : y.val = Fips204.bitRev8 i.val := by rw [← hy, ← rev i.val hi, ← e8]; rfl
  have c : (UScalar.cast .U64 y).val = y.val := by scalar_tac
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  refine spec_mono (powq_spec _ _) fun r hr => ?_
  rw [hr, hv, hu, c, ey, zeta_eq _ hi, show (1753 : ZMod 8380417) = ((1753 : ℕ) : ZMod 8380417) from rfl, ← Nat.cast_pow,
    ZMod.val_natCast]
  rfl

section
open Fips204 (rejNTTPoly expandA every candidate q Bound Rq)
open Refine.Mldsa (Poly Red rq Under read_spec)
open Refine.Mldsa.Sample (seedOf read_get)

/-- The bound of 1,024 draws. -/
def drawn : Bound := ⟨0, 0, 1024, 0⟩

theorem entry_loop_spec {f : ℕ → Fin 256} (s : mldsa.keccak.Stream) (h : Refine.Mldsa.Gives s f 0) (b : Array U8 3#usize) :
    mldsa.plain.entry_loop s (Array.repeat 256#usize 0#u32) b 0#usize 0#usize ⦃ r =>
      ∃ t ≤ 1024, Refine.Mldsa.Sample.Holds f t r.1 r.2.val ∧ (r.2.val = 256 ∨ t = 1024) ⦄ := by
  have hN : mldsa.N.val = 256 := by simp [mldsa.N]
  have hD : mldsa.DRAWS.val = 1024 := by simp [mldsa.DRAWS]
  have hQ : fq.Q.val = q := Q_val
  unfold mldsa.plain.entry_loop
  refine loop.spec_decr_nat (fun x => 1024 - x.2.2.2.2.val) (fun x => x.2.2.2.2.val ≤ 1024 ∧
    Refine.Mldsa.Gives x.1 f (3 * x.2.2.2.2.val) ∧ Refine.Mldsa.Sample.Holds f x.2.2.2.2.val x.2.1 x.2.2.2.1.val) _ _ _ ?_
    ⟨Nat.zero_le _, h, holds_start⟩
  rintro ⟨s, a, b, j, m⟩ ⟨h6, hg, hh⟩
  dsimp only at h6 hg hh ⊢
  unfold mldsa.plain.entry_loop.body
  split
  · rename_i c0
    have c0' : j.val < 256 := hN ▸ c0
    split
    · rename_i c
      have c' : m.val < 1024 := hD ▸ c
      step as ⟨s0, back, hs0, hback⟩
      step as ⟨st, s1, hl, hr, hg1⟩
      have l0 : s0.val.length = 3 := by rw [hs0]; exact b.property
      have hb : ∀ k < 3, ((back s1).val[k]!).val = (f (3 * m.val + k)).val := fun k hk => by
        rw [hback, Array.from_slice_val _ _ (by rw [hl, l0]; rfl), read_get hr (l0 ▸ hk)]
      rw [l0] at hg1
      generalize back s1 = b1 at hb ⊢
      step with read_spec as ⟨y0, e0⟩
      step as ⟨w0, c0⟩
      step with read_spec as ⟨y1, e1⟩
      step as ⟨w1, c1⟩
      have b0 : w0.val = (f (3 * m.val)).val := by rw [← Nat.add_zero (3 * m.val), ← hb 0 (by omega), c0, e0]; scalar_tac
      have b1' : w1.val = (f (3 * m.val + 1)).val := by rw [← hb 1 (by omega), c1, e1]; scalar_tac
      have l0 := (f (3 * m.val)).isLt
      have l1 := (f (3 * m.val + 1)).isLt
      clear c0 c1 e0 e1
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step with read_spec as ⟨y2, e2⟩
      step as ⟨i7, h7⟩
      step as ⟨w2, c2⟩
      have b2 : w2.val = (f (3 * m.val + 2)).val % 128 := by rw [← hb 2 (by omega), c2, ← e2, ← h7]; scalar_tac
      clear c2 e2
      step as ⟨i9, h9⟩
      step as ⟨z, hz⟩
      have ez : z.val = candidate f m.val := by unfold candidate; omega
      have next : (if z < fq.Q then (do let a2 ← Array.update a j z; let k2 ← j + 1#usize; ok (a2, k2)) else ok (a, j)) ⦃ r =>
          Refine.Mldsa.Sample.Holds f (m.val + 1) r.1 r.2.val ⦄ := by
        split
        · rename_i d
          step as ⟨a1, ha⟩
          step as ⟨j1, hj⟩
          rw [ha, hj]
          exact holds_keep hh c0' ez (hQ ▸ d)
        · rename_i d
          exact (spec_ok _).2 (holds_skip hh fun e => d (show z.val < fq.Q.val by rw [hQ, ez]; exact e))
      refine spec_bind next ?_
      rintro ⟨a1, j1⟩ h1
      step as ⟨m1, hm⟩
      refine ⟨by omega, ?_, hm ▸ h1, by omega⟩
      rw [hm, Nat.mul_add]; exact hg1
    · rename_i c
      have c' : ¬ m.val < 1024 := hD ▸ c
      exact (spec_ok _).2 ⟨_, h6, hh, .inr (by omega)⟩
  · rename_i c
    have c' : ¬ j.val < 256 := hN ▸ c
    exact (spec_ok _).2 ⟨_, h6, hh, .inl (by have := hh.1; dsimp only; omega)⟩

theorem entry_spec (rho : Array U8 32#usize) (k m : Usize) : mldsa.plain.entry rho k m ⦃ a b => Red a ∧
    (b = true ↔ (rejNTTPoly real drawn (seedOf rho k.val m.val)).isSome) ∧
      ∀ x ∈ rejNTTPoly real drawn (seedOf rho k.val m.val), rq a = x ⦄ := by
  have hN : mldsa.N.val = 256 := by simp [mldsa.N]
  have cast8 (x : Usize) : [Rust.byte (UScalar.cast .U8 x)] = Fips204.integerToBytes x.val 1 := by
    rw [Fips204.integerToBytes_one]; congr 1; apply Fin.ext; rw [Rust.byte_val, UScalar.cast_val_eq]; rfl
  unfold mldsa.plain.entry
  step as ⟨x, hx⟩
  step as ⟨s1, hs1⟩
  step as ⟨x1, hx1⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨s2, hs2⟩
  step as ⟨x2, hx2⟩
  step as ⟨st, hst⟩
  have e : [] ++ Rust.bytes s1.val ++ Rust.bytes s2.val = seedOf rho k.val m.val := by
    rw [seedOf, ← cast8, ← cast8, hs1, hs2, hi, hi1]; simp [Array.make]
  rw [e, Refine.Mldsa.shake128_eq] at hst
  refine spec_bind (entry_loop_spec st hst _) ?_
  rintro ⟨a, j⟩ ⟨t, ht, hh, he⟩
  refine (spec_ok _).2 ⟨hh.2.1, ?_, hh.value (b := drawn) ht he⟩
  rw [← hh.ends (b := drawn) ht he, decide_eq_true_iff, UScalar.eq_equiv, hN]

theorem row_spec (rho : Array U8 32#usize) (k : Usize) : mldsa.plain.row rho k ⦃ row b =>
    (∀ m < 5, Red row.val[m]! ∧ ∀ x ∈ rejNTTPoly real drawn (seedOf rho k.val m), rq row.val[m]! = x) ∧
      (b = true ↔ ∀ m < 5, (rejNTTPoly real drawn (seedOf rho k.val m)).isSome) ⦄ := by
  unfold mldsa.plain.row mldsa.plain.row_loop
  refine Rust.range_loop _ 5 (fun u (s : Array Poly 5#usize × Bool) =>
    (∀ m < u, Red s.1.val[m]! ∧ ∀ x ∈ rejNTTPoly real drawn (seedOf rho k.val m), rq s.1.val[m]! = x) ∧
    (s.2 = true ↔ ∀ m < u, (rejNTTPoly real drawn (seedOf rho k.val m)).isSome)) _ _ _ (by simp [mldsa.L]) (by simp) (by simp)
    ?_ ?_
  · rintro i it it' ⟨row, g⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    simp only [mldsa.plain.row_loop.body, e, bind_tc_ok]
    step with entry_spec as ⟨a, b, e1, e2, e3⟩
    step with Array.update_spec row i a (by simpa using hi) as ⟨row1, e4⟩
    refine ⟨_, rfl, fun m hm => ?_, by simp only [Bool.and_eq_true, h2, e2, Nat.forall_lt_succ_right]⟩
    dsimp only
    rw [e4, Refine.Mldsa.set_get _ _ _ _ (show i.val < 5 by omega)]
    split_ifs with c
    · exact c ▸ ⟨e1, e3⟩
    · exact h1 m (by omega)
  · rintro it ⟨row, g⟩ e h
    simp only [mldsa.plain.row_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem expand_matrix_spec (rho : Array U8 32#usize) : mldsa.plain.expand_matrix rho ⦃ o => match o with
    | none => ¬ (expandA ml65 real drawn (bytes rho.val)).isSome
    | some a => (expandA ml65 real drawn (bytes rho.val)).isSome ∧ ∀ (k : Fin 6) (m : Fin 5) (i : Fin 256),
      a.val[k.val]!.val[m.val]!.val[i.val]!.val = (Aggregate.Built.expand (bytes rho.val) k m i).val ⦄ := by
  have all : (expandA ml65 real drawn (bytes rho.val)).isSome ↔
      ∀ k < 6, ∀ m < 5, (rejNTTPoly real drawn (seedOf rho k m)).isSome := by
    simp only [expandA, Refine.Mldsa.Sample.every_isSome]
    exact ⟨fun h k hk m hm => h ⟨k, hk⟩ ⟨m, hm⟩, fun h k m => h k k.2 m m.2⟩
  unfold mldsa.plain.expand_matrix mldsa.plain.expand_matrix_loop
  refine spec_bind (Rust.range_loop _ 6 (fun u (s : Array (Array Poly 5#usize) 6#usize × Bool) =>
    (∀ k < u, ∀ m < 5, Red s.1.val[k]!.val[m]! ∧ ∀ x ∈ rejNTTPoly real drawn (seedOf rho k m), rq s.1.val[k]!.val[m]! = x) ∧
    (s.2 = true ↔ ∀ k < u, ∀ m < 5, (rejNTTPoly real drawn (seedOf rho k m)).isSome))
    (fun s => (∀ k < 6, ∀ m < 5, Red s.1.val[k]!.val[m]! ∧
      ∀ x ∈ rejNTTPoly real drawn (seedOf rho k m), rq s.1.val[k]!.val[m]! = x) ∧
    (s.2 = true ↔ ∀ k < 6, ∀ m < 5, (rejNTTPoly real drawn (seedOf rho k m)).isSome)) _ _ (by simp [mldsa.K]) (by simp)
    (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨a, g⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    simp only [mldsa.plain.expand_matrix_loop.body, e, bind_tc_ok]
    step with row_spec as ⟨r, b, e1, e2⟩
    step with Array.update_spec a i r (by simpa using hi) as ⟨a1, e4⟩
    refine ⟨_, rfl, fun k hk => ?_, by
      simp only [Bool.and_eq_true, h2, e2]; exact (Nat.forall_lt_succ_right (p := fun k =>
        ∀ m < 5, (rejNTTPoly real drawn (seedOf rho k m)).isSome)).symm⟩
    dsimp only
    rw [e4, Refine.Mldsa.set_get _ _ _ _ (show i.val < 6 by omega)]
    split_ifs with c
    · exact c ▸ e1
    · exact h1 k (by omega)
  · rintro it ⟨a, g⟩ e h
    simp only [mldsa.plain.expand_matrix_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨a, g⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    cases g
    swap
    · have hs := all.2 (h2.1 rfl)
      refine (spec_ok _).2 ⟨hs, fun k m i => ?_⟩
      obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hs
      have hx := (Fips204.every_eq_some _ _).1 ((Fips204.every_eq_some _ _).1 hA k) m
      rw [expand_eq hA, val_of_red (h1 k k.2 m m.2).1, (h1 k k.2 m m.2).2 _ hx]
    · exact (spec_ok _).2 fun hs => Bool.false_ne_true (h2.2 (all.1 hs))

theorem raised_spec (t : Poly) (ht : Under 1024 t) : mldsa.plain.raised t ⦃ r => ∀ i : Fin 256,
    r.val[i.val]!.val = (Aggregate.Flat.transform (fun u => 2 ^ 13 * (t.val[u]!.val : ℤ)) i).val ⦄ := by
  have hN : mldsa.N.val = 256 := by simp [mldsa.N]
  unfold mldsa.plain.raised mldsa.plain.raised_loop
  refine spec_bind (Rust.fill_loop _ (fun u (x : U32) => x.val = 8192 * t.val[u]!.val) 0#usize mldsa.N _ (by simp) (by simp [hN])
    ?_ ?_) fun a ha => ?_
  · intro i it it' x _ hi e _ _
    have := ht i.val (hN ▸ hi)
    simp only [mldsa.plain.raised_loop.body, e, bind_tc_ok]
    step with read_spec as ⟨y, hy⟩
    step as ⟨v, hv⟩
    step as ⟨a, ha⟩
    exact ⟨v, by rw [hv, hy], by rw [ha]⟩
  · intro it it' x e
    simp only [mldsa.plain.raised_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · have hv : ∀ j < 256, a.val[j]!.val = 8192 * t.val[j]!.val := fun j hj => ha.1 j (by simp) (hN ▸ hj)
    refine spec_mono (Refine.Mldsa.ntt_spec a fun j hj => by have := ht j hj; rw [hv j hj]; unfold q; omega) fun r hr i => ?_
    rw [val_of_red hr.1, hr.2, ntt_transform _ _ fun j => ?_]
    rw [Fin.getElem_fin, rq, Vector.getElem_ofFn, hv j j.2]
    push_cast
    rfl
end

theorem expand_key_spec (pk : Array U8 1952#usize) : mldsa.plain.expand_key pk ⦃ o => match o with
    | none => ¬ Expands (bytes pk.val)
    | some x => Expands (bytes pk.val) ∧ ∀ (k : Fin 6) (i : Fin 256),
      (∀ m < 5, x.1.val[k.val]!.val[m]!.val[i.val]!.val = (entryOf (bytes pk.val) k m i).val) ∧
        x.2.val[k.val]!.val[i.val]!.val = (entryOf (bytes pk.val) k 5 i).val ⦄ := by
  have hK : mldsa.K.val = 6 := by simp [mldsa.K]
  unfold mldsa.plain.expand_key
  step as ⟨s, hs⟩
  step as ⟨s1, back, hs1, hback⟩
  have l1 : s1.val.length = 6 := by rw [hs1]; simp
  step with Refine.Mldsa.pk_decode_spec .MlDsa65 s s1 (by rw [hs]; simp; decide) (l1 ▸ le_rfl) as ⟨rho, s2, hu, hd, hf⟩
  have hp : Rust.bytes s.val = bytes pk.val := by rw [hs, Rust.to_slice_val]; rfl
  rw [hp] at hd
  have hrho : bytes rho.val = (pkDecode ml65 (bytes pk.val)).1 := congrArg Prod.fst hd
  have ht : Refine.Mldsa.vi s2.val 6 = (pkDecode ml65 (bytes pk.val)).2 := congrArg Prod.snd hd
  have hb : (back s2).val = s2.val := by rw [hback, Array.from_slice_val _ _ (by rw [hf.1, l1]; rfl)]
  refine spec_bind (expand_matrix_spec rho) ?_
  rintro (_ | a) ho
  · simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq]
    exact (spec_ok _).2 (by rwa [hrho] at ho)
  · simp only [Rust.branch_some, bind_tc_ok]
    rw [hrho] at ho
    unfold mldsa.plain.expand_key_loop
    refine spec_bind (Rust.fill_loop _ (fun k (x : Refine.Mldsa.Poly) => ∀ i : Fin 256, x.val[i.val]!.val =
      (Aggregate.Flat.transform (fun u => 2 ^ 13 * (s2.val[k]!.val[u]!.val : ℤ)) i).val) 0#usize mldsa.K _ (by simp)
      (by simp [hK]) ?_ ?_) fun t2 h2 => ?_
    · intro k it it' x _ hk e _ hx
      simp only [mldsa.plain.expand_key_loop.body, e, bind_tc_ok]
      step with Refine.Mldsa.read_spec as ⟨y, hy⟩
      have ey : y = s2.val[k.val]! := by rw [hy, hx k.val (.inr le_rfl), hb]
      step with raised_spec y (ey ▸ hu.2 k.val (show k.val < 6 from hK ▸ hk)) as ⟨v, hv⟩
      step as ⟨x1, h1⟩
      exact ⟨v, ey ▸ hv, by rw [h1]⟩
    · intro it it' x e
      simp only [mldsa.plain.expand_key_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
    · refine (spec_ok _).2 ⟨ho.1, fun k i => ⟨fun m hm => ?_, ?_⟩⟩
      · rw [entryOf, dif_pos hm]; exact ho.2 k ⟨m, hm⟩ i
      · rw [entryOf, dif_neg (by omega), h2.1 k (by simp) (k.2.trans_eq hK.symm) i, ← ht]
        rw [_root_.Aggregate.Flat.transform_form, _root_.Aggregate.Flat.transform_form]
        refine congrArg ZMod.val (Finset.sum_congr rfl fun u hu => ?_)
        simp only [dif_pos (Finset.mem_range.1 hu), Refine.Mldsa.vi, Refine.Mldsa.ri, Vector.getElem_ofFn]

end Refine.FlatRegistered.Code
