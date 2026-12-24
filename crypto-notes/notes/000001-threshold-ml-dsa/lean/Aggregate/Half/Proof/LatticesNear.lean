import Aggregate.Flat.Proof.Slot
import Aggregate.Half.Proof.Expand
import Aggregate.Half.Statement.Lattices
import Aggregate.Proof.Relaxed
open Aggregate.Circuit Aggregate.Circuit.Ring Fips204

/-! # A relaxed forgery in algebraic form -/

noncomputable section
namespace Aggregate.Half
open Fips204 Common Finset
open Aggregate.Flat (transform)

/-- The relaxed verifier after its reads of the hash. -/
def Near (G : Bytes → ℕ → Fin 256) (pk : Bytes) (s : Loose) (ball : Option R) : Prop :=
  let key := Fips204.pkDecode ml65 pk
  let on (f : Fin 256 → ℤ) (u : ℕ) : ℤ := if h : u < 256 then f ⟨u, h⟩ else 0
  pk.length = 1952 ∧ s.1.length = 768 ∧ (∀ m u, |s.2 m u| < 2 ^ 19 - 196) ∧
  ∃ c ∈ ball, ∃ r : Fin 6 → ℕ → ℤ, (∀ k u, |r k u| ≤ 523777) ∧
    ∀ (k : Fin 6) (i : Fin 256), ∑ m : Fin 5, expandAt ⟨fun _ _ => 0, G⟩ key.1 k m i * transform (on (s.2 m)) i -
      transform (on fun u => 2 ^ 13 * key.2[k][u]) i * transform (c.toArray.getD · 0) i =
        transform (fun u => 523776 * high s.1 k u + r k u) i
theorem relaxedAt_iff (X : Xof) (pk M : Bytes) (s : Loose) : RelaxedAt X pk M s.1 s.2 ↔
    Near X.G pk s (Fips204.sampleInBall ml65 X ⟨1032, 0, 0, 0⟩ (X.h (X.h (X.h pk 64 ++ M) 64 ++ s.1) 48)) := by
  rw [RelaxedAt, expandAt_G]; rfl

theorem high_range (w : Bytes) (k : ℕ) (u : Fin 256) : ∃ n : ℕ, n < 16 ∧ high w k u = n ∧
    (Fips204.simpleBitUnpack (Fips204.part w (128 * k) 128) 15)[u] = n := by
  have e := simpleBitUnpack_get (Fips204.part w (128 * k) 128) 15 u
  rw [show Fips204.bitlen 15 = 4 from bitlens.2.2.2.2.2.2.2.2.2.1] at e
  exact ⟨_, Nat.mod_lt _ (by norm_num), Eq.trans (by simp [high, Fips204.part]) e, e⟩
theorem encode_algebraic {s : Loose} (h : s.1.length = 768) : Common.w1Encode (algebraic s).1 = s.1 := by
  have f4 : Fips204.bitlen 15 = 4 := bitlens.2.2.2.2.2.2.2.2.2.1
  rw [Common.w1Encode_form, ← flatMap_bitPack 4 _ fun _ => ZMod.val_lt _]
  refine Eq.trans (List.flatMap_congr (g := fun i : Fin 6 => Fips204.part s.1 (128 * i) 128) fun i _ => ?_) ?_
  · have l : (Fips204.part s.1 (128 * i) 128).length = 32 * Fips204.bitlen 15 := by
      have := i.isLt
      rw [f4, Fips204.part, List.length_take, List.length_drop, h]; omega
    rw [← pack_simpleBitUnpack _ 15 l, simpleBitPack_eq _ _ fun j => by
      obtain ⟨n, a, -, c⟩ := high_range s.1 i j
      rw [c, f4]; simpa using a, f4]
    refine congrArg _ (funext fun j => ?_)
    obtain ⟨n, a, c, e⟩ := high_range s.1 i j
    have := finProdFinEquiv.symm_apply_apply (i, j)
    simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at this
    simp only [Ntt.elt, algebraic, this.1, this.2, c, e, Int.cast_natCast, Int.toNat_natCast]
    exact ZMod.val_cast_of_lt a
  · have := flatMap_part s.1 0 128 6
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map] at this
    simp only [Nat.zero_add] at this
    rw [this, Fips204.part, List.drop_zero, List.take_of_length_le (by omega)]

theorem size_cast {n : ℕ} {v : Vec n Fq} {c : ℕ} (h : ∀ i, ∃ x : ℤ, v i = x ∧ |x| ≤ c) : size (centred v) ≤ c :=
  size_le_iff.2 fun i => by
    obtain ⟨x, e, hx⟩ := h i
    have := ZMod.natAbs_min_of_le_div_two 8380417 (v i).valMinAbs x (by rw [ZMod.coe_valMinAbs, e])
      (ZMod.natAbs_valMinAbs_le _)
    show (v i).valMinAbs.natAbs ≤ c
    rw [abs_le] at hx; omega

theorem Near.short {G pk s c b A} (h : Near G pk s (some c)) (hA : A ∈ expandA ml65 ⟨fun _ _ => 0, G⟩ b (Fips204.pkDecode ml65 pk).1) {o : Out}
    (ho : Common.sampleInBall o = c.get) : Relaxed.Short (toPK pk A) (algebraic s) o := by
  obtain ⟨-, -, hz, _, ⟨⟩, r, hr, e⟩ := h
  refine ⟨Nat.lt_of_le_of_lt (size_cast (c := 524091) fun i => ⟨_, rfl, by have := hz i.divNat i.modNat; omega⟩) (by norm_num),
    size_cast fun i => ⟨-r i.divNat i.modNat, ?_, by simpa using hr i.divNat i.modNat⟩⟩
  let z : Vector R 5 := Vector.ofFn fun m => Vector.ofFn (s.2 m)
  have ez : (algebraic s).2 = Common.modq (toVec z) := funext fun i => by simp only [algebraic, Common.modq, toVec, z, Fin.getElem_fin, Vector.getElem_ofFn]
  have ea : (toPK pk A).A.app (algebraic s).2 - scale c.get (scaleUp (toPK pk A).t1) =
      toVec ((sub (matrixVectorNTT A ((Fips204.modq z).map Fips204.ntt)) (scalarVectorNTT (Fips204.ntt (toRq c))
        ((Fips204.modq ((Fips204.pkDecode ml65 pk).2.map (·.map (· * 2 ^ Fips204.d)))).map Fips204.ntt))).map Fips204.intt) := by
    rw [intt_sub, matrixVectorNTT_intt, scalar_intt, toVec_sub, ← app_toMat, ← scale_toPK A, ez]; rfl
  have l9 := congrArg (Int.cast : ℤ → Fq) (Built.Std.line9_eq A z c (Fips204.pkDecode ml65 pk).2 i.divNat i.modNat)
  simp only [line9, rep, Int.cast_natCast, ZMod.natCast_zmod_val] at l9
  have inner : (fun j => (∑ m : Fin 5, A[i.divNat][m][j] * Ring.ntt (red fun u => z[m][u]) j) -
      Ring.ntt (red fun u => (c : R)[u]) j *
        Ring.ntt (red fun u => (Fips204.pkDecode ml65 pk).2[i.divNat][u] * 2 ^ Circuit.d) j) =
      Ring.ntt (red fun u : Fin 256 => 523776 * high s.1 i.divNat u + r i.divNat u) := funext fun j => by
    have := e i.divNat j
    simp only [expand_eq hA, Flat.transform_eq, Fin.is_lt, dif_pos, Fin.eta] at this
    rw [← this, mul_comm (Ring.ntt _ j)]
    have e1 (m : Fin 5) : (fun u : Fin 256 => z[m][u]) = s.2 m := funext fun u => by
      simp only [z, Fin.getElem_fin, Vector.getElem_ofFn]
    have e2 : (fun u : Fin 256 => (c : R)[u]) = fun u : Fin 256 => c.toArray.getD u 0 := funext fun u => by simp
    have e3 : (fun u : Fin 256 => (Fips204.pkDecode ml65 pk).2[i.divNat][u] * 2 ^ Circuit.d) =
        fun u : Fin 256 => 2 ^ 13 * (Fips204.pkDecode ml65 pk).2[i.divNat][u] := funext fun u => mul_comm _ _
    simp only [e1, e2, e3]
  rw [inner, Ring.intt_ntt] at l9
  obtain ⟨n, a, hn, -⟩ := high_range s.1 i.divNat i.modNat
  rw [ho, ea, Pi.sub_apply, toVec, l9, red]
  simp only [algebraic, hn, Int.cast_natCast, ZMod.val_cast_of_lt a]
  push_cast; ring

theorem Proof.solves : Solves := by
  intro X b pk M s t A hA ht mu hc h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
  have k : Fips204.sampleInBall ml65 X ⟨1032, 0, 0, 0⟩ (X.h (X.h (X.h pk 64 ++ M) 64 ++ s.1) 48) = some c :=
    sampleInBall_keeps _ ⟨256, 0, 0, 0⟩ ⟨1032, 0, 0, 0⟩ ⟨by norm_num, le_rfl, le_rfl, le_rfl⟩ c hc
  rw [relaxedAt_iff, k] at h
  have s' := h.short (Derived.expand_G X _ ▸ hA) (ball_out le_rfl hc)
  rw [show toPK pk A = PK.of ((toPK pk A).rho, toMat A) t by rw [PK.of, ht]; rfl] at s'
  rw [← take_out _ (by norm_num), ← encode_algebraic h.2.1] at s'
  exact ⟨List.length_ofFn, s'.solves⟩

end Aggregate.Half
