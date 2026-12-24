import Sylvanite.Spec.Math.Protocol.Honest
import Sylvanite.Proof.Math.Protocol.Decrypt
/-!
What an honest client's ciphertext decrypts to, and the algebra of the client's blinds under any
well-formed key.
-/
open Matrix
namespace Sylvanite
open _root_.Sylvanite.Neg
namespace Params
variable {P : Params}

theorem decompress_compress (D : ℕ) (x : ZMod P.q) :
    ∃ ε : ℤ, |ε| ≤ P.compErr D ∧ P.decompress D (P.compress D x) = x + ε := by
  have hq := P.primeq.out.pos
  set T := 2 ^ D with hT
  have hT0 : 0 < T := Nat.two_pow_pos D
  have h2 : 2 ^ (D + 1) = 2 * T := by rw [pow_succ, mul_comm]
  set c := (2 * T * x.val + P.q) / (2 * P.q) with hc
  set y := (2 * P.q * (c % T) + T) / (2 * T) with hy
  have hd : P.decompress D (P.compress D x) = (y : ℕ) := by
    simp only [decompress, compress, h2]; rfl
  have c1 := Nat.div_add_mod (2 * T * x.val + P.q) (2 * P.q)
  have c2 := Nat.mod_lt (2 * T * x.val + P.q) (show 0 < 2 * P.q by omega)
  have y1 := Nat.div_add_mod (2 * P.q * (c % T) + T) (2 * T)
  have y2 := Nat.mod_lt (2 * P.q * (c % T) + T) (show 0 < 2 * T by omega)
  have m1 := Nat.div_add_mod c T
  rw [← hc] at c1; rw [← hy] at y1
  refine ⟨y + P.q * (c / T : ℕ) - x.val, ?_, by rw [hd]; push_cast; simp⟩
  generalize (2 * T * x.val + P.q) % (2 * P.q) = r1 at c1 c2
  generalize (2 * P.q * (c % T) + T) % (2 * T) = r2 at y1 y2
  generalize c % T = cm at y1 m1
  generalize c / T = cd at m1 ⊢
  have key : (2 * T : ℤ) * (y + P.q * cd - x.val) = P.q + T - r1 - r2 := by
    zify at c1 y1 m1
    linear_combination c1 + y1 + (2 * P.q : ℤ) * m1
  have hb : |(y + P.q * cd - x.val : ℤ)| * (2 * T) ≤ P.q + T := by
    have : |(2 * T : ℤ) * (y + P.q * cd - x.val)| ≤ P.q + T := by
      rw [key, abs_le]; constructor <;> omega
    rwa [abs_mul, abs_of_nonneg (by positivity), mul_comm] at this
  rw [compErr, h2, ← hT]; push_cast
  exact Int.le_ediv_of_mul_le (by positivity) hb

theorem decompressR_compressR (D : ℕ) (a : P.Rq) :
    ∃ ε : P.Rz, (∀ i, |coeff ε i| ≤ P.compErr D) ∧
      P.decompressR D (P.compressR D a) = a + P.red ε := by
  choose ε h1 h2 using fun i => decompress_compress D (coeff a i)
  refine ⟨ofCoeff ε, by simpa using h1, coeff.injective ?_⟩
  funext i
  simp [decompressR, compressR, h2, coeff_map]

end Params

namespace Suite
open Params
variable {S : Suite}

theorem mem_encCoins {h xs} {c : S.Enc} (hc : some c ∈ (S.encCoins h xs).support) :
    c.w ∈ S.Dw.support ∧ (∀ j, S.P.slots c.w j ≠ 0) ∧
      c.β ∈ (S.Dβ fun b j => S.P.mult h b * S.muOf xs (S.P.slots c.w) j).support ∧
      c.r ∈ S.Dr.support ∧ c.e₀ ∈ S.De.support ∧ c.mask ∈ S.Dmask.support := by
  simp only [encCoins, bind, PMF.mem_support_bind_iff] at hc
  obtain ⟨w, hw, hc⟩ := hc
  split_ifs at hc with h0
  · simp [pure] at hc
  · simp only [PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff, Option.some.injEq] at hc
    obtain ⟨β, hβ, r, hr, e, he, m, hm, rfl⟩ := hc
    exact ⟨hw, not_exists.1 h0, hβ, hr, he, hm⟩

theorem slots_β {h xs} {c : S.Enc} (hc : some c ∈ (S.encCoins h xs).support) (b j) :
    S.P.slots (fun γ i => c.β γ (b, i)) j = S.P.mult h b * S.muOf xs (S.P.slots c.w) j :=
  congrFun (S.Dβ_slots _ _ (mem_encCoins hc).2.2.1 b) j

variable {wMax βMax : ℕ} (hB : S.Bounded wMax βMax) {h xs} {c : S.Enc}
  (hc : some c ∈ (S.encCoins h xs).support)
include hB hc

theorem mu_wit : c.wit.mu = S.muOf xs (S.P.slots c.w) := by
  funext j
  have := slots_β hc 0 j
  simp only [mult, Fin.cons_zero, one_mul] at this
  rw [← this, ClWit.mu]
  congr 1; funext γ i
  refine lift_eq rfl fun k => ?_
  have := hB.β _ _ (mem_encCoins hc).2.2.1 γ (0, i) k
  have := hB.hβ
  omega

theorem gamma_wit (K : S.P.FullKey) : c.wit.gamma K (c.ct K) = S.P.slots c.w := by
  funext j
  simp only [ClWit.gamma, slots_eq]
  generalize (S.P.slotPos j).1.1 = γ, (S.P.slotPos j).1.2 = i, (S.P.slotPos j).2 = k
  obtain ⟨ε, h1, h2⟩ := decompressR_compressR S.P.dv ((K.Bᵀ *ᵥ (S.P.red ∘ c.r γ)
    + K.V *ᵥ (S.P.red ∘ c.β γ) + S.P.tinv • (S.P.red ∘ c.w γ)) i)
  have : lift (c.wit.wh K (c.ct K) γ i) = c.w γ i + S.P.tz * ε := by
    refine lift_eq ?_ fun k => ?_
    · have ht := tq_mul_tinv S.P
      simp only [ClWit.wh, Enc.ct, Enc.wit, encrypt, Ct.v, Pi.smul_apply, Pi.sub_apply, h2]
      simp only [Function.comp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
      rw [show S.P.red S.P.tz = S.P.tq from rfl]
      linear_combination (-S.P.red (c.w γ i)) * ht
    · have h3 := abs_coeff_incl_mul_le S.P.hN S.P.t ε h1 k
      change |coeff (S.P.tz * ε) k| ≤ _ at h3
      have h4 := hB.w _ (mem_encCoins hc).1 γ i k
      have h5 := abs_add_le (coeff (c.w γ i) k) (coeff (S.P.tz * ε) k)
      have := hB.hw
      rw [map_add, Pi.add_apply]; linarith
  rw [this, map_add, piSlot_tz_mul, add_zero]

/-- An honest request that passes the client's norm test decrypts to the client's own values. -/
theorem decrypt_honest (hN : S.P.NoWrap) {k : S.P.KeyCoins} (hK : k.K2) {A : S.P.MatA}
    (hh : ∀ b, nsq (S.P.short (h b)) ≤ S.P.Fh2)
    (hs : c.wit.Short ⟨k.pub A, A⟩ h (c.ct ⟨k.pub A, A⟩)) (j) :
    decrypt k.S (c.ct ⟨k.pub A, A⟩) j
      = S.muOf xs (S.P.slots c.w) j * S.P.tagKey k.k h + S.P.slots c.w j := by
  rw [decrypt_eq hN hK hh hs, mu_wit hB hc, gamma_wit hB hc]

omit hB in
/-- Under a key with witness `w`, the slots of `w* = w + K β` are `μ k + γ`. -/
theorem slots_view (w : S.P.PkWit) (j) :
    S.P.slots (fun γ => c.w γ + w.K *ᵥ c.β γ) j
      = S.muOf xs (S.P.slots c.w) j * S.P.tagKey w.key h + S.P.slots c.w j := by
  have := fun b => slots_β hc b j
  simp only [slots_eq] at this ⊢
  simp only [Pi.add_apply, map_add, piSlot_K_mulVec, this, tagKey, dotProduct, Finset.mul_sum]
  rw [add_comm]; congr 1
  exact Finset.sum_congr rfl fun b _ => by ring

omit hB hc

/-- The blind that gives slot value `z` under key `k`. -/
def blindFrom (S : Suite) (k : S.P.F) (xs : S.P.Slot → Option S.P.F) (z : S.P.Slot → S.P.F)
    (j : S.P.Slot) : S.P.F :=
  match xs j with
  | some x => z j / (k + x)
  | none => z j

/-- The client's blinds are a function of the slot values, the key and the points. -/
theorem blindOf_eq {k : S.P.F} {xs : S.P.Slot → Option S.P.F}
    (hx : ∀ j x, xs j = some x → x ≠ 0 ∧ k + x ≠ 0) (γ : S.P.Slot → S.P.F) :
    S.blindOf xs γ = S.blindFrom k xs fun j => S.muOf xs γ j * k + γ j := by
  funext j
  unfold blindOf blindFrom muOf
  cases hj : xs j with
  | none => simp [hj]
  | some x => obtain ⟨h1, h2⟩ := hx j x hj; simp only [hj]; field_simp

end Suite
end Sylvanite
