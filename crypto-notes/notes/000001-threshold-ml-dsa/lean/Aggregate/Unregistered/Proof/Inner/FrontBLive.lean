import Aggregate.Inner.Proof.RingCheckBase.BLive
import Aggregate.Unregistered.Proof.Inner.FrontB
open Aggregate.Circuit.Unregistered.KOk

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner.FrontProof
open scoped Classical

namespace Aggregate.Iop.Inner.Any.Fr

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

noncomputable def tableOf (cols nc N : ℕ) (b : Fin 2 → ℕ → ℕ → ℕ → Bool) : Tab K := fun col row =>
  if col < cols ∧ row < 2 * (nc * 64 * N) then
    wordOf β (Nat.ofBits fun z : Fin 64 => b ⟨row % 2, Nat.mod_lt _ two_pos⟩
      (64 * (row / 2 % N) + z) (row / 2 / N % 64) (nc * col + row / 2 / N / 64))
  else 0

theorem tableOf_bit {cols nc N : ℕ} (hN : 0 < N) (hnc : 0 < nc) (b : Fin 2 → ℕ → ℕ → ℕ → Bool) (π : Fin 2)
    {key l pl : ℕ} (hk : key < 64 * N) (hl : l < 64) (hp : pl / nc < cols) :
    (wordNat β (tableOf β cols nc N b (pl / nc) (2 * ((pl % nc * 64 + l) * N + key / 64) + π))).testBit (key % 64) =
      b π key l pl := by
  have hk' : key / 64 < N := by omega
  have hπ := π.2
  have hm : pl % nc < nc := Nat.mod_lt _ hnc
  set w := (pl % nc * 64 + l) * N + key / 64 with hw
  have hwlt : w < nc * 64 * N := by
    have : (pl % nc * 64 + l + 1) * N ≤ nc * 64 * N := Nat.mul_le_mul_right _ (by omega)
    rw [hw]; nlinarith
  have c3 : (2 * w + π) / 2 = w := by omega
  have c5 : w % N = key / 64 := by
    rw [hw, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk']
  have c6 : w / N = pl % nc * 64 + l := by
    rw [hw, Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hk', add_zero]
  have c7 : nc * (pl / nc) + (pl % nc * 64 + l) / 64 = pl := by
    rw [show (pl % nc * 64 + l) / 64 = pl % nc by omega, Nat.div_add_mod]
  have c8 : (⟨(2 * w + π) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = π := Fin.ext (by
    show (2 * w + π) % 2 = π
    omega)
  have hz : key % 64 < 64 := Nat.mod_lt _ (by norm_num)
  unfold tableOf
  rw [if_pos ⟨hp, by omega⟩, wordNat_wordOf, Nat.testBit_mod_two_pow, Nat.testBit_ofBits_lt _ _ hz,
    c8, c3, c5, c6, c7]
  simp only [hz, decide_true, Bool.true_and]
  congr 1 <;> omega

theorem exists_c2 {n m1 : ℕ} (h6 : 6 ≤ n) (h1 : n ≤ m1) {g : Group}
    (hg : g.logMsg = m1 + 1) (f : ∀ π, ℕ → ℕ → F π) :
    ∃ c : Tab K, On g (range ((216 + 2 ^ (m1 - n) - 1) / 2 ^ (m1 - n))) c ∧ ∀ π, ∀ key < 2 ^ n, ∀ l < 2 ^ 6,
      fOf (AdjoinRoot.root _) (fInt β n m1 c π) key l = f π key l := by
  choose co hlt hco using fun π key l => exists_coords π (f π key l)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h6
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hN : 2 ^ (6 + a) / 64 = 2 ^ a := by
    rw [pow_add, show 2 ^ 6 = 64 from rfl, Nat.mul_div_cancel_left _ (by norm_num)]
  have hM : 2 ^ (6 + a + e + 1) = 2 * (2 ^ e * 64 * 2 ^ a) := by ring
  have he : 0 < 2 ^ e := by positivity
  refine ⟨tableOf β ((216 + 2 ^ e - 1) / 2 ^ e) (2 ^ e) (2 ^ a)
    fun π key l pl => (co π key l (pl / 24)).testBit (pl % 24), fun c k hck => if_neg ?_,
    fun π key hk l hl => ?_⟩
  · rw [hg, hM, mem_range, Nat.add_sub_cancel_left] at hck
    omega
  · refine (fOf_eq _ _ key l (co π key l) fun v hv' => ?_).trans (hco π key l).symm
    unfold fInt
    rw [← Nat.mod_eq_of_lt (hlt π key l v), ← sum_testBit]
    refine sum_congr rfl fun b hb => ?_
    have hb' := mem_range.1 hb
    have := tableOf_bit β (cols := (216 + 2 ^ e - 1) / 2 ^ e) (N := 2 ^ a) (by positivity) he
      (fun π key l pl => (co π key l (pl / 24)).testBit (pl % 24)) π (key := key) (l := l)
      (pl := 24 * v + b) (by rw [pow_add] at hk; exact hk) hl (by
        rw [Nat.lt_iff_add_one_le, ← Nat.add_div_right _ he]
        exact Nat.div_le_div_right (by omega))
    rw [show (24 * v + b) / 24 = v by omega, show (24 * v + b) % 24 = b by omega] at this
    refine if_congr ?_ rfl rfl
    unfold c2Bit
    simp only [hN, Nat.add_sub_cancel_left]
    rw [this]

theorem b_live_on [Fintype K] (p : FrontPins) (l : KInner) (lr0 m1 : ℕ)
    (g : Group) (δ : ℚ) (a : Tab K) (hok : p.Ok) (h6 : 6 ≤ p.n) (h1 : p.n ≤ m1)
    (hg : g.logMsg = m1 + 1) (h0 : 0 ≤ δ)
    (hδ : ∀ b ∈ [p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound], δ < pass b) (t : Items K) (eh : ∀ π, ℕ → F π)
    (h3 : ∀ π (B : ValsB (F π)), Check3 (valsA β p.n π t) B p.n l.s ↔ B.u = eExt p.n (eh π) B.y)
    (hc1 : ∀ π, Check1 (valsA β p.n π t) p.n l.s (onF π) (inv32 π) (slots β p.n lr0 a))
    (hb : ∀ π, batch (valsA β p.n π t) =
      bv p.n 6 (fold (valsA β p.n π t) (pairRow l π)) (eh π) (valsA β p.n π t).r) :
    ∃ c, On g (range ((216 + 2 ^ (m1 - p.n) - 1) / 2 ^ (m1 - p.n))) c ∧
      ¬ Doomed (ENNReal.ofReal δ) (fun t' => Checks β p.n lr0 m1 p.t l.s t' a c) (frontB β p l t) := by
  obtain ⟨hn, -, -, -, hgs⟩ := hok
  have gReg : p.gReg ≤ 56 := hgs _ (by simp)
  have gRound : p.gRound ≤ 56 := hgs _ (by simp)
  obtain ⟨c, hon, hc⟩ := exists_c2 β h6 h1 hg fun π => fold (valsA β p.n π t) (pairRow l π)
  refine ⟨c, hon, Complete.nd_ground (by omega) Set.univ h0
    (by rw [Complete.chance_univ, mul_one]; exact hδ _ (by simp)) fun d _ => ?_⟩
  refine Complete.nd_bind ?_ (rounds_live β (a := 2) (b := 2) gRound h0 (hδ _ (by simp))
    (d := fun _ => 2) (fun π => deg_Psi p.n 6 p.t (fold (valsA β p.n π t) (pairRow l π))
      (eh π) (valsA β p.n π t).r (chalF β π (point d.2))
      fun q => zAt π ((queryList p.t p.capLog d.1).getD q 0))
    (fun _ => stepR) (fun h hd => ?_) (p.n + 6))
  · intro o ho
    obtain ⟨fu, hfu⟩ := exists_Read β 2 2 fun π j => if j = 0 then
      fExt p.n 6 (fold (valsA β p.n π t) (pairRow l π)) (cut (p.n + 6) (xOf β π o))
      else eExt p.n (eh π) (cut (p.n + 6) (xOf β π o))
    refine Complete.nd_send fu fun hd => hd fun π => ?_
    have e0 := hfu π 0 (by split <;> norm_num)
    have e1 := hfu π 1 (by split <;> norm_num)
    rw [if_pos rfl] at e0
    rw [if_neg one_ne_zero] at e1
    have hr := ho π
    rw [cube_Psi, ← hb π] at hr
    simp only [valsA_packB]
    refine ⟨hc1 π, (check2_packB β l p.n p.t t d.2 _ o fu π hn _ _ _ e1 e0).2 hr, ?_, ?_⟩
    · rw [h3, packB_u, packB_y]
      exact e1
    · rw [check4_iff, packB_f, packB_y, fExt_congr (hc π)]
      exact e0
  · obtain ⟨m, hm⟩ := exists_Read β 2 2 fun π j => if j = 0 then (h π).coeff 0 else (h π).coeff 2
    refine ⟨m, fun π x => stepR_true (hd π) ?_ ?_ x⟩
    · exact (hm π 0 (by split <;> norm_num)).trans (if_pos rfl)
    · exact (hm π 1 (by split <;> norm_num)).trans (if_neg one_ne_zero)

theorem front_b_live [Fintype K] (p : FrontPins) (l : KInner) (lr0 m1 : ℕ)
    (g : Group) (δ : ℚ) (a : Tab K) (hok : p.Ok) (h6 : 6 ≤ p.n) (h1 : p.n ≤ m1)
    (hg : g.logMsg = m1 + 1) (hs : l.s ≤ 2 ^ p.n) (h0 : 0 ≤ δ)
    (hδ : ∀ b ∈ [p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound], δ < pass b) :
    ∀ t, Middle β l p.n lr0 t a → ∃ c, On g (range ((216 + 2 ^ (m1 - p.n) - 1) / 2 ^ (m1 - p.n))) c ∧
      ¬ Doomed (ENNReal.ofReal δ) (fun t' => Checks β p.n lr0 m1 p.t l.s t' a c) (frontB β p l t) :=
  fun t hmid => b_live_on β p l lr0 m1 g δ a hok h6 h1 hg h0 hδ t (fun π => indexW (valsA β p.n π t) p.n l.s)
    (fun _ B => check3_iff _ B hs) (fun π => (hmid π).1) fun π => (hmid π).2.trans (batch_eq _ hs _)

end Aggregate.Iop.Inner.Any.Fr
