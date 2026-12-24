import Aggregate.Inner.Proof.RingCheckBase.B
open Aggregate.Iop.Inner.FrontProof

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.FrontProof

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

noncomputable def tableOf (A M N : ℕ) (b : Fin 2 → ℕ → ℕ → ℕ → Bool) : Tab K := fun col row =>
  if col < 14 * A ∧ row < 2 * M then
    wordOf β (Nat.ofBits fun z : Fin 64 => b ⟨row % 2, Nat.mod_lt _ two_pos⟩
      (64 * ((col % A * M + row / 2) % N) + z) ((col % A * M + row / 2) / N % 64)
      (16 * (col / A) + (col % A * M + row / 2) / N / 64))
  else 0

theorem tableOf_bit {A M N : ℕ} (hN : 0 < N) (hAM : A * M = 1024 * N)
    (b : Fin 2 → ℕ → ℕ → ℕ → Bool) (π : Fin 2) {key l pl : ℕ} (hk : key < 64 * N) (hl : l < 64)
    (hp : pl < 224) :
    (wordNat β (tableOf β A M N b (pl / 16 * A + ((pl % 16 * 64 + l) * N + key / 64) / M)
      (2 * (((pl % 16 * 64 + l) * N + key / 64) % M) + π))).testBit (key % 64) = b π key l pl := by
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => by rw [h] at hAM; omega
  have hA : 0 < A := Nat.pos_of_ne_zero fun h => by rw [h] at hAM; omega
  have hk' : key / 64 < N := by omega
  have hπ := π.2
  set w := (pl % 16 * 64 + l) * N + key / 64 with hw
  have hwlt : w < A * M := by
    have : (pl % 16 * 64 + l + 1) * N ≤ 1024 * N := Nat.mul_le_mul_right _ (by omega)
    rw [hAM, hw]; nlinarith
  have hq : w / M < A := (Nat.div_lt_iff_lt_mul hM).2 hwlt
  have hr : w % M < M := Nat.mod_lt _ hM
  have c1 : (pl / 16 * A + w / M) % A = w / M := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  have c2 : (pl / 16 * A + w / M) / A = pl / 16 := by
    rw [Nat.mul_comm, Nat.mul_add_div hA, Nat.div_eq_of_lt hq, add_zero]
  have c3 : (2 * (w % M) + π) / 2 = w % M := by omega
  have c4 : w / M * M + w % M = w := Nat.div_add_mod' w M
  have c5 : w % N = key / 64 := by
    rw [hw, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk']
  have c6 : w / N = pl % 16 * 64 + l := by
    rw [hw, Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hk', add_zero]
  have c7 : pl / 16 * A + w / M < 14 * A := by
    have : (pl / 16 + 1) * A ≤ 14 * A := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have c8 : (⟨(2 * (w % M) + π) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = π := Fin.ext (by
    show (2 * (w % M) + π) % 2 = π
    omega)
  have hz : key % 64 < 64 := Nat.mod_lt _ (by norm_num)
  unfold tableOf
  rw [if_pos ⟨c7, by omega⟩, wordNat_wordOf, Nat.testBit_mod_two_pow, Nat.testBit_ofBits_lt _ _ hz,
    c8, c1, c2, c3, c4, c5, c6]
  simp only [hz, decide_true, Bool.true_and]
  congr 1 <;> omega

theorem fOf_eq {G : Type} [CommRing G] (θ : G) (f : ℕ → ℕ → ℕ → ℕ) (key l : ℕ) (c : ℕ → ℕ)
    (h : ∀ v < 9, f v key l = c v) : fOf θ f key l = ∑ t ∈ range 9, (c t : G) * θ ^ t :=
  sum_congr rfl fun v hv => by rw [h v (mem_range.1 hv), mul_comm]

theorem exists_c2 {n m1 : ℕ} (h6 : 6 ≤ n) (h1 : n ≤ m1) (h2 : m1 ≤ n + 4) {g : Group}
    (hg : g.logMsg = m1 + 1) (f : ∀ π, ℕ → ℕ → F π) :
    ∃ c : Tab K, On g (range (14 * 2 ^ (n + 4 - m1))) c ∧ ∀ π, ∀ key < 2 ^ n, ∀ l < 2 ^ 6,
      fOf (AdjoinRoot.root _) (fInt β n m1 c π) key l = f π key l := by
  choose co hlt hco using fun π key l => exists_coords π (f π key l)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h6
  have hN : 2 ^ (6 + a) / 64 = 2 ^ a := by
    rw [pow_add, show 2 ^ 6 = 64 from rfl, Nat.mul_div_cancel_left _ (by norm_num)]
  have hAM : 2 ^ (6 + a + 4 - m1) * 2 ^ m1 = 1024 * 2 ^ a := by
    rw [← pow_add, show 6 + a + 4 - m1 + m1 = 10 + a by omega, pow_add]; norm_num
  refine ⟨tableOf β (2 ^ (6 + a + 4 - m1)) (2 ^ m1) (2 ^ a)
    fun π key l pl => (co π key l (pl / 24)).testBit (pl % 24), fun c k hck => if_neg ?_,
    fun π key hk l hl => ?_⟩
  · rw [hg, pow_succ, mem_range] at hck
    omega
  · refine (fOf_eq _ _ key l (co π key l) fun v hv' => ?_).trans (hco π key l).symm
    unfold fInt
    rw [← Nat.mod_eq_of_lt (hlt π key l v), ← sum_testBit]
    refine sum_congr rfl fun b hb => ?_
    have hb' := mem_range.1 hb
    have := tableOf_bit β (by positivity) hAM
      (fun π key l pl => (co π key l (pl / 24)).testBit (pl % 24)) π (key := key) (l := l)
      (pl := 24 * v + b) (by rw [pow_add] at hk; exact hk) hl (by omega)
    rw [show (24 * v + b) / 24 = v by omega, show (24 * v + b) % 24 = b by omega] at this
    refine if_congr ?_ rfl rfl
    unfold c2Bit
    simp only [hN]
    rw [this]

theorem fExt_congr {G : Type} [CommRing G] {n m : ℕ} {f g : ℕ → ℕ → G}
    (h : ∀ key < 2 ^ n, ∀ l < 2 ^ m, f key l = g key l) (y : ℕ → G) : fExt n m f y = fExt n m g y :=
  sum_congr rfl fun l hl => congrArg _ (sum_congr rfl fun key hk => by
    rw [h key (mem_range.1 hk) l (mem_range.1 hl)])

end Aggregate.Iop.Inner.FrontProof

namespace Aggregate.Iop.Inner
open Aggregate.Iop.Inner.FrontProof

theorem front_b_live {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (p : FrontPins) (l : Decode.InnerStmt) (lr0 m1 s : ℕ)
    (g : Group) (δ : ℚ) (a : Tab K) (hok : p.Ok) (h6 : 6 ≤ p.n) (h1 : p.n ≤ m1)
    (h2 : m1 ≤ p.n + 4) (hg : g.logMsg = m1 + 1) (h0 : 0 ≤ δ)
    (hδ : ∀ b ∈ [p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound], δ < pass b) :
    ∀ t, Middle β l p.n lr0 s t a → ∃ c, On g (range (14 * 2 ^ (p.n + 4 - m1))) c ∧
      ¬ Doomed (ENNReal.ofReal δ) (fun t' => Checks β l p.n lr0 m1 p.t s t' a c) (frontB β p l t) := by
  intro t hmid
  obtain ⟨hn, -, -, -, hgs⟩ := hok
  have gReg : p.gReg ≤ 56 := hgs _ (by simp)
  have gRound : p.gRound ≤ 56 := hgs _ (by simp)
  obtain ⟨c, hon, hc⟩ := exists_c2 β h6 h1 h2 hg fun π => FrontProof.fold (valsA β p.n π t) (keyRow l π)
  refine ⟨c, hon, Complete.nd_ground (by omega) Set.univ h0
    (by rw [Complete.chance_univ, mul_one]; exact hδ _ (by simp)) fun d _ => ?_⟩
  refine Complete.nd_bind ?_ (rounds_live β (a := 2) (b := 2) gRound h0 (hδ _ (by simp))
    (d := fun _ => 2) (fun π => deg_Psi p.n 6 p.t (FrontProof.fold (valsA β p.n π t) (keyRow l π))
      ((valsA β p.n π t).ehat p.n l) (valsA β p.n π t).r (chalF β π (point d.2))
      fun q => zAt π ((queryList p.t p.capLog d.1).getD q 0))
    (fun _ => stepR) (fun h hd => ?_) (p.n + 6))
  · intro o ho
    obtain ⟨fu, hfu⟩ := exists_Read β 2 2 fun π j => if j = 0 then
      fExt p.n 6 (FrontProof.fold (valsA β p.n π t) (keyRow l π)) (cut (p.n + 6) (xOf β π o))
      else eExt p.n ((valsA β p.n π t).ehat p.n l) (cut (p.n + 6) (xOf β π o))
    refine Complete.nd_send fu fun hd => hd fun π => ?_
    have e0 := hfu π 0 (by split <;> norm_num)
    have e1 := hfu π 1 (by split <;> norm_num)
    rw [if_pos rfl] at e0
    rw [if_neg one_ne_zero] at e1
    have hb := (hmid π).2
    rw [batch_eq] at hb
    have hr := ho π
    rw [cube_Psi, ← hb] at hr
    simp only [valsA_packB]
    refine ⟨(hmid π).1, (check2_packB β l p.n p.t t d.2 _ o fu π hn _ _ _ e1 e0).2 hr, ?_, ?_⟩
    · unfold ValsB.Check3
      rw [packB_u, packB_y]
      exact e1
    · rw [check4_iff, packB_f, packB_y, fExt_congr (hc π)]
      exact e0
  · obtain ⟨m, hm⟩ := exists_Read β 2 2 fun π j => if j = 0 then (h π).coeff 0 else (h π).coeff 2
    refine ⟨m, fun π x => stepR_true (hd π) ?_ ?_ x⟩
    · exact (hm π 0 (by split <;> norm_num)).trans (if_pos rfl)
    · exact (hm π 1 (by split <;> norm_num)).trans (if_neg one_ne_zero)

end Aggregate.Iop.Inner
