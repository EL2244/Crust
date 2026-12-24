import ClassicalCalls.CallsCore
import ClassicalCalls.SecondModels
import Extraction.Numbers
/-! Theorem 14. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
variable [Fintype W] [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)]
theorem extraction_calls (Λ : Second S.π) {κ : ℕ} {Non M : Type} [Fintype Non] [Nonempty Non] [Fintype M] (nn' : Non → Dig)
    {μ : Mem M (Finset W) Pt Cu} {j N' k0 n t n' T' p : ℕ} {tq η : ℝ} {v}
    (run : CallRun S.π S.cl S.out ∅ (S.ok (κ := κ) nn') M μ j tq N' t n' T' v)
    (J : M → Finset Pt) (T : M → Finset Cu) (claims : M × (Pt → Option Y) × (Cu → Option Y) → List (Kid St Cl W Blk Co))
    (wt : ∀ m, S.π.weight S.cl (S.out (μ.log m)) (J m) (T m) ≤ k0) (hp : ∀ m, #(J m) + #(T m) ≤ p) (hn : j + k0 ≤ n)
    (room : n + S.Z.O.u ≤ S.π.n0) (room0 : n + k0 ≤ S.π.n0) (h0 : T' + p ≤ Λ.T0)
    (hB : S.Z.O.u' ≤ S.Z.Lc.B') (hη : S.Z.Eta η) (hδ0 : 0 ≤ S.Z.O.δ) (hδ : S.Z.O.δ ≤ η) (hN : ∀ d, P (fun v => nn' v = d) ≤ η)
    (small : (n + (S.π.iota * S.Z.O.u + 1) : ℕ) * η ≤ 1 / 1000) :
    S.risk μ.log J T claims n v ≤
      bound S.π.iota S.Z.O.u S.Z.O.u' n N' k0 (tq + √(t * n') / 2 + √(T' + p : ℕ) / 2 + √n) S.Z.O.ε η := by
  have η0 := hδ0.trans hδ
  have c := core_calls (S.ana n hB hη hδ0 hδ) Λ (ok := S.ok (κ := κ) nn') (fun l q k ⟨a, e, h⟩ => e ▸ ask_ok nn' a l n hB hη hδ0 hδ hN h) run
    (S.call J T) (J := J) (S := T) (J' := fun m => J m.1) (S' := fun m => T m.1)
    (μ' := ⟨fun m => μ.log m.1, fun m => μ.Q m.1 ∪ J m.1, fun m => μ.S m.1 ∪ T m.1⟩) (S.call_reads J T)
    (S.call_iso J T) (fun f m' m h => by rw [S.call_ne h]; exact ⟨rfl, rfl, rfl⟩) wt hp hn room room0 h0
    (fun m f => S.tbl f (J m.1) (T m.1) = m.2)
    (fun f m' m h => by rw [S.call_ne h]) (fun m f g a b h => (S.tbl_add f a b).trans h) (S.record μ.log J T claims n hB hη hδ0 hδ)
    S.eps0 η0 (by positivity) (le_mul_of_one_le_left η0 (by exact_mod_cast (by omega))) small
  refine le_trans (cut_mono fun x _ a => ?_) c
  refine a.imp (fun ⟨k, m, ac, nd⟩ e => nd ?_) fun a => a.trans_le (S.entries_le _)
  exact dag rfl (fun _ => star_none (Option.map_eq_none_iff.1 e)) k (List.mem_filter.2 ⟨m, by simpa using ac⟩)
end Sys
open CurveInstance
lemma curve_calls {K : Type} [Field K] [Fintype K] (A : Par K) (hK : Fintype.card K = 2 ^ 128) {M : Type} [Fintype M]
    {κ j N k0 t n' T' p : ℕ} {tq μ v}
    (run : CallRun (proto K) (curveSys A).cl (curveSys A).out ∅ ((curveSys A).ok (κ := κ) id) M μ j tq N t n' T' v) (J T claims)
    (last : ∀ m, (proto K).weight (curveSys A).cl ((curveSys A).out (μ.log m)) (J m) (T m) ≤ k0 ∧ #(J m) + #(T m) ≤ p)
    (hn : j + k0 ≤ 2 ^ 60) (hT : T' + p ≤ 2 ^ 60) (ht : tq + √(t * n') / 2 ≤ 2 ^ 40) (hN : N ≤ 2 ^ 30) :
    (curveSys A).risk μ.log J T claims (2 ^ 60) v ≤ 1 / 2 ^ 20 := by
  have u : (curveSys A).Z.O.u = 2723842 := by show 2 * (2048 * (g A).e + 1) = _; rw [ge]
  have u' : (curveSys A).Z.O.u' = 2723842 := u
  have e : (curveSys A).Z.O.ε ≤ 5447680 / 2 ^ 128 := by
    show max (0:ℝ) (max (((2:ℕ):ℝ) * (((8 - 1 : ℕ):ℝ) * (1 / Fintype.card K)))
      (((2:ℕ):ℝ) * ((2:ℕ):ℝ) * (((2048 * (g A).e : ℕ):ℝ) * (1 / Fintype.card K)))) ≤ _
    rw [ge, hK]; norm_num
  have d : (curveSys A).Z.O.δ = 1 / (2 ^ 128) ^ 8 := by
    show 1 / (Fintype.card K : ℝ) ^ Fintype.card (Fin 8) = _
    rw [hK, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have i : (curveSys A).π.iota = 2 := rfl
  have z : (curveSys A).π.n0 = 2 ^ 125 := rfl
  have := (curveSys A).extraction_calls (secondTot K (Fin 1312) (Fin 8) (δ := 127) (δ'' := 85) (by simp) (by norm_num)) (η := 1 / 2 ^ 256) id run
    J T claims (fun m => (last m).1) (fun m => (last m).2) hn (by rw [u, z]; norm_num) (by rw [z]; omega)
    (hT.trans (by show _ ≤ 2 ^ (85 + 1) - 2; norm_num))
    (by rw [u']; show _ ≤ 2 ^ (23 + 1) - 2; norm_num) (fun d r => by rw [← cardDig hK]; exact eta d r) (by rw [d]; positivity)
    (by rw [d]; norm_num) (fun d => by rw [← cardDig hK]; exact nonce d) (by rw [u, i]; norm_num)
  rw [u, u', i] at this
  have t0 := run.nonneg
  have a : √((T' + p : ℕ) : ℝ) ≤ 2 ^ 30 := rt (by positivity) (le_trans (Nat.cast_le.2 hT) (by norm_num))
  have b : √((2 ^ 60 : ℕ) : ℝ) ≤ 2 ^ 30 := rt (by positivity) (by norm_num)
  have k : k0 ≤ 2 ^ 60 := le_trans (Nat.le_add_left _ _) hn
  have c : tq + √(t * n') / 2 + √((T' + p : ℕ) : ℝ) / 2 + √((2 ^ 60 : ℕ) : ℝ) ≤ 2 ^ 40 + 2 ^ 31 :=
    (add_le_add (add_le_add ht (div_le_div_of_nonneg_right a zero_le_two)) b).trans (by norm_num)
  have f : bound 2 2723842 2723842 (2 ^ 60) (2 ^ 30) (2 ^ 60) (2 ^ 40 + 2 ^ 31) (5447680 / 2 ^ 128) (1 / 2 ^ 256) ≤ 1 / 2 ^ 20 :=
    (bound_le (a := 1 / 2 ^ 98) (b := 1 / 2 ^ 52) (c := 1 / 2 ^ 38) (d := 1 / 2 ^ 67) (e := 1 / 2 ^ 86) (s := 1 / 2000) (by positivity)
    (by positivity) (rt (by positivity) (by norm_num)) (rt (by positivity) (by norm_num)) (rt (by positivity) (by norm_num))
    (rt (by positivity) (by norm_num)) (rt (by positivity) (by norm_num)) (by norm_num)).trans (by norm_num)
  exact this.trans ((bound_mono (ι := 2) (u := 2723842) (u' := 2723842) (n := 2 ^ 60) (η := 1 / 2 ^ 256) (by positivity)
    (add_nonneg (add_nonneg (add_nonneg t0 (by positivity)) (div_nonneg (Real.sqrt_nonneg _) zero_le_two)) (Real.sqrt_nonneg _))
    le_rfl le_rfl hN k c e).trans f)
end QueryPcd
