import Sylvanite.Proof.Math.Nizk.Restart
import Sylvanite.Proof.Math.Nizk.Inst
import Sylvanite.Spec.Math.Nizk.TailAZk
import Sylvanite.Proof.Math.Nizk.Cube
import Sylvanite.Spec.Math.Nizk.TailBZk
import Sylvanite.Proof.Math.Sampler.Reduce
/-! The restart bound for the two tails, and for challenges read from streams. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Nizk
open Privacy Sampler

section Tails
variable {St X D : Type} [Inhabited D] [Inhabited X] [Fintype D] [Fintype X] {g : ℕ}
  {φΓ φγ δr φp : ℝ≥0∞}

theorem Pr_isSome_false {C : Type} (f : X → Option C) :
    Pr (U X) (fun x => (f x).isSome = false) = Pr (U X) fun x => f x = none :=
  Pr_congr _ fun x => by cases f x <;> simp

/-- The prover of tail A restarts when `z` fails its test, and otherwise almost never. -/
theorem TailA.restart_le {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K] {m k l η e nz : ℕ} (T : TailA F K St X m k l η e nz)
    [DecidableEq (Q St (TailA.Msg F K (k + l) η nz) (Leaf F (TailA.Row m e) η) D)]
    (wf : T.Wf g) (hΓ : Pr (U X) (fun x => T.decΓ x = none) ≤ φΓ)
    (hγ : Pr (U X) (fun x => T.decγ x = none) ≤ φγ) (hr : Pr (U X) (fun x => T.decr x = none) ≤ δr)
    (hp : Pr (U X) (fun x => T.grind x = true ∧ T.pos x = none)
      ≤ φp * Pr (U X) fun x => T.grind x = true)
    (st : St) (W : Fin m → Fin k → F) {T₀ : ℕ} (L₀ : Log _ (Ans St _ _ D X)) (hL : L₀.length ≤ T₀) :
    Pr ((Comp.coin (U (TailA.Coins F K m k l η)) >>= T.iop.prove romOracle st W).run
        (ro (unif (Ans St _ _ D X))) L₀) (fun o => o.1 = none)
      ≤ Pr (U X) (fun x => T.front.zok st (T.front.proj st x W) = false)
        + (φΓ + φγ + T.μ * (δr + 2 / Fintype.card K))
        + (Pr (U X) (fun x => T.grind x = false) ^ T.maxNonce + φp)
        + (T₀ + 1 : ℕ) * (((Fintype.card F : ℝ≥0∞) ^ η)⁻¹ + (Fintype.card D : ℝ≥0∞)⁻¹) := by
  have : Inhabited (TailA.Msg F K (k + l) η nz) := ⟨.z 0⟩
  have : Inhabited F := ⟨0⟩
  let φ : ℕ → ℝ≥0∞
    | 0 => φΓ
    | 1 => Pr (U X) fun x => T.front.zok st (T.front.proj st x W) = false
    | 2 => φγ
    | _ => δr + 2 / Fintype.card K
  refine ((TailA.hvzk wf hr).restart_le st W (φ := φ) (fun c xs _ => ?_) hp L₀ hL).trans ?_
  · match xs with
    | [] => exact (Pr_isSome_false _).trans_le hΓ
    | [_] => exact le_rfl
    | [_, _] => exact (Pr_isSome_false _).trans_le hγ
    | a :: b :: d :: ys =>
      refine (Pr_mono' _ (F := fun x => T.decr x = none ∨ ∃ c, T.decr x = some c ∧ (c = 0 ∨ c = 1))
        fun x hx => ?_).trans ((Pr_or _ _ _).trans (add_le_add hr
          ((wf.ur.pr_le _).trans ((Pr_or _ _ _).trans ?_))))
      · simp only [TailA.iop, TailA.ok, List.getLastD_concat] at hx
        rw [if_neg (by simp), if_neg (by simp), if_neg (by simp)] at hx
        cases h : T.decr x with
        | none => exact .inl rfl
        | some c => exact .inr ⟨c, rfl, by rw [h] at hx; simp at hx; tauto⟩
      · rw [Pr_U_eq, Pr_U_eq, ← two_mul, div_eq_mul_inv]
  · refine add_le_add (add_le_add (le_of_eq ?_) le_rfl) le_rfl
    change ∑ i ∈ Finset.range (T.μ + 3), φ i = _
    simp only [Finset.sum_range_succ', φ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-- The prover of tail B restarts when `z` fails its test, and otherwise almost never. -/
theorem TailB.restart_le {F Con Grp : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Con]
    [DecidableEq Con] [Fintype Grp] {m k l η nz ρ nb dq : ℕ}
    (T : TailB F St X Con Grp m k l η nz ρ nb dq)
    [DecidableEq (Q St (TailB.Msg F (k + l) η nz ρ dq) (Leaf F (TailB.Row m ρ nb) η) D)]
    (wf : T.Wf g) (hΓ : Pr (U X) (fun x => T.decΓ x = none) ≤ φΓ)
    (hβ : Pr (U X) (fun x => T.decβ x = none) ≤ φγ)
    (hp : Pr (U X) (fun x => T.grind x = true ∧ T.pos x = none)
      ≤ φp * Pr (U X) fun x => T.grind x = true)
    (st : St) (W : Fin m → Fin k → F) {T₀ : ℕ} (L₀ : Log _ (Ans St _ _ D X)) (hL : L₀.length ≤ T₀) :
    Pr ((Comp.coin (U (TailB.Coins F m k l η ρ nb)) >>= T.iop.prove romOracle st W).run
        (ro (unif (Ans St _ _ D X))) L₀) (fun o => o.1 = none)
      ≤ Pr (U X) (fun x => T.front.zok st (T.front.proj st x W) = false) + (φΓ + φγ)
        + (Pr (U X) (fun x => T.grind x = false) ^ T.maxNonce + φp)
        + (T₀ + 1 : ℕ) * (((Fintype.card F : ℝ≥0∞) ^ η)⁻¹ + (Fintype.card D : ℝ≥0∞)⁻¹) := by
  have : Inhabited (TailB.Msg F (k + l) η nz ρ dq) := ⟨.z 0⟩
  have : Inhabited F := ⟨0⟩
  let φ : ℕ → ℝ≥0∞
    | 0 => φΓ
    | 1 => Pr (U X) fun x => T.front.zok st (T.front.proj st x W) = false
    | _ => φγ
  refine ((TailB.hvzk wf).restart_le st W (φ := φ) (fun c xs hx => ?_) hp L₀ hL).trans ?_
  · match xs, hx with
    | [], _ => exact (Pr_isSome_false _).trans_le hΓ
    | [_], _ => exact le_rfl
    | [_, _], _ => exact (Pr_isSome_false _).trans_le hβ
    | _ :: _ :: _ :: _, hx => exact absurd (show _ < 3 from hx) (by simp)
  · refine add_le_add (add_le_add (le_of_eq ?_) le_rfl) le_rfl
    change ∑ i ∈ Finset.range 3, φ i = _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, φ]
    ring
end Tails

section Streams
variable {B g logN l : ℕ}

theorem Raw.grind_true (hg : g ≤ 64) (hB : 1 ≤ 17 * B) :
    Pr (U (Raw B)) (fun x => x.grind g = true) = ((2 : ℝ≥0∞) ^ g)⁻¹ := by
  have := Raw.pr_run (p := .word .pure) (.word _ 0 fun w => .pure _ _) hB 0 (low g · = 0)
  rw [show (Sampler.word .pure).dist = U Word from PMF.bind_pure _, Pr_grind hg] at this
  rw [← this]
  exact Pr_congr _ fun x => decide_eq_true_iff

theorem Raw.grind_false (hg : g ≤ 64) (hB : 1 ≤ 17 * B) :
    Pr (U (Raw B)) (fun x => x.grind g = false) = 1 - ((2 : ℝ≥0∞) ^ g)⁻¹ := by
  have := Pr_add_not (U (Raw B)) fun x => x.grind g = true
  rw [Raw.grind_true hg hB, add_comm] at this
  simp only [Bool.not_eq_true] at this
  exact ENNReal.eq_sub_of_add_eq (by simp) this

theorem Raw.pos_none (hg : g ≤ 64) (hN : logN ≤ 64) (hB : l * 256 + 1 ≤ 17 * B) :
    Pr (U (Raw B)) (fun x => x.grind g = true ∧ x.pos g logN l = none)
      ≤ l * ((l : ℝ≥0∞) / 2 ^ logN) ^ 256 * Pr (U (Raw B)) fun x => x.grind g = true := by
  classical
  let p : Sampler (Word × Option (List ℕ)) :=
    .word fun w => (positions logN l).bind fun o => .pure (w, o)
  obtain ⟨n, hn, hB'⟩ : ∃ n, Reads (positions logN l) n ∧ n + 0 + 1 ≤ 17 * B :=
    ⟨_, reads_positions logN l, by unfold cap; omega⟩
  have hp : Reads p (n + 0 + 1) := .word _ _ fun w => hn.bind (m := 0) fun _ => .pure _ _
  have e := Raw.pr_run (α := Word × Option (List ℕ)) hp hB' 0
    fun o : Word × Option (List ℕ) => low g o.1 = 0 ∧ o.2 = none
  rw [Raw.grind_true hg (by omega), ← Pr_grind hg]
  refine (Pr_mono' _ fun x hx => ?_).trans (e.trans_le ?_)
  · have h1 : low g (x.stream 0 0) = 0 := of_decide_eq_true hx.1
    have h2 := hx.2
    simp only [Raw.pos, queries, run, h1, if_true] at h2
    simp only [p, run, run_bind]
    exact ⟨h1, h2⟩
  · simp only [p, Sampler.dist, dist_map, Pr_bind, Pr_map]
    rw [Pr_eq_tsum (PMF.uniformOfFintype Word), ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun w => ?_
    split_ifs with h
    · rw [mul_comm]
      gcongr
      exact (Pr_mono' _ fun _ h => h.2).trans ((Pr_eq_apply _ _).trans_le (positions_none_le hN l))
    · rw [Pr_eq_zero _ fun _ h' => h h'.1, mul_zero, mul_zero]

variable {q : ℕ} [Fact q.Prime] {St D : Type} [Inhabited D] [Fintype D]

/-- The restart bound for the client proof's challenges. -/
theorem TailA.ofStreams_restart_le {K : Type} [Field K] [Algebra (ZMod q) K] [Fintype K]
    [DecidableEq K] {m k e nz bits μ η : ℕ} (basis : Module.Basis (Fin e) (ZMod q) K)
    (pt : ℕ → ZMod q) (front : Front (ZMod q) St (Raw B) m k nz)
    [DecidableEq (Q St (TailA.Msg (ZMod q) K (k + l) η nz) (Leaf (ZMod q) (TailA.Row m e) η) D)]
    (wf : (TailA.ofStreams B bits logN μ l η g basis pt front).Wf g)
    (hb : bits ≤ 64) (h2 : 2 ^ bits ≤ 2 * q) (hg : g ≤ 64) (hN : logN ≤ 64)
    (hBΓ : η * (m + e + e) * 256 ≤ 17 * B) (hBγ : e * nz * 256 ≤ 17 * B)
    (hBr : e * 256 ≤ 17 * B) (hBp : l * 256 + 1 ≤ 17 * B)
    (st : St) (W : Fin m → Fin k → ZMod q) {T₀ : ℕ} (L₀ : Log _ (Ans St _ _ D (Raw B)))
    (hL : L₀.length ≤ T₀) :
    Pr ((Comp.coin (U (TailA.Coins (ZMod q) K m k l η)) >>=
        (TailA.ofStreams B bits logN μ l η g basis pt front).iop.prove romOracle st W).run
        (ro (unif (Ans St _ _ D (Raw B)))) L₀) (fun o => o.1 = none)
      ≤ Pr (U (Raw B)) (fun x => front.zok st (front.proj st x W) = false)
        + ((η * (m + e + e) : ℕ) * (2 ^ 256)⁻¹ + (e * nz : ℕ) * (2 ^ 256)⁻¹
          + μ * (e * (2 ^ 256)⁻¹ + 2 / Fintype.card K))
        + ((1 - ((2 : ℝ≥0∞) ^ g)⁻¹) ^ 2 ^ 32 + l * ((l : ℝ≥0∞) / 2 ^ logN) ^ 256)
        + (T₀ + 1 : ℕ) * (((q : ℝ≥0∞) ^ η)⁻¹ + (Fintype.card D : ℝ≥0∞)⁻¹) := by
  have := TailA.restart_le (D := D) _ wf (Raw.mat_none hb h2 _ hBΓ)
    ((Pr_mono' _ fun _ hx => Option.map_eq_none_iff.1 hx).trans (Raw.mat_none hb h2 _ hBγ))
    (TailA.ofStreams_decr_none basis pt front hb h2 hBr) (Raw.pos_none hg hN hBp) st W L₀ hL
  rw [ZMod.card] at this
  rw [← Raw.grind_false hg (show 1 ≤ 17 * B by omega)]
  exact this

/-- The restart bound for the key proof's challenges. -/
theorem TailB.ofStreams_restart_le {Grp : Type} [Fintype Grp] {m k nz nc bits η ρ nb dq : ℕ}
    (pt : ℕ → ZMod q) (ω : Fin k → ZMod q) (front : Front (ZMod q) St (Raw B) m k nz)
    (quad : Quad (ZMod q) St (Fin nc) Grp m k)
    [DecidableEq (Q St (TailB.Msg (ZMod q) (k + l) η nz ρ dq)
      (Leaf (ZMod q) (TailB.Row m ρ nb) η) D)]
    (wf : (TailB.ofStreams B bits logN l η ρ nb dq g pt ω front quad).Wf g)
    (hb : bits ≤ 64) (h2 : 2 ^ bits ≤ 2 * q) (hg : g ≤ 64) (hN : logN ≤ 64)
    (hBΓ : η * (m + ρ * nb + ρ) * 256 ≤ 17 * B) (hBβ : ρ * (nz + nc) * 256 ≤ 17 * B)
    (hBp : l * 256 + 1 ≤ 17 * B)
    (st : St) (W : Fin m → Fin k → ZMod q) {T₀ : ℕ} (L₀ : Log _ (Ans St _ _ D (Raw B)))
    (hL : L₀.length ≤ T₀) :
    Pr ((Comp.coin (U (TailB.Coins (ZMod q) m k l η ρ nb)) >>=
        (TailB.ofStreams B bits logN l η ρ nb dq g pt ω front quad).iop.prove romOracle st W).run
        (ro (unif (Ans St _ _ D (Raw B)))) L₀) (fun o => o.1 = none)
      ≤ Pr (U (Raw B)) (fun x => front.zok st (front.proj st x W) = false)
        + ((η * (m + ρ * nb + ρ) : ℕ) * (2 ^ 256)⁻¹ + (ρ * (nz + nc) : ℕ) * (2 ^ 256)⁻¹)
        + ((1 - ((2 : ℝ≥0∞) ^ g)⁻¹) ^ 2 ^ 32 + l * ((l : ℝ≥0∞) / 2 ^ logN) ^ 256)
        + (T₀ + 1 : ℕ) * (((q : ℝ≥0∞) ^ η)⁻¹ + (Fintype.card D : ℝ≥0∞)⁻¹) := by
  have := TailB.restart_le (D := D) _ wf (Raw.mat_none hb h2 _ hBΓ) (Raw.mat_none hb h2 _ hBβ)
    (Raw.pos_none hg hN hBp) st W L₀ hL
  rw [ZMod.card] at this
  rw [← Raw.grind_false hg (show 1 ≤ 17 * B by omega)]
  exact this
end Streams

end Sylvanite.Nizk
