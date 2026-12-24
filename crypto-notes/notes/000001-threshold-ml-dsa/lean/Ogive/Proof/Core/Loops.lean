import Ogive.Proof.Core.LoopsBase
import Ogive.Proof.Join
/-! # The ideal attempts against the simulator's loop, along a run -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop
open scoped ENNReal
open Rime.Constants (Good ec)
variable {ρ : Row} {M : Model ρ}
namespace Looping
abbrev Entry (M : Model ρ) := M.Kind × M.Known × Sim.Stage M
/-- f on an attempt that is not complete, and 0 on the others. -/
def waiting {N : Type} [Zero N] (f : M.Kind → M.Known → N) : Entry M → N | (k, x, .tossed) => f k x | _ => 0
/-- The number of attempts that may still complete, and the error that they hold. -/
def left (σ : Sim.State M) : ℕ := (σ.attempts.map (waiting fun _ _ => 1)).sum + (M.cap - σ.attempts.length)
def held (e : M.Rest → M.Kind → M.Known → ℝ≥0∞) (D : ℝ≥0∞) (σ : Sim.State M) : ℝ≥0∞ :=
  (σ.attempts.map (waiting (σ.key.elim 0 fun k => e k.1))).sum + (M.cap - σ.attempts.length : ℕ) * D
def Inv (Even : Table → Prop) (w : Start) (σ : Sim.State M) : Prop := (σ.key = none → σ.attempts = []) ∧
  ∀ r star, σ.key = some (r, star) → star = image w.a.2 w.s ∧ Good w.a.2 ∧ Even w.g ∧ M.check r w.s
variable {Even : Table → Prop} {w : Start} {e : M.Rest → M.Kind → M.Known → ℝ≥0∞} {D c : ℝ≥0∞} {σ : Sim.State M} {j : ℕ} {a b : Entry M}

theorem inv_set (h : Inv Even w σ) {τ : Sim.State M} (k : τ.key = σ.key) (t : τ.attempts = σ.attempts.set j b) : Inv Even w τ :=
  ⟨fun n => by rw [t, h.1 (k ▸ n)]; rfl, fun r star e => h.2 r star (k ▸ e)⟩
theorem left_set (h : σ.attempts[j]? = some a) {τ : Sim.State M} (t : τ.attempts = σ.attempts.set j b)
    (z : waiting (fun _ _ => 1) b = 0) : left τ + waiting (fun _ _ => 1) a = left σ := by
  have := sum_set (waiting fun _ _ => (1 : ℕ)) h b
  rw [left, left, t, List.length_set]; omega
theorem held_set (h : σ.attempts[j]? = some a) {τ : Sim.State M} (k : τ.key = σ.key) (t : τ.attempts = σ.attempts.set j b)
    (z : waiting (σ.key.elim 0 fun k => e k.1) b = 0) : held e D τ + waiting (σ.key.elim 0 fun k => e k.1) a = held e D σ := by
  have := sum_set (waiting (σ.key.elim 0 fun k => e k.1)) h b
  rw [held, held, t, k, List.length_set, add_right_comm, this, z, add_zero]
variable (G : Bytes → Out) (c1 : 1 ≤ c)
  (one : ∀ r k x off (F : Plan M → ℝ≥0∞), Good w.a.2 → Even w.g → M.check r w.s → (∀ p, F p ≤ 1) →
    mean (idealPlan w.a.2 w.g r (image w.a.2 w.s) k x off) F ≤
      c * (mean (fixed G (Sim.plan w.a.2 (base w.g) r (image w.a.2 w.s) k x off)) (·.elim 0 F) + e r k x))
  (few : ∀ r k, Good w.a.2 → Even w.g → M.check r w.s → mean M.known (e r k) ≤ D)
include c1 one few in
theorem step (q : Call M) (σ : Sim.State M) (hσ : Inv Even w σ) (fair : Fair Even w σ.key.isSome q) (F F' : q.Reply × Sim.State M → ℝ≥0∞)
    (le : ∀ y, F' y ≤ 1) (ih : ∀ y, Inv Even w y.2 → F y ≤ c ^ left y.2 * (F' y + held e D y.2)) :
    mean (fixed G (Sim.answerBy w.a.2 (base w.g) (fun _ => image w.a.2 w.s)
      (fun r k x off => some <$> sample (idealPlan w.a.2 w.g r (image w.a.2 w.s) k x off)) q σ)) F ≤
    c ^ left σ * (mean (fixed G (Sim.answer w.a.2 (base w.g) (fun _ => image w.a.2 w.s) q σ)) F' + held e D σ) := by
  have still (y : q.Reply) : mean (PMF.pure (y, σ)) F ≤ c ^ left σ * (mean (PMF.pure (y, σ)) F' + held e D σ) := by
    rw [mean_pure, mean_pure]; exact ih _ hσ
  cases q with
  | hash y =>
    simp only [Sim.answerBy, Sim.answer, fixed_map, mean_map]
    exact same_le (K := fun _ => c ^ left σ) (Ψ := fun _ => held e D σ) (fun o _ => ⟨ih _ hσ, le_rfl⟩) (mean_const ..).le
  | deal r =>
    simp only [Sim.answerBy, Sim.answer, fixed_pure]
    split_ifs with k
    · exact still none
    · have n : σ.key = none := by simpa using k
      have ok := fair.resolve_left k
      rw [mean_pure, mean_pure]
      refine (ih _ ⟨fun h => (Option.some_ne_none _ h).elim, fun r star h => by cases h; exact ⟨rfl, ok⟩⟩).trans_eq ?_
      simp only [left, held, hσ.1 n, List.map_nil]
  | toss k =>
    simp only [Sim.answerBy, Sim.answer]
    split_ifs with h
    · obtain ⟨⟨r, star⟩, hk⟩ := Option.isSome_iff_exists.1 h.1
      obtain ⟨-, gd, ev, ck⟩ := hσ.2 r star hk
      obtain ⟨n, hn⟩ : ∃ n, M.cap - σ.attempts.length = n + 1 := ⟨M.cap - σ.attempts.length - 1, by omega⟩
      have hn' : M.cap - (σ.attempts.length + 1) = n := by omega
      simp only [fixed_map, fixed_sample, mean_map]
      refine same_le (K := fun _ => c ^ left σ) (Ψ := fun x => held e D { σ with attempts := σ.attempts ++ [(k, x, .tossed)] }) (fun x _ => ⟨?_, le_rfl⟩) ?_
      · refine (ih _ ⟨fun z => by simp [hk] at z, hσ.2⟩).trans_eq ?_
        congr 2
        simp only [left, List.map_append, List.sum_append, List.length_append, List.map_singleton, List.sum_singleton, waiting,
          List.length_singleton, hn, hn']
        omega
      · simp only [held, hk, List.map_append, List.sum_append, List.length_append, List.map_singleton, List.sum_singleton, waiting,
          List.length_singleton, hn, hn', Option.elim, mean_add, mean_const]
        push_cast
        rw [add_mul, one_mul, add_assoc, add_comm (_ * D)]
        gcongr
        exact few r k gd ev ck
    · exact still none
  | complete j off =>
    simp only [Sim.answerBy, Sim.answer]
    rcases hk : σ.key with _ | ⟨r, star⟩
    · exact still none
    rcases ha : σ.attempts[j]? with _ | ⟨k, x, _ | _ | _⟩
    · exact still none
    rotate_left
    · exact still none
    · exact still none
    obtain ⟨rfl, gd, ev, ck⟩ := hσ.2 r star hk
    let τ (p : Plan M) : Sim.State M := { σ with attempts := σ.attempts.set j (k, x, .planned p) }
    have l (p : Plan M) : left (τ p) + 1 = left σ := left_set (τ := τ p) ha rfl rfl
    have u (p : Plan M) : held e D (τ p) + e r k x = held e D σ := by
      have := held_set (e := e) (D := D) (τ := τ p) ha rfl rfl rfl
      rwa [hk] at this
    obtain ⟨n, hn⟩ : ∃ n, left σ = n + 1 := ⟨left σ - 1, by
      have : 1 ≤ left σ := by have := left_set (τ := { σ with attempts := σ.attempts.set j (k, x, .placed none) }) ha rfl rfl; simp only [waiting] at this; omega
      omega⟩
    obtain ⟨ψ, hψ, hψ'⟩ : ∃ ψ, ψ + e r k x = held e D σ ∧ ∀ p, held e D (τ p) = ψ := by
      have := held_set (e := e) (D := D) (τ := { σ with attempts := σ.attempts.set j (k, x, .placed none) }) ha rfl rfl rfl
      rw [hk] at this
      refine ⟨_, this, fun p => ?_⟩
      have i : j < σ.attempts.length := (List.getElem?_eq_some_iff.1 ha).1
      have := held_set (e := e) (D := D) (σ := τ p) (a := (k, x, .planned p)) (b := (k, x, .placed none)) (j := j)
        (τ := { σ with attempts := σ.attempts.set j (k, x, .placed none) }) (by simp [τ, i]) rfl (by simp [τ]) rfl
      simpa [waiting, hk] using this.symm
    simp only [fixed_map, fixed_sample, mean_map, Option.elim]
    calc _ ≤ c ^ n * (mean (idealPlan w.a.2 w.g r (image w.a.2 w.s) k x off) (fun p => F' (some p.v, τ p)) + ψ) :=
          same_le (K := fun _ => c ^ n) (Ψ := fun _ => ψ) (fun p _ => ⟨by
            have := ih (some p.v, τ p) (inv_set hσ rfl rfl)
            rw [hψ', show left (τ p) = n by have := l p; omega] at this
            simpa only [τ, hk] using this, le_rfl⟩) (mean_const ..).le
      _ ≤ c ^ n * (c * (mean (fixed G (Sim.plan w.a.2 (base w.g) r (image w.a.2 w.s) k x off))
            (·.elim 0 fun p => F' (some p.v, τ p)) + e r k x) + c * ψ) := by
          gcongr
          · exact one r k x off _ gd ev ck fun _ => le _
          · exact le_mul_of_one_le_left' c1
      _ ≤ _ := by
          rw [← mul_add, ← mul_assoc, ← pow_succ, ← hn, add_assoc, add_comm (e r k x), hψ]
          gcongr
          refine mean_mono _ fun o _ => ?_
          cases o with
          | none => exact zero_le
          | some p => simp only [τ, hk, Option.elim, le_refl]
  | place j mu =>
    simp only [Sim.answerBy, Sim.answer, fixed_pure]
    rcases ha : σ.attempts[j]? with _ | ⟨k, x, _ | p | _⟩
    · exact still none
    · exact still none
    swap
    · exact still none
    dsimp only
    split_ifs
    · rw [mean_pure, mean_pure]
      refine (ih _ (inv_set hσ rfl rfl)).trans_eq ?_
      congr 2
      · exact left_set ha rfl rfl
      · exact (add_zero _).symm.trans (held_set ha rfl rfl rfl)
    · exact still none
  | release j =>
    simp only [Sim.answerBy, Sim.answer, fixed_pure]
    exact still _
end Looping
open Looping in
theorem loops_of (h : LoopOne) : Loops := by
  intro grid ρ M Λ Even χ α εc G₀ δ B snd
  have e1 := one_le_ec
  have δ0 := snd.signs.2.2.2
  set f : ℝ := if ρ.L = 0 then 0 else (M.trials / 2 ^ 700 : ℝ) with hf
  have f0 : 0 ≤ f := by rw [hf]; split_ifs <;> positivity
  rw [mul_add]
  refine onTable_le_fixed _ _ _ _ _ _ _ B (by positivity) (by positivity) fun G => ?_
  have c1 : 1 ≤ ENNReal.ofReal (ec ^ 2) := ENNReal.one_le_ofReal.2 (one_le_pow₀ e1)
  have each (w : Start) : fixed G (run Even true (·.key.isSome) (fun w => Sim.answerBy w.a.2 (base w.g) (fun _ => image w.a.2 w.s)
        fun r k x off => some <$> sample (idealPlan w.a.2 w.g r (image w.a.2 w.s) k x off)) (fun w => Sim.last (base w.g) w.a) w (B w.a) Sim.start) true ≤
      ENNReal.ofReal (ec ^ 2) ^ M.cap * (fixed G (run (fun _ => True) false (·.key.isSome) (fun w => Sim.answer w.a.2 (base w.g) fun _ => image w.a.2 w.s)
        (fun w => Sim.last (base w.g) w.a) w (B w.a) Sim.start) true + M.cap * (.ofReal δ + .ofReal f)) := by
    have pick (r : M.Rest) (k : M.Kind) : ∃ r₀ : M.Known → ℝ, Good w.a.2 → Even w.g → M.check r w.s → (∀ x, 0 ≤ r₀ x ∧ r₀ x ≤ 1) ∧
        (∀ x off u, passes w.a.2 w.g r (image w.a.2 w.s) k x off u ≠ 0 → .ofReal (r₀ x) ≤ passes w.a.2 w.g r (image w.a.2 w.s) k x off u) ∧
        mean M.known (fun x => .ofReal ((1 - r₀ x / (8 * ec)) ^ M.trials)) ≤ .ofReal δ := by
      by_cases ok : Good w.a.2 ∧ Even w.g ∧ M.check r w.s
      · exact (snd.ends _ _ r _ k ok.1 ok.2.1 ok.2.2).imp fun _ y _ _ _ => y
      · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ ok⟩
    choose r₀ hr using pick
    let e (r : M.Rest) (k : M.Kind) (x : M.Known) : ℝ≥0∞ := .ofReal ((1 - r₀ r k x / (8 * ec)) ^ M.trials) + .ofReal f
    refine (run_le G (Even := Even) (Even' := fun _ => True) (dealt := (·.key.isSome)) (host := fun w => Sim.answerBy w.a.2 (base w.g) (fun _ => image w.a.2 w.s)
        fun r k x off => some <$> sample (idealPlan w.a.2 w.g r (image w.a.2 w.s) k x off))
      (host' := fun w => Sim.answer w.a.2 (base w.g) fun _ => image w.a.2 w.s) w (Inv Even w) (fun σ => ENNReal.ofReal (ec ^ 2) ^ left σ) (held e (.ofReal δ + .ofReal f)) (fun _ => one_le_pow₀ c1)
      (fun q σ hσ fair F F' le ih => step (e := e) G c1 (fun r k x off F gd ev ck le => ?_) (fun r k gd ev ck => ?_) q σ hσ fair F F' le ih)
      (B w.a) Sim.start ⟨fun _ => rfl, fun _ _ z => (Option.some_ne_none _ z.symm).elim⟩).trans_eq ?_
    · obtain ⟨a, b, -⟩ := hr r k gd ev ck
      exact (h grid ρ M _ _ G r _ k x off (r₀ r k x) F snd.row.1 snd.row.2 gd (snd.lead k) (snd.rate _ r k x) (a x).1 (a x).2 (b x off) le).trans_eq
        (by rw [add_assoc])
    · rw [mean_add_const]; exact add_le_add_left (hr r k gd ev ck).2.2 _
    · simp [left, held, Sim.start]
  refine (mean_mono _ fun w _ => each w).trans_eq ?_
  rw [mean_mul, mean_add_const, mul_add, ← ENNReal.ofReal_pow (by positivity), ← pow_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_add δ0 f0]
  rfl
end Ogive.Core
