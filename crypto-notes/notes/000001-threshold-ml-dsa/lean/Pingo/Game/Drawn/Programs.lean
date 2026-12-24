import Pingo.Statement.Programs
import Pingo.Squares.Main
import Pingo.Relation.Joins.Main
import Pingo.Scores.Proof.Exact

/-! # Pingo: the printed programs have the two facts that the step to the game on attempts reads -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Coin Relation JointTest Scores
open scoped ENNReal

theorem mem_given {α : Type} {p : PMF α} {E : α → Prop} {x : α} (h : x ∈ (given p E).support) : x ∈ p.support := by
  by_cases z : p.toOuterMeasure {x | E x} = 0
  · rwa [given_of_null z] at h
  · intro e; rw [PMF.mem_support_iff, given_apply z, e] at h; simp at h
theorem mem_bits {n : ℕ} {x : ℤ} : x ∈ (Scores.bits n).support ↔ 0 ≤ x ∧ x < 2 ^ n := by
  have p : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
  refine (PMF.mem_support_map_iff ..).trans ⟨?_, fun h => ⟨⟨x.toNat, ?_⟩, PMF.mem_support_uniformOfFintype _, by simp [h.1]⟩⟩
  · rintro ⟨v, -, rfl⟩
    exact ⟨by positivity, by rw [zero_add]; exact_mod_cast v.2.trans_eq p⟩
  · rw [p]; zify; rw [Int.toNat_of_nonneg h.1]; exact h.2

theorem mem_each {α : Type} {n : ℕ} {f : Fin n → PMF α} {v : Fin n → α} : v ∈ (each n f).support ↔ ∀ i, v i ∈ (f i).support := by
  simp only [PMF.mem_support_iff, each_apply, prod_ne_zero_iff, mem_univ, forall_true_left]

theorem mem_hatLaw {h : Fin 257 → ℤ} (m : h ∈ hatLaw.support) : ∃ w : Squares.Words, w.hat = h ∧
    (Monotone w.s ∧ w.s 0 = 0 ∧ w.s 129 = 2 ^ 192 ∧ w.s 129 - w.s 128 ≤ 2 ^ 191) ∧
    ∀ j, 2 ^ 204 + 2 ^ 106 ≤ w.x j ^ 2 + w.y j ^ 2 ∧ w.x j ^ 2 + w.y j ^ 2 ≤ 2 ^ 208 - 2 ^ 106 := by
  obtain ⟨v, hv, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨p, hp, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  have range : ∀ j, 0 ≤ v j ∧ v j < 2 ^ 192 := fun j => mem_bits.1 (mem_each.1 (mem_given hv) j)
  obtain ⟨i, hi⟩ := given_passes (test := fun v : Fin 128 → ℤ => ∃ j, 2 ^ 191 ≤ v j) (event_ne_zero_iff.2 ⟨fun _ => 2 ^ 191,
    ⟨0, le_rfl⟩, mem_each.2 fun _ => mem_bits.2 (by norm_num)⟩) hv
  have mono := Tuple.monotone_sort v
  refine ⟨_, ((PMF.mem_support_pure_iff ..).1 m).symm, ⟨Fin.monotone_iff_le_succ.2 fun j => ?_, rfl, rfl, ?_⟩,
    fun j => given_passes (event_ne_zero_iff.2 ⟨(2 ^ 103, 0), by norm_num, ?_⟩) (mem_each.1 hp j)⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact (range _).1
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · exact (range _).2.le
      · simp only [← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
        rw [show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc]
        exact mono (Fin.castSucc_le_succ j)
  · have := mono (Fin.le_last ((Tuple.sort v).symm i))
    simp only [comp, Equiv.apply_symm_apply] at this
    show (2 : ℤ) ^ 192 - v (Tuple.sort v (Fin.last 127)) ≤ 2 ^ 191
    linarith
  · exact (PMF.mem_support_bind_iff ..).2 ⟨2 ^ 104 + 2 ^ 103, mem_bits.2 (by norm_num), (PMF.mem_support_bind_iff ..).2
      ⟨2 ^ 104, mem_bits.2 (by norm_num), (PMF.mem_support_pure_iff ..).2 (by norm_num)⟩⟩

theorem programs_drawn {r places} {tw : Twists} {X deal rules} (D : ℤ) (vec : tw.W → Squares.Vectors) (hr : r ∈ rows) (fit : tw.Fit)
    (turns : Turns tw vec) (void : ∀ w, (vec w).Void → tw.void w) :
    Family.Drawn ⟨r, places, tw, programs r D tw vec, X, deal, rules⟩ := by
  have start (φ) : mean (programs r D tw vec).start φ = mean hatLaw fun h => mean (Squares.direction h) fun a => φ (a, h, 0, 0) := by
    refine (mean_map ..).trans ?_
    simp only [programs, mean_bind', mean_pure', mean_const]
  refine ⟨ext_mean fun φ => ?_, fun A x w u c y n sums known hA hx hc nv hu hk => ?_⟩
  · simp only [mean_bind', mean_pure', start]
    rw [mean_comm]
    refine (mean_bind' ..).trans (mean_congr _ fun h _ => ?_)
    rw [mean_comm shift]
    refine (mean_bind' ..).trans (mean_congr _ fun a _ => (mean_bind' ..).trans (mean_congr _ fun u _ => (mean_pure' ..).trans ?_))
    exact congrArg φ (Prod.ext (funext fun z => by cases z <;> rfl) rfl)
  intro o
  let P : Relation.Public := ⟨c, tw.matrix w, tw.shift w, o⟩
  simp only [Draws.run, mean_bind', mean_pure', start]
  simp only [programs, mean_bind', mean_pure', mean_map', leafOf, mean_const, ← mean_mul]
  refine mean_mono _ fun h hh => ?_
  rw [mean_comm]
  refine mean_mono _ fun rad hrad => ?_
  rw [mean_comm]
  refine mean_mono _ fun y' _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun n' hn => ?_
  by_cases q : y' = y ∧ n' = n
  swap
  · exact (mean_le _ fun a _ => (ind_mono fun h => q ⟨h.1, h.2.1⟩).trans_eq ind_false).trans zero_le
  obtain ⟨rfl, rfl⟩ := q
  obtain ⟨w₀, rfl, sorted, ring⟩ := mem_hatLaw hh
  obtain ⟨⟨_, coin⟩, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hrad
  obtain ⟨word, hw, hz⟩ := (PMF.mem_support_bind_iff ..).1 (mem_given hz)
  obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨rfl, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 hz)
  obtain ⟨⟨u₁, u₂, u₃⟩, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hn
  obtain ⟨_, h₁, hz⟩ := (PMF.mem_support_bind_iff ..).1 (mem_given hz)
  obtain ⟨_, h₂, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨rfl, hz'⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 hz)
  obtain ⟨rfl, -⟩ := Prod.mk.inj hz'
  let W : Squares.Words := ⟨w₀.s, w₀.x, w₀.y, u, word, u₁, u₂, u₃, x.kappa, sums⟩
  have kept : W.Kept := ⟨sorted, ring, hu, mem_bits.1 hw, mem_bits.1 h₁, mem_bits.1 h₂⟩
  have room : ∑ k, W.kc P k ^ 2 ≤ r.Bt ^ 2 := (Squares.room r x hx).2.1 c hc
  have := Squares.complete r P (W.draws r P (vec w) (reach 257)) _ _ known (Scores.Proof.tuned_of hr) Relation.quantiles.1
    ((turns w).1 ▸ (fit w).2 nv) (Squares.accurate r P (vec w) _ W Relation.quantiles.1 (fun v => nv (void w v)) kept room)
    ⟨room, hu, (fit w).1, kept.dither, rfl⟩ hk
  rw [← mean_ind] at this
  simp only [true_and, and_self, ind_true, mul_one]
  exact this

theorem programsDrawn : ProgramsDrawn := fun Γ D vec hr e fit turns void => by
  have := programs_drawn (places := Γ.places) (deal := Γ.deal) (rules := Γ.rules) D vec hr fit turns void
  rwa [← e] at this
end Pingo.Game
