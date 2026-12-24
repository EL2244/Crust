import Refine.MoulinMajorityFull.Proof.ClaimStopsNum
import Refine.MoulinMajorityFull.Proof.ClaimTransfer
import Refine.MoulinMajorityFull.Stock.Controls.Statement
import Refine.MoulinMajorityFull.Witness.Top.Start
/-! # Chances near 1, and the play against the program that panics -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Controls
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority TopWitness MeasureTheory
open scoped ENNReal
variable {α : Type} {R m : ℕ}

/-- If f misses 1 by at most F and ε at each table, its mean misses 1 by at most the mean of F and ε. -/
theorem near_one {f F : Drawn → ℝ≥0∞} {ε δ : ℝ} (e0 : 0 ≤ ε) (d0 : 0 ≤ δ) (h1 : ∀ d, f d ≤ 1) (hF : Measurable F)
    (h : ∀ d, 1 ≤ F d + .ofReal ε + f d) (mean : ∫⁻ d, F d ∂Drawn.dist ≤ .ofReal δ) : 1 - (δ + ε) ≤ upper f := by
  have : IsProbabilityMeasure Drawn.dist := by unfold Drawn.dist; infer_instance
  have one : ∫⁻ _, (1 : ℝ≥0∞) ∂Drawn.dist = 1 := by rw [lintegral_const, measure_univ, mul_one]
  have fin : upperE f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le h1 one.le)))
  have a : (1 : ℝ≥0∞) ≤ upperE ((fun d => F d + .ofReal ε) + f) :=
    le_iInf fun u => le_iInf fun _ => le_iInf fun hu => one.symm.trans_le (lintegral_mono fun d => (h d).trans (hu d))
  have b := a.trans (upperE_add (hF.add measurable_const))
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at b
  have c := ENNReal.toReal_mono (by simp [fin]) (b.trans (add_le_add_left (add_le_add_left mean _) _))
  rw [← ENNReal.ofReal_add d0 e0, ENNReal.toReal_add ENNReal.ofReal_ne_top fin, ENNReal.toReal_ofReal (add_nonneg d0 e0)] at c
  rw [upper_eq]
  simpa using sub_le_iff_le_add'.2 c

theorem same_le {X : Type} [Fintype X] [Nonempty X] (T : ℕ) (many : 2 ^ T ≤ Fintype.card X) (I : Fintype (Fin 3 → X)) :
    (@PMF.uniformOfFintype (Fin 3 → X) I _).toOuterMeasure {s | s 1 = s 2} ≤ .ofReal (1 / 2 ^ T) := by
  obtain rfl : I = Pi.instFintype := Subsingleton.elim _ _
  refine unif_le _ T ?_
  have c : Fintype.card (Fin 3 → X) = Fintype.card (X × X) * Fintype.card X := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]; ring
  rw [c]
  refine Nat.mul_le_mul (Finset.card_le_card_of_injOn (fun s => (s 0, s 1)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    fun a ha b hb e => ?_) many
  have ha' : a 1 = a 2 := (Finset.mem_filter.1 ha).2
  have hb' : b 1 = b 2 := (Finset.mem_filter.1 hb).2
  funext v
  fin_cases v
  · exact (Prod.ext_iff.1 e).1
  · exact (Prod.ext_iff.1 e).2
  · exact ha'.symm.trans (((Prod.ext_iff.1 e).2).trans hb')
/-- The run of an attacker from the seeds s. -/
abbrev from' (k : Kit (trio R)) (N : ℕ) (P : Program (trio R)) (g : Tables) (A : Attacker (trio R) α) (s : Party (trio R) → Dig) :=
  distOn (fun x w => (PMF.uniformOfFintype (Fin 3 → Sixty)).map fun u => World.move k N P g u x w) (A fun j => (k.K.gen (s j)).1)
    ({ pk := fun j => (k.K.gen (s j)).1, seeds := s } : World P g)
/-- An event that is sure once the two honest hosts have distinct seeds misses 1 by at most 2^-256. -/
theorem play_near (k : Kit (trio R)) (N : ℕ) (P : Program (trio R)) (g : Tables) (A : Attacker (trio R) α) (E : Set (α × World P g))
    (h : ∀ s : Party (trio R) → Dig, s j1 ≠ s j2 → (from' k N P g A s).toOuterMeasure E = 1) :
    1 ≤ .ofReal (1 / 2 ^ 256) + (play k N P g A).toOuterMeasure E := by
  set p := PMF.uniformOfFintype (Party (trio R) → Dig) with hp
  have h1 : p.toOuterMeasure {s | s j1 ≠ s j2} ≤ (play k N P g A).toOuterMeasure E := by
    rw [play, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    refine ENNReal.tsum_le_tsum fun s => Set.indicator_apply_le' (fun hs => ?_) fun _ => bot_le
    exact ((mul_one _).symm.trans (congrArg _ (h s hs).symm)).le
  have h2 : p.toOuterMeasure {s | s j1 = s j2} ≤ .ofReal (1 / 2 ^ 256) :=
    same_le (X := Dig) 256 (by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num) _
  refine ((PMF.toOuterMeasure_apply_eq_one_iff p _).2 (Set.subset_univ _)).symm.trans_le ?_
  refine le_trans (measure_mono (μ := p.toOuterMeasure) (t := {s : Party (trio R) → Dig | s j1 = s j2} ∪ {s : Party (trio R) → Dig | s j1 ≠ s j2})
    fun s _ => Classical.em (s j1 = s j2)) ?_
  exact (measure_union_le _ _).trans (add_le_add h2 h1)

theorem fits (P : Program (trio R)) (g : Tables) (s : Party (trio R) → Dig) (hs : s j1 ≠ s j2) :
    World.Fits (kit R m) ({ pk := keysOf s, seeds := s } : World P g) 0 (committeeOf (keysOf s)) := fits_committee g s hs
theorem pure_move (N : ℕ) (g : Tables) (x : Move (trio R)) (w : World (panics (trio R)) g) :
    (PMF.uniformOfFintype (Fin 3 → Sixty)).map (fun u => World.move (kit R m) N (panics _) g u x w) =
      PMF.pure (World.move (kit R m) N (panics _) g 0 x w) := by
  have : (fun u => World.move (kit R m) N (panics _) g u x w) = const _ (World.move (kit R m) N (panics _) g 0 x w) :=
    funext fun u => by cases x <;> rfl
  rw [this, PMF.map_const]
theorem play_panics (N : ℕ) (g : Tables) (o : α) (E : Set (α × World (panics (trio R)) g)) (hE : ∀ e, e.2.broke = true → e ∈ E) :
    1 ≤ .ofReal (1 / 2 ^ 256) + (play (kit R m) N (panics _) g (starting fun _ => pure o)).toOuterMeasure E := by
  refine play_near _ N _ g _ E fun s hs => ?_
  show (distOn _ (starting (R := R) (fun _ => .ret o) (keysOf s))
    ({ pk := keysOf s, seeds := s } : World (panics (trio R)) g)).toOuterMeasure E = 1
  simp only [starting, distOn, pure_move, PMF.pure_bind]
  rw [PMF.toOuterMeasure_pure_apply, if_pos]
  refine hE _ ?_
  have none' (a b c : Bytes) (n : ℕ) (x : Box) : returned ((panics (trio R)).start g a b c n x) = none :=
    dif_neg fun ⟨_, hx⟩ => Aeneas.Std.fail_not_ok hx
  simp only [World.move, if_pos (fits (m := m) _ g s hs)]
  rw [if_pos ⟨rfl, ⟨_, List.mem_cons_self .., rfl⟩, List.length_replicate .., by norm_num⟩]
  simp only [World.spawn, none']
/-- The program that panics loses to the attacker with two messages, whatever the verdict. -/
theorem chance_panics (N : ℕ) (r : Rest) (o : α) (win : (g : Tables) → α → World (panics (trio R)) g → Prop) :
    1 - 1 / 2 ^ 256 ≤ chance (kit R m) N (panics _) r win (starting fun _ => pure o) := by
  have := near_one (F := fun _ => 0) (ε := 1 / 2 ^ 256) (δ := 0) (by positivity) le_rfl (fun _ => TopWitness.outer_le_one _ _) measurable_const
    (fun d => by rw [zero_add]; exact play_panics (m := m) N (Tables.of (kit R m) r d) o {e | e.2.broke ∨ win _ e.1 e.2} fun _ h => .inl h) (by simp)
  rwa [zero_add] at this

/-- The premises on the setup and the kit. -/
theorem kit_meets (hR : R ≤ 2 ^ 23) (hm : m ≤ 2 ^ 39) {M : ℕ} (hM : M ≤ 4) : (kit R m).Ok ∧ (kit R m).Takes ∧
    OnBytes.Caps (kit R m) (sent M) ∧ Reach (kit R m) M ∧ keyClash (kit R m) ≤ 1 / 2 ^ 200 := by
  obtain ⟨a, b, c, -, -, -, e⟩ := caps_four
  refine ⟨kitB_ok, kitB_takes, ⟨a, b, c, hR, by unfold sent; omega, hm, e⟩, ?_, le_trans (b := 1 / 2 ^ 256) keyClash_kitB (by norm_num)⟩
  simp only [Reach, sent, trio, big]
  omega
/-- With no ciphertext there is no challenge, so the advantage against the KEM is zero. -/
theorem cca_none {ι : Type} [Fintype ι] (K : Kem) (D) : ManyKeys.cca K ι 0 D = 0 := by
  have : ManyKeys.game K ι 0 true = ManyKeys.game K ι 0 false := by
    unfold ManyKeys.game
    congr 1
  rw [ManyKeys.cca, this, sub_self, abs_zero]
/-- One rest of the tables. -/
def rest0 : Rest := ⟨0, fun _ => Classical.arbitrary _, 0, 0, 0⟩
theorem half_le (T : ℕ) (h : 1 ≤ T) : (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ T := by
  have : (1 : ℝ) / 2 ^ T ≤ 1 / 2 ^ 1 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)
  linarith
end Refine.MoulinMajorityFull.Stock.Controls
