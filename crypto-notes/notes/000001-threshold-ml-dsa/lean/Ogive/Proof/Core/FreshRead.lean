import Ogive.Proof.Core.Base
import Common.Tools.Prog
import Common.Tools.Encoding
import Rime.Proof.Functions
/-! # Reads of the hash under written values -/
noncomputable section
namespace Ogive.Core.Fresh
open Classical Function Common Common.Hop
open scoped ENNReal
variable {β : Type} {g : Table} {C T : Cover} {D : Finset Bytes} {e : ℝ≥0∞}

abbrev worth (p : P Bool) (T : Cover) : ℝ≥0∞ := lazy ro p T true
theorem worth_sample (q : PMF β) (K : β → P Bool) (T : Cover) : worth (sample q >>= K) T = mean q fun b => worth (K b) T := bind_true _ _
theorem worth_le_one (p : P Bool) (T : Cover) : worth p T ≤ 1 := PMF.coe_le_one _ _
/-- Written values laid over a table. -/
def atop (C T : Cover) : Cover := fun y => (C y).or (T y)
/-- The table has values at points of D alone. -/
def Held (D : Finset Bytes) (T : Cover) : Prop := ∀ y, T y ≠ none → y ∈ D
def Long (C : Cover) : Prop := ∀ y : Bytes, y.length = 48 → C y = none
theorem Held.insert (h : Held D T) (y : Bytes) : Held (insert y D) T := fun z hz => Finset.mem_insert_of_mem (h z hz)
theorem base_long {y : Bytes} (h : y.length ≠ 48) (K : Out → P β) : base g y >>= K = .ask y K := by rw [base, if_neg h]; rfl

theorem read_le (hC : Long C) (hD : Held D (atop C T)) (y : Bytes) {K K' : Out → P Bool}
    (H : ∀ v T', Held (insert y D) (atop C T') → worth (K v) (atop C T') ≤ worth (K' v) T' + e) :
    worth (base g y >>= K) (atop C T) ≤ worth (look g C y >>= K') T + e := by
  by_cases h : y.length = 48
  · simp only [look, hC y h, Option.elim, base, h, if_true, pure_bind]; exact H _ _ (hD.insert y)
  rw [base_long h]
  cases hc : C y with
  | some v =>
    have o : atop C T y = some v := by simp [atop, hc]
    simp only [look, hc, Option.elim, pure_bind, worth]
    rw [lazy_ask_some _ o]; exact H _ _ (hD.insert y)
  | none =>
    simp only [look, hc, Option.elim, worth]
    rw [base_long h]
    cases ht : T y with
    | some v =>
      have o : atop C T y = some v := by simp [atop, hc, ht]
      rw [lazy_ask_some _ o, lazy_ask_some _ ht]; exact H _ _ (hD.insert y)
    | none =>
      have o : atop C T y = none := by simp [atop, hc, ht]
      rw [lazy_ask_none _ o, lazy_ask_none _ ht, bind_true, bind_true, avg_eq_mean, avg_eq_mean, ← mean_add_const]
      refine mean_mono _ fun v _ => ?_
      refine le_of_eq_of_le (congrArg (fun t => lazy ro (K v) t true) (funext fun z => ?_)) (H v _ fun z hz => ?_)
      · by_cases hz : z = y
        · subst hz; simp [atop, hc]
        · simp [atop, Function.update, hz]
      · by_cases e : z = y
        · simp [e]
        · exact Finset.mem_insert_of_mem (hD z (by simpa [atop, Function.update, e] using hz))
theorem via_le (hC : Long C) (p : P Bool) : ∀ {T D}, Held D (atop C T) → worth (p.via (base g)) (atop C T) ≤ worth (p.via (look g C)) T + e := by
  induction p with
  | ret a => exact fun _ => le_self_add
  | draw q k ih =>
    intro T D h
    refine (worth_sample q _ _).trans_le (le_of_le_of_eq ?_ (congrArg (· + e) (worth_sample q _ _).symm))
    rw [← mean_add_const]; exact mean_mono _ fun b _ => ih b h
  | ask y k ih => exact fun h => read_le hC h y fun v _ h' => ih v h'

/-- Values written at n points. -/
def writes {n : ℕ} (T : Cover) (y : Fin n → Bytes) (o : Fin n → Out) : Cover := fun z => if h : ∃ j, y j = z then some (o h.choose) else T z
theorem writes_at {n : ℕ} (T : Cover) {y : Fin n → Bytes} (hy : Injective y) (o : Fin n → Out) (j : Fin n) : writes T y o (y j) = some (o j) := by
  have h : ∃ i, y i = y j := ⟨j, rfl⟩
  rw [writes, dif_pos h, hy h.choose_spec]
theorem writes_off {n : ℕ} (T : Cover) {y : Fin n → Bytes} (o : Fin n → Out) {z : Bytes} (h : ¬ ∃ j, y j = z) : writes T y o z = T z := dif_neg h
/-- Calls at distinct new points give independent uniform values. -/
theorem worth_each : ∀ (n : ℕ) (y : Fin n → Bytes) (T : Cover) (K : (Fin n → Out) → P Bool), Injective y → (∀ j, (y j).length ≠ 48) →
    (∀ j, T (y j) = none) → worth (each n (fun j => base g (y j)) >>= K) T = mean (each n fun _ => unif Out) fun o => worth (K o) (writes T y o)
  | 0, y, T, K, _, _, _ => by
    rw [each_zero, each_zero, pure_bind, mean_pure']
    exact congrArg _ (funext fun z => (writes_off T _ fun ⟨j, _⟩ => j.elim0).symm)
  | n + 1, y, T, K, hy, hl, hT => by
    have hy' : Injective fun i : Fin n => y i.succ := fun i j h => Fin.succ_injective _ (hy h)
    rw [each_succ, each_succ, LawfulMonad.bind_assoc, base_long (hl 0), worth, lazy_ask_none _ (hT 0), bind_true, avg_eq_mean, mean_bind']
    refine congrArg _ (funext fun a => ?_)
    simp only [LawfulMonad.bind_assoc, pure_bind, mean_bind', mean_pure']
    refine (worth_each n _ _ _ hy' (fun j => hl _) fun j => ?_).trans (congrArg _ (funext fun v => congrArg _ (funext fun z => ?_)))
    · have : y j.succ ≠ y 0 := fun h => Fin.succ_ne_zero j (hy h)
      simp [Function.update, this, hT]
    · by_cases h : ∃ j, y j = z
      · obtain ⟨j, rfl⟩ := h
        rw [writes_at T hy]
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [writes_off _ _ fun ⟨i, h⟩ => Fin.succ_ne_zero i (hy h)]; simp
        · exact writes_at _ hy' v i
      · have : z ≠ y 0 := fun e => h ⟨0, e.symm⟩
        rw [writes_off T _ h, writes_off _ _ fun ⟨i, e⟩ => h ⟨i.succ, e⟩]; simp [Function.update, this]
theorem atop_writes {n : ℕ} (y : Fin n → Bytes) (o : Fin n → Out) : writes (atop C T) y o = atop (writes C y o) T := funext fun z => by
  unfold atop writes; split_ifs <;> simp

/-! ## Steering -/
variable {ρ : Row}
theorem base_take (o : Out) : base g (take 48 o) = pure (g fun i => o (i.castLE (by decide))) := by
  rw [base, if_pos (length_take48 o)]
  refine congrArg (fun x => (pure (g x) : P Out)) (funext fun i => ?_)
  have : i.val < (take 48 o).length := by rw [length_take48]; exact i.2
  rw [List.getD_eq_getElem _ _ this]
  simp only [take, List.getElem_take, List.getElem_ofFn]; rfl
theorem pickOn_base (f : Form) (t : Vec 6 Fq) (X : Rime.Cells) (o : Fin 8 → Out) : ρ.pickOn f (base g) t X o = pure (pickAt (ρ := ρ) f g t X o) := by
  simp only [Row.pickOn, base_take, map_pure, each_pure, pure_bind]; rfl
theorem steer_via (f : Form) (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (w : Vec 6 Fq) (u : Vec 5 ℤ) :
    (ρ.steer f call A t mu w u).via (base g) = pickAt (ρ := ρ) f g t (Sim.cellsAt (ρ := ρ) A w u) <$>
      each 8 fun j => base g (inputs mu (Sim.cellsAt (ρ := ρ) A w u) j) := by
  simp only [Row.steer, Row.pickOn, Common.via_bind, Common.via_each, Common.via_call, Common.via_map, Common.via_pure, base_take, map_pure,
    each_pure, pure_bind]
  rfl
theorem inputs_injective (mu : Bytes) (A : Mat) (w : Vec 6 Fq) (u : Vec 5 ℤ) : Injective (inputs mu (Sim.cellsAt (ρ := ρ) A w u)) :=
  fun _ _ h => Rime.cells_injective _ _ _ (commitment_inj h).2
theorem length_inputs {mu : Bytes} (h : mu.length = 64) (X : Rime.Cells) (j : Fin 8) : (inputs mu X j).length ≠ 48 := by
  rw [inputs, List.length_append, h, length_w1Encode]; decide
/-- The chance that an input is among the points of D. -/
theorem old_le {A : Mat} {μ : ℝ≥0∞} (out : PMF Bool)
    (h : ∀ w w1, (boxInt 5 (-4) 8).toOuterMeasure {y | ∃ j, (Rime.cells A ρ.hid (w + A.app (modq y))).w1 j = w1} ≤ μ) (mu : Bytes) (w : Vec 6 Fq) :
    mean (unless' out (boxInt 5 (-4) 8)) (fun u => ind (∃ v ∈ u, ∃ j, inputs mu (Sim.cellsAt (ρ := ρ) A w v) j ∈ D)) ≤ D.card * μ := by
  have one : mean (boxInt 5 (-4) 8) (fun v => ind (∃ j, inputs mu (Sim.cellsAt (ρ := ρ) A w v) j ∈ D)) ≤ D.card * μ := by
    refine (mean_ind_mono _ (E' := fun v => ∃ z ∈ D, ∃ j, inputs mu (Sim.cellsAt (ρ := ρ) A w v) j = z) fun v _ ⟨j, hj⟩ => ⟨_, hj, j, rfl⟩).trans
      ((mean_ind_exists_le ..).trans ?_)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : ∃ w1, mu ++ w1Encode w1 = z
    · obtain ⟨w1, rfl⟩ := hz
      refine le_trans (mean_ind_mono _ fun v _ ⟨j, hj⟩ => ⟨j, (commitment_inj hj).2⟩) ((mean_ind ..).trans_le (h w w1))
    · exact ((mean_ind_eq_zero ..).2 fun v _ ⟨j, hj⟩ => hz ⟨_, hj⟩).trans_le zero_le
  rw [unless', mean_bind']
  refine mean_le _ fun b _ => ?_
  cases b
  · simpa using one
  · simp
end Ogive.Core.Fresh
