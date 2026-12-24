import Common.Tools.OracleTable
import Common.Tools.Prog
import Common.Laws
/-! # Calls under two namings

A program calls random oracles at names. A naming sends each name to a point. While no two names that were called meet at one
point, the naming does not matter. -/
noncomputable section
namespace Refine.Glaze.Play.Names
open Classical Function Common
open scoped ENNReal
variable {C Z α : Type} {W : C → Type} {V : Z → Type}

/-- The point of a name, and how its value is read. -/
abbrev Naming (W : C → Type) (V : Z → Type) := (c : C) → (z : Z) × (V z → W c)
def Naming.run (f : Naming W V) (c : C) : Prog Z V (W c) := (f c).2 <$> call (f c).1
variable (f : Naming W V) {μ : (c : C) → PMF (W c)} {ν : (z : Z) → PMF (V z)} {Bad : Tab W → Prop}
def ind (P : Prop) : ℝ≥0∞ := if P then 1 else 0
/-- The mean of φ of the result and the table of names. -/
def mean (μ : (c : C) → PMF (W c)) (p : Prog C W α) (S : Tab W) (φ : α → Tab W → ℝ≥0∞) : ℝ≥0∞ :=
  avg (lawWith (ro μ) p S) fun r => φ r.1 r.2
theorem mean_ret (a : α) (S φ) : mean μ (.ret a) S φ = φ a S := avg_pure ..
theorem mean_draw {β : Type} (d : PMF β) (k : β → Prog C W α) (S φ) : mean μ (.draw d k) S φ = avg d fun b => mean μ (k b) S φ := avg_bind ..
theorem mean_some {c : C} {k : W c → Prog C W α} {S φ v} (h : S c = some v) : mean μ (.ask c k) S φ = mean μ (k v) S φ := by
  rw [mean, lawWith, ro_some μ h, PMF.pure_bind]; rfl
theorem mean_none {c : C} {k : W c → Prog C W α} {S φ} (h : S c = none) :
    mean μ (.ask c k) S φ = avg (μ c) fun v => mean μ (k v) (update S c (some v)) φ := by
  rw [mean, lawWith, ro_none μ h, PMF.bind_map, avg_bind]; rfl
theorem avg_le {β : Type} {P : PMF β} {x y : β → ℝ≥0∞} (h : ∀ b ∈ P.support, x b ≤ y b) : avg P x ≤ avg P y :=
  ENNReal.tsum_le_tsum fun b => by
    by_cases z : P b = 0
    · simp [z]
    · exact mul_le_mul_right (h b z) _
theorem avg_const {β : Type} (P : PMF β) (x : ℝ≥0∞) : avg P (fun _ => x) = x := by rw [avg, ENNReal.tsum_mul_right, P.tsum_coe, one_mul]
theorem avg_add {β : Type} (P : PMF β) (x y : β → ℝ≥0∞) : avg P (fun b => x b + y b) = avg P x + avg P y := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem avg_map {β γ : Type} (P : PMF β) (m : β → γ) (x : γ → ℝ≥0∞) : avg (P.map m) x = avg P fun b => x (m b) :=
  (avg_bind P _ x).trans (congrArg (avg P) (funext fun b => avg_pure (m b) x))
theorem stays (mono : ∀ S c v, Bad S → Bad (update S c (some v))) (p : Prog C W α) (φ : α → Tab W → ℝ≥0∞) {x} (h : ∀ a S, Bad S → φ a S = x) :
    ∀ S, Bad S → mean μ p S φ = x := by
  induction p with
  | ret a => exact fun S b => (mean_ret a S φ).trans (h a S b)
  | draw d k ih => exact fun S b => by rw [mean_draw, funext fun v => ih v S b, avg_const]
  | ask c k ih =>
    intro S b
    cases e : S c with
    | some v => rw [mean_some e, ih v S b]
    | none => rw [mean_none e, funext fun v => ih v _ (mono S c v b), avg_const]
/-- The table of points holds the values of the names that were called, and no other. -/
def Match (S : Tab W) (T : Tab V) : Prop := (∀ c, S c ≠ none → S c = (T (f c).1).map (f c).2) ∧ ∀ z, T z ≠ none → ∃ c, S c ≠ none ∧ (f c).1 = z
theorem between (law : ∀ c, μ c = (ν (f c).1).map (f c).2) (mono : ∀ S c v, Bad S → Bad (update S c (some v)))
    (meet : ∀ S c c', c ≠ c' → S c ≠ none → S c' ≠ none → (f c).1 = (f c').1 → Bad S) {φ : α → ℝ≥0∞} (one : ∀ a, φ a ≤ 1) (p : Prog C W α) :
    ∀ S T, Match f S T → mean μ p S (fun a S => φ a * ind (¬ Bad S)) ≤ avg (lazy ν (p.via f.run) T) φ ∧
      avg (lazy ν (p.via f.run) T) φ ≤ mean μ p S fun a S => φ a * ind (¬ Bad S) + ind (Bad S) := by
  induction p with
  | ret a =>
    intro S T _
    rw [mean_ret, mean_ret, show avg (lazy ν ((Prog.ret a).via f.run) T) φ = φ a from avg_pure ..]
    by_cases b : Bad S <;> simp [ind, b, one]
  | draw d k ih =>
    intro S T m
    rw [mean_draw, mean_draw, show avg (lazy ν ((Prog.draw d k).via f.run) T) φ = avg d fun b => avg (lazy ν ((k b).via f.run) T) φ from avg_bind ..]
    exact ⟨avg_le fun b _ => (ih b S T m).1, avg_le fun b _ => (ih b S T m).2⟩
  | ask c k ih =>
    intro S T m
    rw [show (Prog.ask c k).via f.run = .ask (f c).1 fun v => (k ((f c).2 v)).via f.run from rfl, lazy]
    cases e : S c with
    | some w =>
      have := m.1 c (by simp [e])
      rw [e] at this
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 this.symm
      rw [mean_some e, mean_some e, hv]
      exact ih _ S T m
    | none =>
      rw [mean_none e, mean_none e]
      cases e' : T (f c).1 with
      | none =>
        have next (v) : Match f (update S c (some ((f c).2 v))) (update T (f c).1 (some v)) := by
          refine ⟨fun d hd => ?_, fun z hz => ?_⟩
          · by_cases x : d = c
            · subst x; simp
            · rw [update_of_ne x] at hd ⊢
              rw [update_of_ne, m.1 d hd]
              intro y
              have := m.1 d hd
              rw [show T (f d).1 = none by rw [y]; exact e'] at this
              exact hd this
          · by_cases x : z = (f c).1
            · exact ⟨c, by simp, x.symm⟩
            · obtain ⟨d, hd, rfl⟩ := m.2 z (by rwa [update_of_ne x] at hz)
              exact ⟨d, by rwa [update_of_ne fun y => x (by rw [y])], rfl⟩
        dsimp only
        rw [law c, avg_map, avg_map, avg_bind]
        exact ⟨avg_le fun v _ => (ih _ _ _ (next v)).1, avg_le fun v _ => (ih _ _ _ (next v)).2⟩
      | some v =>
        obtain ⟨d, hd, y⟩ := m.2 _ (by rw [e']; nofun)
        have n : d ≠ c := fun x => hd (x ▸ e)
        have bad (w) : Bad (update S c (some w)) := meet _ d c n (by rwa [update_of_ne n]) (by simp) y
        rw [funext fun w => stays mono (k w) _ (x := 0) (fun a S b => by simp [ind, b]) _ (bad w),
          funext fun w => stays mono (k w) _ (x := 1) (fun a S b => by simp [ind, b]) _ (bad w), avg_const, avg_const]
        exact ⟨zero_le, (avg_le fun a _ => one a).trans (avg_const _ _).le⟩
/-- Two namings give one mean, but for the chance that names meet. -/
theorem renamed {Z' : Type} {V' : Z' → Type} (f' : Naming W V') {ν' : (z : Z') → PMF (V' z)} (law : ∀ c, μ c = (ν (f c).1).map (f c).2)
    (law' : ∀ c, μ c = (ν' (f' c).1).map (f' c).2) (mono : ∀ S c v, Bad S → Bad (update S c (some v)))
    (meet : ∀ S c c', c ≠ c' → S c ≠ none → S c' ≠ none → (f c).1 = (f c').1 ∨ (f' c).1 = (f' c').1 → Bad S) {φ : α → ℝ≥0∞}
    (one : ∀ a, φ a ≤ 1) (p : Prog C W α) : avg (lazy ν (p.via f.run) fun _ => none) φ ≤
      avg (lazy ν' (p.via f'.run) fun _ => none) φ + mean μ p (fun _ => none) fun _ S => ind (Bad S) := by
  refine (between f law mono (fun S c c' n a b e => meet S c c' n a b (.inl e)) one p _ _ ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩).2.trans ?_
  rw [mean, avg_add]
  exact add_le_add (between f' law' mono (fun S c c' n a b e => meet S c c' n a b (.inr e)) one p _ _
    ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩).1 le_rfl
/-- A program with n marked calls adds at most n marked names to the table. -/
theorem few {o : C → Bool} (p : Prog C W α) : ∀ n S, Law.Calls o p n → ∀ r ∈ (lawWith (ro μ) p S).support,
    ∃ F : Finset C, F.card ≤ n ∧ ∀ c, r.2 c ≠ none → o c → S c ≠ none ∨ c ∈ F := by
  induction p with
  | ret a => intro n S _ r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨∅, Nat.zero_le _, fun _ h _ => .inl h⟩
  | draw d k ih => intro n S h r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b n S (h b hb) r hr
  | ask c k ih =>
    intro n S h r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨F, card, hF⟩ := ih _ _ _ (h.2 y.1) r hr
    have := h.1
    refine ⟨if o c then insert c F else F, ?_, fun d hd od => ?_⟩
    · split
      · rename_i x; rw [x] at this card; exact (Finset.card_insert_le ..).trans (by simp at this card; omega)
      · omega
    · by_cases x : d = c
      · subst x; exact .inr (by rw [if_pos od]; exact Finset.mem_insert_self ..)
      · refine (hF d hd od).imp (by rw [(mem_ro μ hy).1, update_of_ne x]; exact id) fun m => ?_
        split
        exacts [Finset.mem_insert_of_mem m, m]

end Refine.Glaze.Play.Names
