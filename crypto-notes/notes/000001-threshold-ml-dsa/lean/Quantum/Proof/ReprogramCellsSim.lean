import Quantum.Proof.ReprogramPlan
import Common.Prog
import Common.Oracle
/-! # A player on fewer points that stops with none

Sim relates a player on points C to a player on points X, along a one-to-one map e. The first follows the second until
it stops with none, which has chance at most η. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Reset
open Classical Common
open scoped ENNReal
variable {X C D Y α β : Type} [Fintype C]

/-- The points of C whose images lie in l. -/
def lower (e : C → X) (l : List X) : List C := (Finset.univ.filter fun c => e c ∈ l).toList
theorem mem_lower (e : C → X) (l : List X) (c : C) : c ∈ lower e l ↔ e c ∈ l := by simp [lower]
def lowerLaw (e : C → X) (p : PMF (List X × D)) : PMF (List C × List X × D) := p.map fun z => (lower e z.1, z)
inductive Sim (e : C → X) : ReprogramMany.Player C (List X × D) Y (Option α) → ReprogramMany.Player X D Y α → ℝ≥0∞ → Prop
  | ret (a : α) (η) : Sim e (.ret (some a)) (.ret a) η
  | stop (p) (η) : 1 ≤ η → Sim e (.ret none) p η
  | draw {β : Type} (p : PMF β) (k' k) (w : β → ℝ≥0∞) (η) : (∀ b, Sim e (k' b) (k b) (w b)) → ∑' b, p b * w b ≤ η →
      Sim e (.draw p k') (.draw p k) η
  | ask (c : C) (k' k) (η) : (∀ y, Sim e (k' y) (k y) η) → Sim e (.ask (.ask c) k') (.ask (.ask (e c)) k) η
  | set (p : PMF (List X × D)) (k' k) (w : List X × D → ℝ≥0∞) (η) : (∀ l z, Sim e (k' (l, z)) (k z) (w z)) →
      ∑' z, p z * w z ≤ η → Sim e (.ask (.set (lowerLaw e p)) k') (.ask (.set p) k) η
/-- Two routines that make the same calls. -/
inductive Same (e : C → X) : ReprogramMany.Player C (List X × D) Y β → ReprogramMany.Player X D Y β → Prop
  | ret (a : β) : Same e (.ret a) (.ret a)
  | ask (c : C) (k' k) : (∀ y, Same e (k' y) (k y)) → Same e (.ask (.ask c) k') (.ask (.ask (e c)) k)
variable {e : C → X}
theorem Same.bind {γ : Type} {p' : ReprogramMany.Player C (List X × D) Y β} {p : ReprogramMany.Player X D Y β} (h : Same e p' p)
    {g' : β → ReprogramMany.Player C (List X × D) Y γ} {g : β → ReprogramMany.Player X D Y γ} (hg : ∀ v, Same e (g' v) (g v)) :
    Same e (p'.bind g') (p.bind g) := by
  induction h with
  | ret a => exact hg a
  | ask c k' k _ ih => exact .ask c _ _ ih
theorem Same.sim {p' : ReprogramMany.Player C (List X × D) Y β} {p : ReprogramMany.Player X D Y β} (h : Same e p' p)
    {g' : β → ReprogramMany.Player C (List X × D) Y (Option α)} {g : β → ReprogramMany.Player X D Y α} {η}
    (hg : ∀ v, Sim e (g' v) (g v) η) : Sim e (p'.bind g') (p.bind g) η := by
  induction h with
  | ret a => exact hg a
  | ask c k' k _ ih => exact .ask c _ _ _ ih
theorem Same.each : ∀ (n : ℕ) (f' : Fin n → ReprogramMany.Player C (List X × D) Y β) (f : Fin n → ReprogramMany.Player X D Y β),
    (∀ i, Same e (f' i) (f i)) → Same e (each n f') (each n f)
  | 0, _, _, _ => .ret _
  | n + 1, _, _, h => (h 0).bind fun _ => (Same.each n _ _ fun i => h i.succ).bind fun _ => .ret _
theorem Same.every {S : Regs} {f' : S.X → ReprogramMany.Player C (List X × D) Y S.V} {f : S.X → ReprogramMany.Player X D Y S.V}
    (h : ∀ x, Same e (f' x) (f x)) : Same e (every f') (every f) :=
  (Same.each _ _ _ fun _ => h _).bind fun _ => .ret _

theorem tsum_bind (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) :
    ∑' a, p.bind f a * φ a = ∑' b, p b * ∑' a, f b a * φ a := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem tsum_pure (a : α) (φ : α → ℝ≥0∞) : ∑' b, PMF.pure a b * φ b = φ a := by
  rw [tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]; simp
theorem tsum_map (p : PMF β) (g : β → α) (φ : α → ℝ≥0∞) : ∑' a, p.map g a * φ a = ∑' b, p b * φ (g b) := by
  rw [← PMF.bind_pure_comp, tsum_bind]; simp only [Function.comp, tsum_pure]
theorem tsum_le_one (p : PMF α) {φ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ 1) : ∑' a, p a * φ a ≤ 1 :=
  (ENNReal.tsum_le_tsum fun a => mul_le_of_le_one_right' (h a)).trans p.tsum_coe.le
theorem tsum_split (p : PMF β) {u v w : β → ℝ≥0∞} {η} (h : ∀ b, u b ≤ v b + w b) (hw : ∑' b, p b * w b ≤ η) :
    ∑' b, p b * u b ≤ ∑' b, p b * v b + η := by
  refine le_trans ?_ (add_le_add_right hw _)
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun b => by rw [← mul_add]; gcongr; exact h b
theorem lower_mass (p : PMF (List X × D)) (c : C) :
    ((lowerLaw e p).map fun z => c ∈ z.1) True = (p.map fun z => e c ∈ z.1) True := by
  unfold lowerLaw; rw [PMF.map_comp]; congr 2; funext z; simp [mem_lower]
theorem top_lower (p : PMF (List X × D)) : top (lowerLaw e p) ≤ top p :=
  iSup_le fun c => (lower_mass p c).trans_le (le_iSup (fun x => (p.map fun z => x ∈ z.1) True) (e c))
theorem update_comp (he : e.Injective) (T : X → Option Y) (c : C) (v : Option Y) :
    Function.update (T ∘ e) c v = Function.update T (e c) v ∘ e := (Function.update_comp_eq_of_injective T he c v).symm

variable {P' : ReprogramMany.Player C (List X × D) Y (Option α)} {P : ReprogramMany.Player X D Y α} {η : ℝ≥0∞}
theorem Sim.calls (h : Sim e P' P η) : ∀ m, Law.Calls isSet P m → Law.Calls isSet P' m := by
  induction h with
  | ret => exact fun _ _ => trivial
  | stop => exact fun _ _ => trivial
  | draw p k' k w η _ _ ih => exact fun m h b hb => ih b m (h b hb)
  | ask c k' k η _ ih => exact fun m h => ⟨h.1, fun y => ih y _ (h.2 y)⟩
  | set p k' k w η _ _ ih => exact fun m h => ⟨h.1, fun r => ih r.1 r.2 _ (h.2 r.2)⟩
variable [Fintype Y] [Nonempty Y]
theorem Sim.sets (h : Sim e P' P η) (ε) : ∀ m, ReprogramMany.Sets ε P m → ReprogramMany.Sets ε P' m := by
  induction h with
  | ret => exact fun _ _ => trivial
  | stop => exact fun _ _ => trivial
  | draw p k' k w η _ _ ih => exact fun m h b hb => ih b m (h b hb)
  | ask c k' k η _ ih => exact fun m h y => ih y _ (h y)
  | set p k' k w η _ _ ih =>
    refine fun m h => ⟨h.1, fun c => (lower_mass p c).trans_le (h.2.1 _), fun r hr => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ih _ z _ (h.2.2 z hz)
theorem Sim.masses_le (he : e.Injective) (h : Sim e P' P η) : ∀ T, masses P' (T ∘ e) ≤ masses P T := by
  induction h with
  | ret => exact fun _ => le_rfl
  | stop => exact fun _ => zero_le
  | draw p k' k w η _ _ ih => exact fun T => ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b T
  | ask c k' k η _ ih =>
    intro T
    simp only [masses, Function.comp]
    cases hT : T (e c) with
    | some y => exact ih y T
    | none =>
      refine ENNReal.tsum_le_tsum fun y => ?_
      have := ih y (Function.update T (e c) (some y))
      rw [← update_comp he] at this
      exact mul_le_mul_right this _
  | set p k' k w η _ _ ih =>
    intro T
    simp only [masses]
    refine add_le_add (top_lower p) ?_
    rw [lowerLaw, tsum_map p _ fun z => masses (k' z) (T ∘ e)]
    exact ENNReal.tsum_le_tsum fun z => by gcongr; exact ih _ z T
/-- The chance of an event lies between that of the first player and that plus η. -/
theorem Sim.between (he : e.Injective) (h : Sim e P' P η) (b : Bool) (φ : α → ℝ≥0∞) (h1 : ∀ a, φ a ≤ 1) : ∀ T,
    ∑' a, ReprogramMany.law b P' (T ∘ e) a * a.elim 0 φ ≤ ∑' a, ReprogramMany.law b P T a * φ a ∧
    ∑' a, ReprogramMany.law b P T a * φ a ≤ ∑' a, ReprogramMany.law b P' (T ∘ e) a * a.elim 0 φ + η := by
  induction h with
  | ret a η => intro T; simp only [ReprogramMany.law, tsum_pure, Option.elim]; exact ⟨le_rfl, le_self_add⟩
  | stop p η hη =>
    intro T; simp only [ReprogramMany.law, tsum_pure, Option.elim, zero_add]
    exact ⟨zero_le, (tsum_le_one _ h1).trans hη⟩
  | draw p k' k w η _ hw ih =>
    intro T; simp only [ReprogramMany.law, tsum_bind]
    exact ⟨ENNReal.tsum_le_tsum fun x => by gcongr; exact (ih x T).1, tsum_split p (fun x => (ih x T).2) hw⟩
  | ask c k' k η _ ih =>
    intro T
    simp only [ReprogramMany.law, Function.comp]
    cases hT : T (e c) with
    | some y => exact ih y T
    | none =>
      simp only [tsum_bind]
      have key (y : Y) := ih y (Function.update T (e c) (some y))
      simp only [← update_comp he] at key
      refine ⟨ENNReal.tsum_le_tsum fun y => by gcongr; exact (key y).1, tsum_split _ (fun y => (key y).2) ?_⟩
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | set p k' k w η _ hw ih =>
    intro T
    have tab (z : List X × D) : (fun c => if b = true ∧ c ∈ lower e z.1 then none else (T ∘ e) c) =
        (fun x => if b = true ∧ x ∈ z.1 then none else T x) ∘ e := by funext c; simp [mem_lower]
    simp only [ReprogramMany.law, lowerLaw, PMF.bind_map, tsum_bind, Function.comp_def]
    have key (z : List X × D) := ih (lower e z.1) z fun x => if b = true ∧ x ∈ z.1 then none else T x
    simp only [← tab, Function.comp_def] at key
    exact ⟨ENNReal.tsum_le_tsum fun z => by gcongr; exact (key z).1, tsum_split p (fun z => (key z).2) hw⟩
end Quantum.Reset
