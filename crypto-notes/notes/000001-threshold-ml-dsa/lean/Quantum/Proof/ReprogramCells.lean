import Quantum.Proof.ReprogramCellsSim
import Common.Oracle
import Common.Prog
/-! # The finite part of a tree on ReprogramMany's calls, and the step from finite types of points to all types -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Reset
open Classical Common
open scoped ENNReal
variable {X D Y α β : Type} {S : Regs} [Fintype Y]

/-- Each point of F has a name in C. -/
def Covers {C : Type} (e : C → X) (F : Finset X) : Prop := ∀ x ∈ F, ∃ c, e c = x
theorem Covers.mono {C : Type} {e : C → X} {F F' : Finset X} (h : Covers e F) (s : F' ⊆ F) : Covers e F' :=
  fun x hx => h x (s hx)
theorem Covers.part {C ι : Type} {e : C → X} {L : Finset ι} {F : ι → Finset X} (h : Covers e (L.biUnion F)) {i} (hi : i ∈ L) :
    Covers e (F i) := h.mono (Finset.subset_biUnion_of_mem F hi)
/-- A routine reads finitely many points. -/
theorem routine (f : ReprogramMany.Player X D Y β) : ∀ J, Law.Plain isAsk f J → ∃ F : Finset X, ∀ (C : Type) [Fintype C] (e : C → X),
    Covers e F → ∃ f' : ReprogramMany.Player C (List X × D) Y β, Law.Plain isAsk f' J ∧ Same e f' f := by
  induction f with
  | ret a => exact fun J _ => ⟨∅, fun C _ e _ => ⟨.ret a, trivial, .ret a⟩⟩
  | draw p k _ => exact fun J h => h.elim
  | ask x k ih =>
    intro J h
    cases x with
    | set p => exact absurd h.1 (by simp [isAsk])
    | ask x =>
      choose F hF using fun y : Y => ih y _ (h.2.2 y)
      refine ⟨insert x (Finset.univ.biUnion F), fun C _ e hc => ?_⟩
      obtain ⟨c, rfl⟩ := hc x (Finset.mem_insert_self _ _)
      choose g hg using fun y : Y => hF y C e ((hc.mono (Finset.subset_insert _ _)).part (Finset.mem_univ y))
      exact ⟨.ask (.ask c) g, ⟨rfl, h.2.1, fun y => (hg y).1⟩, .ask c _ _ fun y => (hg y).2⟩
/-- A finite part of the support leaves a weight of at most η, where each kept branch loses η/2. -/
theorem tail (p : PMF β) {η : ℝ≥0∞} (hη : 0 < η) : ∃ L : Finset β, (∀ b ∈ L, b ∈ p.support) ∧
    ∑' b, p b * (if b ∈ L then η / 2 else 1) ≤ η := by
  have h2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨L, hL⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero (f := p) (by simp)).eventually (Iio_mem_nhds h2)).exists
  refine ⟨L.filter (· ∈ p.support), fun b hb => (Finset.mem_filter.1 hb).2, ?_⟩
  have out : ∑' b, p b * (if b ∈ L then 0 else 1) ≤ η / 2 := by
    refine le_trans (le_of_eq ?_) (Set.mem_Iio.1 hL).le
    rw [show (∑' b : {x // x ∉ L}, p b) = ∑' b : ↑{x | x ∉ L}, p b from rfl, tsum_subtype {x | x ∉ L} p]
    exact tsum_congr fun b => by by_cases hb : b ∈ L <;> simp [hb]
  calc _ ≤ ∑' b, (p b * (if b ∈ L then 0 else 1) + p b * (η / 2)) := ENNReal.tsum_le_tsum fun b => by
        by_cases hb : b ∈ L <;> by_cases hs : p b = 0 <;> simp [hb, hs]
    _ ≤ η / 2 + η / 2 := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; gcongr
    _ = η := ENNReal.add_halves η
/-- What the finite part of T gives for each naming of its points. -/
def Part (J : ℕ) (T : Tr S X D Y α) (q d N : ℕ) (η : ℝ≥0∞) (F : Finset X) : Prop :=
  ∀ (C : Type) [Fintype C] (e : C → X), Covers e F → ∃ T' : Tr S C (List X × D) Y (Option α),
    T'.Caps isAsk (Law.Plain isAsk · J) q d N ∧ (∀ ψ, Sim e (T'.shadow ψ) (T.shadow ψ) η) ∧ Sim e T'.skel T.skel η
/-- Branches outside L stop with none. -/
theorem branches {J q d N : ℕ} {η : ℝ≥0∞} (k : β → Tr S X D Y α) (L : Finset β) (h : ∀ b ∈ L, ∃ F, Part J (k b) q d N η F) :
    ∃ F : Finset X, ∀ (C : Type) [Fintype C] (e : C → X), Covers e F → ∃ k' : β → Tr S C (List X × D) Y (Option α), ∀ b,
      (k' b).Caps isAsk (Law.Plain isAsk · J) q d N ∧ (∀ ψ, Sim e ((k' b).shadow ψ) ((k b).shadow ψ) (if b ∈ L then η else 1)) ∧
      Sim e (k' b).skel (k b).skel (if b ∈ L then η else 1) := by
  choose! F hF using h
  refine ⟨L.biUnion F, fun C _ e hc => ?_⟩
  have (b : β) : ∃ T' : Tr S C (List X × D) Y (Option α), T'.Caps isAsk (Law.Plain isAsk · J) q d N ∧
      (∀ ψ, Sim e (T'.shadow ψ) ((k b).shadow ψ) (if b ∈ L then η else 1)) ∧ Sim e T'.skel (k b).skel (if b ∈ L then η else 1) := by
    by_cases hb : b ∈ L
    · simp only [if_pos hb]; exact hF b hb C e (hc.part hb)
    · simp only [if_neg hb]; exact ⟨.ret none, trivial, fun _ => .stop _ _ le_rfl, .stop _ _ le_rfl⟩
  choose k' hk' using this
  exact ⟨k', hk'⟩
theorem flat (p : PMF β) (η : ℝ≥0∞) : ∑' b, p b * η ≤ η := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem part (J : ℕ) (T : Tr S X D Y α) : ∀ q d N (η : ℝ≥0∞), 0 < η → T.Caps isAsk (Law.Plain isAsk · J) q d N →
    ∃ F, Part J T q d N η F := by
  induction T with
  | ret a => exact fun q d N η _ _ => ⟨∅, fun C _ e _ => ⟨.ret (some a), trivial, fun _ => .ret a η, .ret a η⟩⟩
  | draw p k ih =>
    intro q d N η hη h
    obtain ⟨L, hL, hw⟩ := tail p hη
    obtain ⟨F, hF⟩ := branches k L fun b hb => ih b q d N _ (ENNReal.half_pos hη.ne') (h b (hL b hb))
    refine ⟨F, fun C _ e hc => ?_⟩
    obtain ⟨k', hk'⟩ := hF C e hc
    exact ⟨.draw p k', fun b _ => (hk' b).1, fun ψ => .draw p _ _ _ _ (fun b => (hk' b).2.1 ψ) hw,
      .draw p _ _ _ _ (fun b => (hk' b).2.2) hw⟩
  | ask x k ih =>
    intro q d N η hη h
    cases x with
    | ask x =>
      obtain ⟨F, hF⟩ := branches (β := Y) k Finset.univ fun y _ => ih y _ _ _ η hη (h.2 y)
      refine ⟨insert x F, fun C _ e hc => ?_⟩
      obtain ⟨c, rfl⟩ := hc x (Finset.mem_insert_self _ _)
      obtain ⟨k', hk'⟩ := hF C e (hc.mono (Finset.subset_insert _ _))
      simp only [Finset.mem_univ, if_true] at hk'
      exact ⟨.ask (.ask c) k', ⟨h.1, fun y => (hk' y).1⟩, fun ψ => .ask c _ _ _ fun y => (hk' y).2.1 ψ,
        .ask c _ _ _ fun y => (hk' y).2.2⟩
    | set p =>
      obtain ⟨L, -, hw⟩ := tail p hη
      obtain ⟨F, hF⟩ := branches (β := List X × D) k L fun z _ => ih z _ _ _ _ (ENNReal.half_pos hη.ne') (h.2 z)
      refine ⟨F, fun C _ e hc => ?_⟩
      obtain ⟨k', hk'⟩ := hF C e hc
      exact ⟨.ask (.set (lowerLaw e p)) fun r => k' r.2, ⟨h.1, fun r => (hk' r.2).1⟩,
        fun ψ => .set p _ _ _ _ (fun _ z => (hk' z).2.1 ψ) hw, .set p _ _ _ _ (fun _ z => (hk' z).2.2) hw⟩
  | act m op k ih =>
    intro q d N η hη h
    obtain ⟨F, hF⟩ := branches k Finset.univ fun o _ => ih o q d N η hη (h.2 o)
    refine ⟨F, fun C _ e hc => ?_⟩
    obtain ⟨k', hk'⟩ := hF C e hc
    simp only [Finset.mem_univ, if_true] at hk'
    exact ⟨.act m op k', ⟨h.1, fun o => (hk' o).1⟩, fun ψ => .draw _ _ _ (fun _ => η) _ (fun o => (hk' o).2.1 _) (flat _ _),
      .draw _ _ _ (fun _ => η) _ (fun o => (hk' o).2.2) (flat _ _)⟩
  | layer l f k ih =>
    intro q d N η hη h
    obtain ⟨F, hF⟩ := ih _ _ _ η hη h.2.2.2
    choose G hG using fun x => routine (f x) J (h.1 x)
    refine ⟨F ∪ Finset.univ.biUnion G, fun C _ e hc => ?_⟩
    obtain ⟨k', hk'⟩ := hF C e (hc.mono Finset.subset_union_left)
    choose f' hf' using fun x => hG x C e ((hc.mono Finset.subset_union_right).part (Finset.mem_univ x))
    exact ⟨.layer l f' k', ⟨fun x => (hf' x).1, h.2.1, h.2.2.1, hk'.1⟩,
      fun ψ => (Same.every fun x => (hf' x).2).sim fun v => hk'.2.1 _, hk'.2.2⟩

theorem cells : Cells := by
  intro fin X D Y α _ _ S T ψ E J q d N hψ hT
  have key (η : ℝ≥0∞) (hη : 0 < η) : ∃ (c' : Bool → ℝ≥0∞) (M' : ℝ≥0∞) (C : Type) (K : ReprogramMany.Player C (List X × D) Y (Option α)),
      Bounds c' M' (J * q + N) K ∧ (∀ b, c' b ≤ hit b (T.shadow ψ) E ∧ hit b (T.shadow ψ) E ≤ c' b + η) ∧
      M' ≤ masses (T.shadow ψ) (fun _ => none) ∧ (∀ m, Law.Calls isSet T.skel m → Law.Calls isSet K m) ∧
      ∀ ε m, ReprogramMany.Sets ε T.skel m → ReprogramMany.Sets ε K m := by
    obtain ⟨F, hF⟩ := part J T q d N η hη hT
    obtain ⟨T', caps, sim, skel⟩ := hF {x // x ∈ F} Subtype.val fun x hx => ⟨⟨x, hx⟩, rfl⟩
    refine ⟨_, _, _, _, fin _ _ Y _ S T' ψ (·.elim false E) J q d N hψ caps, fun b => ?_,
      (sim ψ).masses_le Subtype.val_injective fun _ => none, skel.calls, skel.sets⟩
    have := (sim ψ).between Subtype.val_injective b (fun a => if E a then 1 else 0) (fun a => by split <;> simp) fun _ => none
    have e : (fun a : Option α => a.elim (0 : ℝ≥0∞) fun a => if E a then 1 else 0) = fun a => if a.elim false E then 1 else 0 := by
      funext a; cases a <;> [simp; rfl]
    simp only [fun a => congrFun e a] at this
    exact this
  intro b t ht
  refine ⟨fun m hm => ?_, ?_, fun m ε hm => ?_⟩ <;> refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_ <;>
    obtain ⟨c', M', C, K, B, hc, hM, calls, sets⟩ := key η (by exact_mod_cast hη) <;> refine (hc b).2.trans (add_le_add_left ?_ _)
  · refine ((B b t ht).1 m (calls m hm)).trans ?_
    gcongr; exact (hc _).1
  · refine (B b t ht).2.1.trans ?_
    gcongr; exact (hc _).1
  · refine ((B b t ht).2.2 m ε (sets ε m hm)).trans ?_
    gcongr; exact (hc _).1
end Quantum.Reset
