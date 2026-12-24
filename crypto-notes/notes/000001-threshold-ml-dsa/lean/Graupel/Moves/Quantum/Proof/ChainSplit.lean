import Common.Hops.Main
import Graupel.Moves.Quantum.Proof.UpperPlan
/-! # Across resharing, with calls in superposition: the last game on the stores splits into three -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady
open Classical Common
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {F : Prims E L kem.CT} {i : ℕ} {A : Opener' L kem}
  {p p₁ p₂ : Bool → List (Mark L kem.CT) → Prop}

theorem level_split (h : ∀ b l, p b l → p₁ b l ∨ p₂ b l) :
    (level F i p).chance A ≤ (level F i p₁).chance A + (level F i p₂).chance A :=
  Hop.splits _ _ _ _ (level F i p) A _ (fun b s => pure (b, s.2)) (fun y => decide (p y.1 y.2)) (fun y => decide (p₁ y.1 y.2))
    (fun y => decide (p₂ y.1 y.2)) fun y w => by simpa using h _ _ (of_decide_eq_true w)
theorem level_mono (h : ∀ b l, p b l → p₁ b l) : (level F i p).chance A ≤ (level F i p₁).chance A :=
  Hop.chance_le (level F i p) (level F i p₁) Eq (fun _ _ u => Hop.avg_le_avg fun _ _ => u _ _ _ rfl)
    (fun _ _ _ _ _ e u => e ▸ Hop.avg_le_avg fun _ _ => u _ _ _ rfl) (fun a s _ e => by
      subst e
      change PMF.pure (decide (p a s.1.2)) true ≤ PMF.pure (decide (p₁ a s.1.2)) true
      by_cases w : p a s.1.2
      · simp [w, h _ _ w]
      · simp [w]) A
/-- The first mark that meets P. -/
theorem ever_first {P : List (Mark L CT) → Mark L CT → Prop} : ∀ {l}, Ever l P → ∃ e t, e :: t <:+ l ∧ P t e ∧ ¬ Ever t P
  | [], ⟨_, _, s, _⟩ => by simp at s
  | a :: l, h => by
    by_cases w : Ever l P
    · obtain ⟨e, t, s, r⟩ := ever_first w; exact ⟨e, t, s.trans (List.suffix_cons ..), r⟩
    · obtain ⟨e, t, s, r⟩ := h
      rcases List.suffix_cons_iff.1 s with u | u
      · cases u; exact ⟨_, _, s, r, w⟩
      · exact (w ⟨e, t, u, r⟩).elim
theorem Single.mono {l l' : List (Mark L kem.CT)} (h : Single F l) (s : l' <:+ l) : Single F l' := by
  simp only [Single, twins, List.find?_eq_none] at h ⊢
  have m {x} (u : x ∈ records (E := E) (l'.filterMap fun | .event y => some y | _ => none)) :=
    ((s.sublist.filterMap _).filterMap _).subset u
  exact fun x u => h x (List.mem_product.2 ⟨m (List.mem_product.1 u).1, m (List.mem_product.1 u).2⟩)
theorem Won.plain {blind b : Bool} {l : List (Mark L kem.CT)} (h : b ∧ Single F l) : Won F blind b l := .inl h
/-- A win has no bad mark, or its first one is a clash with no rare event, or it is seldom. -/
theorem Won.cases {b : Bool} {l : List (Mark L kem.CT)} (h : Won F false b l) : (b ∧ ¬ Ever l Rare ∧ ¬ Ever l Clash) ∨
    (Ever l fun l' e => Clash l' e ∧ ¬ Ever (e :: l') Rare ∧ Single F (e :: l')) ∨
    Ever l fun l' e => (Rare l' e ∨ Bad l' e false ∧ ¬ Clash l' e) ∧ ¬ Ever l' (Bad · · false) := by
  have rare {t : List (Mark L kem.CT)} (w : Ever t Rare) : Ever t (Bad · · false) :=
    let ⟨e, t, s, r⟩ := w; ⟨e, t, s, by simp, .inr (.inl r)⟩
  have one : ∃ t, t <:+ l ∧ Single F t ∧ (Ever t (Bad · · false) ∨ t = l ∧ b) := by
    rcases h with ⟨w, s⟩ | ⟨e, t, s, w, u⟩
    exacts [⟨l, List.suffix_rfl, s, .inr ⟨rfl, w⟩⟩, ⟨_, s, u, .inl ⟨e, t, List.suffix_rfl, w⟩⟩]
  obtain ⟨t, s, u, w⟩ := one
  by_cases bad : Ever t (Bad · · false)
  · obtain ⟨e, t', s', r, n⟩ := ever_first bad
    by_cases c : Rare t' e ∨ ¬ Clash t' e
    · exact .inr (.inr ⟨e, t', s'.trans s, c.imp_right (⟨r, ·⟩), n⟩)
    · refine .inr (.inl ⟨e, t', s'.trans s, not_not.1 (not_or.1 c).2, fun ⟨a, v, z, y⟩ => ?_, u.mono s'⟩)
      rcases List.suffix_cons_iff.1 z with x | x
      · cases x; exact c (.inl y)
      · exact n (rare ⟨a, v, x, y⟩)
  · obtain ⟨rfl, y⟩ := w.resolve_left bad
    exact .inl ⟨y, fun r => bad (rare r), fun ⟨e, t, s, r⟩ => bad ⟨e, t, s, by simp, .inl r⟩⟩
end Graupel.Reshare.Moves.Steady
