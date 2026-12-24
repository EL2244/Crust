import Cost.Proof.Gyre.Top
/-! # Witnesses for the counted form of Gyre's online game -/
noncomputable section
set_option maxRecDepth 8000
namespace Cost.Gyre.Witness
open Classical Common Gyre.Online Ladder
open Data (code)

/-- A forger that starts one attempt and outputs a fixed pair. -/
def once : Player := fun _ => .ask (.inr (0, [7])) fun _ => .ret ([7], ⟨[], 0, fun _ => false⟩)
/-- It meets the caps with one attempt and not with none. -/
def CapsMet : Prop := ∀ H expandA, Starts (.plain H expandA) once 1 ∧ ¬ Starts (.plain H expandA) once 0 ∧ Short once (2 ^ 16)
/-- Keys and instances fit the bound on inputs, and each answer of the stock signer fits the bound on replies. -/
def Fits : Prop := (∀ k : Key, (code k).size ≤ 2 ^ 18) ∧
  ∀ H expandA L a s m, Leaves (fun o => (code o).size ≤ 2 ^ 16) (Stock.sign (World.plain H expandA).hash 55 L a s m)
/-- The price `ζ` counts requests: a program that asks twice for one attempt meets no bound with one `ζ`. -/
def Counts : Prop := ∀ H g T, ∃ ζ, ∀ c c', ¬ Runs Signs (Bytes × Sig) (library H g ζ)
  ⟨.pair .id (.num 0), .id, .comp c (.pair (.comp .ask (.pair (.num 1) (.num 1))) (.comp .ask (.pair (.num 1) (.num 1)))), c'⟩ once (T + 1 * ζ)

theorem pair_size (m : Bytes) (s : Sig) : (code (m, s)).size ≤ (code m).size + (code s.ct).size + 36613 := by
  have a : (code s.z).size ≤ 32001 := (Small.out _).trans (by decide +kernel)
  have b : (code s.h).size ≤ 4609 := (Small.out _).trans (by decide +kernel)
  change (code m).size + ((code s.ct).size + ((code s.z).size + (code s.h).size + 1) + 1) + 1 ≤ _; omega
theorem capsMet : CapsMet := fun H expandA => by
  refine ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun h => Nat.not_succ_le_zero 0 (h ((0, 0), 0)).1, fun k => ⟨⟨?_, fun _ => trivial⟩, le_rfl, fun _ => ?_⟩⟩
  · have : (code ([7] : Bytes)).size = 10 := by rw [bytes_size]; rfl
    simp [this]
  · exact (pair_size _ _).trans (by rw [bytes_size, bytes_size]; decide)
theorem fits : Fits := ⟨size_instance, fun _ _ => sign_short _⟩
theorem pays_le {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {E : Library} {ρ n : ℕ} {P : Val × ℕ → ℕ → Prop}
    (short : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) (hP : ∀ r m, P r m → m ≤ n) : ∀ {p : Run (Val × ℕ)} {m}, Ends R' E ρ P p m → m ≤ n
  | .ret _, _, h => hP _ _ h
  | .draw l _, _, h => let ⟨b, hb⟩ := l.support_nonempty; pays_le short hP (h b hb)
  | .ask (.inl _) _, _, h => let ⟨x, e⟩ := h.1; let ⟨r, hr⟩ := short x; (Nat.le_add_right _ _).trans (pays_le short hP (h.2 x e r hr))
  | .ask (.inr z) _, _, h => let ⟨b, hb⟩ := (E.law z.1 z.2).support_nonempty; (Nat.le_add_right _ _).trans (pays_le short hP (h b hb))
theorem counts : Counts := fun H g T => ⟨T + 1, fun c c' h => by
  have e : code (.inr [] : Empty ⊕ Bytes) = .pair (.num 1) (.num 1) := rfl
  have one := (h ((0, 0), 0) (size_instance _)).2.2.2
  have two := (one.2 (.inr []) e none (show 1 ≤ 2 ^ 16 by decide)).2 (.inr []) e none (show 1 ≤ 2 ^ 16 by decide)
  have := pays_le (R' := Signs) (fun | .inl x => x.elim | .inr _ => ⟨none, show 1 ≤ 2 ^ 16 by decide⟩) (fun r m u => (Nat.le_add_left _ _).trans u.1) two
  change _ + (T + 1) + (T + 1) ≤ T + 1 * (T + 1) - _ at this
  omega⟩
end Cost.Gyre.Witness
