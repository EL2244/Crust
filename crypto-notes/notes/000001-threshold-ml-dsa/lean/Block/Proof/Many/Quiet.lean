import Block.Proof.Many.Step
/-! # A session that is not drawn stays as it is -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {σ : Type} {D : Kind σ} {Q : Caps} {bad : ℕ → Prop} {i n sid : ℕ} {m : Machine} {w : World σ}

/-- The machine holds nothing of the session but runs that wait to join it. -/
structure Clean (sid : ℕ) (m : Machine) : Prop where
  stored : m.stored sid = none
  loaded : m.loaded sid = none
  runs : ∀ n ρ, m.runs n = some ρ → runSession ρ = some sid → ∃ t h, ρ = .joining sid t h false
def Still (sid n : ℕ) (x : Command τ ⊕ In) (m : Machine) (w : World σ) (r : Res × World σ) : Prop := r.2.1.1.drawn sid = none →
  r.1.1.2 = [] ∧ (r.1.2 = m ∨ Joins x ∧ ∃ t h, r.1.2 = m.set n (Run.joining sid t h false)) ∧ r.2.1 = w.1 ∧ BoardCell sid w.2 r.2.2
theorem fetch_leaves {t new o} : Leaves (fun r => r.1 = none ∧ r.2 = w ∨ r.2.1.1.drawn o ≠ none ∧ ∀ o', w.1.1.drawn o' ≠ none → r.2.1.1.drawn o' ≠ none)
    (host D Q bad i (.inl (.inr (.fetch o t new))) w) := by
  obtain ⟨⟨b, k⟩, B⟩ := w
  have give (f) : (b.give i o new f).drawn o ≠ none ∧ ∀ o', b.drawn o' ≠ none → (b.give i o new f).drawn o' ≠ none :=
    ⟨by simp [Prep.give], fun o' h => by
      by_cases e : o' = o
      · simp [Prep.give, e]
      · exact (give_frame e).drawn.trans_ne h⟩
  simp only [host, Prep.answer]
  cases b.may bad i o t new with
  | none => exact .inl ⟨rfl, rfl⟩
  | some N => cases b.drawn o; exacts [fun _ _ => .inr (give _), .inr (give _)]
variable (hD : ∀ sid t N z, (D.name sid t N z).1.drawn = z.1.drawn)
include hD
theorem stays {α : Type} (p : Party α) (h : w.1.1.drawn sid ≠ none) : Leaves (fun r => r.2.1.1.drawn sid ≠ none) (p.serve (host D Q bad i) w) := by
  refine Leaves.serve (B := fun w => w.1.1.drawn sid ≠ none) _ (fun c w h => ?_) p w h
  rcases c with (z | y) | y
  · exact fun _ => h
  · cases y with
    | name => exact (congrFun (hD ..) sid).trans_ne h
    | join => exact h
    | coin =>
      obtain ⟨⟨b, k⟩, B⟩ := w
      simp only [host, Prep.answer]; split_ifs; exacts [fun _ => h, h]
    | fetch => exact fetch_leaves.mono fun r => Or.rec (fun e => e.2 ▸ h) fun e => e.2 _ h
  · exact h
theorem still_fetch {P : Res × World σ → Prop} {t new} {k : Option Machine → Machine.Result} (no : Leaves P ((k none).serve (host D Q bad i) w))
    (yes : ∀ r, r.2.1.1.drawn sid ≠ none → P r) : Leaves P ((m.fetch sid t new >>= k).serve (host D Q bad i) w) := by
  refine Leaves.bind fetch_leaves ?_
  rintro ⟨r, w'⟩ (⟨rfl, rfl⟩ | e)
  exacts [no, (stays hD _ e.1).mono yes]
theorem still_step (c : Clean sid m) (x : Command τ ⊕ In) (h : ∀ y, x = .inl y → session y = some sid)
    (h' : ∀ ρ, m.runs n = some ρ → runSession ρ = some sid) : Leaves (Still sid n x m w) ((m.step i n x).serve (host D Q bad i) w) := by
  have q : Leaves (Still sid n x m w) (m.quiet.serve (host D Q bad i) w) := fun _ => ⟨rfl, .inl rfl, rfl, .refl⟩
  have yes (r) (d : r.2.1.1.drawn sid ≠ none) : Still sid n x m w r := fun e => (d e).elim
  cases x with
  | inl y =>
    have s := h y rfl
    simp only [Machine.step]; unfold Machine.start
    split
    · cases s; exact still_fetch hD q yes
    · cases s; exact fun _ => ⟨rfl, .inr ⟨⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩, rfl, .refl⟩
    · cases s; split_ifs; exacts [still_fetch hD q yes, q]
    · cases s; rw [c.stored]; exact q
    · rename_i old _ _; cases s; cases m.stored old; exacts [q, still_fetch hD q yes]
    · cases s; rw [if_neg fun ⟨⟨_, l, _⟩, _⟩ => nomatch c.loaded.symm.trans l]; exact q
    · cases s
    · exact q
  | inr y =>
    simp only [Machine.step]
    split
    any_goals first | exact q | (rename_i v; obtain ⟨_, _, e⟩ := c.runs _ _ v (h' _ v); cases e)
    unfold Machine.join
    split
    · rename_i sd x _ _
      show Leaves _ (Prog.serve _ (if (w.2.act bad i (.passes _)).1 then _ else m.quiet) (w.1, (w.2.act bad i (.passes _)).2))
      have cell {a} : BoardCell sid w.2 (w.2.act bad i (.passes a)).2 := by
        simp only [Board.act]; split_ifs; exacts [⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .rfl⟩, .refl]
      split_ifs
      · exact still_fetch hD (fun _ => ⟨rfl, .inl rfl, rfl, cell⟩) yes
      · exact fun _ => ⟨rfl, .inl rfl, rfl, cell⟩
    · contradiction
    · exact q
end Block.Many
