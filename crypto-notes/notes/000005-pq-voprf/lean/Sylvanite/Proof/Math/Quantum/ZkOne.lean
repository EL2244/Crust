import Sylvanite.Spec.Math.Quantum.ZkOne
import Sylvanite.Proof.Math.Quantum.Zk
/-!
Lemmas for the simulator that programs the chain value after round 0: how `pin` acts on slots, cost and traces,
`Iop.setH` with its expectation rule, and the keys of the prover's body.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Nizk
open Quantum Privacy
variable {St Wit Coins Msg Part Leaf X D : Type} [Inhabited D] [Inhabited X] [Inhabited Msg]
  [Inhabited Leaf] [Fintype D] [Fintype X] [Fintype Coins] [Nonempty Coins]
  [DecidableEq (Q St Msg Leaf D)]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {Z α β : Type}
  {leak : St → Wit → X → Z} {l : ℕ} {δ p p₀ : ℝ≥0∞} {M : Reg (Q St Msg Leaf D)}

local notation "𝓛" => Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)

theorem pin_cases (b : Bool) (h : D) (x : X) (q : (Q St Msg Leaf D)) :
    (slotOf q = .chain 1 ∧ ∃ r, (∀ E, pin b h x q E = pure (r, ⟨q, r⟩ :: E)) ∧
      ∀ t : P.Tape D, at' t.2.1 1 = h → P.ans t q = r) ∨
    (slotOf q = .chal 1 ∧ ∃ r, (∀ E, pin b h x q E =
      pure (r, if b then ⟨q, r⟩ :: E else E)) ∧
      ∀ t : P.Tape D, at' t.2.2.1 1 = x → P.ans t q = r) ∨
    (slotOf q ≠ .chain 1 ∧ slotOf q ≠ .chal 1 ∧ ∀ E, pin b h x q E = (·, E) <$> Comp.ask q) := by
  rcases q with (_ | _ | ⟨_ | i, _, _⟩ | _ | _) | (⟨_ | _ | i, _⟩ | _)
  all_goals first
    | exact .inl ⟨rfl, h, fun _ => rfl, fun _ e => e⟩
    | exact .inr (.inl ⟨rfl, x, fun _ => rfl, fun _ e => e⟩)
    | exact .inr (.inr ⟨by simp [slotOf], by simp [slotOf], fun _ => rfl⟩)

theorem slots_pin (P : Iop St Wit Coins Msg Part Leaf X) (b : Bool) (h : D) (x : X) {c : Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) α} {A : Set Slot} (hc : Comp.Slots slotOf c A)
    (E : 𝓛) : Comp.Slots slotOf (c.sim (pin b h x) E) (A \ {.chain 1, .chal 1}) := by
  induction hc generalizing E with
  | pure a A => exact .pure _ _
  | query q k A hq _ ih =>
    rw [Comp.sim_query]
    rcases pin_cases (P := P) b h x q with ⟨-, r, e, -⟩ | ⟨-, r, e, -⟩ | ⟨h1, h2, e⟩
    · rw [e]; exact (ih _ _).mono (by gcongr; exact Set.sdiff_subset)
    · rw [e]; exact (ih _ _).mono (by gcongr; exact Set.sdiff_subset)
    · rw [e]
      exact .query _ _ _ ⟨hq, by simp [h1, h2]⟩ fun r => (ih r E).mono (by
        rw [Set.diff_diff_comm])

theorem cost_pin (b : Bool) (h : D) (x : X) (q : (Q St Msg Leaf D)) (E : 𝓛) : (pin b h x q E).QBound 1 := by
  rcases q with (_ | _ | ⟨_ | i, _, _⟩ | _ | _) | (⟨_ | _ | i, _⟩ | _)
  all_goals first | exact .pure _ _ | exact (Comp.Cost.ask _).map _

open Classical in
theorem trace_pin (b : Bool) (t t' : P.Tape D) {c : Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) α} {A : Set Slot} (hc : Comp.Slots slotOf c A)
    (ht : ∀ q : (Q St Msg Leaf D), slotOf q ≠ .chain 1 → slotOf q ≠ .chal 1 → P.ans t' q = P.ans t q) (E : 𝓛) :
    (c.sim (pin b (at' t.2.1 1) (at' t.2.2.1 1)) E).trace (P.ans t') =
      (((c.trace (P.ans t)).1,
        (c.trace (P.ans t)).2.filter
          (fun e => slotOf e.1 = .chain 1 ∨ b ∧ slotOf e.1 = .chal 1) ++ E),
        (c.trace (P.ans t)).2.filter fun e => slotOf e.1 ≠ .chain 1 ∧ slotOf e.1 ≠ .chal 1) := by
  induction hc generalizing E with
  | pure a A => rfl
  | query q k A hq _ ih =>
    rw [Comp.sim_query]
    rcases pin_cases (P := P) b (at' t.2.1 1) (at' t.2.2.1 1) q with
      ⟨h1, r, e, hr⟩ | ⟨h1, r, e, hr⟩ | ⟨h1, h2, e⟩
    · rw [e, pure_bind, ih, Comp.trace, hr t rfl]; simp [h1]
    · rw [e, pure_bind, ih, Comp.trace, hr t rfl]; cases b <;> simp [h1]
    · rw [e, bind_map_left]
      show (fun o => (o.1, o.2 ++ [⟨q, P.ans t' q⟩])) (Comp.trace (P.ans t')
        ((k (P.ans t' q)).sim _ E)) = _
      rw [ih, Comp.trace, ht q h1 h2]; simp [h1, h2]

/-- Puts `h` in place of the chain value after round 0. -/
def Iop.setH (P : Iop St Wit Coins Msg Part Leaf X) (t : P.Tape D) (h : D) : P.Tape D :=
  (t.1, set' t.2.1 1 h, t.2.2)

theorem Iop.ex_setH (hn : 2 ≤ P.n) (F : Coins → P.Tape D → ℝ≥0∞) :
    (Ex (U (Coins × D)) fun ch => Ex (U (P.Tape D)) fun t => F ch.1 (P.setH t ch.2)) =
      Ex (U (P.Tape D)) fun t => Ex (U Coins) fun c => F c t := by
  have e := resample_lens (fun t : P.Tape D => at' t.2.1 1) P.setH
    (fun t a => at'_set'_same t.2.1 (by omega) a)
    (fun t a b => congrArg (fun f => (t.1, f, t.2.2)) (set'_set' t.2.1 1 a b))
    (fun t => congrArg (fun f => (t.1, f, t.2.2)) (set'_at' t.2.1 1))
  rw [Hidden.ex_comm (U (P.Tape D)) (U Coins), U, uniform_prod, ex_bind]
  refine ex_congr _ fun c _ => ?_
  conv_rhs => rw [← e]
  simp only [ex_map, ex_bind]

theorem Iop.mem_body_key (st w c) (h₀ : D) (t : P.Tape D) :
    ∀ e ∈ ((P.body st w c h₀).trace (P.ans t)).2,
      P.Key t e.1 ∨ ∃ x, e.1 = .inl (.leaf (2 ^ P.logN + x) (P.leaf st w c x)) := fun e he => by
  rw [P.trace_body] at he
  rcases List.mem_append.1 he with he | he
  · exact .inl ((P.mid_key st h₀ t _).1 e he)
  · simp only [List.mem_reverse, List.mem_map] at he
    obtain ⟨x, -, rfl⟩ := he
    exact .inr ⟨x, rfl⟩

theorem _root_.Sylvanite.Quantum.QClose.trans_symm {Q : Type} {R : Q → Type} [DecidableEq Q]
    [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {c₁ c₂ c₃ : Game R M α} {ε ε' L ψ}
    (h : QClose ε c₁ c₂ L ψ) (h' : QClose ε' c₃ c₂ L ψ) : QClose (ε + ε') c₁ c₃ L ψ := fun g hg =>
  ⟨(h g hg).1.trans ((add_le_add (h' g hg).2 le_rfl).trans_eq (by ring)),
    (h' g hg).1.trans ((add_le_add (h g hg).2 le_rfl).trans_eq (by ring))⟩

end Sylvanite.Nizk
