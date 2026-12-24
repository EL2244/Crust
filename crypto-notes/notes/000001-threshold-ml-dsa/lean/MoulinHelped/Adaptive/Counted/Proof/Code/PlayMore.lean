-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.PlayMore`.
import Cost.Proof.ShapeDep
import MoulinHelped.Adaptive.Counted.Proof.Code.Play
open Common Cost MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {α γ γ' O Q A : Type} {R : Q → Type} {β : ℕ} {E : Library} {get : (x : Q) → A → R x} {t : Task G} {o : O}
  {rQ : _root_.Cost.Rep Q} {rA : _root_.Cost.Rep A} {v : Val} {c c' c'' c₁ c₂ c₃ c₄ c₅ : Code} {a b k m n m₁ m₂ m₃ m₄ m₅ : ℕ} {r' : _root_.Cost.Rep γ'}

theorem twin_zero : twin 0 (num 0) := ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩⟩
theorem vals_zero : vals 0 (num 0) := ⟨⟨fun _ => by rw [get_zero]; exact twin_zero, by decide⟩, fun _ _ => rfl⟩
instance : Blank vals 0 := ⟨vals_zero⟩
theorem entries_zero : (entries : _root_.Cost.Rep (Party G → Vals)) 0 (num 0) := ⟨fun _ => by rw [get_zero]; exact vals_zero, by decide⟩
theorem mostly_all {x : Vals} {w} (h : vals x w) : (mostly vals : _root_.Cost.Rep (Party G → Vals)) (fun _ => x) (pair w (num 0)) :=
  ⟨by have := h.1.2; simp only [Val.size]; norm_num at this ⊢; omega, fun j => by simpa [Val.snd, get_zero, Val.fst] using h⟩
theorem ev_mostly {x : Vals} (h : Ev E v x vals c m) :
    Ev E v (fun _ : Party G => x) (mostly vals) (.pair c (.num 0)) (m + 2) :=
  ((h.two (y := ()) (r' := fun _ u => u = num 0) (m' := 1) ⟨_, _, rfl, rfl, le_rfl⟩).as (by
    rintro _ ⟨_, _, rfl, g, rfl⟩; exact mostly_all g)).le (by omega)
theorem ev_vals0 : Ev E v (0 : Vals) vals (.num 0) 1 := ⟨_, _, rfl, vals_zero, le_rfl⟩
theorem ev_entry0 : Ev E v (0 : Party G → Vals) (mostly vals) (.pair (.num 0) (.num 0)) 3 := ev_mostly ev_vals0
theorem ev_deal0 : Ev E v (0 : Bool → Party G → Vals) (sides entries) (.pair (.num 0) (.num 0)) 3 :=
  ⟨_, _, rfl, ⟨entries_zero, entries_zero, rfl⟩, le_rfl⟩
theorem ev_seeds0 : Ev E v (fun _ : ℕ => (none : Option Pair)) (fits (2 ^ 26) (table (maybe (pairs 70)))) (.num 0) 1 :=
  ⟨_, _, rfl, ⟨fun _ => get_zero _, by decide⟩, le_rfl⟩
theorem ev_echo0 : Ev E v (∅ : Finset (Party G)) seatSet (.num 0) 1 := ⟨_, _, rfl, ⟨by simp [code], by simp⟩, le_rfl⟩
theorem ev_bool (x : Bool) : Ev E v x (sized 2) (.num x.toNat) 2 := ⟨_, _, rfl, ⟨rfl, by cases x <;> decide⟩, by cases x <;> decide⟩
theorem ev_other : Ev E v Step.other step (.num 0) 1 := ⟨_, _, rfl, ⟨by decide, rfl⟩, le_rfl⟩
theorem ev_lock : Ev E v Step.commit step (.pair (.num 1) (.num 0)) 4 := ⟨_, _, rfl, ⟨by decide, rfl⟩, by decide⟩

abbrev five (c₁ c₂ c₃ c₄ c₅ : Code) : Code := .pair c₁ (.pair c₂ (.pair c₃ (.pair c₄ (.pair c₅ (.num 0)))))
theorem ev_five {α₁ α₂ α₃ α₄ α₅ : Type} {x₁ : α₁} {x₂ : α₂} {x₃ : α₃} {x₄ : α₄} {x₅ : α₅} {r₁ r₂ r₃ r₄ r₅} {x : α} {s : _root_.Cost.Rep α}
    (h₁ : Ev E v x₁ r₁ c₁ m₁) (h₂ : Ev E v x₂ r₂ c₂ m₂) (h₃ : Ev E v x₃ r₃ c₃ m₃) (h₄ : Ev E v x₄ r₄ c₄ m₄) (h₅ : Ev E v x₅ r₅ c₅ m₅)
    (h : ∀ a b c d e, r₁ x₁ a → r₂ x₂ b → r₃ x₃ c → r₄ x₄ d → r₅ x₅ e → s x (tuple [a, b, c, d, e])) :
    Ev E v x s (five c₁ c₂ c₃ c₄ c₅) (m₁ + m₂ + m₃ + m₄ + m₅ + 6) :=
  ((h₁.two (h₂.two (h₃.two (h₄.two (h₅.two (y := ()) (r' := fun _ u => u = num 0) (m' := 1) ⟨_, _, rfl, rfl, le_rfl⟩))))).as (by
    rintro _ ⟨_, _, rfl, g₁, _, _, rfl, g₂, _, _, rfl, g₃, _, _, rfl, g₄, _, _, rfl, g₅, rfl⟩
    exact h _ _ _ _ _ g₁ g₂ g₃ g₄ g₅)).le (by omega)
abbrev bodyCode (c₁ c₂ c₃ c₄ c₅ c₆ : Code) : Code := .pair c₁ (five c₂ c₃ c₄ c₅ c₆)
theorem ev_fields {x : Message G} {c₆ m₆} (h₁ : Ev E v x.sum vals c₁ m₁) (h₂ : Ev E v x.toCoordinator vals c₂ m₂) (h₃ : Ev E v x.entry (mostly vals) c₃ m₃)
    (h₄ : Ev E v x.deal (sides entries) c₄ m₄) (h₅ : Ev E v x.seeds (fits (2 ^ 26) (table (maybe (pairs 70)))) c₅ m₅)
    (h₆ : Ev E v x.covered vals c₆ m₆) : Ev E v x body (bodyCode c₁ c₂ c₃ c₄ c₅ c₆) (m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + 7) :=
  ((h₁.two (ev_five (x := ()) (s := fun _ t => ∀ u, vals x.sum u → body x (pair u t)) h₂ h₃ h₄ h₅ h₆
    fun _ _ _ _ _ g₂ g₃ g₄ g₅ g₆ _ g₁ => ⟨_, _, _, _, _, _, rfl, g₁, g₂, g₃, g₄, g₅, g₆⟩)).as (by
    rintro _ ⟨_, _, rfl, g, g'⟩; exact g' _ g)).le (by omega)
theorem ev_body {x : Message G} (h₁ : Ev E v x.sum vals c₁ m₁) (h₂ : Ev E v x.toCoordinator vals c₂ m₂) (h₃ : Ev E v x.entry (mostly vals) c₃ m₃)
    (h₄ : Ev E v x.deal (sides entries) c₄ m₄) (h₅ : Ev E v x.seeds (fits (2 ^ 26) (table (maybe (pairs 70)))) c₅ m₅)
    (e : x.covered = 0 := by rfl) : Ev E v x body (bodyCode c₁ c₂ c₃ c₄ c₅ (.num 0)) (m₁ + m₂ + m₃ + m₄ + m₅ + 8) :=
  (ev_fields h₁ h₂ h₃ h₄ h₅ (e ▸ ev_vals0)).le (by omega)
theorem ev_sent {s : Outgoing G O} (h₁ : Ev E v (s.body o) body c₁ m₁) (h₂ : Ev E v s.echo seatSet c₂ m₂) (e : ∀ j ∈ s.echo, j ∈ seats t)
    (h₃ : Ev E v s.lists (sized a) c₃ m₃) (h₄ : Ev E v s.spread (sized b) c₄ m₄) (h₅ : Ev E v s.step step c₅ m₅)
    (g : (∀ y, s.holds y) ∧ s.shown = id := by exact ⟨fun _ => trivial, rfl⟩) :
    Ev E v s (sent t o) (five c₁ c₂ c₃ c₄ c₅) (m₁ + m₂ + m₃ + m₄ + m₅ + 6) :=
  ev_five h₁ h₂ h₃ h₄ h₅ fun _ _ _ _ _ g₁ g₂ g₃ g₄ g₅ => ⟨_, _, _, _, by rw [g₃.1, g₄.1]; rfl, g₁, g₂, e, g₅, .inl ⟨rfl, g⟩⟩
theorem ev_gatedSent {s : Outgoing G O} {c₆ m₆} (h₁ : Ev E v (s.body o) body c₁ m₁) (h₂ : Ev E v s.echo seatSet c₂ m₂) (e : ∀ j ∈ s.echo, j ∈ seats t)
    (h₃ : Ev E v s.lists (sized a) c₃ m₃) (h₄ : Ev E v s.spread (sized b) c₄ m₄) (h₅ : Ev E v s.step step c₅ m₅)
    (h₆ : Ev E v () (fun _ => gated s.holds s.shown) c₆ m₆) :
    Ev E v s (sent t o) (.pair c₁ (.pair c₂ (.pair c₃ (.pair c₄ (.pair c₅ c₆))))) (m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + 5) :=
  ((h₁.two (h₂.two (h₃.two (h₄.two (h₅.two h₆))))).as (by
    rintro _ ⟨_, _, rfl, g₁, _, _, rfl, g₂, _, _, rfl, g₃, _, _, rfl, g₄, _, _, rfl, g₅, g₆⟩
    exact ⟨_, _, _, _, by rw [g₃.1, g₄.1]; rfl, g₁, g₂, e, g₅, g₆⟩)).le (by omega)
abbrev blankBody : Code := bodyCode (.num 0) (.num 0) (.pair (.num 0) (.num 0)) (.pair (.num 0) (.num 0)) (.num 0) (.num 0)
theorem ev_body0 : Ev E v ({} : Message G) body blankBody 17 :=
  Ev.le (ev_body (x := {}) ev_vals0 ev_vals0 ev_entry0 ev_deal0 ev_seeds0) (by omega)
theorem ev_summed {x y : Vals} (h₁ : Ev E v x vals c₁ m₁) (h₂ : Ev E v y vals c₂ m₂) : Ev E v ({ sum := x, toCoordinator := y } : Message G) body
    (bodyCode c₁ c₂ (.pair (.num 0) (.num 0)) (.pair (.num 0) (.num 0)) (.num 0) (.num 0)) (m₁ + m₂ + 15) :=
  (ev_body h₁ h₂ ev_entry0 ev_deal0 ev_seeds0).le (by omega)
theorem ev_plain {f : O → Message G} (h : Ev E v (f o) body c m) : Ev E v ({ body := f } : Outgoing G O) (sent t o)
    (five c (.num 0) (.num 0) (.num 0) (.num 0)) (m + 12) :=
  (ev_sent h ev_echo0 (by simp) (ev_bool false) (ev_bool false) ev_other).le (by omega)
theorem ev_decide {P : Prop} {d : Decidable P} (h : Ev E v P (sized k) c m) : Ev E v (@decide P d) (sized k) c m :=
  h.as fun _ g => ⟨by rw [g.1]; by_cases e : P <;> simp [code, e], g.2⟩

namespace Plays
theorem listing {i : Party G} {s echo : Finset (Party G)} {x : O → Vals} {st : Step} (h₁ : Ev E v (i ∈ s) (sized k) c₁ m₁)
    (h₂ : i ∈ s → Ev E v (x o) vals c₂ m₂) (h₃ : Ev E v echo seatSet c₃ m₃) (e : ∀ j ∈ echo, j ∈ seats t) (h₄ : Ev E v st step c₄ m₄) :
    Plays β E get t o rQ rA v (MoulinHelped.Adaptive.listing i s echo x st : PartySteps G O Q R _) (sparse 0 vals)
      (.ite (head 1 0) (next (stay 0 (.comp .snd .snd))) (stay 2 (five
        (bodyCode (.num 0) (.num 0) (.pair (.ite c₁ c₂ (.num 0)) (.num 0)) (.pair (.num 0) (.num 0)) (.num 0) (.num 0)) c₃ c₁ (.num 0) c₄)))
      (2 * m₁ + m₂ + m₃ + m₄ + 60) :=
  (fly (f := fun _ l => .done l) (ev_sent (ev_body ev_vals0 ev_vals0 (ev_mostly (x := if i ∈ s then x o else 0) (h₁.branch (fun _ => test_zero)
      (fun g => (h₂ g).as fun _ u => by rwa [if_pos g]) fun g => ev_vals0.as fun _ u => by rwa [if_neg g]))
      ev_deal0 ev_seeds0) h₃ e (ev_decide h₁) (ev_bool false) h₄)
    fun z => done (m := 3) ⟨_, _, rfl, z.ok.2, le_rfl⟩).le (by omega)

end Plays
end MoulinHelped.Adaptive.Code
