import Graupel.Adaptive.Keygen.Proof.Net.Transport
/-! # The code of one party in two setups, on exact draws: the relation of Proof.Net.Plan -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Exact
open Classical Finset Function Common
open Moulin.Engine (Setup Crs Got Sent PartyProg Coins scene)
open Graupel.Keygen.Program (rules)

/-- The law of a party's code up to its next message or its end. -/
def ahead {G : Setup} {α : Type} : PartyProg G α → PMF (Next G α)
  | .ret a => .pure (.inl a)
  | .coin n k => (unif (Fin (n + 1))).bind fun i => ahead (k i)
  | .ask (.draw l) k => (l.pmf true).bind fun z => ahead (k z)
  | .ask (.send m) k => .pure (.inr (m, k))
variable {N : ℕ} {C : Finset Party} {α α' : Type}
/-- The same, with a fresh value for a toss. -/
def aheadWith (p : PartyProg (Base N) α) : PMF (Next (Base N) α × Coins (Base N)) :=
  (ahead p).bind fun a => (unif (Coins (Base N))).map (a, ·)
/-- The two programs send alike messages on alike replies, and their results meet Rel. -/
inductive Sim (Rel : α → α' → Prop) : PartyProg (Base N) α → PartyProg (setup N C) α' → Prop
  | mk {p p'} (S : Next (Base N) α × Coins (Base N) → Next (setup N C) α' → Prop)
      (law : Coupled S 1 0 (aheadWith p) (ahead p'))
      (ends : ∀ a y b, S (.inl a, y) b → ∃ a', b = .inl a' ∧ Rel a a')
      (heads : ∀ m k y b, S (.inr (m, k), y) b → ∃ m' k', b = .inr (m', k') ∧ Heads m y m')
      (goes : ∀ m k y m' k', S (.inr (m, k), y) (.inr (m', k')) → ∀ r r', Replies r r' → Sim Rel (k r) (k' r')) : Sim Rel p p'
/-- The relation on one step. -/
def Steps (Rel : α → α' → Prop) : Next (Base N) α × Coins (Base N) → Next (setup N C) α' → Prop
  | (.inl a, _), .inl a' => Rel a a'
  | (.inr (m, k), y), .inr (m', k') => Heads m y m' ∧ ∀ r r', Replies r r' → Sim Rel (k r) (k' r')
  | _, _ => False
theorem Sim.law {Rel : α → α' → Prop} {p : PartyProg (Base N) α} {p' : PartyProg (setup N C) α'} (h : Sim Rel p p') :
    Coupled (Steps Rel) 1 0 (aheadWith p) (ahead p') := by
  obtain ⟨S, law, ends, heads, goes⟩ := h
  refine law.mono ?_ le_rfl le_rfl
  rintro ⟨a | ⟨m, k⟩, y⟩ b e
  · obtain ⟨a', rfl, r⟩ := ends a y b e; exact r
  · obtain ⟨m', k', rfl, r⟩ := heads m k y b e; exact ⟨r, goes m k y m' k' e⟩
theorem Sim.of_law {Rel : α → α' → Prop} {p : PartyProg (Base N) α} {p' : PartyProg (setup N C) α'}
    (h : Coupled (Steps Rel) 1 0 (aheadWith p) (ahead p')) : Sim Rel p p' := by
  refine .mk _ h (fun a y b e => ?_) (fun m k y b e => ?_) fun m k y m' k' e => e.2
  · rcases b with a' | b; exacts [⟨a', rfl, e⟩, e.elim]
  · rcases b with a' | ⟨m', k'⟩; exacts [e.elim, ⟨m', k', rfl, e.1⟩]
end Graupel.Adaptive.Keygen.Net.Exact
