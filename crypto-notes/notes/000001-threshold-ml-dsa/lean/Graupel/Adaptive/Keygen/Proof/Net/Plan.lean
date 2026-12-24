import Graupel.Adaptive.Keygen.Statement.Cell
import Common.Tools.Coupled
/-! # Key generation on the lattice engine under adaptive corruption: the code of one party in two setups

The code of a party does not read the set of corrupt parties. The relation Sim says so for the two setups that the split
compares. It also moves each toss: a fresh uniform value on the left meets the value that the party on the right draws. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common
open Moulin.Engine (Setup Crs Got Sent PartyProg Coins scene)
open Graupel.Keygen.Program (rules)

/-- The end of a party's code, or its next message with the code that follows. -/
abbrev Next (G : Setup) (α : Type) := α ⊕ Sent G × (Got G → PartyProg G α)
/-- The law of a party's code up to its next message or its end. -/
def ahead {G : Setup} {α : Type} : PartyProg G α → PMF (Next G α)
  | .ret a => .pure (.inl a)
  | .coin n k => (unif (Fin (n + 1))).bind fun i => ahead (k i)
  | .ask (.draw l) k => (l.pmf false).bind fun z => ahead (k z)
  | .ask (.send m) k => .pure (.inr (m, k))
variable {N : ℕ} {C : Finset Party} {α α' : Type}
/-- The same, with a fresh value for a toss. -/
def aheadWith (p : PartyProg (Base N) α) : PMF (Next (Base N) α × Coins (Base N)) :=
  (ahead p).bind fun a => (unif (Coins (Base N))).map (a, ·)
/-- Two messages are alike, each echo opens a toss, and y is the value that the second message carries for it. -/
structure Heads (m : Sent (Base N)) (y : Coins (Base N)) (m' : Sent (setup N C)) : Prop where
  body : m.body = body m'.body
  echo : m'.echo = m.echo
  opens : ∀ e ∈ m.echo, Opens e
  dealing : m'.dealing = 0
  coin : m.echo.isSome → ∃ x, m'.coin = some x ∧ y = coins x
/-- Two replies are alike, and nothing is dealt. -/
structure Replies (r : Got (Base N)) (r' : Got (setup N C)) : Prop where
  body : r'.body = body r.body
  held : r'.held = r.held
  given : r.given = 0 ∧ r'.given = 0
  g : r.g = 0 ∧ r'.g = 0
  coin : r.coin = coins r'.coin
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
/-- Both runs stop, or both pass with the same shares and outputs. -/
def Ended : Option (Ends N) → Option (Moulin.Engine.Kept (setup N C)) → Prop
  | none, none => True
  | some k, some k' => k.σ = k'.σ ∧ k.out = k'.out ∧ k.out.isSome
  | _, _ => False
/-- The code of party j from its first draws on. -/
def code (n : ℕ) (s : Crs (setup N C)) (j : Seat N) : PartyProg (setup N C) (Option (Moulin.Engine.Kept (setup N C))) :=
  Moulin.Engine.drawn (G := setup N C) j >>= fun x => ((scene (rules N N C 0 n) s (task _)).party j x).run
/-- **The transport.** The code in the two setups is alike, and it starts with a message that has no echo. -/
def Transports : Prop := ∀ (N : ℕ) (C : Finset Party) (n : ℕ) (s : Crs (setup N C)) (j : Seat N),
  Sim Ended (code 0 (string s) j) (code n s j) ∧ ∀ a ∈ (ahead (code n s j)).support, ∃ m k, a = .inr (m, k) ∧ m.echo = none
end Graupel.Adaptive.Keygen.Net
