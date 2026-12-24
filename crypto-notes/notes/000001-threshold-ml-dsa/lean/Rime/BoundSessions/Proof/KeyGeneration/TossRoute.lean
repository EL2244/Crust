import Rime.BoundSessions.Proof.KeyGeneration.TossHost
import Rime.Proof.KeyGeneration.TossRoute
open Common.Hop
namespace Rime.BoundSessions.Keygen.Toss
export Rime.Keygen.Toss (Arg At Data Fun Keeps Pnt Row Spot Tagged digs keeps_curried keeps_of mask noDraw_digs)
end Rime.BoundSessions.Keygen.Toss
noncomputable section
namespace Rime.BoundSessions.Keygen.Toss
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G}
abbrev Low₀ (T : Signer G) := Ora T ⊕ Cell G
abbrev On (T : Signer G) (A : Type) := Tagged (Below T) (Data G) A (Key × Dig)
abbrev low (T : Signer G) : (z : Low₀ T) → PMF (Below T z) := laws Ora.law Cell.law
abbrev law (T : Signer G) (A : Type) : (z : Low₀ T ⊕ A) → PMF (Two (Below T) (fun _ => Key × Dig) z) := laws (low T) fun _ => unif _
abbrev coin (pid : Dig) (j : Party G) (c : Key) : Low₀ T := .inl (.h (.coin pid j c))
def through (L : List (Party G)) : (z : Low₀ T ⊕ Data G × Row G) → Prog _ (On T (Spot G)) (On T (Row G) z)
  | .inl z => call (Sum.inl z)
  | .inr (p, U, c) => if U = p.2.1 then digs (fun j => call (Sum.inl (coin p.1 j (c j)))) L >>= fun d =>
      call (Sum.inr (p, .inr (mask L c, d))) else call (Sum.inr (p, .inl (U, c)))
theorem noDraw_through (L : List (Party G)) (z) : NoDraw (through (T := T) L z) := by
  rcases z with z | ⟨p, U, c⟩
  · exact noDraw_call _
  · simp only [through]; split
    exacts [noDraw_bind (noDraw_digs (by exact fun _ _ => trivial) _) fun _ => noDraw_call _, noDraw_call _]
abbrev Side (T : Signer G) := Low₀ T ⊕ Data G × Spot G
abbrev Toward (T : Signer G) := Prog (Pnt ⊕ Side T) (Two (fun _ => Dig × Fun G) (On T (Spot G)))
abbrev side (z : Side T) : Toward T (On T (Spot G) z) := call (Sum.inr z)
abbrev game (x : Pnt) : Toward T (Dig × Fun G) := call (Sum.inl x)
def toward (j : Party G) (L : List (Party G)) :
    (z : Low₀ T ⊕ Data G × Row G) → Toward T (On T (Row G) z)
  | .inl (.inl (.h (.coin pid i c))) => if i = j then (·.1) <$> game (pid, c) else side (.inl (coin pid i c))
  | .inl z => side (.inl z)
  | .inr (p, U, c) => if U = p.2.1 then digs (fun i => side (.inl (coin p.1 i (c i)))) L >>= fun d =>
      (fun r => r.2 (p, mask (j :: L) c, d)) <$> game (p.1, c j) else side (.inr (p, .inl (U, c)))
theorem cases_low (z : Low₀ T) : (∃ pid i c, z = coin pid i c) ∨ ∀ pid i c, z ≠ coin pid i c := by
  by_cases h : ∃ pid i c, z = coin pid i c
  exacts [.inl h, .inr fun a b c e => h ⟨a, b, c, e⟩]
theorem toward_other (j L) {z : Low₀ T} (h : ∀ pid i c, z ≠ coin pid i c) : toward j L (.inl z) = side (.inl z) := by
  rcases z with (x | _ | _ | _) | _ <;> try rfl
  cases x <;> first | rfl | exact (h _ _ _ rfl).elim
theorem noDraw_toward (j L) (z) : NoDraw (toward (T := T) j L z) := by
  rcases z with z | ⟨p, U, c⟩
  · rcases cases_low z with ⟨pid, i, c, rfl⟩ | h
    · simp only [toward]; split
      exacts [noDraw_map _ (noDraw_call _), noDraw_call _]
    · rw [toward_other j L h]; exact noDraw_call _
  · simp only [toward]; split
    exacts [noDraw_bind (noDraw_digs (by exact fun _ _ => trivial) _) fun _ => noDraw_map _ (noDraw_call _), noDraw_call _]

variable {I : Type}
abbrev Apart' (T : Signer G) (I : Type) : (Side T ⊕ Pnt) ⊕ (_ : I) × Arg G → Type := Two (Two (On T (Spot G)) fun _ => Dig) fun _ => Key × Dig
def place (j : Party G) (key : Arg G → I × Arg G) : (z : Side T) → (z' : (Side T ⊕ Pnt) ⊕ (_ : I) × Arg G) × (Apart' T I z' → On T (Spot G) z)
  | .inl (.inl (.h (.coin pid i c))) => if i = j then ⟨.inl (.inr (pid, c)), id⟩ else ⟨.inl (.inl (.inl (coin pid i c))), id⟩
  | .inr (p, .inr a) => ⟨.inr ⟨(key (p, a)).1, (key (p, a)).2⟩, id⟩
  | z => ⟨.inl (.inl z), id⟩
theorem place_other (j) (key : Arg G → I × Arg G) {z : Low₀ T} (h : ∀ pid i c, z ≠ coin pid i c) :
    place j key (.inl z) = ⟨.inl (.inl (.inl z)), id⟩ := by
  rcases z with (x | _ | _ | _) | _ <;> try rfl
  cases x <;> first | rfl | exact (h _ _ _ rfl).elim
theorem place_cases (j) (key : Arg G → I × Arg G) (z : Side T) : place j key z = ⟨.inl (.inl z), id⟩ ∨
    (∃ pid c, ∃ e : z = .inl (coin pid j c), place j key z = ⟨.inl (.inr (pid, c)), fun v => e ▸ v⟩) ∨
    ∃ p a, ∃ e : z = .inr (p, .inr a), place j key z = ⟨.inr ⟨(key (p, a)).1, (key (p, a)).2⟩, fun v => e ▸ v⟩ := by
  rcases z with z | ⟨p, a | a⟩
  · rcases cases_low z with ⟨pid, i, c, rfl⟩ | h
    · by_cases e : i = j
      · subst e; exact .inr (.inl ⟨pid, c, rfl, if_pos rfl⟩)
      · exact .inl (if_neg e)
    · exact .inl (place_other j key h)
  · exact .inl rfl
  · exact .inr (.inr ⟨p, a, rfl, rfl⟩)
abbrev Three (T : Signer G) (I : Type) : Side T ⊕ Pnt ⊕ I → Type := Two (On T (Spot G)) (Two (fun _ => Dig) fun _ => Fun G)
def assoc : (z : (Side T ⊕ Pnt) ⊕ I) → (z' : Side T ⊕ Pnt ⊕ I) × (Three T I z' → Two (Two (On T (Spot G)) fun _ => Dig) (fun _ => Fun G) z)
  | .inl (.inl z) => ⟨.inl z, id⟩ | .inl (.inr x) => ⟨.inr (.inl x), id⟩ | .inr i => ⟨.inr (.inr i), id⟩
def spread (j : Party G) (key : Arg G → I × Arg G) (z : Side T) : Prog _ (Three T I) (On T (Spot G) z) :=
  (((place j key z).2 <$> call (place j key z).1).via (curried (W := fun _ => Arg G) (U := fun _ _ => Key × Dig))).via
    fun z => (assoc z).2 <$> call (assoc z).1
theorem keeps_spread (tl : Tools) (j : Party G) {key : Arg G → I × Arg G} (inj : Injective key) :
    Keeps (law T _) (laws (law T _) (laws (fun _ => unif Dig) fun _ : I => unif (Fun G))) (spread j key) := by
  refine ((keeps_of tl (ν' := laws (laws (law T _) fun _ => unif Dig) fun _ => unif _) (place j key) (fun z z' e => ?_) fun z => ?_).comp
    (keeps_curried tl _)).comp (keeps_of tl assoc ?_ ?_)
  · dsimp only at e
    rcases place_cases j key z with h | ⟨_, _, rfl, h⟩ | ⟨_, _, rfl, h⟩ <;>
      rcases place_cases j key z' with h' | ⟨_, _, rfl, h'⟩ | ⟨_, _, rfl, h'⟩ <;> rw [h, h'] at e <;> simp at e
    · exact e
    · rw [e.1, e.2]
    · have := inj (Prod.ext e.1 e.2); simp_all
  · rcases place_cases j key z with h | ⟨_, _, rfl, h⟩ | ⟨_, _, rfl, h⟩ <;> rw [h] <;> exact PMF.map_id _
  · rintro ((a | a) | a) ((b | b) | b) e <;> simp_all [assoc]
  · rintro ((a | a) | a) <;> exact PMF.map_id _
theorem noDraw_spread (j : Party G) (key : Arg G → I × Arg G) (z : Side T) : NoDraw (spread j key z) :=
  noDraw_via (noDraw_via (noDraw_map _ (noDraw_call _)) fun | .inl _ => fun _ => trivial | .inr _ => fun _ => trivial)
    fun _ => noDraw_map _ (noDraw_call _)
variable (g : (z : Side T ⊕ Pnt ⊕ I) → Three T I z) (j : Party G) (key : Arg G → I × Arg G)
theorem spread_coin (pid c) : Hop.eval g (spread j key (.inl (coin pid j c))) = g (.inr (.inl (pid, c))) := by
  rw [spread, show place j key (.inl (coin pid j c)) = _ from if_pos rfl]; rfl
theorem spread_ne {i : Party G} (h : i ≠ j) (pid c) : Hop.eval g (spread j key (.inl (coin pid i c))) = g (.inl (.inl (coin pid i c))) := by
  rw [spread, show place j key (.inl (coin pid i c)) = _ from if_neg h]; rfl
theorem spread_other {z : Low₀ T} (h : ∀ pid i c, z ≠ coin pid i c) : Hop.eval g (spread j key (.inl z)) = g (.inl (.inl z)) := by
  rw [spread, place_other j key h]; rfl
end Rime.BoundSessions.Keygen.Toss
