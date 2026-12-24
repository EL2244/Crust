import ExactSeeds.Robust.Witness.IdealPlay
import ExactSeeds.Witness.RunsGames
/-! # The robust form: the games can be won, and the ordinary game is lost on a signed message -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open ExactSeeds.Witness (Verifies accepts_fixed pick pick_verifies mem_seq mem_pure mem_map pr_one pr_zero)
namespace Play
theorem of_leaves {α : Type} {P : α → Prop} {p : Prog Empty (fun _ => Unit) α} (h : Leaves P p) : ∀ x ∈ (law p).support, P x := by
  induction p with
  | ret a => intro x hx; obtain rfl := mem_pure hx; exact h
  | draw l k ih => intro x hx; rw [Prog.draw_eq] at hx; obtain ⟨a, -, hx⟩ := mem_seq hx; exact ih a (h a) x hx
  | ask x => exact x.elim
/-- What a result of the game says: for some matrix and short key, the verdict on an output and a last state of the forger's run. -/
theorem mem_game {H : Bytes → Out} {e : Rho → Mat} {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)} {cap : ℕ} {strong : Bool}
    {B : Forger (.plain H e) Γ ρ} {x : Prop} (h : x ∈ (law (game (.plain H e) Γ ρ C cap strong B)).support) :
    ∃ (a : Rho × Mat) (s : Pair), (size s.1 ≤ 4 ∧ size s.2 ≤ 4) ∧ ∃ r ∈ (law ((B (a, image a.2 s)).serve
      (host Γ ρ C cap (fun y => call (R := fun _ : Empty => Unit) y) (fixedHash H) (a, image a.2 s)
        (trueValues Γ.N ρ Γ.σ a.2 s)) (State.start (Held.empty ρ)))).support,
      (x ↔ Verifies H (.of a (image a.2 s)) r.1.1 r.1.2 ∧ if strong then r.1 ∉ r.2.given else r.1.1 ∉ r.2.signed) := by
  obtain ⟨a, -, h⟩ := mem_seq h
  obtain ⟨s, hs, h⟩ := mem_seq h
  obtain ⟨⟨⟨m, σ⟩, st⟩, hr, h⟩ := mem_seq h
  obtain ⟨b, hb, h⟩ := mem_seq h
  replace hs : s ∈ Stock.key.support := Env.law_sample Env.closed Stock.key ▸ hs
  obtain rfl := mem_pure ((congrArg (fun p => b ∈ (law p).support) (accepts_fixed H _ m σ)).mp hb)
  exact ⟨a, s, Stock.key_short hs, _, hr, (mem_pure h).to_iff⟩
/-- The forger that makes the asks `l`, and then picks a valid signature on `m` with no bound on its work. -/
def picker (H : Bytes → Out) (e : Rho → Mat) {Γ : Profile} {ρ : Rule} (l : List (Ask Γ ρ)) (m : Bytes) : Forger (.plain H e) Γ ρ :=
  fun pk => (fun _ => (m, pick H pk m)) <$> play l
/-- A result of the game against this forger, from a fact on the states that its asks leave. -/
theorem picker_state {H : Bytes → Out} {e : Rho → Mat} {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)} {cap : ℕ} {strong : Bool}
    {l : List (Ask Γ ρ)} {m : Bytes} {x : Prop} {P : State Γ (Held ρ) → Prop}
    (p : ∀ pk val, Does P ((play l).serve (host Γ ρ C cap (fun y => call (R := fun _ : Empty => Unit) y) (fixedHash H) pk val)
      (State.start (Held.empty ρ)))) (h : x ∈ (law (game (.plain H e) Γ ρ C cap strong (picker H e l m))).support) :
    ∃ st σ, P st ∧ (x ↔ if strong then (m, σ) ∉ st.given else m ∉ st.signed) := by
  obtain ⟨a, s, hs, r, hr, k⟩ := mem_game h
  erw [picker, serve_map] at hr
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hr
  exact ⟨y.2, _, of_leaves (p _ _) _ hy, k.trans (and_iff_right (pick_verifies H a hs.1 hs.2 m))⟩
/-- A result of the game against this forger after two starts on `m`. -/
theorem picker_ends {H : Bytes → Out} {e : Rho → Mat} {ρ : Rule} {z : ρ.Z} {m m' : Bytes} {strong : Bool} {x : Prop} (h : x ∈ (law
    (game (.plain H e) four ρ ({3} : Finset (Fin 4)) 1 strong (picker H e (twoStarts z m) m'))).support) :
    x ↔ strong = true ∨ m' ≠ m := by
  obtain ⟨st, σ, ⟨-, sg, gv, -⟩, k⟩ := picker_state (fun _ _ => twoStarts_signs z m _) h
  rw [k]
  cases strong
  · simpa using (sg m').not
  · simp [gv]
end Play
open Play

variable (H : Bytes → Out) (e : Rho → Mat)
/-- Witness: under every hash, profile and corrupt set, a forger with no bound on its work that asks nothing wins both games with
certainty. -/
theorem games_won (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (strong : Bool) (m : Bytes) :
    (World.plain H e).Pr (game _ Γ ρ C cap strong (picker H e [] m)) = 1 := by
  refine pr_one fun x hx => ?_
  obtain ⟨a, s, hs, r, hr, k⟩ := mem_game hx
  obtain rfl := mem_pure hr
  exact k.2 ⟨pick_verifies H a hs.1 hs.2 m, by cases strong <;> simp [State.start]⟩
variable (ρ : Rule) (z : ρ.Z) (m : Bytes)
/-- Witness: among four holders with one corrupt, after two honest starts on a message, a valid signature on this message loses the
ordinary game. It wins the strong game, since no party has entered the round of Release. -/
theorem signed_message_lost :
    (World.plain H e).Pr (game _ four ρ ({3} : Finset (Fin 4)) 1 false (picker H e (twoStarts z m) m)) = 0 ∧
    (World.plain H e).Pr (game _ four ρ ({3} : Finset (Fin 4)) 1 true (picker H e (twoStarts z m) m)) = 1 :=
  ⟨pr_zero fun _ hx k => by simpa using (picker_ends hx).1 k, pr_one fun _ hx => (picker_ends hx).2 (.inl rfl)⟩
/-- Witness: after the same starts, a valid signature on another message wins both games. -/
theorem other_message_won (strong : Bool) {m' : Bytes} (hm : m' ≠ m) :
    (World.plain H e).Pr (game _ four ρ ({3} : Finset (Fin 4)) 1 strong (picker H e (twoStarts z m) m')) = 1 :=
  pr_one fun _ hx => (picker_ends hx).2 (.inr hm)
end ExactSeeds.Robust.Witness
