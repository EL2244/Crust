import ExactSeeds.Robust.Statement.Keys
import ExactSeeds.Robust.Witness.IdealGames
/-! # The robust form over the ideal engine: the game with many keys is played, and the count of starts -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset
open Common hiding law
open ExactSeeds.Witness (heavy)

section Under
variable (W : World) (Γ : Profile) (ρ : Rule)
/-- The asks of a forger for one key, sent under the first key. -/
def underFirst : (x : W.Q ⊕ Ask Γ ρ) →
    Prog (W.Q ⊕ Keys.KeyAsk Γ ρ) (Two W.R fun _ => Keys.KeyAnswer ρ) (Two W.R (fun _ => Answer ρ) x)
  | .inl y => call (R := Two W.R fun _ : Keys.KeyAsk Γ ρ => Keys.KeyAnswer ρ) (Sum.inl y)
  | .inr x => (fun | .inner y => y | _ => .refused) <$>
      call (R := Two W.R fun _ : Keys.KeyAsk Γ ρ => Keys.KeyAnswer ρ) (Sum.inr (.under 0 x))
/-- A forger for one key as a forger for many: it has one key made and stored. -/
def oneKey (B : Forger W Γ ρ) : Keys.Forger W Γ ρ := do
  let k ← call (R := Two W.R fun _ : Keys.KeyAsk Γ ρ => Keys.KeyAnswer ρ) (Sum.inr .generate)
  let _ ← call (R := Two W.R fun _ : Keys.KeyAsk Γ ρ => Keys.KeyAnswer ρ) (Sum.inr (.store 0))
  match k with
  | .key pk => (0, ·) <$> (B pk).via (underFirst W Γ ρ)
  | _ => pure (0, [], heavy)
theorem keys_oneKey (C : Finset (Fin Γ.N)) (cap : ℕ) (strong : Bool) (B : Forger W Γ ρ) :
    Keys.game W Γ ρ C cap strong (oneKey W Γ ρ B) = Robust.game W Γ ρ C cap strong B := by
  have e (a : Rho × Mat) (s : Pair) (st) : ((B (a, image a.2 s)).via (underFirst W Γ ρ)).serve (Keys.own W Γ ρ C cap)
      [⟨a, s, some true, st⟩] = (fun r => (r.1, [⟨a, s, some true, r.2⟩])) <$> (B (a, image a.2 s)).serve
        (host Γ ρ C cap (fun y => call y) W.hash (a, image a.2 s) (trueValues Γ.N ρ Γ.σ a.2 s)) st := by
    rw [serve_via]
    refine (serve_abs (fun st => [(⟨a, s, some true, st⟩ : Keys.KeyRec Γ ρ)]) (fun x st => ?_) _ _).symm
    cases x with
    | inl y => simp [underFirst, Keys.own, host]
    | inr x => simp [underFirst, Keys.own]
  simp only [Keys.game, Robust.game, oneKey, serve_seq, serve_call, Keys.own, bind_assoc, pure_bind, List.nil_append,
    List.getElem?_cons_zero, List.set_cons_zero, serve_map, e, bind_map_left]
end Under
/-- The game with many keys is won by a forger with no bound on its work, and its ordinary form is lost on a signed message. -/
theorem keys_won_and_lost (H : Bytes → Out) (e : Rho → Mat) (ρ : Rule) (z : ρ.Z) (m : Bytes) (strong : Bool) :
    (World.plain H e).Pr (Keys.game _ Play.four ρ ({3} : Finset (Fin 4)) 1 strong (oneKey _ _ _ (Play.picker H e [] m))) = 1 ∧
    (World.plain H e).Pr (Keys.game _ Play.four ρ ({3} : Finset (Fin 4)) 1 false
      (oneKey _ _ _ (Play.picker H e (Play.twoStarts z m) m))) = 0 := by
  rw [keys_oneKey, keys_oneKey]
  exact ⟨games_won H e _ ρ _ 1 strong m, (signed_message_lost H e ρ z m).1⟩
section Count
open Function Robust.Proof Play
/-- Among four holders with the corrupt one outside the online set, two honest starts on one request leave the message unsigned. -/
theorem two_starts_not_signed {τ : Type} {ρ : Rule} {up : (y : Empty) → Prog Empty (fun _ => Unit) Unit}
    {hash : Bytes → Prog Empty (fun _ => Unit) Out} {pk : Online.Key} {val : Values Empty (fun _ => Unit) 4 ρ τ}
    (z : ρ.Z) (m : Bytes) (x : τ) :
    2 * four.f + 1 - #({3} : Finset (Fin 4)) = 2 ∧
    Does (fun s => s.signed = [] ∧ (∃ y ∈ (s.party (0 : Fin 4)).runs, y.req = request {0, 1, 2} m) ∧
        (∃ y ∈ (s.party (1 : Fin 4)).runs, y.req = request {0, 1, 2} m))
      ((play (opening z m m ++ [.start (0 : Fin 4) (request {0, 1, 2} m), .start (1 : Fin 4) (request {0, 1, 2} m)])).serve
        (host four ρ ({3} : Finset (Fin 4)) 1 up hash pk val) (State.start x)) := by
  have nq (s : State four τ) (h : (s.party (2 : Fin 4)).runs = []) : ¬ Quorum ({3} : Finset (Fin 4)) s (request {0, 1, 2} m) := fun q => by
    refine absurd (q.trans (card_le_card (t := ({0, 1} : Finset (Fin 4))) fun j hj => ?_)) (by decide)
    have a := (mem_filter.1 hj).1
    have b := (mem_filter.1 hj).2
    rcases (by decide : ∀ j : Fin 4, j ∈ ({0, 1, 2} : Finset (Fin 4)) → j = 2 ∨ j ∈ ({0, 1} : Finset (Fin 4))) j a with rfl | o
    · rcases b with b | ⟨y, hy, -⟩
      · exact absurd b (by decide)
      · rw [h] at hy; cases hy
    · exact o
  refine ⟨by decide, play_append (opened (.inl rfl) z m m x) fun s o => play_cons (does_wait (by decide)
    (mayStart o.prep o.first (by decide) (by decide)) (nq _ o.third.2)) ?_⟩
  rintro _ rfl
  refine play_cons (does_wait (by decide) (mayStart o.prep o.second (by decide) (by decide)) (nq _ o.third.2)) ?_
  rintro _ rfl
  exact ⟨o.signed, mem_startAt _ _, mem_startAt _ _⟩
end Count
end ExactSeeds.Robust.Witness
