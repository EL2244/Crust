import Graupel.Flat.Proof.Plan.Order
import Graupel.Proof.Top.OutCoins
import Graupel.Proof.Top.OutMu
open Common.Hop
/-! # Flat Graupel: routes through the game's code -/
noncomputable section
namespace Graupel.Flat.Outside
open Classical Function Common Common.Threshold
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc)
variable {Z Z' β σ : Type} {V : Z → Type} {V' : Z' → Type}

instance : ∀ z : Oracle, Countable z.Ans := by
  rintro (((((_ | _) | _) | (_ | _ | _)) | (_ | _ | _ | _ | _)) | _) <;> infer_instance
instance : ∀ x : PrfInput, Countable x.Ans := by
  rintro (⟨_, _, _ | _ | _ | _ | _, _⟩ | ⟨_, _, _ | _, _⟩) <;> infer_instance
instance : ∀ c : Cell, Countable c.Ans := by rintro (_ | _) <;> infer_instance
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The board, the dealer's keys and the state of the answers. -/
abbrev Scene (σ : Type) := Board F T N × Keys × σ
abbrev Player := Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)
def conf (g : Scene F T N σ) : Config (scheme F T N) := ⟨g.1.1, g.1.2, g.2.1⟩
section
variable (ora : (z : Oracle) → Prog Z V z.Ans) (answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ))
def opening (u : σ) : Prog Z V (Given E × Scene F T N σ) :=
  (fun d => let y := begin F T N C d.1 d.2.1; (y.1, y.2, d.2.2, u)) <$> (deal F T N).via ora
def host : (x : Move (scheme F T N)) → Scene F T N σ → Prog Z V (x.Reply × Scene F T N σ) :=
  hosting F T N ora fun _ run s x u =>
    (fun y => (y.1, u.1, y.2)) <$> (step (.own s.secrets) s run x).serve (answer s.secrets) u.2
/-- The run of the game with the answers answer from the state u, and the last step last. -/
def run (u : σ) (last : Forgery types → Scene F T N σ → Prog Z V β) (A : Player F T N) : Prog Z V β :=
  play (opening F T N C ora u) (host F T N ora answer) last A
/-- A step on a command or a message. -/
def moved (s : State E) (r : ℕ) (x : Command types ⊕ Input) : Code E (Output × State E) :=
  (input s.secrets x).elim (pure (.refused, s)) (step (.own s.secrets) s r)
def Allowed (w : Log (scheme F T N)) (i : Party) (r : ℕ) (x : Command types ⊕ Input) : Prop :=
  ¬ w.Corrupt i ∧ (model F T N).allows w i r x ∧ (x.isLeft → ∀ t, ¬ w.Started i r t)
def after (g : Board F T N) (i : Party) (r : ℕ) (x : Command types ⊕ Input) (y : Output × State E) : Board F T N :=
  (g.1.add (.step i r x y.1 (notes y.1)), update g.2 i y.2)
theorem host_step (i r x) (g : Scene F T N σ) : host F T N ora answer (.step i r x) g = if Allowed F T N g.1.1 i r x then
      (fun y => (some (y.1.1, notes y.1.1), after F T N g.1 i r x y.1, g.2.1, y.2)) <$>
        (moved (g.1.2 i) r x).serve (answer (g.1.2 i).secrets) g.2.2
    else pure (none, g) := by
  obtain ⟨⟨w, s⟩, κ, u⟩ := g
  by_cases h : Allowed F T N w i r x
  · refine (if_pos h).trans (Eq.trans ?_ (if_pos h).symm)
    simp only [moved]
    cases input (s i).secrets x
    · rfl
    · exact map_twice ..
  · exact (if_neg h).trans (if_neg h).symm
variable (r : (z : Z) → Prog Z' V' (V z))
theorem opening_via (u : σ) : (opening F T N C ora u).via r = opening F T N C (fun z => (ora z).via r) u := by
  simp only [opening, Hop.via_map, via_twice]
theorem verdict_via (f g) : (verdict F T N ora f g).via r = verdict F T N (fun z => (ora z).via r) f g := by
  simp only [verdict, Hop.via_map, via_twice]
theorem host_via (x g) : (host F T N ora answer x g).via r =
    host F T N (fun z => (ora z).via r) (fun p x u => (answer p x u).via r) x g := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact Hop.via_map ..
  · rw [host_step, host_step]
    split_ifs
    · exact (Hop.via_map ..).trans (congrArg _ (Hop.via_serve ..))
    · rfl
  · rfl
  · exact x.elim
theorem run_via (u : σ) (last : Forgery types → Scene F T N σ → Prog Z V β) (A) : (run F T N C ora answer u last A).via r =
    run F T N C (fun z => (ora z).via r) (fun p x u => (answer p x u).via r) u (fun f g => (last f g).via r) A := by
  simp only [run, via_play, opening_via, host_via]
theorem keyed_via (hidden : (c : PrfCall) → Prog Z V c.Ans) (p j x) :
    (keyed F C hidden p j x).via r = keyed F C (fun c => (hidden c).via r) p j x := by
  simp only [keyed, via_ite, Hop.via_pure]
theorem listing_via (hidden : (c : PrfCall) → Prog Z V c.Ans) (p x l) : (listing F C ora hidden p x l).via r =
    listing F C (fun z => (ora z).via r) (fun c => (hidden c).via r) p x l := by
  cases x <;> simp only [listing, Hop.via_map, Hop.via_pure, keyed_via]
end
theorem playing_run {Q' α : Type} {R' : Q' → Type} (ν : (z : Z) → PMF (V z))
    (ora : (z : Oracle) → Prog (Q' ⊕ Z) (Two R' V) z.Ans)
    (answer : Secrets → (x : Call E) → σ → Prog (Q' ⊕ Z) (Two R' V) (x.Ans × σ)) (start : σ)
    (last : Forgery types → Config (scheme F T N) → σ → Prog (Q' ⊕ Z) (Two R' V) α) (A : Player F T N) :
    (playing F T N C ν ora answer start last).run A () =
      aside ν (run F T N C ora answer start (fun f g => last f (conf F T N g) g.2.2) A) := rfl
end Graupel.Flat.Outside
