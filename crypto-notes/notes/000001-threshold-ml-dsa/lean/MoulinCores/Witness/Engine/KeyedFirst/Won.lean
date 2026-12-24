import MoulinCores.Witness.Engine.Supply.Won
import MoulinCores.Proof.Engine.KeyedFirst.Calls

/-! # The game of the first kind on keys can be won -/
noncomputable section
namespace MoulinCores.Run.First.Keyed.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open Frame.Supply (Port)
open SeedEngine.Setup.Setting (Hedging)
open SeedEngine.Specified (Dealing)
open Bytewise (Wins)
open First.Swap (hosting play_eq)
open Run.Swap (lift aside_serve)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B : Type} {RB : B → Type} (ν : Vec 5 Short → PMF Pair) (N : Counts) {Y : Type} (show' : Vec 5 ℤ → PMF Y)
/-- A way to answer calls, beside a further family. -/
def beside {Q Q' U : Type} {A : Q → Type} {A' : Q' → Type} {V : U → Type} (g : (c : Q) → Prog Q' A' (A c)) : (c : Q ⊕ U) → Prog (Q' ⊕ U) (Two A' V) (Two A V c)
  | .inl c => (g c).via fun q => call (R := Two A' V) (.inl q)
  | .inr z => call (R := Two A' V) (.inr z)
variable (K B RB) in
/-- The forger of `Witness/Engine/First/Won`, as an adversary of the game on keys. -/
def thief : Caller K B RB (Bytes × Sig) := (Won.thief F (F.Dg × (p.Party → F.Mac)) fun z : K.Post B => z.port.Ans RB).via fun
  | .inl z => call (R := Reply K RB) (.inl z)
  | .inr x => call (R := Reply K RB) (.inr (.inl x))
/-- It meets no key of the steps after the message, so the run on keys is the underlying game for it. -/
theorem thief_eq : Prod.fst <$> run panel L ν N show' (fun _ => thief K B RB) =
    (play panel N ν (barred K L B RB) show' fun _ => Won.thief F _ _).via fun c => call (R := L.Ans RB) (.inl c) := by
  have out {U : Type} {V : U → Type} (μ : (y : U) → PMF (V y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ U) (Two A V) γ) :
      f <$> aside μ x = aside μ (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  have across {U : Type} {V : U → Type} (μ : (y : U) → PMF (V y)) {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {γ : Type} (g : (c : Q) → Prog Q' A' (A c))
      (x : Prog (Q ⊕ U) (Two A V) γ) : (aside μ x).via g = aside μ (x.via (beside g)) := by
    rw [aside, aside, via_map, via_serve, serve_via]
    congr; funext c T
    rcases c with c | z
    · simp only [keeps, beside, via_map, via_call, serve_via, serve_call]
      rw [serve_still call, via_self]
    · simp only [beside, serve_call, keeps]
      split <;> rfl
  rw [run_eq, play_eq, out, out, across, across]
  congr 2
  simp only [_root_.map_bind, via_bind, via_sample, via_accepts', via_pure, map_pure]
  refine congrArg _ (funext fun key => congrArg _ (funext fun o => ?_))
  simp only [thief, Won.thief, via_bind, via_call, serve_seq, serve_call, running, turn, plain, hosting, LawfulMonad.bind_assoc, bind_map_left]
  refine congr (congrArg _ (congrArg (via · _) ?_)) (funext fun r => ?_)
  · funext c; rcases c with (_ | _) | _ <;> rfl
  · obtain ⟨_ | k, s⟩ := r <;> rfl
/-- **Control: the game on keys can be won,** on a KEM and on keys from a dealer, for each panel, frame, supply, corrupt set, rules, sampler and counts. -/
theorem keyed_won : (∀ (W : K.setup.Wiring) (D : Hedging W), 0.6 ≤ K.onKem X D (game panel L ν N show' fun _ => thief K _ _)) ∧
    ∀ D : Dealing K.setup, 0.6 ≤ K.onDeal X D (game panel L ν N show' fun _ => thief K _ _) := by
  have wins {B : Type} {RB : B → Type} : Wins (game panel L ν N show' fun _ => thief K B RB) := by
    rw [game, ← via_map, thief_eq]
    exact Wins.via (Wins.via (Won.thief_wins panel N ν _ show') _) _
  exact ⟨fun _ _ => wins.onKem K X, fun _ => wins.onDeal K X⟩

end MoulinCores.Run.First.Keyed.Witness
