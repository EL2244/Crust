import MoulinCores.Witness.Engine.Supply.Won
import MoulinCores.Proof.Engine.Keyed.Calls

/-! # The game on keys can be won

The forger of `Witness/Engine/Runs/Won`, which has no bound on its work, wins the game on keys beside any host. So it wins in both real worlds. -/
noncomputable section
namespace MoulinCores.Run.Keyed.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Run.Frame Frame.Supply MoulinCores.Witness Honest Bytewise
open SeedEngine.Setup.Setting (Hedging)
open SeedEngine.Specified (Dealing)

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C') (L : Later K) {B : Type} {RB : B → Type}
  (ν : Vec 5 Short → PMF Pair) (N : Counts)
variable (K B RB) in
/-- The forger, as an adversary of the game on keys. -/
def thief : Player K B RB (Bytes × Sig) := (keyThief F (F.Dg × (p.Party → F.Mac)) fun z : K.Post B => z.port.Ans RB).via fun
  | .inl z => call (R := Reply K RB) (.inl z)
  | .inr x => call (R := Reply K RB) (.inr (.inl x))
theorem via_aside {Q Q' Y α : Type} {A : Q → Type} {A' : Q' → Type} {U : Y → Type} (μ : (y : Y) → PMF (U y)) (x : Prog (Q ⊕ Y) (Two A U) α)
    (g : (c : Q) → Prog Q' A' (A c)) : (aside μ x).via g =
      aside μ (x.via fun | .inl c => (g c).via fun z => call (R := Two A' U) (.inl z) | .inr y => call (R := Two A' U) (.inr y)) := by
  rw [aside, aside, via_map, via_serve, serve_via]
  congr; funext c T
  rcases c with c | y
  · simp only [keeps, via_map, via_call, serve_via, serve_call]
    rw [serve_still call, via_self]
  · simp only [serve_call, keeps]
    split <;> rfl
/-- It meets no key of the steps after the message, so the game on keys is the underlying game for it. -/
theorem thief_eq : (game L ν N fun _ => thief K B RB) = playShown (p.noise · 0) N (K.barring B RB L.own) fun _ => keyThief F _ _ := by
  have out {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ Y) (Two A U) γ) :
      f <$> aside ν x = aside ν (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  rw [game, run_eq, via_aside, via_aside, out, out, Stack.shown_eq]
  congr 2
  simp only [via_bind, via_sample, _root_.map_bind]
  refine congrArg _ (funext fun key => congrArg _ (funext fun _ => ?_))
  let h (c) (s : Home L) := (fun r => (r.1, { s with toHome := r.2 })) <$> Swap.hosting (p.noise · 0) N (K.barring B RB L.own) key c s.toHome
  rw [← serve_abs (h := h) Home.toHome (fun c s => by simp only [h, Functor.map_map]; exact id_map' _) _ {}, bind_map_left]
  refine congr (congrArg _ ?_) (funext fun r => by simp only [via_accepts', via_pure, map_pure]; rfl)
  rw [thief, serve_via, via_serve]
  simp only [keyThief, askOn, serve_seq, serve_call]
  refine congr (congrArg _ ?_) (funext fun r => ?_)
  · simp only [running, turn, h, via_map, via_via]
    refine congrArg _ (Eq.trans (congrArg (Prog.via · _) (funext ?_)) (via_self _))
    rintro ((c | z) | z) <;> rfl
  · obtain ⟨_ | k, s⟩ := r
    · rfl
    · simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure]
      rfl
theorem thief_wins : Wins (game L ν N fun _ => thief K B RB) := thief_eq L ν N ▸ shown_wins _ N _

/-- **Control: the game on keys can be won,** on a KEM and on keys from a dealer, for each frame, supply, corrupt set, rules and counts. -/
theorem keyedWon : (∀ (W : K.setup.Wiring) (D : Hedging W), 0.6 ≤ K.onKem X D (game L ν N fun _ => thief K _ _)) ∧
    ∀ D : Dealing K.setup, 0.6 ≤ K.onDeal X D (game L ν N fun _ => thief K _ _) :=
  ⟨fun _ _ => (thief_wins L ν N).onKem K X, fun _ => (thief_wins L ν N).onDeal K X⟩

end MoulinCores.Run.Keyed.Witness
