import Glaze.Game.Quantum.Proof.Whole.SeedsHide
import Glaze.Game.Quantum.Proof.Whole.SeedsLoop
import Common.Hops.Proof.ExpandA.Exact
import Quantum.Proof.BuiltSame
/-! # The run after a set-up, as a player against hidden points -/
noncomputable section
namespace Glaze.Game.Quantum.Whole.Unseed
open Common hiding Vec
open Common.Threshold Common.Hop Classical Function Seeding
open scoped ENNReal
variable {τ : Types} {O X Z σ α Ω : Type} {RO : O → Type} {Y : X → Type} {V : Z → Type} {S : Scheme τ O RO}
  {setup : Prog X Y (τ.Pub × (τ.Id → S.State × σ) × S.Shared)}

/-- The further oracles are read from the table or from a private copy, and the other calls are passed on. -/
def sent (T : Tab Y) : (x : Move (reseeded S setup) ⊕ Z) → Prog (Move S ⊕ Z ⊕ X) (Two Move.Reply (Two V Y)) (Two Move.Reply V x) :=
  let move (x : Move S ⊕ Z ⊕ X) := call (R := Two Move.Reply (Two V Y)) x
  fun
  | .inl (.oracle (.inl y)) => move (.inl (.oracle y))
  | .inl (.oracle (.inr z)) => (T z).elim (move (.inr (.inr z))) pure
  | .inl (.step i run x) => move (.inl (.step i run x))
  | .inl (.corrupt _) => pure none
  | .inl (.ideal c x) => move (.inl (.ideal c x))
  | .inr z => move (.inr (.inl z))
variable (ν : (z : Z) → PMF (V z)) (ν' : (z : X) → PMF (Y z))
theorem keeps_sent (T : Tab Y) (p : Prog (Move (reseeded S setup) ⊕ Z) (Two Move.Reply V) α) (K : Tab V) (K' : Tab Y) :
    Prod.fst <$> (p.via (sent T)).serve (keeps (laws ν ν')) (beside K K') =
      Prod.fst <$> (Prod.fst <$> p.serve (keeps ν) K).serve (passing ν') (above T K') := by
  induction p generalizing K K' with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b K K')
  | ask x k ih =>
    rcases x with ((y | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩) | z
    · exact congrArg (Prog.ask (R := Move.Reply (S := S)) (.oracle y)) (funext fun r => ih r K K')
    · change _ <$> (((T z).elim (call (R := Two Move.Reply (Two V Y)) (.inr (.inr z))) pure).bind fun r => (k r).via (sent T)).serve _ _ =
        _ <$> (((above T K' z).elim ((fun v => (v, update (above T K') z (some v))) <$> sample (ν' z)) fun v => pure (v, above T K')).bind
          fun r => (Prod.fst <$> (k r.1).serve (keeps ν) K).serve (passing ν') r.2)
      rcases e : T z with _ | v
      · change _ <$> (keeps (V := Move.Reply) (laws ν ν') (.inr (.inr z)) (beside K K')).bind (fun r => ((k r.1).via (sent T)).serve _ r.2) = _
        rcases e' : K' z with _ | v <;> simp only [keeps, beside, above, e, e', Option.or_none, Option.none_or]
        · refine congrArg (Prog.draw (ν' z)) (funext fun v => ?_)
          have : update (above T K') z (some v) = above T (update K' z (some v)) := funext fun y => by
            by_cases c : y = z
            · subst c; simp [above, e]
            · simp [above, update_of_ne c]
          exact (congrArg (fun t => Prod.fst <$> ((k v).via (sent T)).serve (keeps (laws ν ν')) t) (@beside_right _ _ _ _ (Classical.decEq _) K K' z v)).trans
            ((ih v K _).trans (by rw [← this]; rfl))
        · exact ih v K K'
      · simp only [above, e, Option.some_or]; exact ih v K K'
    · exact congrArg (Prog.ask (R := Move.Reply (S := S)) (.step i run x)) (funext fun r => ih r K K')
    · exact ih none K K'
    · exact congrArg (Prog.ask (R := Move.Reply (S := S)) (.ideal c x)) (funext fun r => ih r K K')
    · change _ <$> (keeps (V := Move.Reply) (laws ν ν') (.inr (.inl z)) (beside K K')).bind (fun r => ((k r.1).via (sent T)).serve _ r.2) =
        _ <$> (_ <$> (keeps (V := Move.Reply) ν (.inr z) K).bind fun r => (k r.1).serve (keeps ν) r.2).serve _ _
      rcases e : K z with _ | v <;> simp only [keeps, beside, e]
      · exact congrArg (Prog.draw (ν z)) (funext fun v => (congrArg (fun t => Prod.fst <$> ((k v).via (sent T)).serve (keeps (laws ν ν')) t)
          (@beside_left _ _ _ _ (Classical.decEq _) K K' z v)).trans (ih v _ K'))
      · exact ih v K K'
/-- A table that grows acts as a fixed table before a private oracle. -/
theorem aside_sent (T : Tab Y) (p : Prog (Move (reseeded S setup) ⊕ Z) (Two Move.Reply V) α) :
    aside (laws ν ν') (p.via (sent T)) = Prod.fst <$> (aside ν p).serve (passing ν') T := by
  have := keeps_sent ν ν' T p (fun _ => none) fun _ => none
  rwa [show beside (fun _ => none) (fun _ => none) = fun _ => none from funext fun z => by cases z <;> rfl,
    show above T (fun _ => none) = T from funext fun z => Option.or_none] at this

/-- All oracles: those of the game, those of the adversary and the further ones. -/
abbrev Every (RO : O → Type) (V : Z → Type) (Y : X → Type) : O ⊕ Z ⊕ X → Type := Two RO (Two V Y)
def raised (T : Tab Y) : Tab (Every RO V Y) := beside (fun _ => none) (beside (fun _ => none) T)
variable (M : Model S) (win : Goal S α)
/-- The game from the state g, around an adversary with the input i. Oracle calls are asked, and the game's own calls are sent. -/
def code {I : Type} (i : I) (g : Config S) : _root_.Quantum.Code I (Two (Move.Reply (S := reseeded S setup)) V) α Unit
    (Hide.Call.Reply (Every RO V Y) (Every RO V Y)) Bool :=
  let send (w) := call (R := Hide.Call.Reply (Every RO V Y) (Every RO V Y)) (.send w)
  let ask (w) := call (R := Hide.Call.Reply (Every RO V Y) (Every RO V Y)) (.ask w)
  ⟨Config S, fun _ => pure (i, g), fun x g => ((sent (fun _ => none) x).serve (_root_.Quantum.beside M.answer) g).via
    (bif Sum.elim Move.isOracle (fun _ => true) x then ask else send), fun a g => ((fun b => decide b) <$> _root_.Quantum.up (win a g)).via send⟩
theorem after_worth (ν₀ : (y : O) → PMF (RO y)) (C : Finset τ.Id) (A : _ → Prog (Move (reseeded S setup) ⊕ Z) (Two Move.Reply V) α) (x seeds T) :
    Seeding.after M ν' (.random ν₀) C win (fun y => aside ν (A y)) x seeds T = worth (laws ν₀ (laws ν ν'))
      ((code M win (x.1, fun i => if i ∈ C then some (x.2.1 i, seeds i) else none) ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩).run A ()) (raised T) := by
  have host {I} (i : I) (g₀) (x : Move (reseeded S setup) ⊕ Z) (g) : ((code (V := V) M win i g₀).host x g).via (route (raised T)) =
      (sent T x).serve (_root_.Quantum.beside M.answer) g := by
    rcases x with ((y | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩) | z
    · rfl
    · change ((T z).elim (call (R := Every RO V Y) (.inr (.inr z))) pure).bind (fun v => pure (v, g)) =
        ((T z).elim (call (R := Two Move.Reply (Two V Y)) (.inr (.inr z))) pure).serve _ g
      cases T z <;> rfl
    · exact (via_via ..).trans (via_self _)
    · rfl
    · exact (via_via ..).trans (via_self _)
    · rfl
  have last {I} (i : I) (g₀) (a : α) (g) : ((code (setup := setup) (V := V) M win i g₀).last a g).via (route (raised T)) =
      (fun b => decide b) <$> _root_.Quantum.up (win a g) := (via_via ..).trans (via_self _)
  have up {β γ : Type} (p : Prog (O ⊕ Z ⊕ X) (Every RO V Y) β) (f : β → Prog O RO γ) :
      aside (laws ν ν') p >>= f = aside (laws ν ν') (p >>= fun a => _root_.Quantum.up (f a)) := (_root_.Quantum.aside_bind_up ..).symm
  have fst (p : Prog (Move S) Move.Reply (α × Tab Y)) (g) : (p.serve M.answer g >>= fun r => win r.1.1 r.2) =
      (Prod.fst <$> p).serve M.answer g >>= fun r => win r.1 r.2 := by rw [serve_map, bind_map_left]
  simp only [Seeding.after, worth, _root_.Quantum.Code.run, Common.via_bind, Common.via_serve, host, last]
  rw [fst, ← aside_sent, _root_.Quantum.aside_serve, up, Env.law_random, ExpandA.Swap.lazy_aside, serve_via, ← mean_ind_true, ← mean_ind_eq]
  simp only [code, Common.via_pure, pure_bind, ← _root_.map_bind, lazy_map, mean_map, decide_eq_true_eq]
/-- **After the set-up**, hidden entries of the table cost the adversary's gain in hiding. -/
theorem near_after (ν₀ : (y : O) → PMF (RO y)) (C : Finset τ.Id) {A : _ → Prog (Move (reseeded S setup) ⊕ Z) (Two Move.Reply V) α} {v : Gains}
    (b : v.Bounds (Sum.elim Move.isOracle fun _ => true) A) (x seeds) {ε : ℝ} (ε0 : 0 ≤ ε) {μ : PMF Ω} {T : Ω → Tab Y} {T' : Tab Y}
    (h : ∀ z, mean μ (fun t => ind (T t z ≠ T' z)) ≤ .ofReal ε) : let F := Seeding.after M ν' (.random ν₀) C win (fun y => aside ν (A y)) x seeds
    Near (mean μ fun t => F (T t)).toReal (F T').toReal (v.hideX 1 0 ε) (v.hideE 1 0 ε) := by
  simp only [after_worth]
  refine near_worth b _ rfl ?_ (fun x s hx => ?_) (fun _ _ => quiet_via (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _) ε0 ?_
  · rintro (((y | z) | _ | _ | _) | z) g hx <;> try cases hx
    exacts [.inr ⟨.ask (.inl y), id, rfl, rfl⟩, .inr ⟨.ask (.inr (.inr z)), id, rfl, rfl⟩, .inr ⟨.ask (.inr (.inl z)), id, rfl, rfl⟩]
  · simp only [code, Bool.not_eq_true _ ▸ hx, cond_false]
    exact quiet_via (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _
  · rintro (y | z | z)
    exacts [by simp [raised, beside, ind], by simp [raised, beside, ind], h z]

/-! ## Counts -/
theorem calls_sent (T : Tab Y) (f : Bool → Bool) (x : Move (reseeded S setup) ⊕ Z) :
    Law.Calls (fun y => f (Sum.elim Move.isOracle (fun _ => true) y)) (sent (V := V) T x) (1 * (f (Sum.elim Move.isOracle (fun _ => true) x)).toNat) := by
  rw [one_mul]
  rcases x with ((y | z) | _ | _ | _) | z
  case inl.oracle.inr => simp only [sent]; cases T z; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  case inl.corrupt => trivial
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem plain_sent (T : Tab Y) (x : Move (reseeded S setup) ⊕ Z) (hx : Sum.elim Move.isOracle (fun _ => true) x = true) :
    Law.Plain (Sum.elim Move.isOracle fun _ => true) (sent (V := V) T x) 1 := by
  rcases x with ((y | z) | _ | _ | _) | z <;> try cases hx
  case inl.oracle.inr => simp only [sent]; cases T z; exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial]
  all_goals exact ⟨rfl, one_pos, fun _ => trivial⟩

end Glaze.Game.Quantum.Whole.Unseed
