import Ogive.Proof.Shared.Eval
import Ogive.Statement.Pairs.Game
/-! # Two pairs: steps with no draw, and their values at fixed tables -/
noncomputable section
namespace Ogive.Pairs
open Classical Finset Function Common Common.Hop
variable {slots : Bool} {Γ : Setting} {α : Type} (g : Table (.pairs slots) Γ) (pid : Hash) (S : Seats slots Γ) (A : Mat) (t : Vec 6 Fq) (s : Fin 2 → Pair)
  (i : Γ.Party) (k : Keeper slots Γ)

theorem noDraw_both {c : Fin 2} {x : Fin 4 → Code slots Γ α} (h : ∀ j, NoDraw (x j)) : NoDraw (both c x) :=
  noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_link (j) : NoDraw (link pid S j) := noDraw_stream _ _ _ _
theorem noDraw_taken (p x) : NoDraw (taken pid S p x) := noDraw_map _ (noDraw_F _)
theorem noDraw_commit (a K) : NoDraw (commit pid A i k a K) := by
  refine noDraw_bind (Ogive.noDraw_commit _ _ _ _ _ _) ?_
  rintro ⟨r, k'⟩
  dsimp only; split
  exacts [noDraw_bind (noDraw_link _ _ _) fun _ => noDraw_bind (noDraw_F _) fun _ => trivial, trivial]
theorem noDraw_open (a K cm sum x) : NoDraw («open» pid i k a K cm sum x) := noDraw_elim trivial fun _ => noDraw_map _ (Ogive.noDraw_open _ _ _ _ _ _ _)
theorem noDraw_list (pk r) : NoDraw (list k pk r).run := noDraw_optionBind (Ogive.noDraw_list _ _ _ _ _) fun ⟨_, _, _⟩ => noDraw_up <|
  noDraw_bind (noDraw_halfOf _ _ _ _ _) fun _ => noDraw_bind (noDraw_taken _ _ _ _) fun _ => noDraw_bind (noDraw_H _) fun _ => trivial
theorem noDraw_coinOf (d₁ c) : NoDraw (coinOf pid S d₁ c) :=
  noDraw_bind (noDraw_both fun _ => noDraw_bind (noDraw_link _ _ _) fun _ => noDraw_H _) fun _ => noDraw_bind (noDraw_halves _ _ _ _) fun _ => trivial
theorem noDraw_keys (c d n b) : NoDraw (keys pid S c d n b) := noDraw_both fun _ => noDraw_bind (noDraw_link _ _ _) fun _ => noDraw_H _
theorem noDraw_begin (c d) : NoDraw (begin pid S c d) := noDraw_bind (noDraw_both fun _ => noDraw_stream _ _ _ _) fun _ =>
  noDraw_bind (noDraw_both fun _ => noDraw_bind (noDraw_link _ _ _) fun _ => noDraw_H _) fun _ => noDraw_H _
theorem noDraw_tested (c x ch) : NoDraw (tested S A s c x ch) := noDraw_bind (noDraw_nonce _ _ _ _ _ _) fun _ => noDraw_bind (noDraw_stream _ _ _ _) fun _ => trivial
theorem noDraw_bodies (p x w) {how} (hh : ∀ y, NoDraw (how y)) (l m used out c) : NoDraw (bodies pid S p x w how l m used out c) := by
  induction l generalizing m used out c with
  | nil => trivial
  | cons y l ih =>
    refine noDraw_bind (hh y) ?_
    rintro ⟨flag, z⟩
    refine noDraw_bind (noDraw_H _) fun _ => noDraw_bind (noDraw_taken _ _ _ _) fun _ => noDraw_bind (noDraw_H _) fun _ =>
      noDraw_bind (noDraw_keys _ _ _ _ _ _) fun _ => noDraw_bind (noDraw_H _) fun _ => noDraw_bind (noDraw_H _) fun _ => ?_
    cases flag
    · exact noDraw_bind (noDraw_pure _) fun _ => noDraw_bind (noDraw_H _) fun _ => ih _ _ _ _
    · exact noDraw_bind (noDraw_keys _ _ _ _ _ _) fun _ => noDraw_bind (noDraw_H _) fun _ => ih _ _ _ _
theorem noDraw_enter (p x d₁ c coin) : NoDraw (enter pid S p x d₁ c coin).run := by
  unfold enter; split
  · exact noDraw_optionBind (noDraw_up (noDraw_coinOf _ _ _ _)) fun _ => noDraw_optionBind (noDraw_test _) fun _ => noDraw_up <|
      noDraw_bind (noDraw_H _) fun _ => noDraw_bind (noDraw_stream _ _ _ _) fun _ => noDraw_bind (noDraw_taken _ _ _ _) fun _ =>
      noDraw_bind (noDraw_H _) fun _ => noDraw_bind (noDraw_begin _ _ _ _) fun _ => trivial
  · trivial
  · trivial
theorem noDraw_filled (p x d n w) : NoDraw (filled pid S p x d n w) := noDraw_ite trivial (noDraw_map _ (noDraw_stream _ _ _ _))
theorem noDraw_flags (d₁ start n coin) : NoDraw (flags A t s k d₁ start n coin) :=
  noDraw_orElse <| noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (noDraw_test _) fun _ =>
    noDraw_optionBind (noDraw_enter _ _ _ _ _ _ _) fun ⟨_, _⟩ => noDraw_up <| noDraw_bind (noDraw_picks _ _ _ _ _ _ _) fun _ =>
    noDraw_bind (noDraw_filled _ _ _ _ _ _ _) fun _ => noDraw_bind (noDraw_bodies _ _ _ _ _ (fun _ => noDraw_tested _ _ _ _ _ _) _ _ _ _ _) fun ⟨_, _⟩ => trivial
theorem noDraw_call (d₁ n value) : NoDraw («call» A s k d₁ n value) :=
  noDraw_orElse <| noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (noDraw_need _) fun _ =>
    noDraw_optionBind (noDraw_test _) fun _ => noDraw_optionBind (noDraw_up (noDraw_tested _ _ _ _ _ _)) fun _ => trivial

/-! ## Values -/
theorem eval_both (c : Fin 2) (x : Fin 4 → Code slots Γ α) : eval g (both c x) = (eval g (x (seat c 0)), eval g (x (seat c 1))) := by
  simp only [both, eval_bind, eval_pure]
theorem eval_taken (p x) : eval g (taken pid S p x) = x + (g (.inr (.inr (.link (S (mateOf p)) (S p) pid))) : Key) := eval_map g _ _
theorem eval_coinOf (d₁ c) : eval g (coinOf pid S d₁ c) = eval g (halves pid S d₁ c) +
    (g (.inr (.inl (.across (eval g (link pid S (seat (c + 1) 0))) d₁))) : Key) + (g (.inr (.inl (.across (eval g (link pid S (seat (c + 1) 1))) d₁))) : Key) := by
  simp only [coinOf, eval_bind, eval_pure, eval_both, eval_H]
theorem eval_keys (c d n b) : eval g (keys pid S c d n b) = ((g (.inr (.inl (.key (eval g (link pid S (seat (c + 1) 0))) d n b))) : Key),
    (g (.inr (.inl (.key (eval g (link pid S (seat (c + 1) 1))) d n b))) : Key)) := by
  simp only [keys, eval_bind, eval_both, eval_H]
theorem eval_tested (c x ch) : eval g (tested S A s c x ch) = let y := (eval g (nonce A x.pid S x.toss x.j c)).getD 0
    (Γ.ρ.accept (s c) ch y (eval g (stream x.pid S c (.accept x.j))), y.1 + scale ch (s c).1) := by
  simp only [tested, eval_bind, eval_pure]
end Ogive.Pairs
