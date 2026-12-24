import Ogive.Proof.Adaptive.Recast
/-! # Requests to a party draw nothing -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop
variable {slots : Bool} {Γ : Setting} {α β : Type}

namespace Three.Adaptive
theorem nd_own [Zero α] {p : Fin 3} {x : Fin 3 → Code Γ α} (h : ∀ g, NoDraw (x g)) : NoDraw (own p x) := noDraw_each fun _ => noDraw_ite trivial (h _)
theorem nd_staged [Zero α] {l : List β} {x : Fin 64 → β → Code Γ α} (h : ∀ m y, NoDraw (x m y)) : NoDraw (staged l x) :=
  noDraw_each fun _ => noDraw_elim trivial (h _)
theorem nd_mask (pid S) (x : Named Γ) (n g) : NoDraw (mask pid S x n g) := noDraw_ite (noDraw_F _) trivial
theorem nd_loose (pid S) (x : Named Γ) (n g) : NoDraw (loose pid S x n g) := noDraw_ite (noDraw_F _) trivial
theorem nd_piece (pid S) (x : Named Γ) (n g) : NoDraw (piece pid S x n g) := noDraw_ite (noDraw_bind (noDraw_F _) fun _ =>
  noDraw_bind (noDraw_each fun _ => nd_mask _ _ _ _ _) fun _ => noDraw_bind (nd_loose _ _ _ _ _) fun _ => noDraw_bind (nd_loose _ _ _ _ _) fun _ => trivial)
  (nd_loose _ _ _ _ _)
theorem nd_pieces (pid) (P : Pool Γ) (st) : NoDraw (pieces pid P st) := nd_own fun _ => nd_staged fun _ _ => nd_piece _ _ _ _ _
theorem nd_claim (pid) (P : Pool Γ) (d st told claimed n) : NoDraw (claim pid P d st told claimed n).run :=
  noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_up (nd_pieces _ _ _)) fun _ => noDraw_up (noDraw_H _)
theorem nd_enter (d₁ l) (P : Pool Γ) (r) : NoDraw (enter d₁ l P r).run := by
  cases r <;> simp only [enter] <;> (try split) <;> try trivial
  · exact noDraw_optionBind (noDraw_up (nd_own fun _ => noDraw_halves _ _ _ _)) fun _ => noDraw_optionBind trivial fun _ =>
      noDraw_optionBind (noDraw_up (noDraw_H _)) fun _ => trivial
  · exact noDraw_optionBind (nd_claim _ _ _ _ _ _ _) fun _ => trivial
theorem nd_veils (pid) (P : Pool Γ) (d₂ places kit g) : NoDraw (veils pid P d₂ places kit g) := nd_staged fun _ _ => noDraw_stream _ _ _ _
theorem nd_score (A t s) (k : Keeper Γ) (d₁ r) : NoDraw (score A t s k d₁ r) :=
  noDraw_orElse <| noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind (nd_enter _ _ _ _) fun ⟨_, _, _, _, _, _⟩ =>
    noDraw_optionBind trivial fun _ => noDraw_up <| noDraw_bind (noDraw_H _) fun _ => noDraw_bind (noDraw_picks _ _ _ _ _ _ _) fun _ =>
    noDraw_bind (noDraw_H _) fun _ => noDraw_bind (nd_own fun _ => nd_staged fun _ _ => noDraw_bind (nd_mask _ _ _ _ _) fun _ =>
      noDraw_bind (noDraw_bind (noDraw_nonce _ _ _ _ _ _) fun _ => noDraw_bind (noDraw_stream _ _ _ _) fun _ => trivial) fun _ => trivial) fun _ =>
    noDraw_bind (nd_own fun _ => noDraw_stream _ _ _ _) fun _ => noDraw_bind (nd_veils _ _ _ _ _ _) fun _ => noDraw_bind (nd_veils _ _ _ _ _ _) fun _ =>
    noDraw_bind (nd_pieces _ _ _) fun _ => trivial
theorem nd_release (A s i) (k : Keeper Γ) (d₁ n told) : NoDraw (release A s i k d₁ n told) := by
  refine noDraw_orElse <| noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => ?_
  split
  · exact noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun ⟨_, _, _⟩ => noDraw_optionBind (nd_claim _ _ _ _ _ _ _) fun _ => noDraw_up <|
      noDraw_bind (noDraw_H _) fun _ => noDraw_bind (noDraw_H _) fun _ =>
      noDraw_bind (noDraw_bind (noDraw_F _) fun _ => noDraw_bind (noDraw_F _) fun _ => trivial) fun _ =>
      noDraw_bind (nd_own fun _ => noDraw_map _ (noDraw_nonce _ _ _ _ _ _)) fun _ => noDraw_bind (noDraw_F _) fun _ => noDraw_bind (noDraw_H _) fun _ =>
      noDraw_bind (noDraw_H _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_ite trivial (noDraw_bind (noDraw_F _) fun _ =>
        noDraw_bind (noDraw_stream _ _ _ _) fun _ => trivial)) fun _ => trivial
  · trivial
theorem Asks.recast {m : Move Γ} (h : Asks m) (u : Γ.Party) : Asks (m.recast u) := by cases m <;> exact h
theorem nd_answer (a x) {m : Move Γ} (h : Asks m) (σ) : NoDraw (Three.answer a x m σ) := by
  cases m with
  | commit => exact noDraw_map _ (noDraw_commit _ _ _ _ _ _)
  | «open» => exact noDraw_map _ (noDraw_open _ _ _ _ _ _ _)
  | take => exact noDraw_map _ (noDraw_takeBlock _ _ _ _ _)
  | list => exact noDraw_orElse <| noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_optionBind (noDraw_list _ _ _ _ _) fun ⟨_, _, _⟩ =>
      noDraw_optionBind (noDraw_up (nd_own fun _ => noDraw_halfOf _ _ _ _ _)) fun _ => trivial) fun ⟨_, _, _⟩ => trivial
  | score => exact noDraw_elim trivial fun _ => noDraw_map _ (nd_score _ _ _ _ _ _)
  | release => exact noDraw_elim trivial fun _ => noDraw_map _ (nd_release _ _ _ _ _ _ _)
  | reclaim => trivial
  | _ => exact h.elim
end Three.Adaptive

namespace Pairs.Adaptive
variable (pid : Hash) (S : Seats slots Γ)
theorem nd_both {g : Fin 2} {x : Fin 4 → Code slots Γ α} (h : ∀ l, NoDraw (x l)) : NoDraw (both g x) := noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem nd_link (l) : NoDraw (link pid S l) := noDraw_stream _ _ _ _
theorem nd_taken (p x) : NoDraw (taken pid S p x) := noDraw_map _ (noDraw_F _)
theorem nd_keys (g d n b) : NoDraw (keys pid S g d n b) := nd_both fun _ => noDraw_bind (nd_link _ _ _) fun _ => noDraw_H _
theorem nd_tested (A s g x c) : NoDraw (tested S A s g x c) := noDraw_bind (noDraw_nonce _ _ _ _ _ _) fun _ => noDraw_bind (noDraw_stream _ _ _ _) fun _ => trivial
theorem nd_bodies (p x w) {how} (hh : ∀ y, NoDraw (how y)) (l m used out c) : NoDraw (bodies pid S p x w how l m used out c) := by
  induction l generalizing m used out c with
  | nil => trivial
  | cons y l ih =>
    refine noDraw_bind (hh y) ?_
    rintro ⟨flag, z⟩
    refine noDraw_bind (noDraw_H _) fun _ => noDraw_bind (nd_taken _ _ _ _) fun _ => noDraw_bind (noDraw_H _) fun _ => noDraw_bind (nd_keys _ _ _ _ _ _) fun _ =>
      noDraw_bind (noDraw_H _) fun _ => noDraw_bind (noDraw_H _) fun _ => ?_
    cases flag
    · exact noDraw_bind (p := pure _) trivial fun _ => noDraw_bind (noDraw_H _) fun _ => ih _ _ _ _
    · exact noDraw_bind (nd_keys _ _ _ _ _ _) fun _ => noDraw_bind (noDraw_H _) fun _ => ih _ _ _ _
theorem nd_enter (p x d₁ c coin) : NoDraw (enter pid S p x d₁ c coin).run := by
  unfold enter; split
  · exact noDraw_optionBind (noDraw_up (noDraw_bind (nd_both fun _ => noDraw_bind (nd_link _ _ _) fun _ => noDraw_H _) fun _ =>
      noDraw_bind (noDraw_halves _ _ _ _) fun _ => trivial)) fun _ => noDraw_optionBind trivial fun _ => noDraw_up <| noDraw_bind (noDraw_H _) fun _ =>
      noDraw_bind (noDraw_stream _ _ _ _) fun _ => noDraw_bind (nd_taken _ _ _ _) fun _ => noDraw_bind (noDraw_H _) fun _ =>
      noDraw_bind (noDraw_bind (nd_both fun _ => noDraw_stream _ _ _ _) fun _ => noDraw_bind (nd_both fun _ => noDraw_bind (nd_link _ _ _) fun _ => noDraw_H _)
        fun _ => noDraw_H _) fun _ => trivial
  · trivial
  · trivial
theorem nd_list (k : Keeper slots Γ) (pk r) : NoDraw (list k pk r).run := by
  refine noDraw_optionBind (noDraw_list _ _ _ _ _) ?_
  rintro ⟨d₁, P, k'⟩
  exact noDraw_up (noDraw_bind (noDraw_halfOf _ _ _ _ _) fun _ => noDraw_bind (nd_taken _ _ _ _) fun _ => noDraw_bind (noDraw_H _) fun _ => noDraw_pure _)
theorem Asks.recast {m : Move slots Γ} (h : Asks m) (u : Γ.Party) : Asks (m.recast u) := by cases m <;> exact h
theorem nd_answer (a x) {m : Move slots Γ} (h : Asks m) (σ) : NoDraw (Pairs.answer a x m σ) := by
  cases m with
  | commit =>
    refine noDraw_map _ (noDraw_bind (noDraw_commit _ _ _ _ _ _) ?_)
    rintro ⟨r, k⟩
    dsimp only; split
    · exact noDraw_bind (nd_link _ _ _) fun _ => noDraw_bind (noDraw_F _) fun _ => trivial
    · trivial
  | «open» => exact noDraw_ite (noDraw_map _ (noDraw_map _ (noDraw_elim trivial fun _ => noDraw_map _ (noDraw_open _ _ _ _ _ _ _)))) trivial
  | take => exact noDraw_map _ (noDraw_takeBlock _ _ _ _ _)
  | list => exact noDraw_orElse <| noDraw_optionBind trivial fun _ => noDraw_optionBind (nd_list _ _ _) fun ⟨_, _, _⟩ => trivial
  | flags => exact noDraw_elim trivial fun _ => noDraw_map _ <| noDraw_orElse <| noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ =>
      noDraw_optionBind trivial fun _ => noDraw_optionBind (nd_enter _ _ _ _ _ _ _) fun ⟨_, _⟩ => noDraw_up <| noDraw_bind (noDraw_picks _ _ _ _ _ _ _) fun _ =>
      noDraw_bind (noDraw_ite trivial (noDraw_map _ (noDraw_stream _ _ _ _))) fun _ =>
      noDraw_bind (nd_bodies _ _ _ _ _ (fun _ => nd_tested _ _ _ _ _ _) _ _ _ _ _) fun ⟨_, _⟩ => trivial
  | «call» => exact noDraw_elim trivial fun _ => noDraw_map _ <| noDraw_orElse <| noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ =>
      noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind (noDraw_up (nd_tested _ _ _ _ _ _)) fun _ => trivial
  | _ => exact h.elim
end Pairs.Adaptive
end Ogive
