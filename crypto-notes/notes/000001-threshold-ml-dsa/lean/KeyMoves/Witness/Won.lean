import KeyMoves.Proof.SignerMoved
import MoulinTables.Witness.Play

/-! # Both games of the signer can be won

A forger with no bound on its work finds a short key for `t`. So the claims on the signer are no statements about games that cannot be won. -/
noncomputable section
namespace KeyMoves.Witness
open Finset Function Common Common.KeyOnly Classical
open MoulinTables (Book Vault vault)
open MoulinTables.Witness (thief winnable)
open MoulinCores.Witness (steal)

/-- **The game of many working keys can be won,** under all crews and caps. The forger uses no corrupt party. -/
def ManyWon : Prop := ∀ (ι : Type) (s : ι → Crew) (Q : ℕ), Nonempty ι → ∃ A, 0.66 ≤ Pr (gameMany s Q A)
/-- **The joined game can be won,** in each design. The public key shows from the start, so the forger makes no move and no call that signs. The file `Held`
shows courses after which the calls that sign are open. -/
def JoinedWon : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (ρ : Rule T) forms (g Q : ℕ), ∃ A : Joint D C ρ (Bytes × Sig),
  Law.Calls Sum.isRight A 0 ∧ 0.66 ≤ Pr (joined D C ρ forms g Q A)

section
variable {ι : Type} (s : ι → Crew) (Q : ℕ) (i : ι)
/-- It asks for the public key under one working key, and signs. -/
def thiefAt : Forger s (Bytes × Sig) := do
  match ← call (R := Two (fun _ => Out) (CrewCalls.Reply s)) (.inr ⟨i, .key⟩) with
  | some k => steal (fun x => call (R := Two (fun _ => Out) (CrewCalls.Reply s)) (.inl x)) k
  | none => pure ([], ⟨[], 0, 0⟩)
theorem many_eq : gameMany s Q (thiefAt s i) = MoulinTables.game (s i).C (s i).C' Q (thief (pure ())) := by
  unfold gameMany MoulinTables.game aroundAll MoulinTables.around thiefAt thief
  refine congrArg _ (funext fun key => ?_)
  simp only [pure_bind, serve_seq, serve_call, MoulinTables.ask, Book.step, if_neg id, via_map, vault, via_call, bind_map_left, Functor.map_map]
  refine congrArg (Prog.draw _) (funext fun r => ?_)
  have last (k : Option Public) (a : Prop) (m : Bytes) : let B := update (fun j => ({} : Book (s j).p)) i { key := k, keyed := True }
      (a ∧ (∃ j, (B j).key ≠ none) ∧ ∀ j, m ∉ (B j).signed) = (a ∧ k ≠ none ∧ m ∉ ([] : List Bytes)) := by
    refine propext (and_congr_right fun _ => and_congr ⟨fun ⟨j, h⟩ => ?_, fun h => ⟨i, by rwa [update_self]⟩⟩ (iff_of_true (fun j => ?_) List.not_mem_nil))
    all_goals by_cases e : j = i
    · subst e; rwa [update_self] at h
    · rw [update_of_ne e] at h; exact (h rfl).elim
    · subst e; rw [update_self]; exact List.not_mem_nil
    · rw [update_of_ne e]; exact List.not_mem_nil
  obtain ⟨_ | k, V⟩ := r
  · exact congrArg (Prog.bind _) (funext fun a => congrArg Prog.ret (last ..))
  · iterate 4 refine congrArg (Prog.ask _) (funext fun _ => ?_)
    exact congrArg (Prog.bind _) (funext fun a => congrArg Prog.ret (last ..))
end
theorem manyWon : ManyWon := fun _ s Q ⟨i⟩ => ⟨thiefAt s i, many_eq s Q i ▸ (winnable _ _ Q (pure ()) trivial).2⟩

variable {T : Sorts} (D : Design T) (C : Picks T) (ρ : Rule T) (w : Working T)
def joint : Joint D C ρ (Bytes × Sig) := (thiefAt (ρ.crew D C) w).via fun x => call (R := Below D C ρ fun _ : Act T => Reply T) (.inl x)
theorem inside_joint (v : T.V) (g : ℕ) : Prod.fst <$> inside D C ρ v g (joint D C ρ w) = thiefAt (ρ.crew D C) w := by
  have last (a : Bytes × Sig) : ∃ r, broken D C (a, ({}, 0), []) = pure (a, r) := by
    have (h : {x : State T × Place × T.Name | x.1 ∈ [({} : State T)] ∧ ((x.1.place x.2.1).works x.2.2).isSome}.Finite) : h.toFinset.toList = [] := by
      simp +contextual [eq_empty_iff_forall_notMem]
    simp only [broken, falseShifts, statesOf, List.map_nil]
    split
    · rw [this]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have opens : w.Opens D {} g (.key : MoulinTables.Call (ρ.crew D C w).p) := trivial
  rw [inside_eq, joint]
  simp only [serve_seq, serve_call, moves, thiefAt, via_bind, via_call, if_pos opens]
  refine congrArg (Prog.ask _) (funext fun r => ?_)
  rcases r with _ | k
  swap; iterate 4 refine congrArg (Prog.ask _) (funext fun _ => ?_)
  all_goals
    show Prod.fst <$> Prod.fst <$> ((broken D C _).via _).serve _ _ = _
    rw [(last _).choose_spec]; rfl
theorem joinedWon : JoinedWon := fun T D C ρ forms g Q => by
  let w : Working T := ⟨⟨(D.home 0).1, 0, []⟩, .whole, ∅, D.H .none, D.H .none⟩
  refine ⟨joint D C ρ w, ⟨le_rfl, fun r => ?_⟩, ?_⟩
  · rcases r with _ | k
    exacts [trivial, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩]
  refine (many_eq (ρ.crew D C) Q w ▸ (winnable _ _ Q (pure ()) trivial).2).trans ?_
  obtain ⟨τ, H, u, pr⟩ : ∃ (τ : Type) (H : _) (u : τ), ∀ p : P Prop, Pr p = (mean (lawWith H p u) fun r => ind r.1).toReal :=
    ⟨_, (Env.random fun _ => unif Out).answer, fun _ => none, fun p => by
      rw [Pr, law_eq_lazy, lazy_eq_lawWith, ← mean_ind_eq, mean_map]; simp only [eq_iff_iff, iff_true]⟩
  rw [pr, pr]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
  unfold gameMany joined aroundAll
  rw [mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  refine mean_mono _ fun key _ => ?_
  rw [← inside_joint D C ρ w (forms key.2) g, serve_map, serve_map, mean_lawWith_seq, mean_lawWith_seq, mean_lawWith_map]
  have swap {X : Type} {a b : PMF X} {f f' : X → ENNReal} (e : a = b) (h : ∀ x, f x ≤ f' x) : mean a f ≤ mean b f' := e ▸ mean_mono _ fun x _ => h x
  refine swap (by congr 2; funext x z; rcases x with x | ⟨i, x⟩ <;> rfl) fun r => ?_
  exact (mean_lawWith_seq ..).trans_le ((mean_mono _ fun a _ => by rw [mean_lawWith_pure, mean_lawWith_pure]; exact ind_mono .inl).trans_eq
    (mean_lawWith_seq ..).symm)

end KeyMoves.Witness
