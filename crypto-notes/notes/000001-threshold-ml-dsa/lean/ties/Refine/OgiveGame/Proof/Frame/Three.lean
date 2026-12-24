import Refine.OgiveGame.Proof.Frame.Refused
/-! # Three signers: the relation under a request at one party -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common
open Common.Hop (eval)
open Single
namespace Three
variable {Y : Setup} {K : Calls Y} {g : Y.Tables} {a : Rho × Mat} {fit : Y.Fit} {drawn : Drawn g} {s : Hosted Y} {n : Notes Y}
  {σ σ' : Ogive.Three.State Y.Γ} {i : Y.Party}
/-- The world of the relation. -/
abbrev Rel.world (_ : Rel K g a fit drawn s n σ) : World Y := ⟨K, g, a, n.t, σ.key.getD 0, fit, drawn⟩
/-- A party that keeps a pool has a key. -/
theorem Rel.keyed (R : Rel K g a fit drawn s n σ) {id q} (e : (s.keepers i).pool id = .ok q) :
    ∃ all, σ.key = some all ∧ n.t = Ogive.Three.vector a.2 all := by
  cases h : σ.key with
  | none => have := (pool_ok e).1; rw [((R.early.2 h).2 i).1] at this; cases this
  | some all => exact ⟨all, rfl, (R.key all h).1⟩
theorem Rel.update (R : Rel K g a fit drawn s n σ) (r : Request) {N : Keeper}
    (same : σ'.dealt = σ.dealt ∧ σ'.key = σ.key ∧ σ'.making = σ.making ∧ σ'.attempts = σ.attempts)
    (others : ∀ j, j ≠ i → σ'.keepers j = σ.keepers j) (notes : N = bare (@Request.run (shake g) (K.φ g) (s.keepers i) r).2)
    (holds : Holds R.world i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2 (σ'.keepers i))
    (log : Logged σ'.log ((r.answered (@Request.run (shake g) (K.φ g) (s.keepers i) r)).map (i, ·) ++ s.log)) :
    Rel K g a fit drawn { s with keepers := Function.update s.keepers i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2,
                                 log := (r.answered (@Request.run (shake g) (K.φ g) (s.keepers i) r)).map (i, ·) ++ s.log } { n with keepers := Function.update n.keepers i N } σ' := by
  obtain ⟨t, e, l, m⟩ := @Tidy.run _ (shake g) (K.φ g) (R.tidy i) r
  obtain ⟨a1, a2, a3, a4⟩ := same
  have at' (p : Y.Party → Keeper → Prop) (here : p i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2) (rest : ∀ j, j ≠ i → p j (s.keepers j)) (j) :
      p j (Function.update s.keepers i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2 j) := by
    by_cases c : j = i
    · subst c; rwa [update_self]
    · rw [update_of_ne c]; exact rest j c
  refine ⟨by rw [a1, a2, a3, a4]; exact R.ideal, ⟨by rw [a1, a2]; exact R.early.1, fun h => ?_⟩, by rw [a3]; exact R.sized, fun all h => ?_,
    fun j => ?_, at' (fun _ k => Tidy k) t fun j _ => R.tidy j, ?_, log⟩
  · have := R.early.2 (a2 ▸ h)
    exact ⟨a3 ▸ this.1, at' (fun _ k => k.pools = [] ∧ k.named = []) ⟨List.length_eq_zero_iff.1 (by rw [(this.2 i).1] at l; exact Nat.le_zero.1 l),
      m.trans (this.2 i).2⟩ fun j _ => this.2 j⟩
  · have := R.key all (a2 ▸ h)
    exact ⟨this.1, at' (fun j k => k.s = (keepers a n.t all j).s) (e.trans (this.2 i)) fun j _ => this.2 j⟩
  · dsimp only
    by_cases c : j = i
    · subst c; rw [update_self, update_self, notes]
    · rw [update_of_ne c, update_of_ne c, R.notes]
  · rw [a2]
    exact at' (fun j k => j ≠ Y.u → Holds R.world j k (σ'.keepers j)) (fun _ => holds) fun j c h => others j c ▸ R.holds j h
/-- The model does not move. -/
theorem Rel.still (R : Rel K g a fit drawn s n σ) (r : Request) {N : Keeper} (notes : N = bare (@Request.run (shake g) (K.φ g) (s.keepers i) r).2)
    (holds : Holds R.world i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2 (σ.keepers i)) :
    Rel K g a fit drawn { s with keepers := Function.update s.keepers i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2,
                                 log := (r.answered (@Request.run (shake g) (K.φ g) (s.keepers i) r)).map (i, ·) ++ s.log } { n with keepers := Function.update n.keepers i N } σ :=
  R.update r ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) notes holds (R.log.more _)
/-- The model moves at the keeper of the party alone. -/
theorem Rel.at (R : Rel K g a fit drawn s n σ) (r : Request) {N : Keeper} {k} (notes : N = bare (@Request.run (shake g) (K.φ g) (s.keepers i) r).2)
    (holds : Holds R.world i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2 k) :
    Rel K g a fit drawn { s with keepers := Function.update s.keepers i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2,
                                 log := (r.answered (@Request.run (shake g) (K.φ g) (s.keepers i) r)).map (i, ·) ++ s.log } { n with keepers := Function.update n.keepers i N }
      { σ with keepers := Function.update σ.keepers i k } :=
  R.update r ⟨rfl, rfl, rfl, rfl⟩ (fun _ c => update_of_ne c ..) notes (by dsimp only; rw [update_self]; exact holds) (R.log.more _)
theorem same_forget (id) : Same (.forget id) := fun _ _ _ _ _ _ _ _ _ _ i R h =>
  ⟨rfl, R.still _ (by rw [R.notes]; exact bare_forget ..) ((R.holds i h).forget (R.tidy i).pools id)⟩
theorem same_close (id) : Same (.close id) := fun _ _ _ _ _ _ _ _ _ _ i R h =>
  ⟨rfl, R.still _ (by rw [R.notes]; exact bare_close ..) ((R.holds i h).sub (fun _ m => m) (fun _ m => m) List.eraseP_sublist.subset)⟩
theorem same_dropBlocks : Same .dropBlocks := fun _ _ _ _ _ _ _ _ _ _ i R h =>
  ⟨rfl, R.still _ (by rw [R.notes]; rfl) ((R.holds i h).sub (List.nil_subset _) (fun _ m => m) fun _ m => m)⟩
theorem same_decline (b) : Same (.decline b) := fun _ _ _ _ _ _ _ s n _ i R h => by
  have e : done ((n.keepers i).decline b) = ((done ((s.keepers i).decline b)).1, bare ((s.keepers i).decline b).1) := by
    rw [R.notes, bare_decline]; rfl
  exact ⟨(congrArg Prod.fst e :), R.still _ (congrArg Prod.snd e :) (decline_holds (R.holds i h) b)⟩
theorem same_flags (b) : Same (.flags b) := fun _ K g _ _ _ _ _ _ _ i R h => by
  obtain ⟨a, c, e⟩ := @flags_three _ _ _ _ _ _ (shake g) _ (R.holds i h) (R.tidy i) (R.holds i h).form b
  rw [← R.notes] at c
  exact ⟨(congrArg Prod.fst c).trans a.symm, R.still _ (congrArg Prod.snd c :) e⟩
theorem same_call (b) : Same (.call b) := fun _ _ _ _ _ _ _ _ _ _ i R h => by
  obtain ⟨a, c, e⟩ := call_three (R.holds i h) (R.tidy i) (R.holds i h).form b
  rw [← R.notes] at c
  exact ⟨(congrArg Prod.fst c).trans a.symm, R.still _ (congrArg Prod.snd c :) e⟩
end Three
end Refine.Ogive.Play
