import Refine.OgiveGame.Proof.Frame.Refused
/-! # Two pairs: the relation under a request at one party -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common
open Common.Hop (eval)
open Single
namespace Pairs
variable {slots : Bool} {Y : Setup slots} {K : Calls Y} {g : Y.Tables} {a : Rho × Mat} {fit : Y.Fit} {drawn : Drawn g} {s : Hosted Y} {n : Notes Y}
  {σ σ' : Ogive.Pairs.State slots Y.Γ} {i : Y.Party}
/-- The world of the relation. -/
abbrev Rel.world (_ : Rel K g a fit drawn s n σ) : World Y := ⟨K, g, a, n.t, σ.key.getD 0, fit, drawn⟩
/-- A party that keeps a pool has a key. -/
theorem Rel.keyed (R : Rel K g a fit drawn s n σ) {id q} (e : (s.keepers i).pool id = .ok q) :
    ∃ all, σ.key = some all ∧ n.t = Ogive.Pairs.vector a.2 all := by
  cases h : σ.key with
  | none => have := (pool_ok e).1; rw [((R.early.2 h).2 i).1] at this; cases this
  | some all => exact ⟨all, rfl, (R.key all h).1⟩
theorem Rel.update (R : Rel K g a fit drawn s n σ) (r : Request) {N : Keeper} {used}
    (same : σ'.dealt = σ.dealt ∧ σ'.key = σ.key ∧ σ'.runs = σ.runs) (cap : σ'.attempts = used ∧ used.card ≤ Y.Qa)
    (others : ∀ j, j ≠ i → σ'.keepers j = σ.keepers j) (notes : N = bare (@Request.run (shake g) (K.φ g) (s.keepers i) r).2)
    (holds : Holds R.world i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2 (σ'.keepers i))
    (log : Logged σ'.log ((r.answered (@Request.run (shake g) (K.φ g) (s.keepers i) r)).map (i, ·) ++ s.log)) :
    Rel K g a fit drawn { s with keepers := Function.update s.keepers i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2,
                                 log := (r.answered (@Request.run (shake g) (K.φ g) (s.keepers i) r)).map (i, ·) ++ s.log, attempts := used }
      { n with keepers := Function.update n.keepers i N, attempts := used } σ' := by
  obtain ⟨t, e, l, m⟩ := @Tidy.run _ (shake g) (K.φ g) (R.tidy i) r
  obtain ⟨a1, a2, a3⟩ := same
  obtain ⟨i1, i2, i3, -, -, i6⟩ := R.ideal
  have at' (p : Y.Party → Keeper → Prop) (here : p i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2) (rest : ∀ j, j ≠ i → p j (s.keepers j)) (j) :
      p j (Function.update s.keepers i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2 j) := by
    by_cases c : j = i
    · subst c; rwa [update_self]
    · rw [update_of_ne c]; exact rest j c
  refine ⟨by rw [a1, a2, a3]; exact ⟨i1, i2, i3, cap.1.symm, cap.1.symm, i6⟩, ⟨by rw [a1, a2]; exact R.early.1, fun h => ?_⟩, cap.1 ▸ cap.2,
    by rw [a3]; exact R.runs, fun all h => ?_, fun j => ?_, at' (fun _ k => Tidy k) t fun j _ => R.tidy j, ?_, log⟩
  · have := R.early.2 (a2 ▸ h)
    exact ⟨this.1, at' (fun _ k => k.pools = [] ∧ k.named = []) ⟨List.length_eq_zero_iff.1 (by rw [(this.2 i).1] at l; exact Nat.le_zero.1 l),
      m.trans (this.2 i).2⟩ fun j _ => this.2 j⟩
  · have := R.key all (a2 ▸ h)
    exact ⟨this.1, at' (fun j k => k.s = (keepers a n.t all j).s) (e.trans (this.2 i)) fun j _ => this.2 j⟩
  · dsimp only
    by_cases c : j = i
    · subst c; rw [update_self, update_self, notes]
    · rw [update_of_ne c, update_of_ne c, R.notes]
  · rw [a2]
    exact at' (fun j k => j ≠ Y.u → Holds R.world j k (σ'.keepers j)) (fun _ => holds) fun j c h => others j c ▸ R.holds j h
/-- A request other than Open leaves the attempts under the cap as they are. -/
theorem Rel.used (R : Rel K g a fit drawn s n σ) {r : Request} (h : opened (s.keepers i) s.attempts r = s.attempts) (p : Prop) [Decidable p] :
    σ.attempts = (if p then opened (s.keepers i) s.attempts r else s.attempts) ∧
      (if p then opened (s.keepers i) s.attempts r else s.attempts).card ≤ Y.Qa := by
  rw [h, ite_self, R.ideal.2.2.2.1]; exact ⟨rfl, R.capped⟩
/-- The model does not move. -/
theorem Rel.still (R : Rel K g a fit drawn s n σ) (r : Request) {N : Keeper} {used} (cap : σ.attempts = used ∧ used.card ≤ Y.Qa)
    (notes : N = bare (@Request.run (shake g) (K.φ g) (s.keepers i) r).2)
    (holds : Holds R.world i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2 (σ.keepers i)) :
    Rel K g a fit drawn { s with keepers := Function.update s.keepers i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2,
                                 log := (r.answered (@Request.run (shake g) (K.φ g) (s.keepers i) r)).map (i, ·) ++ s.log, attempts := used }
      { n with keepers := Function.update n.keepers i N, attempts := used } σ :=
  R.update r ⟨rfl, rfl, rfl⟩ cap (fun _ _ => rfl) notes holds (R.log.more _)
/-- The model moves at the keeper of the party alone. -/
theorem Rel.at (R : Rel K g a fit drawn s n σ) (r : Request) {N : Keeper} {k used} (cap : σ.attempts = used ∧ used.card ≤ Y.Qa)
    (notes : N = bare (@Request.run (shake g) (K.φ g) (s.keepers i) r).2)
    (holds : Holds R.world i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2 k) :
    Rel K g a fit drawn { s with keepers := Function.update s.keepers i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2,
                                 log := (r.answered (@Request.run (shake g) (K.φ g) (s.keepers i) r)).map (i, ·) ++ s.log, attempts := used }
      { n with keepers := Function.update n.keepers i N, attempts := used } { σ with keepers := Function.update σ.keepers i k } :=
  R.update r ⟨rfl, rfl, rfl⟩ cap (fun _ c => update_of_ne c ..) notes (by dsimp only; rw [update_self]; exact holds) (R.log.more _)
theorem form_ne {W : World Y} {k : Keeper} {k'} (H : Holds W i k k') : k.s.g.τ.form ≠ .three := by rw [H.form]; cases slots <;> nofun
theorem same_forget (id) : Same (.forget id) := fun _ _ _ _ _ _ _ _ _ _ _ i R h _ =>
  ⟨rfl, R.still _ (R.used rfl _) (by rw [R.notes]; exact bare_forget ..) ((R.holds i h).forget (R.tidy i).pools id)⟩
theorem same_close (id) : Same (.close id) := fun _ _ _ _ _ _ _ _ _ _ _ i R h _ =>
  ⟨rfl, R.still _ (R.used rfl _) (by rw [R.notes]; exact bare_close ..) ((R.holds i h).sub (fun _ m => m) (fun _ m => m) List.eraseP_sublist.subset)⟩
theorem same_dropBlocks : Same .dropBlocks := fun _ _ _ _ _ _ _ _ _ _ _ i R h _ =>
  ⟨rfl, R.still _ (R.used rfl _) (by rw [R.notes]; rfl) ((R.holds i h).sub (List.nil_subset _) (fun _ m => m) fun _ m => m)⟩
theorem same_decline (b) : Same (.decline b) := fun _ _ _ _ _ _ _ _ s n _ i R h _ => by
  have e : done ((n.keepers i).decline b) = ((done ((s.keepers i).decline b)).1, bare ((s.keepers i).decline b).1) := by
    rw [R.notes, bare_decline]; rfl
  exact ⟨(congrArg Prod.fst e :), R.still _ (R.used rfl _) (congrArg Prod.snd e :) (decline_holds (R.holds i h) b)⟩
theorem same_score (b) : Same (.score b) := fun _ _ K g _ _ _ _ _ _ _ i R h _ => by
  obtain ⟨a, c, e⟩ := @score_pairs _ _ _ _ _ _ (shake g) (K.φ g 0) (R.holds i h) (form_ne (R.holds i h)) b
  rw [← R.notes] at c
  exact ⟨(congrArg Prod.fst c).trans a.symm, R.still _ (R.used rfl _) (congrArg Prod.snd c :) e⟩
theorem same_release (b) : Same (.release b) := fun _ _ K g _ _ _ _ _ _ _ i R h _ => by
  obtain ⟨a, c, e⟩ := release_pairs (K.φ g 1) (R.holds i h) (form_ne (R.holds i h)) b
  rw [← R.notes] at c
  exact ⟨(congrArg Prod.fst c).trans a.symm, R.still _ (R.used rfl _) (congrArg Prod.snd c :) e⟩
theorem same_reclaim (b) : Same (.reclaim b) := fun _ _ _ _ _ _ _ _ _ _ _ i R h _ => by
  obtain ⟨a, c, e⟩ := reclaim_pairs (R.holds i h) (R.tidy i) (form_ne (R.holds i h)) b
  rw [← R.notes] at c
  exact ⟨(congrArg Prod.fst c).trans (congrArg (Option.map _) a).symm, R.still _ (R.used rfl _) (congrArg Prod.snd c :) e⟩
end Pairs
end Refine.Ogive.Play
