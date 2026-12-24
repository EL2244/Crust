import Glaze.Finer.Game.Proof.Generated.PlantHidesTie
-- A copy of `Glaze.Game.Proof.Generated.PlantHidesDigests` for cells of 11 bits and more signers.
/-! # Hidden seeds and keys: the call that reads seeds and hashes them -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {R : ℕ}
namespace Digests
section Core
variable {C : Finset (Party ρ)} {R₀ : ℕ} {c : Core ρ} {p : Side ρ} {ω : Names ρ} {A : Set (Entries ρ × Slot ρ)} {K : Set (Slot ρ × B32)}
  {v : Entries ρ} {i : Party ρ} {U : PieceSet ρ} {s : SeedList ρ} {run : ℕ}
theorem named (a : (v, .inl U) ∈ A) (hU : C ⊆ U.1) : Named C ω A v (.digest v U (ω (v, .inl U))) := ⟨_, a, if_pos hU⟩
/-- The digest of a hidden seed is drawn. -/
theorem tie_hidden [D : DecidableEq (Entries ρ × PieceSet ρ)] (h : Tie C R₀ ω A K c p) (a : (v, .inl U) ∈ A) (hU : C ⊆ U.1) (e : c.hidden (v, U) = none) (d : Dig) :
    Tie C R₀ ω A K { c with hidden := update c.hidden (v, U) (some d) }
      { p with table := update p.table (.digest v U (ω (v, .inl U))) (some d) } := by
  have g := h.good
  refine ⟨h.tabs.write v rfl (fun z => ?_) (fun w z b => ?_) fun z b o => ?_, ⟨h.holds.mail, h.holds.got, h.holds.opened, h.holds.seeds⟩,
    ⟨g.tosses, g.owner, g.got, g.mail, g.opened, g.numbered, fun w U' o => ?_, g.pieces, g.noises, g.pairs⟩, h.act, h.asked⟩
  · by_cases b : z = .digest v U (ω (v, .inl U))
    · subst b
      exact .inr ⟨h.tabs.blank v _ (named a hU) ⟨rfl, e⟩, named a hU, fun b => by simpa using b.2⟩
    · exact .inl (update_of_ne b ..)
  · cases z <;> try exact b
    next w' U' x =>
    refine ⟨b.1, ?_⟩
    have : update c.hidden (v, U) (some d) (w, U') = none := b.2
    rw [update_apply] at this; split at this
    · cases this
    · exact this
  · cases z <;> try exact .inl o
    next w U' x =>
    have : update c.hidden (v, U) (some d) (w, U') = some b := o.1
    rw [update_apply] at this; split at this
    · next q => cases q; cases this; cases o.2; exact .inr (by simp only [update_self])
    · exact .inl ⟨this, o.2⟩
  · change update c.hidden (v, U) (some d) (w, U') ≠ none at o
    rw [update_apply] at o; split at o
    · next q => cases q; exact h.act ▸ a
    · exact g.hidden w U' o
/-- Party `i` keeps the seeds that it read. -/
theorem tie_got (h : Tie C R₀ ω A K c p) (hi : i ∉ C) (own : c.owner (v, i) = some run) (free : c.got (v, i) = none)
    (all : ∀ l ∉ C, c.owner (v, l) ≠ none) (hs : ∀ U, s U = none ↔ i ∈ U.1) (hm : ∀ U, i ∉ U.1 → s U = c.mail (v, U, i)) :
    Tie C R₀ ω A K { c with seeds := update c.seeds (i, run) s, got := update c.got (v, i) (some s) }
      { p with seeds := update p.seeds (i, run) (reseed C (front ω) v s), got := update p.got (v, i) (some (reseed C (front ω) v s)) } := by
  have g := h.good
  have keep {x s'} (e : c.got x = some s') : update c.got (v, i) (some s) x = some s' :=
    (update_of_ne (fun b => by simp [b, free] at e) ..).trans e
  have back {w l s'} (e : update c.got (v, i) (some s) (w, l) = some s') : w = v ∧ l = i ∧ s' = s ∨ (w, l) ≠ (v, i) ∧ c.got (w, l) = some s' := by
    rw [update_apply] at e; split at e
    · next b => cases b; cases e; exact .inl ⟨rfl, rfl, rfl⟩
    · next b => exact .inr ⟨b, e⟩
  have other {w l r} (b : (w, l) ≠ (v, i)) (o : c.owner (w, l) = some r) : (l, r) ≠ (i, run) := fun q => by
    cases q; exact b (by rw [(g.owner _ _ _ own).2 _ o])
  refine ⟨h.tabs.frame rfl (fun _ z b => by cases z <;> exact b) fun z a o => ?_,
    ⟨h.holds.mail, fun w l => ?_, h.holds.opened, fun w l r s' o e => ?_⟩,
    ⟨g.tosses, g.owner, fun w l s' e => ?_, g.mail, fun w l o => ?_, g.numbered, g.hidden, g.pieces, g.noises, g.pairs⟩, h.act, h.asked⟩
  · cases z <;> try exact o
    · obtain ⟨w, x, y, l, hl, s', e, q⟩ := o
      rcases back e with ⟨rfl, -⟩ | e
      · exact (g.unripe hi free (g.noises _ _ x).1).elim
      · exact ⟨w, x, y, l, hl, s', e.2, q⟩
    · obtain ⟨w, x, y, l, hl, s', e, q⟩ := o
      rcases back e with ⟨rfl, -⟩ | e
      · exact (g.unripe hi free (g.pairs _ _ _ (Option.ne_none_iff_exists'.2 ⟨_, x⟩))).elim
      · exact ⟨w, x, y, l, hl, s', e.2, q⟩
  · show update p.got (v, i) _ (w, l) = (update c.got (v, i) _ (w, l)).map _
    by_cases b : (w, l) = (v, i)
    · cases b; simp only [update_self, Option.map_some]
    · simp only [update_of_ne b, h.holds.got]
  · show update p.seeds (i, run) _ (l, r) = _
    rcases back e with ⟨rfl, rfl, rfl⟩ | e
    · cases own.symm.trans o; exact update_self ..
    · exact (update_of_ne (other e.1 o) ..).trans (h.holds.seeds w l r s' o e.2)
  · rcases back e with ⟨rfl, rfl, rfl⟩ | e
    · exact ⟨fun r o => by cases own.symm.trans o; exact update_self .., hs, all, fun U _ => hm U⟩
    · obtain ⟨a, b⟩ := g.got w l s' e.2
      exact ⟨fun r o => (update_of_ne (other e.1 o) ..).trans (a r o), b⟩
  · obtain ⟨s', a, b⟩ := g.opened w l o
    refine ⟨s', keep a, fun l' hl U x y => ?_⟩
    obtain ⟨s₀, e₀, e₁⟩ := Option.map_eq_some_iff.1 (b l' hl U x y)
    exact Option.map_eq_some_iff.2 ⟨s₀, keep e₀, e₁⟩
end Core
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {ω : Names Γ.ρ} {A : Set (Entries Γ.ρ × Slot Γ.ρ)}
  {K : Set (Slot Γ.ρ × B32)} {v : Entries Γ.ρ} {i : Party Γ.ρ}
/-- The seeds that party `i` reads. -/
def inbox (m : Mach Γ R) (v : Entries Γ.ρ) (i : Party Γ.ρ) : SeedList Γ.ρ := fun U => if i ∈ U.1 then none else m.board.mail (v, U, i)
theorem serve_inbox (k v') (m : Mach Γ R) : (across fun U : PieceSet Γ.ρ => if i ∈ U.1 then pure none else ask₅ (.read v U)).serve (low C k i v') m =
    pure (inbox m v i, m) := Writing.across_hit fun U => by
  unfold inbox; split <;> rfl
/-- The loop over the pieces keeps the levels tied, and leaves seeds and runs as they were in `u₀`. -/
def Loop (C : Finset (Party Γ.ρ)) (R₀ : ℕ) (ω : Names Γ.ρ) (A : Set (Entries Γ.ρ × Slot Γ.ρ)) (K : Set (Slot Γ.ρ × B32))
    (u₀ m u : Mach Γ R) : Prop :=
  Close C R₀ ω A K m u ∧ u.got = u₀.got ∧ u.owner = u₀.owner ∧ u.board.mail = u₀.board.mail
theorem runs_digest {u₀ : Mach Γ R} (all : ∀ l ∉ C, u₀.owner (v, l) ≠ none) (v') (s : SeedList Γ.ρ) (hs : ∀ U, i ∈ U.1 → s U = none) (U) :
    Runs (low C 2 i v') (low C 3 i v') (Loop C R₀ ω A K u₀) ((reseed C (front ω) v s U).elim (pure 0) fun x => ora₅ (.digest v U x))
      ((s U).elim (pure 0) fun x => ora₅ (.digest v U x)) := by
  rcases e : s U with _ | x
  · simp only [reseed, e]; exact .pure _
  rintro m u ⟨h, same⟩
  by_cases hU : C ⊆ U.1
  · rw [show reseed C (front ω) v s U = some (front ω (v, U)) by simp only [reseed, e, Option.map_some, if_pos hU]]
    simp only [Option.elim_some, ora₅, serve_call, low, show ¬ 3 ≤ 2 by norm_num, false_and, if_false, le_refl, true_and, if_pos hU]
    obtain ⟨p, rfl, t⟩ := id h
    have a : (v, .inl U) ∈ A := by
      obtain ⟨d, x⟩ := exists_dealer (mt (hs U) (by simp [e]))
      exact t.act ▸ ⟨hU, d, x, (congrFun same.2.1 (v, d)).trans_ne (all d fun y => dealer_not_mem x (hU y))⟩
    unfold Mach.read cell
    rcases b : u.hidden (v, U) with _ | d
    · rw [show (lower u p).table (.digest v U (front ω (v, U))) = none from t.tabs.blank v _ (named a hU) ⟨rfl, b⟩]
      simp only [Option.elim_none, Functor.map_map]
      exact .both _ fun d => ⟨rfl, ⟨_, rfl, tie_hidden (D := fun _ _ => propDecidable _) t a hU b d⟩, same⟩
    · rw [show (lower u p).table (.digest v U (front ω (v, U))) = some d from t.tabs.full (.digest v U _) d ⟨b, rfl⟩]
      exact .pure ⟨rfl, h, same⟩
  · rw [show reseed C (front ω) v s U = some x by simp only [reseed, e, Option.map_some, if_neg hU]]
    simp only [Option.elim_some, ora₅, serve_call, low, show ¬ 3 ≤ 2 by norm_num, false_and, if_false, le_refl, true_and, if_neg hU]
    refine ((h.read' (z := .digest v U x) (if_neg hU)).leaves (read_leaves u _)).mono ?_
    rintro r r' ⟨a, T, b, -⟩
    refine ⟨a.1, a.2, ?_⟩
    rw [b]; exact same
end Digests
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ}
open Digests
theorem follows_digests (i run v) : Follows test C n Qr R₀ (.act i run (.digests v)) := by
  rintro R X ω A K _ u ⟨hi, own, free, all⟩ h
  obtain ⟨p, rfl, t⟩ := id h
  have seeds : inbox (lower u p) v i = reseed C (front ω) v (inbox u v i) := funext fun U => by
    simp only [inbox, reseed]; split
    exacts [rfl, t.holds.mail v U i]
  have hs (U) (e : i ∈ U.1) : inbox u v i U = none := by simp only [inbox, if_pos e]
  have run' (k) (m : Mach Γ R) : go test C k X (.act i run (.digests v)) m = (fun r => (r.1, r.2.after (.act i run (.digests v)) r.1)) <$>
      byCode test C k i run (fun _ => {}) (.digests v) m := rfl
  simp only [run', byCode, operate₅, serve_seq, serve_inbox, LawfulMonad.pure_bind, seeds, ne_eq, reseed_eq_none]
  split
  · next full =>
    simp only [serve_map, Functor.map_map]
    refine (Runs.across (runs_digest (u₀ := u) all _ _ hs) _ _ ⟨h, rfl, rfl, rfl⟩).map ?_
    rintro ⟨d, m'⟩ ⟨d', u'⟩ ⟨e, ⟨p', e', t'⟩, a, b, c⟩
    dsimp only at e e' t' a b c ⊢
    subst e e'
    have := tie_got (s := inbox u v i) t' hi ((congrFun b _).trans own) ((congrFun a _).trans free) (fun l hl => (congrFun b _).trans_ne (all l hl))
      (fun U => ⟨fun e => by_contra fun x => full U x e, hs U⟩) fun U e => (show inbox u v i U = _ by simp only [inbox, if_neg e]).trans (congrFun c _).symm
    refine ⟨rfl, ?_⟩
    simp only [Mach.after, reduceCtorEq, if_false, update_self]
    refine ⟨_, ?_, (congrArg (fun c : Core Γ.ρ => { c with got := update u'.got (v, i) (some (inbox u v i)) })
      (core_secrets u' (i, run) { u.secrets (i, run) with seeds := inbox u v i } (update u'.keys i (u.keys i)))).symm ▸ this⟩
    exact congrArg (fun m : Mach Γ R => { m with got := update p'.got (v, i) (some (reseed C (front ω) v (inbox u v i))) })
      (lower_secrets u' p' (i, run) { u.secrets (i, run) with seeds := inbox u v i } _ _)
  · simp only [serve_pure, map_pure, update_eq_self, Mach.after, if_true]
    exact .pure ⟨rfl, h⟩

end Glaze.Game.Generated.Plant.Hiding
