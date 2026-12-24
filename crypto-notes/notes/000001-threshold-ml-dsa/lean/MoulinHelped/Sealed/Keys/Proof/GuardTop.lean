import MoulinHelped.Sealed.Keys.Proof.GuardSteps
import MoulinHelped.Sealed.Keys.Proof.World
/-! # The step to the guarded game -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α : Type} {W : Wire G}
namespace Guard

theorem countable_below : ∀ z, Countable (Below G z) := fun z => by
  rcases z with (c | c) | z
  · cases c with
    | base x => exact Sealed.countable_oracle (.inr x)
    | _ => infer_instance
  · cases c with
    | base x => exact countable_oracle (.inr x)
    | _ => infer_instance
  · exact Sealed.countable_oracle (G := G) (.inl z)
/-- Code that asks nothing for machines and nothing of the KEM. -/
def Mute : Served G α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Mute (k b)
  | .ask x k => ((∀ i w, x ≠ .wish i w) ∧ ∀ c w, x ≠ .kem c w) ∧ ∀ r, Mute (k r)
theorem Mute.bind {β} {p : Served G α} {f : α → Served G β} (h : Mute p) (h' : ∀ a, Mute (f a)) : Mute (p >>= f) := by
  show Mute (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem mute_aside (p : X α) : Mute (aside' (G := G) p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨⟨nofun, nofun⟩, ih⟩
theorem mute_opening : Mute (opening' W) := by
  have keys (l : List (Party G × Party G)) : Mute (l.mapM fun p => (.ask (.key p) fun k => .ret (p, k) : Served G ((Party G × Party G) × Dig))) := by
    induction l with
    | nil => trivial
    | cons p l ih => rw [List.mapM_cons]; exact Mute.bind ⟨⟨nofun, nofun⟩, fun _ => trivial⟩ fun _ => ih.bind fun _ => trivial
  have hedges {n} (e : Fin n → Party G) : Mute (each n fun i => (.ask (.hedge (e i)) .ret : Served G Dig)) := by
    induction n with
    | zero => trivial
    | succ n ih => exact Mute.bind (p := .ask (.hedge (e 0)) .ret) ⟨⟨nofun, nofun⟩, fun _ => trivial⟩ fun _ => (ih fun i => e i.succ).bind fun _ => trivial
  exact (keys _).bind fun _ => (hedges id).bind fun _ => trivial
/-- It keeps the state, with or without the guard. -/
theorem Mute.serve {p : Served G α} (h : Mute p) (s : Mid G) :
    p.serve (mid true false false false) s = p.serve (mid false false false false) s ∧ Leaves (·.2 = s) (p.serve (mid false false false false) s) := by
  induction p with
  | ret a => exact ⟨rfl, rfl⟩
  | draw q k ih => exact ⟨congrArg (Prog.draw q) (funext fun b => (ih b (h b)).1), fun b => (ih b (h b)).2⟩
  | ask x k ih =>
    have : mid true false false false x s = mid false false false false x s ∧ Leaves (·.2 = s) (mid false false false false x s) := by
      cases x with
      | wish i w => exact (h.1.1 i w rfl).elim
      | kem c w => exact (h.1.2 c w rfl).elim
      | ask x | more x => exact ⟨rfl, Rule.leaves_bind (Rule.leaves_true _) fun _ _ => rfl⟩
      | ora | side => exact ⟨rfl, fun _ => rfl⟩
      | key | hedge => exact ⟨rfl, rfl⟩
    refine ⟨?_, Rule.leaves_bind this.2 fun r e => e ▸ (ih r.1 (h.2 _)).2⟩
    show (mid true false false false x s).bind _ = (mid false false false false x s).bind _
    rw [this.1]
    exact Rule.bind_congr_leaves this.2 fun r e => e ▸ (ih r.1 (h.2 _)).1
theorem serve_wishes (b : Bool) (i : Party G) (p : Acts G α) (s : Mid G) :
    (p.via fun w => (.ask (.wish i w) .ret : Served G _)).serve (mid b false false false) s = p.serve (fun x s => s.wish b false false false i x) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun c => ih c s)
  | ask x k ih => exact congrArg (Prog.bind (s.wish b false false false i x)) (funext fun r => ih r.1 r.2)
variable (g : Tbl G)
theorem runs_seen (i : Party G) (p : Acts G α) (s : Mid G) : s.seen ⊆ (runs g false false false false i p s).2.seen := by
  induction p generalizing s with
  | ret a => exact List.Subset.refl _
  | draw q k ih => exact ih _ s
  | ask x k ih =>
    rw [runs_ask]
    refine List.Subset.trans ?_ (ih ..)
    cases x with
    | cts => exact List.subset_cons_self ..
    | send => exact List.Subset.refl _
    | flow => rw [does_flow]; dsimp only; rewrite [if_neg (by simp), if_neg (by simp)]; exact List.Subset.refl _
    | wide => rewrite [does_wide, if_neg (by simp)]; exact List.Subset.refl _
    | old κ x =>
      cases x with
      | hash | nonce => exact List.subset_cons_self ..
      | close => rw [does_close, if_neg (by simp)]; unfold Mid.closed; split <;> exact List.Subset.refl _
      | check => rewrite [does_check]; exact List.Subset.refl _
      | due => rewrite [does_due]; exact List.Subset.refl _
      | expects => rewrite [does_expects]; exact List.Subset.refl _
      | pub => rewrite [does_pub]; exact List.Subset.refl _
      | tag => rewrite [does_tag]; exact List.Subset.refl _
      | runKey => rewrite [does_runKey, if_neg (by simp)]; exact List.Subset.refl _
      | seeds => rewrite [does_seeds, if_neg (by simp)]; exact List.Subset.refl _
      | ora => exact List.Subset.refl _
      | deposit => rewrite [does_deposit, if_neg (by simp)]; exact List.Subset.refl _
      | padded => rw [does_padded, if_neg (by simp)]; unfold Mid.paddedAt; dsimp only; split <;> exact List.Subset.refl _
      | verdict => rewrite [does_verdict, if_neg (by simp)]; exact List.Subset.refl _
/-- A call of the KEM keeps the log, the seals and the kinds. -/
theorem kem_keeps (s : Mid G) (c x) : let s' := (eval g (s.kem c x)).2; s'.seen = s.seen ∧ s'.formed = s.formed ∧ s'.kinds = s.kinds ∧
    s'.uses = s.uses ∧ s'.spoke = s.spoke := by
  cases x with
  | encaps => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | secret => simp only [Mid.kem]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- The answer to a move at a fixed table. -/
def replied (b : Bool) : (x : Threshold.Move (layered W)) → Seats W × Mid G → x.Reply × Seats W × Mid G
  | .oracle (.inl (.inl z)), s => (g (.inr z), s)
  | .oracle (.inl (.inr x)), s => (s.2.askAt g false x, s)
  | .oracle (.inr x), s => (eval g (s.2.more x), s)
  | .step i run x, s => if ¬ s.1.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ s.1.log.Started i run t) then
      let y := runs g b false false false i ((s.1.desk i).step i W x) s.2
      (some (y.1.1, []), ⟨s.1.log.add (.step i run x y.1.1 []), update s.1.desk i y.1.2⟩, y.2) else (none, s)
  | .corrupt _, s => (none, s)
  | .ideal c x, s => if ∀ i ∈ c, s.1.log.Corrupt i then (some (eval g (s.2.kem c x)).1, s.1, (eval g (s.2.kem c x)).2) else (none, s)
theorem nest_eq (b : Bool) (x : Threshold.Move (layered W)) (s) : fixed g (Law.nest moving' (mid b false false false) x s) = .pure (replied g b x s) := by
  cases x with
  | oracle z =>
    rcases z with (z | z) | z
    · rfl
    · exact (fixed_eval g (Hop.noDraw_map _ (Hop.noDraw_bind (Hop.noDraw_map _ (noDraw_ask ..)) fun _ => by exact trivial))).trans
        (congrArg _ ((eval_map ..).trans (by erw [eval_bind, eval_map]; rfl)))
    · exact (fixed_eval g (Hop.noDraw_map _ (Hop.noDraw_bind (Hop.noDraw_map _ (noDraw_more ..)) fun _ => by exact trivial))).trans
        (congrArg _ ((eval_map ..).trans (by erw [eval_bind, eval_map]; rfl)))
  | corrupt => rfl
  | ideal c x =>
    rw [Law.nest, moving', replied]
    split
    · exact (fixed_eval g (Hop.noDraw_map _ (Hop.noDraw_bind (noDraw_kem ..) fun _ => by exact trivial))).trans
        (congrArg _ ((eval_map ..).trans (by erw [eval_bind]; rfl)))
    · rfl
  | step i run x =>
    rw [Law.nest, moving', replied]
    split
    · rw [show ∀ (f : _ → _) (p : Served G _), (f <$> p).serve (mid b false false false) s.2 = (fun r => (f r.1, r.2)) <$> p.serve (mid b false false false) s.2 from
        fun _ _ => Law.serve_bind .., serve_wishes, fixed_map, fixed_map, runs_fixed (still_desk ..).1, PMF.pure_map, PMF.pure_map]
    · rfl
theorem leaves_fixed {P : α → Prop} {p : Low G α} (h : Leaves P p) {g} : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => exact fun b m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun b m => let ⟨c, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih c (h c) b m
  | ask z k ih => exact ih _ (h _)
theorem leaves_both {P P' : α → Prop} {p : Low G α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun v => ih v (h v) (h' v)
theorem leaves_served {P : α → Prop} {p : Served G α} (h : Leaves P p) (k : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)) (s) :
    Leaves (fun r => P r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q c ih => exact fun b => ih b (h b) s
  | ask z c ih => exact Rule.leaves_bind (Rule.leaves_true _) fun r _ => ih r.1 (h r.1) r.2
theorem on_until {I Q σ : Type} {R : Q → Type} {f : Low G (I × σ)} {h h' : (x : Q) → σ → Low G (R x × σ)} {l : α → σ → Low G Bool} (Inv : Tbl G → σ → Prop)
    (bad : σ → Prop) (stay : ∀ g x s, bad s → ∀ r ∈ (fixed g (h x s)).support, bad r.2) (lost : ∀ g a s, bad s → fixed g (l a s) true = 0)
    (same : ∀ g x s, Inv g s → ∃ r, fixed g (h x s) = .pure r ∧ Inv g r.2 ∧ (¬ bad r.2 → fixed g (h' x s) = .pure r)) (first : ∀ g, Leaves (fun y => Inv g y.2) f)
    (A : I → Prog Q R α) : (Game.on (belowLaw G) f h l).chance A ≤ (Game.on (belowLaw G) f h' l).chance A := by
  have := countable_below (G := G)
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le (belowLaw G) (play f h l A) (play f h' l A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (avg_le_avg fun y m => Sealed.Guard.val_until' (Inv g) bad (stay g) (lost g) (same g) _ _ (leaves_fixed (first g) y m)).trans le_self_add
  simpa [lazy_pure] using this
def Inv (s : Seats W × Mid G) : Prop := let R := fun j => (s.1.desk j).records; Fair g R s.2 ∧ ∀ i, AllSeated g R (s.1.desk i) s.2 i
end Guard
open Guard in
theorem guarded_by {fin : α → Seats W → X Bool} (A) : (logged G).chance ((worldBy W fin).run A) ≤ (guarded G).chance ((worldBy W fin).run A) := by
  rw [logged, guarded, staged, staged, world_on', world_on']
  simp only [(mute_opening.serve _).1, ((mute_aside _).serve _).1]
  refine on_until Inv (fun s => ¬ s.2.seen.Apart) (fun g x s b r m => ?_) (fun g f s b => ?_) (fun g x s i => ?_) (fun g => ?_) A
  · rw [nest_eq, PMF.mem_support_pure_iff] at m
    subst m
    refine fun u => b (Seen.Apart.mono u ?_)
    rcases x with ((_ | _) | _) | _ | _ | ⟨c, x⟩
    · exact List.Subset.refl _
    · exact List.Subset.refl _
    · exact List.Subset.refl _
    · rw [Guard.replied]; split
      exacts [runs_seen .., List.Subset.refl _]
    · exact List.Subset.refl _
    · rw [Guard.replied]; split
      exacts [(kem_keeps g s.2 c x).1 ▸ List.Subset.refl _, List.Subset.refl _]
  · rw [fixed_bind, bind_true]
    refine le_antisymm ((avg_le_avg fun r m => ?_).trans (avg_const _ 0).le) zero_le
    have : ¬ s.2.Apart := fun u => b u.1
    simp [leaves_fixed ((mute_aside _).serve _).2 r m, this]
  · refine ⟨_, nest_eq .., ?_⟩
    rw [nest_eq]
    rcases x with ((_ | _) | _) | ⟨j, run, x⟩ | _ | ⟨c, x⟩
    · exact ⟨i, fun _ => rfl⟩
    · exact ⟨i, fun _ => rfl⟩
    · exact ⟨i, fun _ => rfl⟩
    rotate_left
    · exact ⟨i, fun _ => rfl⟩
    · simp only [Guard.replied]
      split
      swap; · exact ⟨i, fun _ => trivial⟩
      have k := kem_keeps g s.2 c x
      have e : Ext g (fun j => (s.1.desk j).records) s.2 (eval g (s.2.kem c x)).2 := .same (k.1 ▸ List.Subset.refl _) k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2
      exact ⟨⟨e.fair i.1, fun k q a m => Placed.mono (i.2 k q a m) e⟩, fun _ => trivial⟩
    simp only [Guard.replied]
    split
    swap; · exact ⟨i, fun _ => rfl⟩
    obtain ⟨e, ⟨p, l, grown⟩, u⟩ := fine_desk (g := g) (W := W) i.1 rfl (i.2 j) x
    have more (k) : ∃ x', (update s.1.desk j (runs g false false false false j ((s.1.desk j).step j W x) s.2).1.2 k).records = (s.1.desk k).records ++ x' := by
      by_cases c : k = j
      · subst c; exact ⟨l, by rw [update_self]; exact grown⟩
      · exact ⟨[], by rw [update_of_ne c]; simp⟩
    refine ⟨⟨⟨fun y m => ((e.fair i.1).1 y m).grow more, (e.fair i.1).2, (e.fair i.1).3⟩, fun k q a m => Placed.grow ?_ more⟩, fun c => by rw [u (not_not.1 c)]⟩
    by_cases c : k = j
    · subst c; exact p q a (by simpa only [update_self] using m)
    · exact Placed.mono (i.2 k q a (by simpa only [update_of_ne c] using m)) e
  · refine Rule.leaves_bind (P := fun y : Unit × Mid G => y.2.formed = [] ∧ y.2.kinds = [] ∧ y.2.uses = []) (fun _ => by exact ⟨rfl, rfl, rfl⟩) fun y e => Rule.leaves_bind
      (P := fun r => r.2 = y.2 ∧ r.1.2.desk = fun _ => {}) ?_ fun r u => ⟨⟨fun _ m => (by rw [show _ = y.2 from u.1, e.1] at m; cases m),
        fun _ m => (by rw [show _ = y.2 from u.1, e.2.1] at m; cases m), fun _ m => (by rw [show _ = y.2 from u.1, e.2.2] at m; cases m)⟩, fun i => by show AllSeated _ _ (r.1.2.desk i) _ _; rw [u.2]; exact nofun⟩
    exact leaves_both (mute_opening.serve _).2 (leaves_served (P := fun r : Start W × Seats W => r.2.desk = fun _ => {})
      (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => by exact rfl) _ _)
theorem toGuarded : ToGuarded := fun _ _ A => guarded_by A
end MoulinHelped.Sealed.Keys
