import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Guard
/-! # The step to the guarded game -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α : Type} {D : Form G V}
namespace Guard

theorem countable_below : ∀ z, Countable (Below G z) := fun z => by
  rcases z with (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩) | z
  all_goals first | exact countable_oracle (.inr x) | exact countable_oracle (G := G) (.inl z) | infer_instance
/-- Code that asks nothing for machines. -/
def Mute : Serving G α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Mute (k b)
  | .ask x k => (∀ i w, x ≠ .want i w) ∧ ∀ r, Mute (k r)
theorem Mute.bind {β} {p : Serving G α} {f : α → Serving G β} (h : Mute p) (h' : ∀ a, Mute (f a)) : Mute (p >>= f) := by
  show Mute (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem mute_aside (p : X α) : Mute (aside' (G := G) p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨nofun, ih⟩
theorem mute_opening : Mute (opening' D) := by
  have falls (l : List (Party G)) : Mute (l.mapM fun i => (.ask (.fall i) fun k => .ret (i, k) : Serving G (Party G × (Party G → Dig) × Dig))) := by
    induction l with
    | nil => trivial
    | cons p l ih => rw [List.mapM_cons]; exact Mute.bind ⟨nofun, fun _ => trivial⟩ fun _ => ih.bind fun _ => trivial
  exact (mute_aside _).bind fun _ => (falls _).bind fun _ => trivial
/-- No more has changed than the parties that have fallen and their draws. -/
structure Kept (s s' : Mid G) : Prop where
  (formed : s'.formed = s.formed) (seen : s'.seen = s.seen) (sources : s'.vault.sources = s.vault.sources) (fallen : s.vault.fallen ⊆ s'.vault.fallen)
theorem Kept.rfl {s : Mid G} : Kept s s := ⟨Eq.refl _, Eq.refl _, Eq.refl _, List.Subset.refl _⟩
theorem Kept.trans {s s' s'' : Mid G} (h : Kept s s') (h' : Kept s' s'') : Kept s s'' :=
  ⟨h'.1.trans h.1, h'.2.trans h.2, h'.3.trans h.3, List.Subset.trans h.4 h'.4⟩
/-- It meets no guard. -/
theorem Mute.serve {p : Serving G α} (h : Mute p) (s : Mid G) :
    p.serve (mid true false) s = p.serve (mid false false) s ∧ Leaves (Kept s ·.2) (p.serve (mid false false) s) := by
  induction p generalizing s with
  | ret a => exact ⟨rfl, .rfl⟩
  | draw q k ih => exact ⟨congrArg (Prog.draw q) (funext fun b => (ih b (h b) s).1), fun b => (ih b (h b) s).2⟩
  | ask x k ih =>
    have : mid true false x s = mid false false x s ∧ Leaves (Kept s ·.2) (mid false false x s) := by
      cases x with
      | want i w => exact (h.1 i w rfl).elim
      | ask x => exact ⟨rfl, Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Kept.rfl⟩
      | ora | side => exact ⟨rfl, fun _ => Kept.rfl⟩
      | fall j =>
        refine ⟨rfl, ?_⟩; rw [mid]; split
        · exact Kept.rfl
        · exact Rule.leaves_bind (P := fun k => k.sources = s.vault.sources ∧ s.vault.fallen ⊆ k.fallen)
            (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ⟨rfl, List.subset_append_left ..⟩) fun _ u => ⟨rfl, rfl, u.1, u.2⟩
    refine ⟨?_, Rule.leaves_bind this.2 fun r e => leaves_imp (ih r.1 (h.2 _) r.2).2 fun _ => e.trans⟩
    show (mid true false x s).bind _ = (mid false false x s).bind _
    rw [this.1]
    exact congrArg _ (funext fun r => (ih r.1 (h.2 _) r.2).1)
variable (g : Tbl G)
theorem leaves_eval {P : α → Prop} {p : Low G α} (h : Leaves P p) : P (eval g p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)
theorem mid_seen (x : Svc G) (s : Mid G) : s.seen ⊆ (eval g (mid false false x s)).2.seen := by
  by_cases c : ∀ i w, x ≠ .want i w
  · have := leaves_eval g (Mute.serve (p := .ask x .ret) ⟨c, fun _ => trivial⟩ s).2
    erw [eval_bind] at this
    exact this.seen ▸ List.Subset.refl _
  obtain ⟨i, x, rfl⟩ : ∃ i w, x = .want i w := by simpa using c
  rw [mid]; split
  · exact List.Subset.refl _
  let _ := Bad.of s.vault.fallen.toFinset
  show s.seen ⊆ (does g false false i x s).2.seen
  cases x with
  | hash | nonce => exact List.subset_cons_self ..
  | close => rw [does_close, if_neg (by simp)]; unfold Mid.closed; split <;> exact List.Subset.refl _
  | check => rewrite [does_check]; exact List.Subset.refl _
  | due => rewrite [does_due]; exact List.Subset.refl _
  | expects => rewrite [does_expects]; exact List.Subset.refl _
  | pub => rewrite [does_pub]; exact List.Subset.refl _
  | tag => rewrite [does_tag]; exact List.Subset.refl _
  | _ => exact List.Subset.refl _
theorem served_seen (p : Serving G α) (s : Mid G) : s.seen ⊆ (eval g (p.serve (mid false false) s)).2.seen := by
  induction p generalizing s with
  | ret a => exact List.Subset.refl _
  | draw q k ih => exact ih _ s
  | ask x k ih => erw [eval_bind]; exact List.Subset.trans (mid_seen g x s) (ih ..)
/-- The service refuses each call of a fallen machine. -/
theorem refused {i : Party G} {s : Mid G} (hi : i ∈ s.vault.fallen) (p : Steps G α) :
    let r b := eval g ((p.via fun w => (.ask (.want i w) .ret : Serving G _)).serve (mid b false) s); r true = r false ∧ (r false).2 = s := by
  induction p with
  | ret a => exact ⟨rfl, rfl⟩
  | draw q k ih => exact ih _
  | ask x k ih =>
    have no (b : Bool) : mid b false (.want i x) s = pure (x.junk, s) := if_pos (.inl hi)
    have e (b) : ((Prog.ask x k).via fun w => (.ask (.want i w) .ret : Serving G _)).serve (mid b false) s =
      ((k x.junk).via fun w => (.ask (.want i w) .ret : Serving G _)).serve (mid b false) s := by
      show (mid b false (.want i x) s).bind _ = _
      rw [no]; rfl
    simp only [e]; exact ih _
/-- The answer to a move at a fixed table. -/
def replied (b : Bool) (x : Threshold.Move (layered D)) (s : Seats D × Mid G) : x.Reply × Seats D × Mid G := eval g (Law.nest moving' (mid b false) x s)
theorem nest_eq (b : Bool) (x : Threshold.Move (layered D)) (s) : fixed g (Law.nest moving' (mid b false) x s) = .pure (replied g b x s) := by
  refine fixed_eval g (Hop.noDraw_map _ (noDraw_serve ?_ (fun x s => noDraw_mid b false s x) _))
  rcases x with (_ | _) | _ | _ | ⟨_, x⟩
  · exact fun _ => trivial
  · exact fun _ => trivial
  · exact noDraw_ite (Hop.noDraw_map _ ((still_desk ..).via fun _ => ⟨by exact fun _ => trivial⟩).1) trivial
  · exact noDraw_ite trivial fun _ => trivial
  · exact x.elim
theorem replied_step (b : Bool) (i run x) (s : Seats D × Mid G) : replied g b (.step i run x) s =
    if ¬ s.1.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ s.1.log.Started i run t) then
      let y := eval g ((((s.1.desk i).step i D (mine s.1.recs i) x).via fun w => (.ask (.want i w) .ret : Serving G _)).serve (mid b false) s.2)
      (some (y.1.1, []), ⟨s.1.log.add (.step i run x y.1.1 []), s.1.recs, update s.1.desk i y.1.2⟩, y.2) else (none, s) := by
  rw [replied, Law.nest, moving']
  split
  · rw [show ∀ (f : _ → _) (p : Serving G _), (f <$> p).serve (mid b false) s.2 = (fun r => (f r.1, r.2)) <$> p.serve (mid b false) s.2 from
      fun _ _ => Law.serve_bind .., eval_map, eval_map]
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
theorem leaves_served {P : α → Prop} {p : Serving G α} (h : Leaves P p) (k : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)) (s) :
    Leaves (fun r => P r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q c ih => exact fun b => ih b (h b) s
  | ask z c ih => exact Rule.leaves_bind (Rule.leaves_true _) fun r _ => ih r.1 (h r.1) r.2
theorem on_until {I Q σ : Type} {R : Q → Type} {f : Low G (I × σ)} {h h' : (x : Q) → σ → Low G (R x × σ)} {l : α → σ → Low G Bool} (Inv bad : σ → Prop)
    (stay : ∀ g x s, bad s → ∀ r ∈ (fixed g (h x s)).support, bad r.2) (lost : ∀ g a s, bad s → fixed g (l a s) true = 0)
    (same : ∀ g x s, Inv s → ∃ r, fixed g (h x s) = .pure r ∧ Inv r.2 ∧ (¬ bad r.2 → fixed g (h' x s) = .pure r)) (first : Leaves (fun y => Inv y.2) f)
    (A : I → Prog Q R α) : (Game.on (belowLaw G) f h l).chance A ≤ (Game.on (belowLaw G) f h' l).chance A := by
  have := countable_below (G := G)
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le (belowLaw G) (play f h l A) (play f h' l A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (avg_le_avg fun y m => val_until' Inv bad (stay g) (lost g) (same g) _ _ (leaves_fixed first y m)).trans le_self_add
  simpa [lazy_pure] using this
theorem mine_pub (recs : Shares G) (j : Party G) : (mine recs j).map (·.2.1) = recs.map (·.2.1) := by
  rw [mine, List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl
@[reducible] def naming (recs : Shares G) : Naming G := ⟨D.wire.task (recs.map (·.2.1))⟩
def Inv (s : Seats D × Mid G) : Prop := letI := naming (D := D) s.1.recs; Fair s.2 ∧ ∀ i ∉ s.2.vault.fallen, AllPlaced (s.1.desk i) s.2 i ∧ (s.1.desk i).Drew i s.2.vault
theorem Inv.kept {s s' : Seats D × Mid G} (h : Inv s) (k : Kept s.2 s'.2) (e : s'.1.desk = s.1.desk ∧ s'.1.recs = s.1.recs) : Inv s' := by
  unfold Inv at h ⊢
  rw [e.1, e.2]
  let _ := naming (D := D) s.1.recs
  have x : Ext s.2 s'.2 := .of (k.seen ▸ List.Subset.refl _) k.formed
  exact ⟨x.fair h.1, fun i c => let u := h.2 i fun m => c (k.fallen m); ⟨fun p a m => (u.1 p a m).mono x, u.2.mono (k.sources ▸ List.Subset.refl _)⟩⟩
/-- Moves that are no steps meet no guard. -/
theorem Inv.mute {s : Seats D × Mid G} (h : Inv s) {x} (m : Mute (moving' x s.1)) (e : Leaves (fun y => y.2.desk = s.1.desk ∧ y.2.recs = s.1.recs) (moving' x s.1)) :
    Inv (replied g false x s).2 ∧ replied g true x s = replied g false x s := by
  refine ⟨?_, by rw [replied, Law.nest, (m.serve _).1]; rfl⟩
  rw [replied, Law.nest, eval_map]
  exact h.kept (leaves_eval g (m.serve _).2) (leaves_eval g (leaves_served e _ _))
theorem Inv.move {s : Seats D × Mid G} (h : Inv s) (x) :
    Inv (replied g false x s).2 ∧ ((replied g false x s).2.2.Apart → replied g true x s = replied g false x s) := by
  rcases x with (_ | _) | ⟨j, run, x⟩ | j | ⟨_, x⟩
  iterate 2 exact (h.mute g (by exact ⟨nofun, fun _ => trivial⟩) (by exact fun _ => ⟨rfl, rfl⟩)).imp id fun e _ => e
  rotate_left
  · refine (h.mute g ?_ ?_).imp id fun e _ => e <;> rw [moving'] <;> split
    exacts [trivial, ⟨nofun, fun _ => trivial⟩, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩]
  · exact x.elim
  simp only [replied_step]
  split
  swap; · exact ⟨h, fun _ => rfl⟩
  by_cases hj : j ∈ s.2.vault.fallen
  · obtain ⟨e, e'⟩ := refused g hj ((s.1.desk j).step j D (mine s.1.recs j) x)
    dsimp only at e e' ⊢
    refine ⟨?_, fun _ => by rw [e]⟩
    rw [e']
    exact ⟨h.1, fun k c => by simp only [update_of_ne (show k ≠ j from fun u => c (u ▸ hj))]; exact h.2 k c⟩
  let _ := Bad.of s.2.vault.fallen.toFinset
  simp only [eval_desk rfl hj (h.2 j hj).2]
  let _ := naming (D := D) s.1.recs
  obtain ⟨e, p, u⟩ := fine_desk (g := g) (D := D) (l := mine s.1.recs j) h.1 (h.2 j hj).1 (fun _ => by rw [mine_pub]; rfl) x
  obtain ⟨d, v⟩ := runs_desk (g := g) (guard := false) (ideal := false) (D := D) (l := mine s.1.recs j) (h.2 j hj).2 x
  refine ⟨⟨e.fair h.1, fun k n => ?_⟩, fun c => by rw [u c]⟩
  by_cases c : k = j
  · subst c; simpa only [update_self] using ⟨p, d⟩
  · simp only [update_of_ne c]
    have := h.2 k (by rwa [v] at n)
    exact ⟨fun q a m => (this.1 q a m).mono e, this.2.mono (by rw [v]; exact List.subset_append_right ..)⟩
end Guard
open Guard in
theorem guarded_by (fin : α → Seats D → X Bool) (A) : (logged G).chance ((worldBy D fin).run A) ≤ (guarded G).chance ((worldBy D fin).run A) := by
  rw [logged, guarded, staged, staged, world_on', world_on']
  simp only [(mute_opening.serve _).1, ((mute_aside _).serve _).1]
  refine on_until Inv (fun s => ¬ s.2.Apart) (fun g x s b r m => ?_) (fun g f s b => ?_) (fun g x s i => ?_) ?_ A
  · rw [nest_eq, PMF.mem_support_pure_iff] at m
    subst m
    refine fun u => b (raw_mono u ?_)
    rw [replied, Law.nest, eval_map]; exact served_seen ..
  · rw [fixed_bind, bind_true]
    refine le_antisymm ((avg_le_avg fun r m => ?_).trans (avg_const _ 0).le) zero_le
    have : ¬ r.2.Apart := by unfold Mid.Apart at b ⊢; rwa [(leaves_fixed ((mute_aside _).serve _).2 r m).seen]
    simp [this]
  · exact ⟨_, nest_eq .., (i.move g x).1, fun c => by rw [nest_eq, (i.move g x).2 (not_not.1 c)]⟩
  · refine Rule.leaves_bind (P := fun y : Unit × Mid G => y.2.formed = []) (fun _ => by exact rfl) fun y e => Rule.leaves_bind
      (P := fun r => Kept y.2 r.2 ∧ r.1.2.desk = fun _ => {}) ?_ fun r u => ⟨fun _ m => (by rw [show _ = y.2.formed from u.1.formed, e] at m; cases m), fun i _ => by
        show @AllPlaced _ _ (Guard.naming (D := D) r.1.2.recs) (r.1.2.desk i) _ _ ∧ (r.1.2.desk i).Drew _ _; rw [u.2]; exact ⟨nofun, nofun⟩⟩
    exact leaves_both (mute_opening.serve _).2 (leaves_served (P := fun r : Start D × Seats D => r.2.desk = fun _ => {}) (Rule.leaves_bind (Rule.leaves_true _) fun _ _ =>
      Rule.leaves_bind (Rule.leaves_true _) fun _ _ => by exact rfl) _ _)
theorem toGuarded : ToGuarded := fun _ _ _ _ fin A => guarded_by fin A
end MoulinMajority.Adaptive.Sealed.OnBytes
