import MoulinHelped.Sealed.OnBytes.Proof.Guard
import MoulinHelped.Sealed.OnBytes.Proof.World
/-! # The step to the guarded game -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α : Type} {D : Form G V}
namespace Guard

theorem countable_below : ∀ z, Countable (Below G z) := fun z => by
  rcases z with (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | z
  · exact countable_oracle (.inr x)
  all_goals first | exact countable_oracle (G := G) (.inl z) | infer_instance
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
  have keys (l : List (Party G × Party G)) : Mute (l.mapM fun p => (.ask (.key p) fun k => .ret (p, k) : Serving G ((Party G × Party G) × Dig))) := by
    induction l with
    | nil => trivial
    | cons p l ih => rw [List.mapM_cons]; exact Mute.bind ⟨nofun, fun _ => trivial⟩ fun _ => ih.bind fun _ => trivial
  have hedges {n} (e : Fin n → Party G) : Mute (each n fun i => (.ask (.hedge (e i)) .ret : Serving G Dig)) := by
    induction n with
    | zero => trivial
    | succ n ih => exact Mute.bind (p := .ask (.hedge (e 0)) .ret) ⟨nofun, fun _ => trivial⟩ fun _ => (ih fun i => e i.succ).bind fun _ => trivial
  exact (mute_aside _).bind fun _ => (keys _).bind fun _ => (hedges id).bind fun _ => trivial
/-- It keeps the state, with or without the guard. -/
theorem Mute.serve {p : Serving G α} (h : Mute p) (s : Mid G) :
    p.serve (mid true false false) s = p.serve (mid false false false) s ∧ Leaves (·.2 = s) (p.serve (mid false false false) s) := by
  induction p with
  | ret a => exact ⟨rfl, rfl⟩
  | draw q k ih => exact ⟨congrArg (Prog.draw q) (funext fun b => (ih b (h b)).1), fun b => (ih b (h b)).2⟩
  | ask x k ih =>
    have : mid true false false x s = mid false false false x s ∧ Leaves (·.2 = s) (mid false false false x s) := by
      cases x with
      | want i w => exact (h.1 i w rfl).elim
      | ask x => exact ⟨rfl, Rule.leaves_bind (Rule.leaves_true _) fun _ _ => rfl⟩
      | ora | side => exact ⟨rfl, fun _ => rfl⟩
      | key | hedge => exact ⟨rfl, rfl⟩
    refine ⟨?_, Rule.leaves_bind this.2 fun r e => e ▸ (ih r.1 (h.2 _)).2⟩
    show (mid true false false x s).bind _ = (mid false false false x s).bind _
    rw [this.1]
    exact Rule.bind_congr_leaves this.2 fun r e => e ▸ (ih r.1 (h.2 _)).1
theorem serve_wants' (b : Bool) (i : Party G) (p : Steps G α) (s : Mid G) :
    (p.via fun w => (.ask (.want i w) .ret : Serving G _)).serve (mid b false false) s = p.serve (fun x s => s.want b false false i x) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun c => ih c s)
  | ask x k ih => exact congrArg (Prog.bind (s.want b false false i x)) (funext fun r => ih r.1 r.2)
variable (g : Tbl G)
theorem runs_seen (i : Party G) (p : Steps G α) (s : Mid G) : s.seen ⊆ (runs g false false false i p s).2.seen := by
  induction p generalizing s with
  | ret a => exact List.Subset.refl _
  | draw q k ih => exact ih _ s
  | ask x k ih =>
    rw [runs_ask]
    refine List.Subset.trans ?_ (ih ..)
    cases x with
    | hash | nonce => exact List.subset_cons_self ..
    | close => rw [does_close, if_neg (by simp)]; unfold Mid.closed; split <;> exact List.Subset.refl _
    | check => rewrite [does_check]; exact List.Subset.refl _
    | due => rewrite [does_due]; exact List.Subset.refl _
    | expects => rewrite [does_expects]; exact List.Subset.refl _
    | pub => rewrite [does_pub]; exact List.Subset.refl _
    | tag => rewrite [does_tag]; exact List.Subset.refl _
    | runKey => rewrite [does_runKey]; exact List.Subset.refl _
    | deposit => rewrite [does_deposit, if_neg (by simp)]; exact List.Subset.refl _
    | padded => rw [does_padded, if_neg (by simp)]; unfold Mid.paddedAt; dsimp only; split <;> exact List.Subset.refl _
    | verdict => rewrite [does_verdict]; exact List.Subset.refl _
    | _ => exact List.Subset.refl _
/-- The answer to a move at a fixed table. -/
def replied (b : Bool) : (x : Threshold.Move (layered D)) → Seats D × Mid G → x.Reply × Seats D × Mid G
  | .oracle (.inl z), s => (g (.inr z), s)
  | .oracle (.inr x), s => (s.2.askAt g false x, s)
  | .step i run x, s => if ¬ s.1.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ s.1.log.Started i run t) then
      let y := runs g b false false i ((s.1.desk i).step i D (mine s.1.recs i) x) s.2
      (some (y.1.1, []), ⟨s.1.log.add (.step i run x y.1.1 []), s.1.recs, update s.1.desk i y.1.2⟩, y.2) else (none, s)
  | .corrupt _, s => (none, s)
  | .ideal _ x, _ => x.elim
theorem nest_eq (b : Bool) (x : Threshold.Move (layered D)) (s) : fixed g (Law.nest moving' (mid b false false) x s) = .pure (replied g b x s) := by
  cases x with
  | oracle z =>
    rcases z with z | z
    · rfl
    · exact (fixed_eval g (Hop.noDraw_map _ (Hop.noDraw_bind (Hop.noDraw_map _ (noDraw_ask ..)) fun _ => by exact trivial))).trans
        (congrArg _ ((eval_map ..).trans (by erw [eval_bind, eval_map]; rfl)))
  | corrupt => rfl
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Law.nest, moving', replied]
    split
    · rw [show ∀ (f : _ → _) (p : Serving G _), (f <$> p).serve (mid b false false) s.2 = (fun r => (f r.1, r.2)) <$> p.serve (mid b false false) s.2 from
        fun _ _ => Law.serve_bind .., serve_wants', fixed_map, fixed_map, runs_fixed (still_desk ..).1, PMF.pure_map, PMF.pure_map]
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
@[reducible] def naming (recs : Shares G) : Naming G := ⟨D.wire.task (recs.map (·.2.1))⟩
def Inv (s : Seats D × Mid G) : Prop := letI := naming (D := D) s.1.recs; Fair s.2 ∧ ∀ i, AllPlaced (s.1.desk i) s.2 i
theorem mine_pub (recs : Shares G) (j : Party G) : (mine recs j).map (·.2.1) = recs.map (·.2.1) := by
  rw [mine, List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl
end Guard
open Guard in
theorem guarded_by (fin : α → Seats D → X Bool) (A) : (logged G).chance ((worldBy D fin).run A) ≤ (guarded G).chance ((worldBy D fin).run A) := by
  rw [logged, guarded, staged, staged, world_on', world_on']
  simp only [(mute_opening.serve _).1, ((mute_aside _).serve _).1]
  refine on_until Inv (fun s => ¬ s.2.Apart) (fun g x s b r m => ?_) (fun g f s b => ?_) (fun g x s i => ?_) ?_ A
  · rw [nest_eq, PMF.mem_support_pure_iff] at m
    subst m
    refine fun u => b (raw_mono u ?_)
    rcases x with (_ | _) | _ | _ | ⟨_, x⟩
    · exact List.Subset.refl _
    · exact List.Subset.refl _
    · rw [replied]; split
      exacts [runs_seen .., List.Subset.refl _]
    · exact List.Subset.refl _
    · exact x.elim
  · rw [fixed_bind, bind_true]
    refine le_antisymm ((avg_le_avg fun r m => ?_).trans (avg_const _ 0).le) zero_le
    simp [leaves_fixed ((mute_aside _).serve _).2 r m, b]
  · refine ⟨_, nest_eq .., ?_⟩
    rw [nest_eq]
    rcases x with (_ | _) | ⟨j, run, x⟩ | _ | ⟨_, x⟩
    · exact ⟨i, fun _ => rfl⟩
    · exact ⟨i, fun _ => rfl⟩
    rotate_left
    · exact ⟨i, fun _ => rfl⟩
    · exact x.elim
    simp only [replied]
    split
    swap; · exact ⟨i, fun _ => rfl⟩
    let := naming (D := D) s.1.recs
    obtain ⟨e, p, u⟩ := fine_desk (g := g) (D := D) (l := mine s.1.recs j) i.1 (i.2 j) (fun _ => by rw [mine_pub]; rfl) x
    refine ⟨⟨e.fair i.1, fun k => ?_⟩, fun c => by rw [u (not_not.1 c)]⟩
    by_cases c : k = j
    · subst c; simpa only [update_self] using p
    · simp only [update_of_ne c]; exact fun q a m => (i.2 k q a m).mono e
  · refine Rule.leaves_bind (P := fun y : Unit × Mid G => y.2.formed = [] ∧ y.2.uses = []) (fun _ => by exact ⟨rfl, rfl⟩) fun y e => Rule.leaves_bind
      (P := fun r => r.2 = y.2 ∧ r.1.2.desk = fun _ => {}) ?_ fun r u => ⟨@Guard.Fair.mk _ (naming (D := D) r.1.2.recs) _ (fun _ m => by rw [show _ = y.2 from u.1, e.1] at m; cases m)
        (fun _ m => by rw [show _ = y.2 from u.1, e.2] at m; cases m), fun i => by show @AllPlaced _ _ (naming (D := D) r.1.2.recs) (r.1.2.desk i) _ _; rw [u.2]; exact nofun⟩
    exact leaves_both (mute_opening.serve _).2 (leaves_served (P := fun r : Start D × Seats D => r.2.desk = fun _ => {}) (Rule.leaves_bind (Rule.leaves_true _) fun _ _ =>
      Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => by exact rfl) _ _)
theorem toGuarded : ToGuarded := fun _ _ _ A => guarded_by _ A
end MoulinHelped.Sealed.OnBytes
