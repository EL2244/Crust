import MoulinMajority.Sealed.Adaptive.Moves.Proof.GuardSteps
import MoulinMajority.Sealed.Adaptive.Moves.Proof.World
/-! # The step to the guarded game: moves at a fixed table -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α : Type} {W : Gear G}
namespace Guard

/-- Code that asks nothing for machines. -/
def Mute : Served G α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Mute (k b)
  | .ask x k => (∀ i w, x ≠ .wish i w) ∧ ∀ r, Mute (k r)
theorem mute_aside (p : X α) : Mute (aside' (G := G) p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨nofun, ih⟩
/-- No more has changed than what falls change. -/
structure Lasts (s s' : Mid G) : Prop where
  (formed : s'.formed = s.formed) (seen : s'.seen = s.seen) (kinds : s'.kinds = s.kinds) (sends : s'.sends = s.sends) (seeds : s'.ring.seeds = s.ring.seeds)
  (sources : s'.vault.sources = s.vault.sources) (fallen : s.vault.fallen ⊆ s'.vault.fallen) (roles : s'.roles = s.roles)
theorem Lasts.rfl {s : Mid G} : Lasts s s := ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, List.Subset.refl _, Eq.refl _⟩
theorem Lasts.trans {s s' s'' : Mid G} (h : Lasts s s') (h' : Lasts s' s'') : Lasts s s'' :=
  ⟨h'.1.trans h.1, h'.2.trans h.2, h'.3.trans h.3, h'.4.trans h.4, h'.5.trans h.5, h'.6.trans h.6, List.Subset.trans h.7 h'.7, h'.8.trans h.8⟩
/-- It meets no guard. -/
theorem Mute.serve {p : Served G α} (h : Mute p) (s : Mid G) :
    p.serve (mid W true false false) s = p.serve (mid W false false false) s ∧ Leaves (Lasts s ·.2) (p.serve (mid W false false false) s) := by
  induction p generalizing s with
  | ret a => exact ⟨rfl, .rfl⟩
  | draw q k ih => exact ⟨congrArg (Prog.draw q) (funext fun b => (ih b (h b) s).1), fun b => (ih b (h b) s).2⟩
  | ask x k ih =>
    have : mid W true false false x s = mid W false false false x s ∧ Leaves (Lasts s ·.2) (mid W false false false x s) := by
      cases x with
      | wish i w => exact (h.1 i w rfl).elim
      | ask x | more x => exact ⟨rfl, Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Lasts.rfl⟩
      | ora | side => exact ⟨rfl, fun _ => Lasts.rfl⟩
      | pk => exact ⟨rfl, Lasts.rfl⟩
      | fall j =>
        refine ⟨rfl, ?_⟩; rw [mid]; split
        · exact Lasts.rfl
        refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (P := fun k : Chest G => k.roles = s.roles ∧ k.seen = s.seen ∧ k.sends = s.sends ∧
          k.ring.seeds = s.ring.seeds ∧ k.vault.sources = s.vault.sources ∧ s.vault.fallen ⊆ k.vault.fallen) ?_ fun _ ⟨r, u⟩ => ⟨rfl, u.1, rfl, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2, r⟩
        exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ =>
          Rule.leaves_bind (P := fun k => k.sources = s.vault.sources ∧ s.vault.fallen ⊆ k.fallen)
            (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ⟨rfl, List.subset_append_left ..⟩) fun _ u => ⟨rfl, rfl, rfl, rfl, u⟩
    refine ⟨?_, Rule.leaves_bind this.2 fun r e => leaves_imp (ih r.1 (h.2 _) r.2).2 fun _ => e.trans⟩
    show (mid W true false false x s).bind _ = (mid W false false false x s).bind _
    rw [this.1]
    exact congrArg _ (funext fun r => (ih r.1 (h.2 _) r.2).1)
variable (g : Tbl G)
theorem leaves_eval {P : α → Prop} {p : Low G α} (h : Leaves P p) : P (eval g p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)
/-- The log of hashes only grows. -/
theorem does_seen [Bad] (guard hid ideal i) (x : Wish G) (s : Mid G) : s.seen ⊆ (does W g guard hid ideal i x s).2.seen := by
  have r := List.Subset.refl s.seen
  cases x with
  | cts => exact List.subset_cons_self ..
  | context => exact r
  | send u t j =>
    obtain ⟨a, b, e⟩ := posted_eq W g i s.toChest u t j
    rw [does_send, e]; cases s.sends.lookup _ <;> exact r
  | flow j h rid _ R =>
    obtain ⟨a, b, e⟩ := s.toChest.enter_eq W i j h; obtain ⟨c, d, e'⟩ := ((s.toChest.enter W i j h).cast rid R).judge_eq i j h rid
    rw [does_flow]; dsimp only [Mid.entered]; rw [e', e]; split_ifs <;> exact r
  | wide => rw [does_wide]; split <;> exact r
  | old κ x =>
    cases x with
    | hash | nonce => exact List.subset_cons_self ..
    | close => rw [does_close]; split; exacts [r, by unfold Mid.closed; split <;> exact r]
    | check => rewrite [does_check]; exact r
    | due => rewrite [does_due]; exact r
    | expects => rewrite [does_expects]; exact r
    | pub => rewrite [does_pub]; exact r
    | tag => rewrite [does_tag]; exact r
    | runKey => rw [does_runKey]; unfold Mid.listed; split_ifs <;> exact r
    | seeds => rw [does_seeds]; split <;> exact r
    | ora => exact r
theorem mid_seen (x : Svc G) (s : Mid G) : s.seen ⊆ (eval g (mid W false false false x s)).2.seen := by
  by_cases c : ∀ i w, x ≠ .wish i w
  · have := leaves_eval g (Mute.serve (W := W) (p := .ask x .ret) ⟨c, fun _ => trivial⟩ s).2
    erw [eval_bind] at this
    exact this.seen ▸ List.Subset.refl _
  obtain ⟨i, x, rfl⟩ : ∃ i w, x = .wish i w := by simpa using c
  rw [mid]; split
  · exact List.Subset.refl _
  exact @does_seen G W g (Bad.of s.vault.fallen.toFinset) false false false i x s
theorem served_seen (p : Served G α) (s : Mid G) : s.seen ⊆ (eval g (p.serve (mid W false false false) s)).2.seen := by
  induction p generalizing s with
  | ret a => exact List.Subset.refl _
  | draw q k ih => exact ih _ s
  | ask x k ih => erw [eval_bind]; exact List.Subset.trans (mid_seen g x s) (ih ..)
/-- The service refuses each call of a fallen machine. -/
theorem refused {i : Party G} {s : Mid G} (hi : i ∈ s.vault.fallen) (p : Acts G α) :
    let r b := eval g ((p.via fun w => (.ask (.wish i w) .ret : Served G _)).serve (mid W b false false) s); r true = r false ∧ (r false).2 = s := by
  induction p with
  | ret a => exact ⟨rfl, rfl⟩
  | draw q k ih => exact ih _
  | ask x k ih =>
    have no (b : Bool) : mid W b false false (.wish i x) s = pure (x.junk, s) := if_pos (.inl hi)
    have e (b) : ((Prog.ask x k).via fun w => (.ask (.wish i w) .ret : Served G _)).serve (mid W b false false) s =
      ((k x.junk).via fun w => (.ask (.wish i w) .ret : Served G _)).serve (mid W b false false) s := by
      show (mid W b false false (.wish i x) s).bind _ = _
      rw [no]; rfl
    simp only [e]; exact ih _
/-- The answer to a move at a fixed table. -/
def replied (b : Bool) (x : Threshold.Move (layered W)) (s : Seats W × Mid G) : x.Reply × Seats W × Mid G := eval g (Law.nest moving' (mid W b false false) x s)
theorem noDraw_moving (x : Threshold.Move (layered W)) (s) : NoDraw (moving' x s) := by
  rcases x with ((_ | _) | _) | _ | _ | _
  iterate 3 exact fun _ => trivial
  · exact noDraw_ite (Hop.noDraw_map _ ((still_desk ..).via fun _ => ⟨by exact fun _ => trivial⟩).1) trivial
  · exact noDraw_ite trivial fun _ => trivial
  · exact noDraw_ite (fun _ => trivial) trivial
theorem nest_eq (b : Bool) (x : Threshold.Move (layered W)) (s) : fixed g (Law.nest moving' (mid W b false false) x s) = .pure (replied g b x s) :=
  fixed_eval g (Hop.noDraw_map _ (noDraw_serve (noDraw_moving ..) (fun x s => noDraw_mid W b false false s x) _))
theorem replied_step (b : Bool) (i run x) (s : Seats W × Mid G) : replied g b (.step i run x) s =
    if ¬ s.1.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ s.1.log.Started i run t) then
      let y := eval g ((((s.1.desk i).step W i x).via fun w => (.ask (.wish i w) .ret : Served G _)).serve (mid W b false false) s.2)
      (some (y.1.1, []), ⟨s.1.log.add (.step i run x y.1.1 []), update s.1.desk i y.1.2⟩, y.2) else (none, s) := by
  rw [replied, Law.nest, moving']
  split
  · rw [show ∀ (f : _ → _) (p : Served G _), (f <$> p).serve (mid W b false false) s.2 = (fun r => (f r.1, r.2)) <$> p.serve (mid W b false false) s.2 from
      fun _ _ => Law.serve_bind .., eval_map, eval_map]
  · rfl
theorem leaves_fixed {P : α → Prop} {p : Low G α} (h : Leaves P p) {g} : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => exact fun b m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun b m => let ⟨c, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih c (h c) b m
  | ask z k ih => exact ih _ (h _)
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
    exact (avg_le_avg fun y m => OnBytes.Guard.val_until' (Inv g) bad (stay g) (lost g) (same g) _ _ (leaves_fixed (first g) y m)).trans le_self_add
  simpa [lazy_pure] using this
/-- Some seeds and records R make the state fair, and each machine that has not fallen has its records in R, its processes seated and its draws in the vault. The proof leaves the part of R of a fallen machine as it was at the fall. -/
def Inv (s : Seats W × Mid G) : Prop := ∃ (sd : Party G → Dig) (R : Kept W), Fair W g sd R s.2 ∧
  ∀ i ∉ s.2.vault.fallen, R i = (s.1.desk i).named ∧ AllSeated W g sd R (s.1.desk i) s.2 i ∧ (s.1.desk i).Drew i s.2.vault
variable {g}
theorem Inv.kept {s s' : Seats W × Mid G} (h : Inv g s) (k : Lasts s.2 s'.2) (e : s'.1.desk = s.1.desk) : Inv g s' :=
  let ⟨sd, R, f, h⟩ := h
  have x : Ext W g sd R s.2 s'.2 := .same (k.seen ▸ List.Subset.refl _) k.formed k.kinds k.roles fun p =>
    ⟨k.seeds.trans p.1, by unfold Chest.Posted; rw [k.sends, k.seeds]; exact p.2⟩
  ⟨sd, R, x.fair f, fun i c => e ▸ let u := h i fun m => c (k.fallen m)
    ⟨u.1, fun p a m => Placed.mono (u.2.1 p a m) x, u.2.2.mono (k.sources ▸ List.Subset.refl _)⟩⟩
/-- Moves that are no steps meet no guard. -/
theorem Inv.mute {s : Seats W × Mid G} (h : Inv g s) {x} (m : Mute (moving' x s.1)) (e : Leaves (·.2.desk = s.1.desk) (moving' x s.1)) :
    Inv g (replied g false x s).2 ∧ replied g true x s = replied g false x s := by
  refine ⟨?_, by rw [replied, Law.nest, (m.serve _).1]; rfl⟩
  rw [replied, Law.nest, eval_map]
  exact h.kept (leaves_eval g (m.serve _).2) (leaves_eval g (leaves_served e _ _))
theorem Inv.move {s : Seats W × Mid G} (h : Inv g s) (x) :
    Inv g (replied g false x s).2 ∧ (RawApart (replied g false x s).2.2.seen → replied g true x s = replied g false x s) := by
  rcases x with ((_ | _) | _) | ⟨j, run, x⟩ | j | ⟨c, j⟩
  iterate 3 exact (h.mute (by exact ⟨nofun, fun _ => trivial⟩) (by exact fun _ => rfl)).imp id fun e _ => e
  rotate_left
  · refine (h.mute ?_ ?_).imp id fun e _ => e <;> rw [moving'] <;> split
    exacts [trivial, ⟨nofun, fun _ => trivial⟩, rfl, fun _ => rfl]
  · refine (h.mute ?_ ?_).imp id fun e _ => e <;> rw [moving'] <;> split
    exacts [⟨nofun, fun _ => trivial⟩, trivial, fun _ => rfl, rfl]
  simp only [replied_step]
  split
  swap; · exact ⟨h, fun _ => rfl⟩
  obtain ⟨sd, R, f, h⟩ := h
  by_cases hj : j ∈ s.2.vault.fallen
  · obtain ⟨e, e'⟩ := refused (W := W) g hj ((s.1.desk j).step W j x)
    dsimp only at e e' ⊢
    refine ⟨?_, fun _ => by rw [e]⟩
    rw [e']
    exact ⟨sd, R, f, fun k c => by simp only [update_of_ne (show k ≠ j from fun u => c (u ▸ hj))]; exact h k c⟩
  let _ := Bad.of s.2.vault.fallen.toFinset
  simp only [eval_desk rfl hj (h j hj).2.2]
  obtain ⟨e, ⟨p, l, grown⟩, u⟩ := fine_desk (g := g) (W := W) f (h j hj).1 (h j hj).2.1 x
  obtain ⟨d, v⟩ := runs_desk (g := g) (guard := false) (hid := false) (ideal := false) (W := W) (h j hj).2.2 x
  have more (k) : ∃ x', update R.of j (R j ++ l) k = R k ++ x' := by
    by_cases c : k = j
    · subst c; exact ⟨l, update_self ..⟩
    · exact ⟨[], by rw [update_of_ne c]; simp⟩
  refine ⟨⟨sd, ⟨update R.of j (R j ++ l), R.ok⟩, ⟨fun y m => ((e.fair f).1 y m).grow more, (e.fair f).2⟩, fun k n => ?_⟩, fun c => by rw [u c]⟩
  by_cases c : k = j
  · subst c; simp only [update_self]
    exact ⟨by rw [grown, (h k hj).1], fun q a m => Placed.grow (p q a m) more, d⟩
  · simp only [update_of_ne c]
    have := h k (by rwa [v] at n)
    exact ⟨this.1, fun q a m => Placed.grow (Placed.mono (this.2.1 q a m) e) more, this.2.2.mono (by rw [v]; exact List.subset_append_right ..)⟩
end Guard
open Moves.Guard in
theorem guarded_by (hG : G.Fit) (fin : α → Seats W → X Bool) (A) : (logged W).chance ((worldBy W fin).run A) ≤ (guarded W).chance ((worldBy W fin).run A) := by
  rw [logged, guarded, staged, staged, world_on, world_on]
  simp only [((mute_aside _).serve _).1]
  refine on_until Inv (fun s => ¬ RawApart s.2.seen) (fun g x s b r m => ?_) (fun g f s b => ?_) (fun g x s i => ?_) (fun g => ?_) A
  · rw [nest_eq, PMF.mem_support_pure_iff] at m
    subst m
    refine fun u => b (RawApart.mono u ?_)
    rw [Guard.replied, Law.nest, eval_map]; exact served_seen ..
  · rw [fixed_bind, bind_true]
    refine le_antisymm ((avg_le_avg fun r m => ?_).trans (avg_const _ 0).le) zero_le
    have : ¬ r.2.Apart := fun u => b ((leaves_fixed ((mute_aside _).serve _).2 r m).seen ▸ u.1)
    simp [this]
  · exact ⟨_, nest_eq .., (i.move x).1, fun c => by rw [nest_eq, (i.move x).2 (not_not.1 c)]⟩
  · exact fun _ x => ⟨x, ⟨fun _ => [], hG⟩, ⟨nofun, nofun, nofun, rfl, nofun⟩, fun _ _ => ⟨rfl, nofun, nofun⟩⟩
theorem toGuarded : ToGuarded := fun _ _ _ fin A hG => guarded_by hG fin A
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
