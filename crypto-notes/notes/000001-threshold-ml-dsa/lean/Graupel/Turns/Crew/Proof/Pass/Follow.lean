import Graupel.Turns.Crew.Proof.Pass.Ends
/-! # Graupel by turns, the count at a pass: the last hop from its moves -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Function Common Common.Threshold Common.Hop Follow
open Graupel.Proof.Text (map_twice map_then)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α β : Type}

/-! ## Graupel's game around the wrapper -/
def lowGame (l : β → Lower F Z → Prog Cell Cell.Ans Bool) : Game (Given E) (Graupel.Moves F.toPrimitives (Z.f + 1) Z.N) β :=
  .on Cell.dist ((fun y => (y.1, (y.2, []), [])) <$> Graupel.opening F.toPrimitives (Z.f + 1) Z.N C Out.cell)
    (Release.Up.keeping F.toPrimitives (Z.f + 1) Z.N Out.cell (listing F.toPrimitives C Out.cell Out.tabled)) l
def rightFirst : Here (Given E × Farther F Z) :=
  (fun y => (y.1, copyStart F Z C y.1, (y.2, []), [])) <$> Graupel.opening F.toPrimitives (Z.f + 1) Z.N C oraCell
theorem under_route : (fun y t => (Hop.under Private.Ans (Release.Up.keeping F.toPrimitives (Z.f + 1) Z.N Out.cell
    (listing F.toPrimitives C Out.cell Out.tabled)) y t).via Follow.route) = lowKept F Z C := by
  funext y t
  rcases y with m | z
  · refine (second_route _).trans ((Hop.via_map ..).trans (congrArg _ ((Out.hosting_via ..).trans ?_)))
    simp only [Out.listing_via]
    rfl
  · rfl
theorem around (last : α → Table → Side E → Below F Z β) (l : β → Lower F Z → Prog Cell Cell.Ans Bool) (A) :
    (lowGame F Z C l).chance ((wrapping F Z C last).run A) = (lazy Cells.dist (Hop.play (rightFirst F Z C) (rightKept F Z C)
      (fun a t => (last a t.1.1.log.pub t.1.2).serve (lowKept F Z C) t.2 >>= fun y => (l y.1 y.2).via Follow.up) A)
      (fun _ => none) true).toReal := by
  refine (comp_on ..).trans ((chance_on ..).trans (congrArg (fun p : PMF Bool => (p true).toReal) ((route_keeps _).symm.trans
    (congrArg (lazy Cells.dist · fun _ => none) ((via_play ..).trans ?_)))))
  refine play_congr ?_ (funext fun x => funext fun s => ?_) (funext fun a => funext fun s => ?_) A
  · refine (Hop.via_bind ..).trans ((congrArg (· >>= _) ((second_route _).trans ((Hop.via_map ..).trans
      (congrArg _ (Out.opening_via ..))))).trans ((map_then ..).trans rfl))
  · exact (Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans (congrArg (Prog.serve · _ _) (under_route F Z C))))
  · refine (Hop.via_bind ..).trans (congrArg₂ _ ((Hop.via_serve ..).trans (congrArg (Prog.serve · _ _) (under_route F Z C))) ?_)
    funext r
    exact second_route _
theorem win_eq (A : Adversary F Z (Forgery types)) :
    (prf F.toPrimitives false).chance (fun _ => (Release.toPrf F.toPrimitives (Z.f + 1) Z.N C).run (wrapped F Z C A) ()) =
      (lazy Cells.dist (Hop.play (rightFirst F Z C) (rightKept F Z C) (winLast F Z C) A) (fun _ => none) true).toReal := by
  rw [Release.Up.prf_false, Release.Up.routed_staged]
  refine Eq.trans (b := (lowGame F Z C (Release.Up.judge F.toPrimitives (Z.f + 1) Z.N Out.cell)).chance (wrapped F Z C A))
    (Eq.trans ?_ (chance_on ..).symm) ((around F Z C _ _ A).trans (congrArg (fun p => (lazy Cells.dist p (fun _ => none) true).toReal)
      (play_congr rfl rfl (funext fun f => funext fun t => congrArg _ (funext fun y => Release.Up.judge_via ..)) _)))
  exact congrArg (fun p => (lazy Cell.dist p (fun _ => none) true).toReal) (Release.Up.play_kept ..).symm
def hitLast (f : Forgery types) (t : Farther F Z) : Here Bool := Follow.hitLast F Z f (t.1, t.2.1)
theorem hit_eq (A : Adversary F Z (Forgery types)) : advCollision F Z C A =
    (lazy Cells.dist (Hop.play (rightFirst F Z C) (rightKept F Z C) (hitLast F Z) A) (fun _ => none) true).toReal := by
  have e := around F Z C (fun _ _ u => pure ((u.hashed ×ˢ u.hashed).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))
    (fun o _ => pure (hit F o)) A
  refine (collision_eq ..).trans (Eq.trans ?_ (e.trans (congrArg (fun p => (lazy Cells.dist p (fun _ => none) true).toReal)
    (play_congr rfl rfl (funext fun f => funext fun t => rfl) _))))
  refine (chance_on ..).trans (Eq.trans (congrArg (fun p => (lazy Cell.dist p (fun _ => none) true).toReal) ?_) (chance_on ..).symm)
  refine (map_then ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (map_then ..).symm)
  refine (congrArg (· >>= _) (Out.serve_onto (H := Release.Up.keeping F.toPrimitives (Z.f + 1) Z.N Out.cell
    (listing F.toPrimitives C Out.cell Out.tabled)) Prod.fst (fun x s => (map_twice ..).trans (id_map _)) _ ((y.2, []), [])).symm).trans ?_
  exact map_then ..

/-! ## The run -/
variable (g : (c : Cells) → c.Ans)
def leftVal : Run' F Z → Left F Z × Noted → ℝ≥0∞ := val (fun x s => fixed g (keeping (leftHost F Z C) x s))
  fun f s => fixed g (Ghost.last F Z call (passing F Z) (f, s.2) s.1) true
def rightVal : Run' F Z → Farther F Z → ℝ≥0∞ := val (fun x t => fixed g (rightKept F Z C x t))
  fun f t => fixed g (winLast F Z C f t) true + fixed g (hitLast F Z f t) true
theorem kept_grows (x : Move (scheme F Z)) (t : Farther F Z) : Leaves (t.1.2.hashed ⊆ ·.2.1.2.hashed) (rightKept F Z C x t) := by
  obtain ⟨⟨w, u⟩, d⟩ := t
  refine Proof.Text.leaves_then (P := (u.hashed ⊆ ·.1.2.2.hashed)) (Proof.Text.leaves_serve
    (P := fun y : _ × Config (scheme F Z) × Side E => u.hashed ⊆ y.2.2.hashed) ?_ _ _) fun _ h => h
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact Proof.Text.leaves_then (answer_grows z w.state u) fun _ h => h
  · rw [hosting_step]
    split_ifs
    · refine Proof.Text.leaves_then (P := (u.hashed ⊆ ·.2.hashed)) ?_ fun _ h => h
      cases input Z (w.state i : State E).secrets x
      exacts [List.Subset.refl _, act_grows ..]
    · exact List.Subset.refl _
  · exact List.Subset.refl _
  · exact x.elim
theorem right_one (p : Run' F Z) : ∀ t : Farther F Z, ¬ Apart F.toPrimitives t.1.2.hashed → 1 ≤ rightVal F Z C g p t := by
  induction p with
  | ret f =>
    intro t h
    rw [rightVal, val_ret]
    refine le_add_left ?_
    rw [hitLast, Follow.hitLast, hit_true F h]
    exact (PMF.pure_apply_self _).ge
  | draw q k ih =>
    exact fun t h => le_of_le_of_eq ((avg_const q 1).ge.trans (avg_le_avg fun b _ => ih b t h)) (val_draw ..).symm
  | ask x k ih =>
    intro t h
    refine le_of_le_of_eq ((avg_const _ 1).ge.trans (avg_le_avg fun r m => ih r.1 r.2 fun a => h ?_)) (val_ask ..).symm
    have sub := mem_fixed (kept_grows F Z C x t) g r m
    exact fun x hx y hy => a x (sub hx) y (sub hy)
variable {F Z C g} {table : Table} {handle : Digest}
theorem run_le (keeps : Keeps) (one : OneSet) (sim : ∀ x, Sim F Z C g table handle x) (p : Run' F Z) :
    ∀ s t, Both C g table handle s t → leftVal F Z C g p s ≤ rightVal F Z C g p t := by
  induction p with
  | ret f =>
    intro s t h
    rw [leftVal, rightVal, val_ret, val_ret]
    refine le_add_right ?_
    have apart : Apart F.toPrimitives s.1.2.2.hashed := fun x hx y hy => h.tied.hashed.2 x (h.tied.hashed.1 hx) y (h.tied.hashed.1 hy)
    rw [Ghost.last, if_pos apart, via_self]
    exact ends one f s t h
  | draw q k ih => exact fun s t h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b s t h).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    intro s t h
    rw [leftVal, rightVal, val_ask, val_ask]
    exact sim_kept keeps (sim x) s t (fun y => leftVal F Z C g (k y.1) y.2) (fun y => rightVal F Z C g (k y.1) y.2) h
      (fun r s' t' h' => ih r s' t' h') (fun _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le)
      fun r t' no => right_one F Z C g (k r) t' no
theorem follows (keeps : Keeps) (one : OneSet) (sim : ∀ g table handle x, Sim F Z C g table handle x) (A : Given E → Run' F Z) :
    (placed F Z C (passing F Z)).chance A ≤ advCollision F Z C A +
      (prf F.toPrimitives false).chance fun _ => (Release.toPrf F.toPrimitives (Z.f + 1) Z.N C).run (wrapped F Z C A) () := by
  refine le_of_le_of_eq ?_ (congrArg₂ (· + ·) (hit_eq F Z C A) (win_eq F Z C A)).symm
  rw [add_comm, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine (chance_on ..).trans_le (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_)
  have key {a b c : ℝ≥0∞} (h : a ≤ 1 * b + c + 0) : a ≤ b + c := by simpa using h
  refine key (lazy_le Cells.dist _ _ _ 1 0 fun g => ?_)
  let D := (deal F.toPrimitives (Z.f + 1) Z.N).via oraCell
  have run {σ : Type} (φ : Table × (Party → State E) → Given E × σ) (h : (x : Move (scheme F Z)) → σ → Here (x.Reply × σ))
      (l : Forgery types → σ → Here Bool) : fixed g (Hop.play (φ <$> D) h l A) true = avg (fixed g D) fun d =>
        val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A (φ d).1) (φ d).2 := by
    rw [Hop.play, fixed_bind, bind_true, fixed_map, avg_map]
    exact congrArg _ (funext fun d => fixed_run ..)
  rw [one_mul, add_zero]
  refine ((congrArg (fun p => fixed g (Hop.play p _ _ A) true) (map_twice ..)).trans (run _ _ _)).trans_le (le_of_le_of_eq ?_
    (congrArg₂ (· + ·) ((congrArg (fun p => fixed g (Hop.play p _ _ A) true) (map_twice ..)).trans (run _ _ _))
      ((congrArg (fun p => fixed g (Hop.play p _ _ A) true) (map_twice ..)).trans (run _ _ _))).symm)
  rw [← Key.avg_add]
  refine avg_le_avg fun d m => le_of_le_of_eq ?_ (Key.avg_add ..)
  have dealt : Leaves (fun d : Table × (Party → State E) => ∃ (share : Party → RQ) (K : Party × Party → Key), d.2 = fun i =>
      ⟨⟨i, Z.f + 1, Z.N, d.1, F.hash (.sharing d.1.toPublished (Z.f + 1) Z.N), share i, fun j => K (min i j, max i j)⟩,
        fun _ => .idle, fun _ => none⟩) D :=
    Proof.Text.leaves_via (leaves_bind (leaves_true _) fun _ _ _ _ => ⟨_, _, rfl⟩) _
  obtain ⟨table, s⟩ := d
  obtain ⟨share, K, e⟩ := mem_fixed dealt g _ m
  dsimp only at e
  subst e
  exact run_le keeps one (sim g _ _) _ _ _ ⟨tied_first g table share K [], fun _ _ => rfl, nofun⟩
end Graupel.Turns.Crew.Pass
