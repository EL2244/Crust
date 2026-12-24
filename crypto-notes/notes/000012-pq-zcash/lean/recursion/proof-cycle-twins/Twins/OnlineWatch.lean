import Twins.AuthoritySigning
/-! At every moment of the game. -/
open Classical
namespace LazyTwins
section
variable {C V Rq An St α β : Type} {dv : St → Rq → Prog C V (An × St)} {al : List (Rq × An) → Log C V → Option β}
theorem ends_total [Nonempty V] (P : Prog C V α) (D : Log C V) : ∃ r L, Ends P D r L := by
  induction P generalizing D with
  | ret a => exact ⟨_, _, .ret⟩
  | fail => exact ⟨_, _, .fail⟩
  | call c k ih =>
    cases e : get D c with
    | some v => obtain ⟨r, L, x⟩ := ih v D; exact ⟨r, L, .old e x⟩
    | none => obtain ⟨r, L, x⟩ := ih (Classical.arbitrary V) _; exact ⟨r, L, .new e x⟩
theorem Ends.bind_some {P : Prog C V α} {f : α → Prog C V β} {D D1 L a r} (x : Ends P D (some a) D1)
    (y : Ends (f a) D1 r L) : Ends (P.bind f) D r L := by
  generalize e : some a = o at x
  induction x with
  | ret => cases e; exact y
  | fail => cases e
  | old g _ ih => exact .old g (ih y e)
  | new g _ ih => exact .new g (ih y e)
theorem Ends.bind_none {P : Prog C V α} {f : α → Prog C V β} {D L} (x : Ends P D none L) : Ends (P.bind f) D none L := by
  generalize e : (none : Option α) = o at x
  induction x with
  | ret => cases e
  | fail => exact .fail
  | old g _ ih => exact .old g (ih e)
  | new g _ ih => exact .new g (ih e)
theorem Game.watch_calls (A : Game C V Rq An α) {tr W l n} (h : A.Calls l n) : (A.watch al tr W).Calls l n := by
  induction A generalizing tr W l n with
  | ret a => trivial
  | call c k ih =>
    unfold Game.watch; split_ifs
    · trivial
    simp only [Game.Calls] at h ⊢
    split_ifs at h ⊢
    exacts [fun v => ih v (h v), ⟨h.1, fun v => ih v (h.2 v)⟩]
  | dev r k ih => unfold Game.watch; split_ifs; exacts [trivial, fun a => ih a (h a)]
/-- a halted run is the start of a full run -/
theorem Game.watch_pre [Nonempty V] (A : Game C V Rq An α) {s tr W D r L} (x : Ends ((A.watch al tr W).play dv s tr) D r L) :
    ∃ r' L', Ends (A.play dv s tr) D r' L' ∧ L <:+ L' := by
  induction A generalizing s tr W D with
  | ret a => cases x; exact ⟨_, _, .ret, List.suffix_rfl⟩
  | call c k ih =>
    unfold Game.watch at x; split_ifs at x
    · cases x; obtain ⟨r, L, y⟩ := ends_total ((Game.call c k).play dv s tr) L; exact ⟨r, L, y, y.suf⟩
    · cases x with
      | old g x => obtain ⟨r, L, y, z⟩ := ih _ x; exact ⟨r, L, .old g y, z⟩
      | new g x => obtain ⟨r, L, y, z⟩ := ih _ x; exact ⟨r, L, .new g y, z⟩
  | dev q k ih =>
    unfold Game.watch at x; split_ifs at x
    · cases x; obtain ⟨r, L, y⟩ := ends_total ((Game.dev q k).play dv s tr) L; exact ⟨r, L, y, y.suf⟩
    · rcases x.of_bind with x | ⟨o, D1, x, y⟩
      · exact ⟨_, _, x.bind_none, List.suffix_rfl⟩
      · obtain ⟨r, L, y, z⟩ := ih _ y; exact ⟨r, L, x.bind_some y, z⟩
theorem Game.watch_inv (I : Log C V → Log C V → Prop) (h1 : ∀ W D c v, I W D → get D c = some v → I ((c, v) :: W) D)
    (h2 : ∀ W D c v, I W D → get D c = none → I ((c, v) :: W) ((c, v) :: D))
    (h3 : ∀ W D s r x L, I W D → Ends (dv s r) D x L → I W L) (A : Game C V Rq An α) {s tr W D y L} (i : I W D)
    (x : Ends ((A.watch al tr W).play dv s tr) D (some y) L) : ∃ W', I W' L ∧ y.1 = al y.2 W' := by
  induction A generalizing s tr W D with
  | ret a => cases x; exact ⟨W, i, rfl⟩
  | call c k ih =>
    unfold Game.watch at x; split_ifs at x
    · cases x; exact ⟨W, i, rfl⟩
    · cases x with
      | old g x => exact ih _ (h1 _ _ _ _ i g) x
      | new g x => exact ih _ (h2 _ _ _ _ i g) x
  | dev q k ih =>
    unfold Game.watch at x; split_ifs at x
    · cases x; exact ⟨W, i, rfl⟩
    · rcases x.of_bind with z | ⟨o, D1, x, y⟩
      · have := x.ran; simp [Game.play, z.ran] at this
      · exact ih _ (h3 _ _ _ _ _ _ i x) y
end
namespace Sys
variable {T : Ty} [Fintype T.V] [Nonempty T.V] {Γ St Sec Pub Sd VK Sg : Type} [Fintype Sec] [Nonempty Sec]
omit [Fintype T.V] in
theorem Upto.watch {S : Sys T} {ev Rq An β} {dv : St → Rq → P T (An × St)} {A : Game T.C T.V Rq An Γ}
    {al : List (Rq × An) → L T → Option β} {s tr W D Q} (h : S.Upto ev (A.play dv s tr) D Q) :
    S.Upto ev ((A.watch al tr W).play dv s tr) D Q := fun _ _ x D' a b =>
  let ⟨r, L, y, z⟩ := A.watch_pre x; h r L y D' (a.trans z) b
theorem signed_online (su : Sec → P T (Pub × St)) (dv : St → T.Root → P T (Sg × St)) (S : Pub → Sys T) (V0 : Pub → L T)
    (Z : Pub → Signed T Sd VK Sg) (pl : ∀ b, (Z b).Plants (S b))
    {acc : Pub → L T → Node T → Prop} {ev : Pub → L T → T.C → T.V → Prop} {Q : ℕ} {κ : ℝ} (Y : ∀ b, (S b).Twin (acc b) (ev b) Q κ)
    (av : ∀ b s r, (S b).Avoids (dv s r)) (A : Pub → Game T.C T.V T.Root Sg Γ)
    (obj : Pub → List (T.Root × Sg) → L T → List (Node T)) (ho : ∀ b tr D, ∀ u ∈ obj b tr D, acc b D u) (h0 : 0 ≤ κ)
    (hb : ∀ s o D, Ends (su s) [] (some o) D → (S o.1).Upto (ev o.1) ((A o.1).play dv o.2 []) D Q) :
    let F := fun b => (A b).watch ((Z b).alarm (S b) (obj b) Q) [] (V0 b)
    game su dv F (fun _ x _ => x.1.isSome) ≤
      κ + setup su (fun o D => if (S o.1).View (V0 o.1) D ∧ Free (ev o.1) D then 0 else 1) +
      game su dv F (fun b x E => (Z b).Forge x (get E)) + game su dv F fun b x E => Free (ev b) E ∧ (Z b).Second x.1 (get E) := by
  intro F
  refine setup_le su h0 fun s o D x => ?_
  split_ifs with g
  swap
  · exact prr_le_one.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (by linarith) prr_nonneg) prr_nonneg)
  rw [add_zero, add_assoc]
  have K := g.1.keys g.2
  refine (prr_or fun y E e a => ?_).trans (add_le_add (prr_le_pr.trans ((Y _).rare _ _ _ g.2 (hb s o D x).watch)) (prr_or fun _ _ _ => id))
  refine (Classical.em _).symm.imp_right fun n => ?_
  obtain ⟨W, i, w⟩ := Game.watch_inv (fun W E => V0 o.1 ⊆ W ∧ W ⊆ E ∧ ∀ p ∈ E, (S o.1).parse p.1 ≠ none → p ∈ W)
    (fun W E c v i e => ⟨List.subset_cons_of_subset _ i.1, List.cons_subset.2 ⟨get_mem e, i.2.1⟩,
      fun p m n => List.mem_cons_of_mem _ (i.2.2 p m n)⟩)
    (fun W E c v i e => ⟨List.subset_cons_of_subset _ i.1, List.cons_subset_cons _ i.2.1,
      fun p m n => (List.mem_cons.1 m).elim (· ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (i.2.2 p m n)⟩)
    (fun W E s r y L i e => ⟨i.1, fun _ m => e.suf.subset (i.2.1 m),
      fun p m n => i.2.2 p ((av o.1 s r E y L e p m).resolve_right n) n⟩) _ ⟨List.Subset.refl _, g.1.2⟩ e
  have v : (S o.1).View W E := by
    refine ⟨⟨K.inj, fun d => run_mono (fun c v e => ?_) (g.1.1.key d), fun _ m => i.1 (g.1.1.cst m)⟩, i.2⟩
    cases e' : get W c with
    | none => exact absurd (i.1 (get_mem e)) (get_none e' v)
    | some v' => exact (n.1.get (i.2.1 (get_mem e'))).symm.trans (n.1.get (i.2.1 (i.1 (get_mem e))))
  obtain ⟨y, tr⟩ := y
  dsimp only at w a ⊢
  subst w
  refine (Signed.forged (pl _) ((K.ends e).const n.1) ?_ a).imp_right fun s => ⟨n.1, s⟩
  rw [v.gr (n.1.mono (Y _).yields.1)]
  exact ((Y _).graph _ _ _ (K.ends e) n.1 (fun u m => (Y _).mono _ _ _ (v.le n.1) (ho _ _ _ u m)) n.2).1.1
end Sys
end LazyTwins
