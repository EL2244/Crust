import Refine.NilasRoot.Proof.Game.Leaf
/-! # Both games on one table, and the laws of the composition's moves -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Classical
open Refine.Nilas Refine.Nilas.Code
open _root_.NilasRoot (Root Vouched Fields Desk sharedH labelled place onRoot onLeaf certContext)

theorem fixed_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q') → R' x) (g' : (x : Q) → R x)
    {f : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Common.fixed g (f x) = PMF.pure (g' x)) (p : Prog Q R α) :
    Common.fixed g (p.via f) = Common.fixed g' p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (PMF.bind l) (funext ih)
  | ask x k ih => exact (fixed_bind ..).trans ((congrArg (PMF.bind · _) (h x)).trans ((PMF.pure_bind ..).trans (ih _)))
theorem fixed_map {Q α β : Type} {R : Q → Type} (g : (x : Q) → R x) (f : α → β) (p : Prog Q R α) :
    Common.fixed g (f <$> p) = (Common.fixed g p).map f := fixed_bind ..

variable {Y : Setting} {Z₀ : _root_.NilasRoot.Oracles} {root : Root (sharedH.sum Z₀)} {F : Face Y root} {n : ℕ} (t : Tables Y Z₀)
  {α β : Type}
variable (F n) in
/-- The table on the points of the composition. -/
def Tables.model : (z : (join F n).all.Z) → (join F n).all.V z
  | .inl y => t (.inl (.h y)) | .inr (.inl z) => t (.inr z) | .inr (.inr x) => t (.inl x.1)
def Tables.rooted : (z : (sharedH.sum Z₀).Z) → (sharedH.sum Z₀).V z | .inl y => t (.inl (.h y)) | .inr z => t (.inr z)
def Tables.leaf : (z : (sharedH.sum (labelled Bytes Y.row.b)).Z) → (sharedH.sum (labelled Bytes Y.row.b)).V z
  | .inl y => t (.inl (.h y)) | .inr x => t (.inl x.1)
theorem fixed_ofRoot (p : (sharedH.sum Z₀).Code α) : Common.fixed t (ofRoot p) = Common.fixed t.rooted p :=
  fixed_via _ _ (by rintro (y | z) <;> rfl) p
theorem fixed_onRoot (p : (sharedH.sum Z₀).Code α) :
    Common.fixed (t.model F n) (onRoot (Y := join F n) p) = Common.fixed t.rooted p :=
  fixed_via _ _ (by rintro (y | z) <;> rfl) p
theorem fixed_onLeaf' (p : (sharedH.sum (labelled Bytes Y.row.b)).Code α) :
    Common.fixed (t.model F n) (onLeaf (Y := join F n) p) = Common.fixed t.leaf p :=
  fixed_via _ _ (by rintro (y | z) <;> rfl) p
theorem fixed_place (p : Nilas.Code Bytes Y.row.b α) : Common.fixed t.leaf (p.via place) = Common.fixed t.nilas p :=
  fixed_via _ _ (fun x => by cases x <;> rfl) p
theorem fixed_onLeaf (p : Nilas.Code Bytes Y.row.b α) :
    Common.fixed (t.model F n) (onLeaf (Y := join F n) (p.via place)) = Common.fixed t.nilas p :=
  (fixed_onLeaf' t _).trans (fixed_place t p)
theorem fixed_look (p : Nilas.Code Bytes Y.row.b α) :
    Common.fixed t (p.via fun z => look (Z₀ := Z₀) (.inl z)) = Common.fixed t.nilas p := fixed_via _ _ (fun _ => rfl) p

/-- The law of a program of the reduction, in the composition's game. -/
def under' (p : Under F n α) (m : (join F n).game.σ) : PMF (α × (join F n).game.σ) :=
  Common.fixed (t.model F n) (p.serve (join F n).game.answer m)
theorem under_pure (a : α) (m) : under' (F := F) (n := n) t (pure a) m = PMF.pure (a, m) := rfl
theorem under_bind (p : Under F n α) (f : α → Under F n β) (m) :
    under' t (p >>= f) m = (under' t p m).bind fun r => under' t (f r.1) r.2 :=
  (congrArg (Common.fixed _) (_root_.NilasRoot.serve_bind ..)).trans (fixed_bind ..)
theorem under_map (p : Under F n α) (f : α → β) (m) :
    under' t (f <$> p) m = (under' t p m).map fun r => (f r.1, r.2) := under_bind t p _ m
theorem under_send (z) (m) : under' (F := F) (n := n) t (send F z) m =
    Common.fixed (t.model F n) ((join F n).game.answer z m) :=
  (fixed_bind ..).trans (PMF.bind_pure _)
theorem under_oracles (p : Nilas.Code Bytes Y.row.b α) (m) :
    under' (F := F) (n := n) t (oracles F p) m = (Common.fixed t.nilas p).map (·, m) := by
  rw [under', oracles, _root_.NilasRoot.serve_via _ _ call m fun _ => rfl, fixed_map,
    fixed_via _ (t.model F n) fun _ => rfl, fixed_onLeaf]
theorem under_step (x : Nilas.Move Y.P Y.I) (d : Desk (join F n)) (r : root.σ) (a keys) (m : Nilas.State Y.P Y.I) :
    under' t (step F x) (d, r, (a, keys), m) = (Common.fixed t.nilas ((Nilas.host Y.P Y.I a x m).via
      (Nilas.signing Y.P Y.I keys))).map fun w => (w.1, d, r, (a, keys), w.2) := by
  by_cases h : x.isOracle
  · cases x <;> cases h
    next z =>
      refine (under_oracles t (call z) _).trans ((PMF.pure_map ..).trans ?_)
      show _ = PMF.map _ (PMF.pure (t.nilas z, m))
      rw [PMF.pure_map]
  · rw [step, dif_neg h, under_send]
    have e : (join F n).game.answer (.inr (.leaf ⟨x, h⟩)) (d, r, (a, keys), m) = (fun w => (w.1.1, w.1.2, w.2)) <$>
      (fun w => ((w.1, d), w.2)) <$> (fun y => (y.1, r, y.2)) <$> onLeaf (Y := join F n)
        ((fun w => (w.1, (a, keys), w.2)) <$> ((Nilas.host Y.P Y.I a x m).via (Nilas.signing Y.P Y.I keys)).via place) :=
      congrArg (Functor.map _) (_root_.NilasRoot.desk_leaf ..)
    rw [e, fixed_map, fixed_map, fixed_map, fixed_onLeaf', fixed_map, fixed_place]
    simp only [PMF.map_comp]; rfl
theorem under_via (p : Below Y α) (d : Desk (join F n)) (r : root.σ) (a keys) (m : Nilas.State Y.P Y.I) :
    under' t (p.via (step F)) (d, r, (a, keys), m) = (Common.fixed t.nilas ((p.serve (Nilas.host Y.P Y.I a) m).via
      (Nilas.signing Y.P Y.I keys))).map fun w => (w.1, d, r, (a, keys), w.2) := by
  induction p generalizing m with
  | ret x =>
    show _ = PMF.map _ (PMF.pure (x, m))
    rw [PMF.pure_map]; rfl
  | draw l k ih => exact (congrArg (PMF.bind l) (funext fun b => ih b m)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (under_bind t (step F x) _ _).trans ?_
    rw [under_step, PMF.bind_map]
    refine Eq.trans ?_ (congrArg (PMF.map _) ((congrArg (Common.fixed _) (Nilas.Code.via_bind ..)).trans (fixed_bind ..))).symm
    rw [PMF.map_bind]
    exact congrArg _ (funext fun w => ih w.1 w.2)
theorem under_root (x : root.Q) (d : Desk (join F n)) (r : root.σ) (l)
    (h : ∀ y ∈ root.names x, (join F n).free y.2) : under' t (send F (.inr (.root x))) (d, r, l) =
      (Common.fixed t.rooted (root.host x r)).map fun w => (some w.1, d, w.2, l) := by
  rw [under_send]
  refine (fixed_map ..).trans ?_
  rw [_root_.NilasRoot.desk_root, if_pos h, fixed_map]
  refine (congrArg (fun p => PMF.map _ (PMF.map _ p)) ((fixed_map ..).trans (congrArg (PMF.map _) (fixed_onRoot t _)))).trans ?_
  simp only [PMF.map_comp]; rfl
theorem under_approve (x : root.Q) (c : Vouched Y.I) (f : Fields) (hc : Common.fixed t.nilas (check Y c) = PMF.pure (some f))
    {y} (e : root.names x = some y) (h : Forms F.both f y.2) (d : Desk (join F n)) (r : root.σ) (l) :
    under' t (send F (.inr (.approve x c))) (d, r, l) = (Common.fixed t.rooted (root.host x r)).map fun w =>
      (some w.1, if root.took x w.1 then ⟨d.input, ⟨x, c, f⟩ :: d.passes⟩ else d, w.2, l) := by
  rw [under_send]
  refine (fixed_map ..).trans ?_
  rw [_root_.NilasRoot.desk_approve _ (fun z => onLeaf (call z)) fun _ _ => rfl, show (join F n).root.names x = some y from e]
  have test : Common.fixed (t.model F n) ((_root_.NilasRoot.approves (Y := join F n) d.input x c y.2).via
      fun z => onLeaf (call z)) = PMF.pure (some f) := by
    rw [fixed_via _ t.leaf (by rintro (y | z) <;> rfl), _root_.NilasRoot.approves, if_pos trivial]
    exact (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_place t _).trans hc)).trans ((PMF.pure_bind ..).trans
      (congrArg PMF.pure (if_pos h))))
  refine (congrArg (PMF.map _) ((fixed_bind ..).trans ((congrArg (PMF.bind · _) test).trans (PMF.pure_bind ..)))).trans ?_
  rw [Option.elim_some, fixed_map]
  refine (congrArg (fun p => PMF.map _ (PMF.map _ p)) ((fixed_map ..).trans (congrArg (PMF.map _) (fixed_onRoot t _)))).trans ?_
  simp only [PMF.map_comp]; rfl
end Refine.NilasRoot.Code
