import Common.Hops.Proof.ExpandA.Hide
import Common.Hops.Proof.ExpandA.SwapBase
import Common.Hops.Proof.ToolsHold
import Common.OracleGames.Proof.Mean
import Common.Tools.Same
import Refine.MoulinMajorityFull.Stock.Proof.Mean
/-! # Attackers with private randomness

A private oracle on a finite set of points gives the distribution of a table drawn at the start, and layers keep equal
distributions. A game's chance for an attacker that draws first is the mean of its chances at each draw, and such an
attacker keeps its gains. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Function Common
open scoped ENNReal
variable {I Q α I' Q' α' U : Type} {R : Q → Type} {R' : Q' → Type}

theorem run_same (L : Layer I R α I' R' α') {A A' : I → Prog Q R α} (h : ∀ i, (A i).Same (A' i)) (j : I') :
    (L.run A j).Same (L.run A' j) :=
  ((Prog.Same.right (L.first j) fun y : I × L.σ => ((h y.1).serve L.host y.2).left _).serve _ _).map _
theorem run_draw (L : Layer I R α I' R' α') (p : PMF U) (B : U → I → Prog Q R α) (j : I') :
    (L.run (fun i => .draw p fun u => B u i) j).Same (.draw p fun u => L.run (B u) j) :=
  (((Prog.Same.sample_comm p (L.first j) fun u (y : I × L.σ) =>
    (B u y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2).symm).serve _ _).map _
theorem chance_same (Γ : Game I R α) {A A' : I → Prog Q R α} (h : ∀ i, (A i).Same (A' i)) : Γ.chance A = Γ.chance A' := by
  rw [Game.chance, Game.chance, odds, odds, (run_same Γ h ()).fixed_eq]
theorem chance_draw (Γ : Game I R α) (p : PMF U) (B : U → I → Prog Q R α) :
    ENNReal.ofReal (Γ.chance fun i => .draw p fun u => B u i) = ∑' u, p u * ENNReal.ofReal (Γ.chance (B u)) := by
  simp only [Game.chance, odds, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [(run_draw Γ p B ()).fixed_eq]
  exact PMF.bind_apply _ _ _

/-- The answers to side calls from the table u. -/
def fixSide {Z S : Type} (u : Z → S) : (c : Q ⊕ Z) → Prog Q R (Two R (fun _ => S) c)
  | .inl x => .ask x .ret
  | .inr z => .ret (u z)
theorem unif_redraw {Z S β : Type} [Fintype (Z → S)] [Nonempty (Z → S)] [Fintype S] [Nonempty S] (z : Z) (F : (Z → S) → PMF β) :
    (PMF.uniformOfFintype (Z → S)).bind F =
      (PMF.uniformOfFintype S).bind fun v => (PMF.uniformOfFintype (Z → S)).bind fun u => F (update u z v) := by
  rw [PMF.bind_comm]
  ext b
  simp only [PMF.bind_apply]
  exact mean_put (· z) (fun v u => update u z v) (fun _ _ => update_self ..) (fun _ _ => by simp) fun u => F u b
/-- A private oracle with uniform answers acts as a table drawn at the start. -/
theorem aside_same {Z S : Type} [Fintype (Z → S)] [Nonempty (Z → S)] [Fintype S] [Nonempty S]
    (q : Prog (Q ⊕ Z) (Two R fun _ => S) α) : (aside (fun _ => PMF.uniformOfFintype S) q).Same
      (.draw (PMF.uniformOfFintype (Z → S)) fun u => q.via (fixSide u)) := by
  intro σ h s
  have key : ∀ (T : Z → Option S) (s : σ), lawWith h (Prod.fst <$> q.serve (keeps fun _ => PMF.uniformOfFintype S) T) s =
      (PMF.uniformOfFintype (Z → S)).bind fun u => lawWith h (q.via (fixSide (cover (V := fun _ => S) T u))) s := by
    induction q with
    | ret a => exact fun T s => (PMF.bind_const _ _).symm
    | draw p k ih => exact fun T s => (congrArg p.bind (funext fun b => ih b T s)).trans (PMF.bind_comm _ _ _)
    | ask y k ih =>
      intro T s
      rcases y with x | z
      · exact (congrArg (h x s).bind (funext fun r => ih r.1 T r.2)).trans (PMF.bind_comm _ _ _)
      · cases e : T z with
        | some v =>
          have c (u : Z → S) : cover (V := fun _ => S) T u z = v := by simp [cover, e]
          refine Eq.trans ?_ ((ih v T s).trans (congrArg _ (funext fun u => ?_)))
          · simp only [Prog.serve, keeps, e]; rfl
          · show _ = lawWith h ((k (cover (V := fun _ => S) T u z)).via _) s
            rw [c]
        | none =>
          rw [unif_redraw z]
          refine Eq.trans (b := (PMF.uniformOfFintype S).bind fun v => lawWith h (Prod.fst <$> (k v).serve
            (keeps fun _ => PMF.uniformOfFintype S) (update T z (some v))) s) ?_ (congrArg _ (funext fun v => ?_))
          · simp only [Prog.serve, keeps, e]; rfl
          · refine (ih v _ s).trans (congrArg _ (funext fun u => ?_))
            rw [cover_update e]
            show _ = lawWith h ((k (cover (V := fun _ => S) (update T z (some v)) u z)).via _) s
            simp only [cover, update_self, Option.getD_some]
  exact key (fun _ => none) s

section
variable (p : PMF U) (y : Q → Q') (φ : U → (x : Q) → R' (y x) → R x)
/-- The layer that draws u first, and answers a call x by the call y x and u. -/
def drawing : Layer I R α I R' α where
  σ := U
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := .draw p fun u => .ret (i, u)
  host x u := .ask (.inl (y x)) fun r => .ret (φ u x r, u)
  last a _ := pure a
theorem drawing_run (A : I → Prog Q R α) :
    (drawing p y φ).run A = fun i => .draw p fun u => (A i).via fun x => .ask (y x) fun r => .ret (φ u x r) := by
  funext i
  unfold Layer.run
  simp only [drawing]
  rw [← ExpandA.Swap.via_call (aside _ _), ExpandA.Short.aside_via]
  refine congrArg (Prog.draw p) (funext fun u => ?_)
  show Prog.via _ (Prog.bind (Prog.serve _ (A i) u) fun r => Prog.ret r.1) = _
  generalize A i = q
  induction q with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext fun r => ih (φ u x r))
theorem bounds_drawing {o : Q → Bool} {o' : Q' → Bool} (h : ∀ x, o' (y x) = o x) {A : I → Prog Q R α} {v : Gains} {M : ℕ}
    (hv : v.Bounds o A) (hM : Sends o A M) : v.Bounds o' ((drawing p y φ).run A) := by
  have pr : (drawing (I := I) (α := α) p y φ).Profile o o' id := fun x u hx =>
    ⟨.ask (.inl (y x)) fun r => .ret (φ u x r), rfl, fun _ => ⟨(h x).trans hx, le_rfl, fun _ => trivial⟩⟩
  have ow := Hop.Pass.owns _ _ _ _ _ _ _ _ (drawing (I := I) (α := α) p y φ) o (onBelow o') A M hM
  have st : (drawing (I := I) (α := α) p y φ).Steps o (onBelow o') (fun _ => True) 0 :=
    ⟨fun _ _ _ => trivial, fun x s hx _ => ⟨by show (o' (y x)).toNat ≤ 0; simp [h x, Bool.eq_false_iff.2 hx], fun _ => trivial⟩,
      fun _ _ _ => trivial⟩
  exact (Hop.tools.passes _ _ _ _ _ _ _ _ (drawing (I := I) (α := α) p y φ) o o' id pr).1 ⟨p.support_nonempty.some⟩ A v 0
    (by simpa using ow.1 _ _ st) hv
end
end Refine.MoulinMajorityFull.Stock
