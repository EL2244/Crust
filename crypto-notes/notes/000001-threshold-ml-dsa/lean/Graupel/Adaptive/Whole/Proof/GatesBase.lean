import Common.Hops.Proof.ExpandA.Exact
import Graupel.Adaptive.Whole.Proof.Natural
/-! # A layer over a box, with all tables drawn as they are read -/
noncomputable section
namespace Graupel.Falls
open Classical Function Common Common.Hop Graupel.Proof
open scoped ENNReal
variable {I Q Q' Q₀ Z Z₀ σ σ' τ τ' α β : Type} {R : Q → Type} {R' : Q' → Type} {R₀ : Q₀ → Type} {V : Z → Type} {V₀ : Z₀ → Type}

namespace Judge
variable {j : Judge R R'}
theorem serve {h : (x : Q₀) → σ → Prog Q R (R₀ x × σ)} {h' : (x : Q₀) → σ' → Prog Q' R' (R₀ x × σ')} {Rel : σ → σ' → j.W → Prop}
    (step : ∀ x s s' w, Rel s s' w → j.J w (h x s) (h' x s') fun a b w' => a.1 = b.1 ∧ Rel a.2 b.2 w') (p : Prog Q₀ R₀ α) :
    ∀ s s' w, Rel s s' w → j.J w (p.serve h s) (p.serve h' s') fun a b w' => a.1 = b.1 ∧ Rel a.2 b.2 w' := by
  induction p with
  | ret a => exact fun _ _ _ r => j.ret ⟨rfl, r⟩
  | draw d k ih => exact fun s s' w r => j.draw d fun b _ => ih b s s' w r
  | ask x k ih => exact fun s s' w r => j.bind (step x s s' w r) fun a b w' m => m.1 ▸ ih a.1 a.2 b.2 w' m.2
theorem Still.routed {T : j.W → Prop} {r : (x : Q₀) → Prog Q R (R₀ x)} {r' : (x : Q₀) → Prog Q' R' (R₀ x)}
    (h : ∀ x, j.Still (fun _ => T) 0 (r x) (r' x)) (p : Prog Q₀ R₀ α) : j.Still (fun _ => T) 0 (p.via r) (p.via r') := by
  induction p with
  | ret a => exact fun _ _ t => j.ret ⟨rfl, t⟩
  | draw d k ih => exact fun n w t => j.draw d fun b _ => ih b n w t
  | ask x k ih => exact (h x).bind (c' := 0) ih
end Judge
theorem leaves_post {H : (x : Q) → τ → PMF (R x × τ)} {H' : (x : Q') → τ' → PMF (R' x × τ')} {w} {p : Prog Q R α} {p' : Prog Q' R' β}
    {post} {L : α → Prop} (h : (simJudge H H').J w p p' post) (l : Leaves L p) :
    (simJudge H H').J w p p' fun a b w' => L a ∧ post a b w' := fun F F' le => by
  refine le_trans (avg_le_avg fun a m => ?_) (h (fun a => if L a.1 then F a else 0) F' fun a b r => ?_)
  · rw [if_pos (lawWith_leaves l _ a m)]
  · split_ifs with c; exacts [le a b ⟨c, r⟩, zero_le]
theorem leaves_right {H : (x : Q) → τ → PMF (R x × τ)} {H' : (x : Q') → τ' → PMF (R' x × τ')} {w} {p : Prog Q R α} {p' : Prog Q' R' β}
    {post} {L : β → Prop} (h : (simJudge H H').J w p p' post) (l : Leaves L p') :
    (simJudge H H').J w p p' fun a b w' => L b ∧ post a b w' := fun F F' le =>
  (h F (fun b => if L b.1 then F' b else ⊤) fun a b r => by split_ifs with c; exacts [le a b ⟨c, r⟩, le_top]).trans
    (avg_le_avg fun b m => by rw [if_pos (lawWith_leaves l _ b m)])

/-- The table with one more value. -/
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem put_self (T : Tab V) (z v) : put T z v z = some v := update_self ..
theorem put_ne {T : Tab V} {z y v} (h : y ≠ z) : put T z v y = T y := update_of_ne h ..
theorem put_of {A B : Tab V} {z v} (a : A z = some v) (b : ∀ y, y ≠ z → A y = B y) : A = put B z v := by
  funext y; by_cases e : y = z
  · subst e; rw [put_self, a]
  · rw [put_ne e, b y e]
theorem unif_same {γ : Type} (i i' : Fintype γ) [Nonempty γ] : @unif γ i _ = @unif γ i' _ := congrArg (@unif γ · _) (Subsingleton.elim ..)
/-- A table that is drawn as it is read. -/
def lz (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) : PMF (V z × Tab V) := lazyT ν (.ask z .ret) T
theorem lz_eq (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    lz ν z T = (T z).elim ((ν z).map fun v => (v, put T z v)) fun v => .pure (v, T) := by
  cases e : T z with
  | none => exact lazyT_ask_none _ e
  | some v => exact lazyT_ask_some _ e
variable (ν₀ : (z : Z₀) → PMF (V₀ z)) (ν : (z : Z) → PMF (V z)) (h : (x : Q') → τ → Prog Z V (R' x × τ))
/-- The box with its table, and beside it the layer's own table. -/
def joint : (y : Q' ⊕ Z₀) → Tab V₀ × τ × Tab V → PMF (Two R' V₀ y × Tab V₀ × τ × Tab V)
  | .inl x, u => (lawWith (lz ν) (h x u.2.1) u.2.2).map fun r => (r.1.1, u.1, r.1.2, r.2)
  | .inr z, u => (lz ν₀ z u.1).map fun r => (r.1, r.2, u.2)
theorem chance_joint (L : Layer I R α Unit R' Bool) (h : (x : Q') → τ → Prog Z V (R' x × τ)) (s₀ : τ) (fin : Bool → τ → Bool)
    (A : I → Prog Q R α) : (Game.on ν (pure ((), s₀)) h fun b s => pure (fin b s)).chance (L.run A) =
    (avg (lawWith (joint L.ν ν h) (L.first () >>= fun y => (A y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2)
      (fun _ => none, s₀, fun _ => none)) fun r => indB (fin r.1 r.2.2.1)).toReal := by
  rw [chance_on, play, pure_bind, lazy_eq_map, ExpandA.Swap.lazyT_law, ← avg_true, Hops.Tool.Hyb.avg_map, lawWith_seq, lawWith_serve,
    Layer.run, aside, lawWith_map, lawWith_serve]
  simp only [Hops.Tool.Hyb.avg_bind', Hops.Tool.Hyb.avg_map, lawWith_pure, avg_pure]
  congr 3
  funext y u
  rcases y with x | z
  · simp only [keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · rw [joint, lz_eq, keeps]
    cases u.1 z with
    | none => simp only [lawWith_map, lawWith_sample, PMF.map_comp, Option.elim]; rfl
    | some v => simp only [lawWith_pure, PMF.pure_map, Option.elim]

/-- Under H the program reads the cell z of the table that view shows, and keeps the state of the box. -/
def Reads {W β : Type} (H : (x : Q) → W → PMF (R x × W)) (view : W → Tab V) (box : W → β) (z : Z) (p : Prog Q R (V z)) : Prop :=
  ∀ w, ∃ f : V z → W, (∀ v, view (f v) = put (view w) z v ∧ box (f v) = box w) ∧
    lawWith H p w = (view w z).elim ((ν z).map fun v => (v, f v)) fun v => .pure (v, w)
end Graupel.Falls
