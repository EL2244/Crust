import Ml87.Glaze.Moulin.Proof.Engine.EndPlan
import Ml87.Glaze.Moulin.Proof.First.Mean.Base
-- A copy of `Moulin.Proof.Engine.EndRel`, cut to what is used here, with no constant changed.
open Common Common.Coin Moulin.Base
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open _root_.Common (each)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β σ ι Q' : Type} {R : Q' → Type} {κ : Dist → ℝ≥0∞} {m : Bool} {b c c' : ℝ≥0∞}
variable {post : α → ℝ≥0∞ → Prop} {p p' : Mid F α}

theorem Rel.bind {last : β → ℝ≥0∞ → Prop} {f f' : α → Mid F β} (hp : Rel κ m post b p p')
    (hf : ∀ a b', post a b' → Rel κ m last b' (f a) (f' a)) : Rel κ m last b (p >>= f) (p' >>= f') := by
  induction hp with
  | ret h => exact hf _ _ h
  | coin _ ih => exact .coin ih
  | same hx _ ih => exact .same hx ih
  | paid hb _ ih => exact .paid hb ih
theorem Rel.map {last : β → ℝ≥0∞ → Prop} {f : α → β} (hp : Rel κ m post b p p')
    (hf : ∀ a b', post a b' → last (f a) b') : Rel κ m last b (f <$> p) (f <$> p') :=
  hp.bind fun a b' h => .ret (hf a b' h)
theorem Rel.imp {last : α → ℝ≥0∞ → Prop} (hp : Rel κ m post b p p') (hf : ∀ a b', post a b' → last a b') :
    Rel κ m last b p p' := by simpa only [id_map] using hp.map (f := id) hf
theorem Rel.serve {g g' : (x : Q') → σ → Mid F (R x × σ)} (inv : σ → ℝ≥0∞ → Prop)
    (hg : ∀ x s b, inv s b → Rel κ m (fun r b' => inv r.2 b') b (g x s) (g' x s)) (q : Coin.Prog Q' R α) {s : σ}
    (hs : inv s b) : Rel κ m (fun _ _ => True) b (q.serve g s) (q.serve g' s) := by
  induction q generalizing s b with
  | ret a => exact .ret trivial
  | coin n k ih => exact .coin fun i => ih i hs
  | ask x k ih => exact (hg x s b hs).bind fun r b' h => ih r.1 h

theorem Quiet.pure (a : α) : Quiet (F := F) κ m (Pure.pure a) := fun _ => .ret rfl
theorem Quiet.bind {f : α → Mid F β} (hp : Quiet κ m p) (hf : ∀ a, Quiet κ m (f a)) : Quiet κ m (p >>= f) :=
  fun b => (hp b).bind fun a _ h => h ▸ hf a _
theorem Quiet.map (hp : Quiet κ m p) (f : α → β) : Quiet κ m (f <$> p) := hp.bind fun _ => .pure _
theorem Quiet.call {x : Top F} (hx : Free m x) : Quiet κ m (Coin.call x : Mid F _) := fun _ => .same hx fun _ => .ret rfl
theorem Quiet.inTop (q : Coin.Prog F.Q F.R α) : Quiet κ m (Engine.inTop F q) := by
  refine Quiet.map ?_ _
  induction q with
  | ret a => exact .pure _
  | coin n k ih => exact fun b => .coin fun i => ih i b
  | ask x k ih => exact ((Quiet.call (x := .base x) trivial).map _).bind fun r => ih r.1

variable {H : Bytes → Out} {U : Upper F} {δ δ' : Bool → Dist → PMF ℤ}
theorem mean_add_const (μ : PMF β) (f : β → ℝ≥0∞) (e : ℝ≥0∞) : mean μ f + e = mean μ fun a => f a + e := by
  rw [mean_add, mean_const]
theorem mean_top_draw (ent e : Bool) (l : Dist) (k : ℤ → Mid F α) (u : U.σ) (g : α × U.σ → ℝ≥0∞) :
    mean (ev (top H U δ ent) (.ask (.draw e l) k) u) g = mean (δ e l) fun z => mean (ev (top H U δ ent) (k z) u) g := by
  simp only [ev, top, mean_bind, mean_map]
theorem Rel.factor (hδ : ∀ l, κ l ≠ ⊤ → ∀ z, δ false l z ≤ .ofReal (Real.exp (κ l).toReal) * δ true l z)
    (hp : Rel κ false post b p p') (hb : b ≠ ⊤) (u : U.σ) (g : α × U.σ → ℝ≥0∞) :
    mean (ev (top H U δ true) p u) g ≤ .ofReal (Real.exp b.toReal) * mean (ev (top H U δ true) p' u) g := by
  induction hp generalizing u with
  | ret _ => exact le_mul_of_one_le_left' (by simp)
  | coin _ ih => simp only [ev, mean_bind]; rw [← mean_mul]; exact mean_mono _ fun i _ => ih i hb u
  | same _ _ ih => simp only [ev, mean_bind]; rw [← mean_mul]; exact mean_mono _ fun r _ => ih r.1 hb r.2
  | @paid b b' l k k' hl _ ih =>
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hb hl)
    rw [mean_top_draw, mean_top_draw]
    refine (mean_mono _ fun z _ => ih z h2 u).trans ?_
    rw [mean_mul]
    calc _ ≤ ENNReal.ofReal (Real.exp b'.toReal) * (.ofReal (Real.exp (κ l).toReal) *
          mean (δ true l) fun z => mean (ev (top H U δ true) (k' z) u) g) := by
          gcongr
          rw [mean, mean, ← ENNReal.tsum_mul_left]
          exact ENNReal.tsum_le_tsum fun z => by rw [← mul_assoc]; gcongr; exact hδ l h1 z
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_comm, ← ENNReal.toReal_add h1 h2]
          gcongr
theorem Rel.shut (hp : Rel κ true post b p p') (u : U.σ) : ev (top H U δ true) p u = ev (top H U δ false) p' u := by
  induction hp generalizing u with
  | ret _ => rfl
  | coin _ ih => simp only [ev, ih]
  | @same b x k k' hx _ ih =>
    have : top H U δ true x u = top H U δ false x u := by
      cases x with
      | base x => rfl
      | draw e l => rfl
      | enter v e => exact absurd rfl hx
    simp only [ev, this, ih]
  | paid _ _ ih => simp only [ev, ih]; rfl
end Moulin.Engine.End
