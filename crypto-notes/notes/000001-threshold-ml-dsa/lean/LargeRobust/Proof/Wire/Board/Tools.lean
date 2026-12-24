import LargeRobust.Proof.Wire.Plan
import LargeFew.Proof.Wire.Fresh.Tools
import LargeFew.Proof.Wire.Locks.Tools

/-! # Cells that are read through a map, which may change while a cell is new -/
noncomputable section
namespace LargeRobust.Wire.Board
open Common Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (Reads)
open LargeFew.Wire (Fair)
open scoped ENNReal
variable {Z X σ τ ρ α : Type} {V : Z → Type} {Y : X → Type} (ν : (z : Z) → PMF (V z)) (F : Z → Prop) (g : (z : Z) → V z)

/-- Cells in F are read through a, and all others hold g. -/
def seen (a : (z : Z) → V z → V z) (z : Z) : Prog Z V (V z) := if F z then a z <$> call z else pure (g z)
def val (q : Prog Z V Prop) (a : (z : Z) → V z → V z) (K : Tab V := fun _ => none) : ℝ≥0∞ := lazy ν (q.via (seen F g a)) K True
variable {ν F g}
theorem val_le (q a K) : val ν F g q a K ≤ 1 := PMF.coe_le_one _ _
theorem bind_at {β : Type} (l : PMF β) (f : β → PMF Prop) : l.bind f True = mean l fun b => f b True := by rw [PMF.bind_apply, mean]
theorem val_draw {β : Type} (l : PMF β) (k : β → Prog Z V Prop) (a K) : val ν F g (sample l >>= k) a K = mean l fun b => val ν F g (k b) a K := bind_at ..
theorem val_hard {z : Z} (h : ¬ F z) (k : V z → Prog Z V Prop) (a K) : val ν F g (call z >>= k) a K = val ν F g (k (g z)) a K := by
  rw [val, via_bind, via_call, seen, if_neg h, pure_bind, val]
theorem val_soft {z : Z} (h : F z) (k : V z → Prog Z V Prop) (a K) :
    val ν F g (call z >>= k) a K = mean (ro ν z K) fun r => val ν F g (k (a z r.1)) a r.2 := by
  rw [val, via_bind, via_call, seen, if_pos h, bind_map_left, Blur.lazy_seq, lawWith_call, bind_at]; rfl
theorem val_touch (z : Z) (q a K) : mean (ro ν z K) (fun r => val ν F g q a r.2) = val ν F g q a K := by
  rw [val, ← Blur.touch z, bind_at]; rfl
theorem val_same {a a' : (z : Z) → V z → V z} (q : Prog Z V Prop) {K K' : Tab V}
    (h : ∀ z, F z → K z = none ∧ K' z = none ∧ a z = a' z ∨ ∃ w w', K z = some w ∧ K' z = some w' ∧ a z w = a' z w') : val ν F g q a K = val ν F g q a' K' := by
  induction q generalizing K K' with
  | ret b => rfl
  | draw l k ih => exact (val_draw l k a K).trans ((mean_congr _ fun b _ => ih b h).trans (val_draw l k a' K').symm)
  | ask z k ih =>
    rw [Prog.ask_eq]
    by_cases c : F z
    swap; · rw [val_hard c, val_hard c, ih _ h]
    rw [val_soft c, val_soft c]
    rcases h z c with ⟨e, e', s⟩ | ⟨w, w', e, e', s⟩
    · rw [ro_none _ e, ro_none _ e', mean_map, mean_map]
      refine mean_congr _ fun w _ => ?_
      rw [← s]
      refine ih _ fun y hy => ?_
      by_cases d : y = z
      · subst d; exact .inr ⟨w, w, by simp, by simp, by rw [s]⟩
      · simpa only [update_of_ne d] using h y hy
    · rw [ro_some _ e, ro_some _ e', mean_pure, mean_pure, s, ih _ h]
/-- The map of one cell changes at random, and keeps its law. -/
theorem review {β : Type} {z : Z} (μ : PMF β) {a : (z : Z) → V z → V z} (m : β → V z → V z)
    (law : ∀ φ : V z → ℝ≥0∞, mean (ν z) (fun w => φ (a z w)) = mean μ fun y => mean (ν z) fun w => φ (m y w)) (q : Prog Z V Prop) :
    val ν F g q a = mean μ fun y => val ν F g q (update a z (m y)) := by
  have one (b : V z → V z) : val ν F g q (update a z b) = mean (ν z) fun w => val ν F g q (update a z id) (update (fun _ => none) z (some (b w))) := by
    rw [← val_touch z, ro_none _ rfl, mean_map]
    refine mean_congr _ fun w _ => val_same q fun y _ => ?_
    by_cases d : y = z
    · subst d; exact .inr ⟨w, b w, by simp, by simp, by simp⟩
    · exact .inl ⟨by simp [d], by simp [d], by simp [d]⟩
  simp only [one]
  rw [← law fun u => val ν F g q (update a z id) (update (fun _ => none) z (some u)), ← one, update_eq_self]
theorem val_held {z : Z} {w} {K : Tab V} (hK : K z = some w) (hz : F z) {q : Prog Z V α} (h : Reads (fun y => F y → y = z) q) (k : α → Prog Z V Prop) (a) :
    val ν F g (q >>= k) a K = mean (fixed (update g z (a z w)) q) fun r => val ν F g (k r) a K := by
  induction q with
  | ret b => rw [fixed, mean_pure]; rfl
  | draw l f ih => rw [Prog.draw_seq, Prog.draw_eq, val_draw, fixed, mean_bind]; exact mean_congr _ fun b _ => ih b (h b)
  | ask y f ih =>
    rw [Prog.ask_seq, Prog.ask_eq, fixed]
    by_cases c : F y
    · obtain rfl := h.1 c
      rw [val_soft c, ro_some _ hK, mean_pure, update_self]; exact ih _ (h.2 _)
    · rw [val_hard c, update_of_ne (by rintro rfl; exact c hz)]; exact ih _ (h.2 _)
/-- Code whose law does not depend on the one cell in F that it reads. -/
theorem val_step {z : Z} (hz : F z) {q : Prog Z V α} (h : Reads (fun y => F y → y = z) q) {a} {μ : PMF α} (e : ∀ w, fixed (update g z (a z w)) q = μ)
    (k : α → Prog Z V Prop) : val ν F g (q >>= k) a = mean μ fun r => val ν F g (k r) a := by
  rw [← val_touch z, ro_none _ rfl, mean_map]
  simp only [val_held (update_self ..) hz h, e]
  rw [mean_comm]
  exact mean_congr _ fun r _ => by rw [← val_touch z (k r), ro_none _ rfl, mean_map]
theorem val_fixed {q : Prog Z V α} (h : Reads (¬ F ·) q) (k : α → Prog Z V Prop) (a K) : val ν F g (q >>= k) a K = mean (fixed g q) fun r => val ν F g (k r) a K := by
  induction q with
  | ret b => rw [fixed, mean_pure]; rfl
  | draw l f ih => rw [Prog.draw_seq, Prog.draw_eq, val_draw, fixed, mean_bind]; exact mean_congr _ fun b _ => ih b (h b)
  | ask y f ih => rw [Prog.ask_seq, Prog.ask_eq, fixed, val_hard h.1]; exact ih _ (h.2 _)
theorem val_pin (q : Prog Z V Prop) : val ν F g q (fun _ => id) = lazy ν (q.via (LargeFew.Wire.Fresh.pin F g)) (fun _ => none) True := by
  rw [val, show seen F g (fun _ => id) = LargeFew.Wire.Fresh.pin F g from funext fun z => by simp only [seen, LargeFew.Wire.Fresh.pin, id_map]]

/-- A board on such cells beside a host, along the rules and until a bad state. -/
theorem view_sim {P : ρ → X → Prop} {after : ρ → (x : X) → Y x → ρ} {h : (x : X) → σ → Prog Z V (Y x × σ)} {h' : (x : X) → τ → PMF (Y x × τ)}
    {Inv : ρ → σ → ((z : Z) → V z → V z) → τ → Prop} {Bad : τ → Prop} {test : Prop × σ → Prog Z V Prop} {G : Prop × τ → ℝ≥0∞}
    (step : ∀ B x s a t, P B x → Inv B s a t → ∀ (k : Y x × σ → Prog Z V Prop) (Φ : Y x × τ → ℝ≥0∞),
      (∀ r s' a' t', Inv (after B x r) s' a' t' → val ν F g (k (r, s')) a' ≤ Φ (r, t')) → (∀ r, Bad r.2 → 1 ≤ Φ r) → val ν F g (h x s >>= k) a ≤ mean (h' x t) Φ)
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) (ends : ∀ y B s a t, Inv B s a t → val ν F g (test (y, s)) a ≤ G (y, t)) (bad : ∀ r, Bad r.2 → 1 ≤ G r)
    (D : Prog X Y Prop) {B s a t} (fair : Fair P (fun _ _ => True) after D B) (i : Inv B s a t) : val ν F g (D.serve h s >>= test) a ≤ mean (lawWith h' D t) G := by
  induction D generalizing B s a t with
  | ret y => simp only [lawWith, mean_pure]; exact ends y B s a t i
  | draw l k ih =>
    rw [Prog.draw_eq, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, val_draw, lawWith_sample_seq, mean_bind]
    exact mean_mono l fun b hb => ih b (fair b hb) i
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call, LawfulMonad.bind_assoc, lawWith_call_seq, mean_bind]
    exact step B x s a t fair.1 i _ _ (fun r s' a' t' e => ih r (fair.2 r trivial) e)
      fun r e => le_mean _ fun u hu => bad u (lawWith_inv (Inv := Bad) stays _ e u hu)

/-- A map onto one fibre of L that moves with the kernel gives the uniform law on this fibre. -/
theorem fibre_law {G A S S' : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Fintype S] [Nonempty S] [Fintype S'] [Nonempty S'] (L : G →+ A) (d : A)
    {a : S → G} {a' : S' → G} (h : ∀ y, L (a y) = d) (h' : ∀ y, L (a' y) = d) (m : ∀ κ, L κ = 0 → ∃ e : S ≃ S, ∀ y, a (e y) = a y + κ)
    (m' : ∀ κ, L κ = 0 → ∃ e : S' ≃ S', ∀ y, a' (e y) = a' y + κ) (φ : G → ℝ≥0∞) : mean (unif S) (fun y => φ (a y)) = mean (unif S') fun y => φ (a' y) := by
  have one {S : Type} [Fintype S] [Nonempty S] {b : S → G} (h : ∀ y, L (b y) = d) (m : ∀ κ, L κ = 0 → ∃ e : S ≃ S, ∀ y, b (e y) = b y + κ) (c : G) (hc : L c = d) :
      mean (unif S) (fun y => φ (b y)) = mean (unif L.ker) fun κ => φ (c + κ) := by
    rw [← mean_const (unif L.ker) (mean (unif S) fun y => φ (b y))]
    have e (κ : L.ker) : mean (unif S) (fun y => φ (b y)) = mean (unif S) fun y => φ (b y + κ) := by
      obtain ⟨e, he⟩ := m κ κ.2
      rw [← mean_unif_equiv e]; simp only [he]
    rw [funext e, mean_comm]
    refine (mean_congr _ fun y _ => ?_).trans (mean_const _ _)
    have := mean_unif_equiv (Equiv.addLeft (⟨b y - c, by simp [h, hc]⟩ : L.ker)) fun κ => φ (c + κ)
    rw [← this]; simp only [Equiv.coe_addLeft, AddSubgroup.coe_add, ← add_assoc, add_sub_cancel]
  obtain ⟨y⟩ := ‹Nonempty S›
  rw [one h m _ (h y), one h' m' _ (h y)]

end LargeRobust.Wire.Board
