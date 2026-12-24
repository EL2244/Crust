import Sylvanite.Proof.Math.Final.AverageRom
import Sylvanite.Proof.Math.Final.Basic
/-! Liftings are symmetric, and they hold in a model if they hold under each fixed function. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

theorem ex_one_sub {α} (p : PMF α) {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) :
    Ex p (fun a => 1 - f a) + Ex p f = 1 := by
  rw [← ex_add, ex_congr p (g := fun _ => 1) fun a _ => tsub_add_cancel_of_le (hf a), ex_const]

theorem Lift.symm {α β : Type} {Φ : α → β → Prop} {ε} {p : PMF α} {p' : PMF β} (h : Lift Φ ε p p') :
    Lift (fun b a => Φ a b) ε p' p := by
  intro f g hf hfg
  have m : ∀ a, min (g a) 1 ≤ 1 := fun _ => min_le_right ..
  have := h (fun a => 1 - min (g a) 1) (fun b => 1 - f b) (fun _ => tsub_le_self)
    fun a b e => tsub_le_tsub_left (le_min (hfg b a e) (hf b)) _
  have e1 := ex_one_sub p m
  have e2 := ex_one_sub p' hf
  have fin : Ex p' (fun b => 1 - f b) ≠ ∞ := ne_top_of_le_ne_top one_ne_top (le_self_add.trans e2.le)
  refine le_trans ?_ (add_le_add (ex_mono p fun a _ => min_le_left (g a) 1) le_rfl)
  refine ENNReal.le_of_add_le_add_left fin ?_
  refine (e2.trans e1.symm).le.trans ((add_le_add this le_rfl).trans (le_of_eq (by ring)))

/-- A coin that shows `true` with probability `min x 1`. -/
noncomputable def flip (x : ℝ≥0∞) : PMF Bool :=
  PMF.ofFintype (fun b => cond b (min x 1) (1 - min x 1)) (by simp)

theorem pr_flip {α} (p : PMF α) (f : α → ℝ≥0∞) :
    Pr (p.bind fun a => flip (f a)) (· = true) = Ex p fun a => min (f a) 1 := by
  simp only [pr_bind_ex, pr_true_eq]; rfl

/-- Every result of the program has the property, whatever the answers. -/
inductive Comp.Leaves {Q : Type} {R : Q → Type} {α : Type} (p : α → Prop) : Comp Q R α → Prop
  | pure {a} : p a → Leaves p (.pure a)
  | query {q} {k : R q → _} : (∀ r, Leaves p (k r)) → Leaves p (.query q k)
  | sample {γ : Type} {μ : PMF γ} {k : γ → _} : (∀ r, Leaves p (k r)) → Leaves p (.sample μ k)

namespace Comp.Leaves
variable {Q : Type} {R : Q → Type} {α β σ : Type} {p : α → Prop}

theorem bind (c : Comp Q R β) {k : β → Comp Q R α} (h : ∀ b, Leaves p (k b)) : Leaves p (c >>= k) := by
  induction c with
  | pure a => exact h a
  | query q _ ih => exact .query ih
  | sample μ _ ih => exact .sample ih

theorem map (c : Comp Q R β) {k : β → α} (h : ∀ b, p (k b)) : Leaves p (k <$> c) :=
  bind c fun b => .pure (h b)

theorem map' {q : β → Prop} {c : Comp Q R β} (hc : Leaves q c) {k : β → α} (h : ∀ b, q b → p (k b)) :
    Leaves p (k <$> c) := by
  induction hc with
  | pure a => exact .pure (h _ a)
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih

theorem run {c : Comp Q R α} (h : Leaves p c) (g : ∀ q, σ → PMF (R q × σ)) (s : σ) :
    ∀ o ∈ (c.run g s).support, p o.1 := by
  induction h generalizing s with
  | pure a => simpa using a
  | query _ ih => simpa using fun _ _ _ _ _ => ih _ _ _
  | sample _ ih => simpa using fun _ _ _ _ => ih _ _ _
end Comp.Leaves

namespace Final.Model
variable {Q : Type} {R : Q → Type} {M : Model Q R} {ok : (∀ q, R q) → Prop} {α β : Type}

theorem run_bind_coin (c : M.Prog α) (k : α → PMF β) :
    M.run (c >>= fun a => coin (k a)) = (M.run c).bind k := by
  simp only [run_def, run_bind, run_coin, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def]
  congr 1; funext s; congr 1; funext o; exact PMF.map_id _

theorem Pointwise.lift (h : M.Pointwise ok) {Φ : α → β → Prop} {ε} {c : M.Prog α} {c' : M.Prog β}
    (hp : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Lift Φ ε ((M.at H e t).run c) ((M.at H e t).run c')) : Lift Φ ε (M.run c) (M.run c') := by
  intro f g hf hfg
  have := h.pr_le (c := c >>= fun a => coin (flip (f a))) (c' := c' >>= fun a => coin (flip (g a)))
    (E := (· = true)) (E' := (· = true)) (ε := ε) fun H o τ e t => by
      rw [show (M.at H e t).run (c >>= fun a => coin (flip (f a))) = _ from
          run_bind_coin (M := M.at H e t) c _,
        show (M.at H e t).run (c' >>= fun a => coin (flip (g a))) = _ from
          run_bind_coin (M := M.at H e t) c' _, pr_flip, pr_flip]
      exact hp H o τ e t _ _ (fun _ => min_le_right ..) fun a b x => min_le_min_right _ (hfg a b x)
  rw [run_bind_coin, run_bind_coin, pr_flip, pr_flip,
    ex_congr _ (g := f) fun a _ => min_eq_left (hf a)] at this
  exact this.trans (add_le_add (ex_mono _ fun _ _ => min_le_left ..) le_rfl)

/-- In the random-oracle model. -/
theorem rom_lift [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {Φ : α → β → Prop} {ε}
    {c : (rom Q R).Prog α} {c' : (rom Q R).Prog β}
    (hp : ∀ H, Lift Φ ε ((plain c).eval H) ((plain c').eval H)) :
    Lift Φ ε ((rom Q R).run c) ((rom Q R).run c') :=
  Pointwise.rom.lift fun H _ τ e t => by rw [rom_at_run, rom_at_run]; exact hp H

theorem plain_hon [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (c : Comp Q R α) :
    plain (hon c : (rom Q R).Prog α) = c := by
  exact (subst_subst ..).trans (subst_ask_id c)

end Final.Model
end Sylvanite
