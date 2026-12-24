import Sylvanite.Proof.Math.Oracle.Split
import Sylvanite.Spec.Lemmas.Math.Oracle.EagerMore
import Sylvanite.Spec.Lemmas.Eqns.Math.Oracle.Eager
/-! The order of queries to the lazy oracle does not matter, and on a finite domain it is a
function drawn in advance. -/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp Privacy
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq Q] {α β γ τ : Type}
  (D : ∀ q, PMF (R q))

theorem out_bind (c : Comp Q R α) (f : α → Comp Q R β) (L : Log Q R) :
    out D (c >>= f) L = (c.run (ro D) L).bind fun o => out D (f o.1) o.2 := by
  simp [out, PMF.map_bind]

/-- A program whose result is dropped changes nothing. -/
theorem out_run (c' : Comp Q R β) (c : Comp Q R α) (L : Log Q R) :
    ((c'.run (ro D) L).bind fun o => out D c o.2) = out D c L := by
  induction c' generalizing L with
  | pure a => simp
  | query q k ih => simp only [run_query, PMF.bind_bind, ih, out_ro]
  | sample p k ih => simp only [run_sample, PMF.bind_bind, ih, PMF.bind_const]

theorem out_drop (c' : Comp Q R β) (c : Comp Q R α) (L : Log Q R) :
    out D (c' >>= fun _ => c) L = out D c L := by rw [out_bind, out_run]

theorem out_congr (c : Comp Q R α) {f g : α → Comp Q R β} (h : ∀ a L, out D (f a) L = out D (g a) L)
    (L : Log Q R) : out D (c >>= f) L = out D (c >>= g) L := by simp only [out_bind, h]

theorem out_ask_comm (q : Q) (c : Comp Q R α) (k : R q → α → Comp Q R β) (L : Log Q R) :
    out D (ask q >>= fun r => c >>= k r) L = out D (c >>= fun a => ask q >>= fun r => k r a) L := by
  rw [← out_ro D q (c >>= fun a => ask q >>= fun r => k r a), out_bind, run_ask]
  refine bind_congr_support _ fun o ho => ?_
  rw [out_bind, out_bind]
  refine bind_congr_support _ fun o' ho' => ?_
  rw [out_bind, run_ask, ro_of_some D (run_ro_le D _ _ o' ho' _ _ (ro_get D ho)), PMF.pure_bind]

/-- Two independent programs may run in either order. -/
theorem out_comm (c : Comp Q R α) (c' : Comp Q R β) (k : α → β → Comp Q R γ) (L : Log Q R) :
    out D (c >>= fun a => c' >>= k a) L = out D (c' >>= fun b => c >>= fun a => k a b) L := by
  induction c generalizing L with
  | pure a => rfl
  | query q f ih =>
    have := out_ask_comm D q c' (fun r b => f r >>= fun a => k a b) L
    rw [query_bind, out_query]; simp only [ih]
    rw [← out_query D q (fun r => c' >>= fun b => f r >>= fun a => k a b)]
    exact this
  | sample p f ih =>
    rw [sample_bind, out_sample]; simp only [ih, sample_bind, out_bind, out_sample]
    exact PMF.bind_comm _ _ _

variable [Fintype Q]

theorem piPMF_update (q : Q) :
    ((D q).bind fun r => (piPMF D).map fun H => Function.update H q r) = piPMF D := by
  have h : ∀ r, ((piPMF D).map fun H => Function.update H q r) =
      piPMF (Function.update D q (PMF.pure r)) := fun r => by
    have := piPMF_map D (Function.update (fun j => (id : R j → R j)) q fun _ => r)
    convert this using 2
    · funext H i; by_cases e : i = q
      · subst e; simp
      · simp [e]
    · funext i; by_cases e : i = q
      · subst e; simp only [Function.update_self]; exact (PMF.map_const _ _).symm
      · simp [e, PMF.map_id]
  ext G
  simp only [h, PMF.bind_apply, piPMF_apply]
  have h2 : ∀ r, ∏ i, Function.update D q (PMF.pure r) i (G i) =
      PMF.pure r (G q) * ∏ i ∈ Finset.univ.erase q, D i (G i) := fun r => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [h2, ← mul_assoc, ENNReal.tsum_mul_right]
  rw [← PMF.bind_apply, PMF.bind_pure, Finset.mul_prod_erase _ (fun i => D i (G i)) (Finset.mem_univ q)]

/-- The law of the whole function given the table. -/
noncomputable def complete (L : Log Q R) : PMF (∀ q, R q) := (piPMF D).map L.overlay

@[simp] theorem complete_nil : complete D [] = piPMF D := PMF.map_id _

theorem ro_complete (q : Q) (L : Log Q R) :
    ((ro D q L).bind fun o => (complete D o.2).map fun H => (o.1, H)) =
      (complete D L).map fun H => (H q, H) := by
  cases e : L.get q with
  | some r =>
    rw [ro_of_some D e, PMF.pure_bind, complete, PMF.map_comp, PMF.map_comp]
    congr 1; funext H; simp [Log.overlay, e]
  | none =>
    rw [ro_of_none D e, PMF.bind_map]
    conv_rhs => rw [complete, ← piPMF_update D q]
    simp only [complete, PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1; funext r; congr 1; funext H
    simp [Log.overlay_cons e, Log.overlay, e]

/-- **Lazy is eager**, jointly with the completed table. -/
theorem run_ro_complete (c : Comp Q R α) (L : Log Q R) :
    ((c.run (ro D) L).bind fun o => (complete D o.2).map fun H => (o.1, H)) =
      (complete D L).bind fun H => (c.eval H).map fun a => (a, H) := by
  rw [run_kernel (h' := fun q H => PMF.pure (H q, H)) (complete D) (fun _ => True) (by simp)
    (fun q L _ => ro_complete D q L) c L trivial]
  congr 1; funext H
  rw [← eval_eq_run]
  exact run_congr (· = H) (by rintro q _ rfl o ho; simp at ho; rw [ho]) (by rintro q _ rfl; rfl)
    c H rfl

theorem out_eq_complete (c : Comp Q R α) (L : Log Q R) :
    out D c L = (complete D L).bind c.eval := by
  have := congrArg (PMF.map Prod.fst) (run_ro_complete D c L)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at this
  rw [out, PMF.map]
  convert this using 2
  · funext o; exact (PMF.map_const _ _).symm
  · funext H; exact (PMF.map_id _).symm

/-- **Lazy is eager.** -/
theorem lazy_eq_eager (c : Comp Q R α) :
    (c.run (ro D) []).map Prod.fst = (piPMF D).bind c.eval := by
  rw [← complete_nil]; exact out_eq_complete D c []

theorem lazy_eq_eager_unif [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (c : Comp Q R α) :
    (c.run (ro (unif R)) []).map Prod.fst = (uniformOfFintype (∀ q, R q)).bind c.eval := by
  rw [lazy_eq_eager, piPMF_uniform]

/-- A fixed function on the left, an oracle on the right. -/
noncomputable def fixL (H : ∀ q, R q) (h' : ∀ q, τ → PMF (R' q × τ)) :
    ∀ q : Q ⊕ Q', τ → PMF (SumR R R' q × τ)
  | .inl q, t => PMF.pure (H q, t)
  | .inr q, t => h' q t
/-- An oracle on the left, a fixed function on the right. -/
noncomputable def fixR (h' : ∀ q, τ → PMF (R' q × τ)) (H : ∀ q, R q) :
    ∀ q : Q' ⊕ Q, τ → PMF (SumR R' R q × τ)
  | .inl q, t => h' q t
  | .inr q, t => PMF.pure (H q, t)

/-- Lazy is eager for a finite left summand. -/
theorem lazy_eq_eager_left (h' : ∀ q, τ → PMF (R' q × τ)) (c : Comp (Q ⊕ Q') (SumR R R') α)
    (L : Log Q R) (t : τ) :
    (c.run (prodH (ro D) h') (L, t)).map (fun o => (o.1, o.2.2)) =
      (complete D L).bind fun H => c.run (fixL H h') t := by
  have := out_eq_complete D (c.sim (keepL h') t) L
  rw [out, run_keepL, PMF.map_comp] at this
  refine this.trans ?_
  congr 1; funext H; rw [eval_sim]; congr 1; funext q t
  rcases q with q | q <;> simp [keepL, fixL, PMF.pure_map]

/-- Lazy is eager for a finite right summand. -/
theorem lazy_eq_eager_right (h' : ∀ q, τ → PMF (R' q × τ)) (c : Comp (Q' ⊕ Q) (SumR R' R) α)
    (t : τ) (L : Log Q R) :
    (c.run (prodH h' (ro D)) (t, L)).map (fun o => (o.1, o.2.1)) =
      (complete D L).bind fun H => c.run (fixR h' H) t := by
  have := out_eq_complete D (c.sim (keepR h') t) L
  rw [out, run_keepR, PMF.map_comp] at this
  refine this.trans ?_
  congr 1; funext H; rw [eval_sim]; congr 1; funext q t
  rcases q with q | q <;> simp [keepR, fixR, PMF.pure_map]

end Sylvanite
