import Sylvanite.Proof.Math.Quantum.SearchInst
import Sylvanite.Proof.Math.Nizk.Natural
import Sylvanite.Proof.Math.Sample.Small
/-! Programs on partial functions, and transition bounds along maps of views. -/
open ENNReal Function
namespace Sylvanite
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β : Type}

namespace Comp
/-- The result on a partial function. -/
def runO (h : ∀ q, Option (R q)) : Comp Q R α → Option α
  | .pure a => some a
  | .query q k => (h q).bind fun r => runO h (k r)
  | .sample .. => none

variable {h h' : ∀ q, Option (R q)}

@[simp] theorem runO_pure (a : α) : runO h (Pure.pure a) = some a := rfl
@[simp] theorem runO_pure' (a : α) : runO h (.pure a) = some a := rfl
@[simp] theorem runO_ask (q : Q) : runO h (ask q) = h q := Option.bind_fun_some _
@[simp] theorem runO_bind (c : Comp Q R α) (f : α → Comp Q R β) :
    runO h (c >>= f) = (runO h c).bind fun a => runO h (f a) := by
  induction c with
  | pure a => rfl
  | query q k ih => simp only [query_bind, runO, ih, Option.bind_assoc]
  | sample p k ih => rfl
@[simp] theorem runO_map (f : α → β) (c : Comp Q R α) : runO h (f <$> c) = (runO h c).map f := by
  rw [map_def, runO_bind]; cases runO h c <;> rfl
theorem runO_subst {g : ∀ q, Option (R' q)} (k : ∀ q, Comp Q' R' (R q)) (c : Comp Q R α) :
    runO g (c.subst k) = runO (fun q => runO g (k q)) c := by
  induction c with
  | pure a => rfl
  | query q f ih => simp only [subst_query, runO_bind, runO, ih]
  | sample p f ih => rfl

theorem runO_mono (le : ∀ q r, h q = some r → h' q = some r) {c : Comp Q R α} {a}
    (e : runO h c = some a) : runO h' c = some a := by
  induction c with
  | pure a => exact e
  | query q k ih =>
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    exact Option.bind_eq_some_iff.2 ⟨r, le _ _ h1, ih r h2⟩
  | sample p k ih => cases e

theorem evalLog_eq_runO [DecidableEq Q] (L : Log Q R) (c : Comp Q R α) : L.evalLog c = runO L.get c := by
  induction c with
  | pure a => rfl
  | query q k ih => simp only [Log.evalLog, runO, ih]
  | sample p k ih => rfl

theorem Det.runO_eval {c : Comp Q R α} (hc : c.Det) (H : ∀ q, R q) {a} (ha : a ∈ (c.eval H).support) :
    runO (fun q => some (H q)) c = some a := by
  induction hc with
  | pure b => simpa [eq_comm] using ha
  | query q k _ ih => exact ih _ ha

def simO (h : ∀ q, Option (R q)) : Merkle.Sim (Comp Q R) Option :=
  Merkle.Sim.ofHom (fun x => runO h x) (fun _ => rfl) runO_bind
end Comp

namespace Quantum
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q']
  [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)] {s : ℕ} {m m' : ℝ≥0∞}

theorem Cap.and {G G' : Part R → Prop} {rel c} (h : Cap G rel s c m) (h' : Cap G' rel s c m') :
    Cap (fun p => G p ∧ G' p) rel s c (m + m') := fun p h1 h2 =>
  ((Privacy.Pr_mono _ fun u _ e => by tauto).trans (Privacy.Pr_or ..)).trans
    (add_le_add (h p h1 h2) (h' p h1 h2))

/-- A view of `R` read from a view of `R'`. -/
def pull (enc : Q → Q') (f : ∀ x, R' (enc x) → R x) (p : Part R') : Part R :=
  fun x => (p (enc x)).map (f x)

theorem cap_pull {enc : Q → Q'} (inj : Injective enc) {f : ∀ x, R' (enc x) → R x}
    (hf : ∀ x, (unif R' (enc x)).map (f x) = unif R x) {G : Part R → Prop}
    (h : ∀ x, Cap G (fun _ => True) s x m) (c : Q') :
    Cap (fun p => G (pull enc f p)) (fun _ => True) s c m := by
  classical
  rintro p ⟨F, h1, h2⟩ hc
  by_cases e : ∃ x, enc x = c
  · obtain ⟨x, rfl⟩ := e
    have := h x (pull enc f p) ⟨F.preimage enc inj.injOn,
      (Finset.card_le_card_of_injOn enc (fun a ha => by simpa using ha) inj.injOn).trans h1,
      fun q _ hq => by simpa using h2 _ trivial fun e => hq (by simp [pull, e])⟩ (by simp [pull, hc])
    rw [← hf, Pr, PMF.toOuterMeasure_map_apply] at this
    refine (Privacy.Pr_mono _ fun u _ hu => ?_).trans this
    show ¬ (G (update (pull enc f p) x (some (f x u))) ↔ _)
    rwa [show update (pull enc f p) x (some (f x u)) = pull enc f (update p (enc x) (some u)) from
      funext fun y => by
        by_cases e : y = x
        · subst e; simp [pull]
        · simp [pull, update_of_ne e, update_of_ne (inj.ne e)]]
  · refine (pr_eq_zero fun u _ hu => hu ?_).trans_le zero_le
    beta_reduce
    rw [show pull enc f (update p c (some u)) = pull enc f p from funext fun y => by
      simp [pull, update_of_ne (show enc y ≠ c from fun e' => e ⟨y, e'⟩)]]

end Quantum
end Sylvanite
