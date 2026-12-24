import GyreHelped.Links.Proof.Tables.General
import Common.Channels.Proof.PadsLaw
import GyreHelped.Statement.Layer
/-! # Private oracles as parts of one table, and the law of zero-shares -/
noncomputable section
namespace GyreHelped.Links
open Classical Function Common Common.Channels Finset
open scoped ENNReal
variable {Q Q' Z σ τ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- The host `k` for the first family of calls, with the second family passed on. -/
def liftHost (k : (x : Q) → τ → Prog Q' R' (R x × τ)) : (x : Q ⊕ Z) → τ → Prog (Q' ⊕ Z) (Two R' V) (Two R V x × τ)
  | .inl x, t => (k x t).via fun a => call (R := Two R' V) (.inl a)
  | .inr a, t => (·, t) <$> call (R := Two R' V) (.inr a)
theorem up_keeps (ν : (z : Z) → PMF (V z)) (c : Prog Q R α) (T) :
    (c.via fun a => call (R := Two R V) (.inl a)).serve (keeps ν) T = (·, T) <$> c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem keeps_serve (ν : (z : Z) → PMF (V z)) (k : (x : Q) → τ → Prog Q' R' (R x × τ)) (c : Prog (Q ⊕ Z) (Two R V) α) (T t) :
    (c.serve (keeps ν) T).serve k t = (fun y => ((y.1.1, y.2), y.1.2)) <$> (c.serve (liftHost k) t).serve (keeps ν) T := by
  induction c using Prog.induction_do generalizing T t with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc x f ih =>
    rcases x with x | a
    · simp only [serve_seq, serve_call, keeps, liftHost, up_keeps, bind_map_left, map_bind, ih]
    · simp only [serve_seq, serve_call, keeps, liftHost, bind_map_left, map_bind]
      cases T a <;> simp only [serve_pure, serve_map, serve_sample, pure_bind, bind_map_left, ih]
/-- A host below a program with private oracles moves inside them. -/
theorem aside_serve (ν : (z : Z) → PMF (V z)) (k : (x : Q) → τ → Prog Q' R' (R x × τ)) (c : Prog (Q ⊕ Z) (Two R V) α) (t) :
    (aside ν c).serve k t = aside ν (c.serve (liftHost k) t) := by
  simp only [aside, serve_map, keeps_serve, Functor.map_map]
theorem aside_sample (ν : (z : Z) → PMF (V z)) (l : PMF β) (f : β → Prog (Q ⊕ Z) (Two R V) α) :
    aside ν (sample l >>= f) = sample l >>= fun b => aside ν (f b) := rfl

/-- The laws of two families side by side. -/
def sideLaw (ν₁ : (x : Q) → PMF (R x)) (ν₂ : (z : Z) → PMF (V z)) : (x : Q ⊕ Z) → PMF (Two R V x)
  | .inl x => ν₁ x | .inr z => ν₂ z
theorem lazy_keeps (ν₁ : (x : Q) → PMF (R x)) (ν₂ : (z : Z) → PMF (V z)) (c : Prog (Q ⊕ Z) (Two R V) α) (T : Tab (Two R V)) :
    lazy ν₁ (Prod.fst <$> c.serve (keeps ν₂) fun z => T (.inr z)) (fun x => T (.inl x)) = lazy (sideLaw ν₁ ν₂) c T := by
  induction c generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with x | z
    · have e (T₂) : Prod.fst <$> (Prog.ask (.inl x) k).serve (keeps ν₂) T₂ = .ask x fun r => Prod.fst <$> (k r).serve (keeps ν₂) T₂ := rfl
      rw [e]
      cases h : T (.inl x) with
      | some v => rw [lazy_ask_some (T := fun x => T (.inl x)) h, lazy_ask_some h, ih]
      | none =>
        rw [lazy_ask_none (T := fun x => T (.inl x)) h, lazy_ask_none h]
        refine congrArg _ (funext fun v => ?_)
        rw [← ih]
        congr 1
        · congr 2; funext z; exact (upd_ne (by simp) _ _).symm
        · funext y; by_cases e : y = x
          · subst e; rw [upd_self, upd_self]
          · rw [upd_ne e, upd_ne (by simpa using e)]
    · cases h : T (.inr z) with
      | some v =>
        have e : Prod.fst <$> (Prog.ask (.inr z) k).serve (keeps ν₂) (fun z => T (.inr z)) =
            Prod.fst <$> (k v).serve (keeps ν₂) fun z => T (.inr z) := by
          show Prod.fst <$> (keeps ν₂ (.inr z) fun z => T (.inr z)).bind _ = _
          simp only [keeps, h]; rfl
        rw [e, lazy_ask_some h, ih]
      | none =>
        have e : Prod.fst <$> (Prog.ask (.inr z) k).serve (keeps ν₂) (fun z => T (.inr z)) = .draw (ν₂ z) fun v =>
            Prod.fst <$> (k v).serve (keeps ν₂) (update (fun z => T (.inr z)) z (some v)) := by
          show Prod.fst <$> (keeps ν₂ (.inr z) fun z => T (.inr z)).bind _ = _
          simp only [keeps, h]; rfl
        rw [e, lazy_ask_none h]
        refine congrArg (ν₂ z).bind (funext fun v => ?_)
        rw [← ih]
        congr 1
        · refine congrArg (fun T₂ => Prod.fst <$> (k v).serve (keeps ν₂) T₂) (funext fun y => ?_)
          by_cases e : y = z
          · subst e; rw [upd_self, upd_self]
          · rw [upd_ne e, upd_ne (by simpa using e)]
        · funext y; exact (upd_ne (by simp) _ _).symm
/-- Private oracles above random oracles are random oracles side by side. -/
theorem lazy_aside (ν₁ : (x : Q) → PMF (R x)) (ν₂ : (z : Z) → PMF (V z)) (c : Prog (Q ⊕ Z) (Two R V) α) :
    lazy ν₁ (aside ν₂ c) (fun _ => none) = lazy (sideLaw ν₁ ν₂) c fun _ => none := lazy_keeps ν₁ ν₂ c fun _ => none
/-- With no calls, any table gives the law. -/
theorem closed_law (ν : (x : Empty) → PMF Unit) (c : Prog Empty (fun _ => Unit) α) :
    Env.closed.law c = lazy ν c fun _ => none := by
  rw [Env.closed, Env.law_fixed]
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact x.elim

/-! ## Zero-shares -/
section Fill
variable {N : ℕ} {Γ : Type} [AddCommGroup Γ] [Fintype Γ]
/-- Uniform on a finite set and zero elsewhere, from a uniform function. -/
theorem mean_unifOn {K : Type} [Fintype K] [DecidableEq K] [Fintype (K → Γ)] (H : Finset K) (F : (K → Γ) → ℝ≥0∞) :
    mean (Pads.unifOn H) F = mean (unif (K → Γ)) fun y => F fun k => if k ∈ H then y k else 0 := by
  let φ : (K → Γ) →+ (H → Γ) := .mk' (fun y k => y k) fun _ _ => rfl
  have onto : Surjective φ := fun u => ⟨Pads.ext H u, funext fun k => by simp [φ, Pads.ext]⟩
  rw [Pads.unifOn, mean_map, ← Pads.mean_unif_onto φ onto]
  refine congrArg _ (funext fun y => congrArg F (funext fun k => ?_))
  by_cases h : k ∈ H <;> simp [Pads.ext, φ, h]
/-- The zero-shares of a uniform block have the law of the ideal pads. -/
theorem zs_fill (S : Finset (Fin N)) [Fintype (Fin N × Fin N → Γ)] :
    (unif (Fin N × Fin N → Γ)).map (fun y j => if j ∈ S then Pads.zs S y j else 0) = Layer.fill S 0 := by
  refine ext_mean fun F => ?_
  rw [mean_map, Layer.fill, mean_map]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  let j := S.min' hS
  have hj : j ∈ S := S.min'_mem hS
  have hm : S.min = (j : WithTop (Fin N)) := (S.coe_min' hS).symm
  let G (u : Fin N → Γ) : ℝ≥0∞ := F fun k => if k ∈ S then u k else 0
  have a := Pads.mean_zs (M := Γ) hj G
  rw [mean_unifOn, mean_unifOn] at a
  refine Eq.trans (congrArg _ (funext fun y => congrArg F (funext fun k => ?_))) (a.trans ?_)
  · split
    · next hk =>
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_of_mem_erase hi
      have : (min k i, max k i) ∈ S ×ˢ S := by
        rcases le_total k i with h | h <;> simp [h, hk, hi]
      simp only [this, if_true]
    · rfl
  · refine congrArg _ (funext fun u => congrArg F (funext fun k => ?_))
    split
    · next hk =>
      by_cases e : k = j
      · subst e
        rw [Pads.close, update_self, if_pos hm, ← add_sum_erase _ _ hk, sum_congr rfl fun i hi => if_pos (mem_of_mem_erase hi)]
        abel
      · rw [Pads.close, update_of_ne e, if_pos hk, if_neg (by rw [hm]; exact fun h => e (WithTop.coe_injective h).symm), add_zero]
    · rfl
end Fill
end GyreHelped.Links
