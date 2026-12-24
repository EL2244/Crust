import MoulinTables.Proof.Engine.Digest.Plan
import Common.Tools.Same

/-! # The step from digests to labels beside any host of other calls -/
noncomputable section
namespace MoulinTables.Digest
open Function Classical Common Common.Prog Forest Layer
open MoulinCores.Run.Swap (lift aside_serve swap)
open scoped ENNReal
variable {Q Q' Z Z' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

namespace Scheme
variable (B : Scheme)
/-- The two hosts, where the calls `Q` pass. -/
def realTop : (c : Q ⊕ B.Call) → Prog (Q ⊕ B.A ⊕ B.Raw) (Two R B.Below) (Two R B.Ans c)
  | .inl c => call (R := Two R B.Below) (.inl c)
  | .inr c => (B.real c).via fun z => call (R := Two R B.Below) (.inr z)
@[inherit_doc realTop] def idealTop : (c : Q ⊕ B.Call) → Seen B.Tag B.D → Prog (Q ⊕ B.A ⊕ B.Raw) (Two R B.Below) (Two R B.Ans c × Seen B.Tag B.D)
  | .inl c, k => (·, k) <$> call (R := Two R B.Below) (.inl c)
  | .inr c, k => (B.ideal c k).via fun z => call (R := Two R B.Below) (.inr z)
end Scheme
namespace Top
theorem passes (h : (x : Q) → σ → PMF (R x × σ)) (y : Prog Z V α) (s : σ) :
    (y.via fun z => call (R := Two R V) (.inr z)).serve (drawing h) s = (·, s) <$> y := by
  rw [serve_via]; simp only [serve_call, drawing]; rw [serve_still call, via_self]
theorem hosted (h : Hashed) (B : Scheme) (ok : B.Ok) (W : Env Q R) (x : Prog (Q ⊕ B.Call) (Two R B.Ans) Prop) (n : ℕ)
    (a : x.Calls (Sum.elim (fun _ => false) B.stray) 0) (b : x.Spent (Sum.elim (fun _ => 0) B.weight) n) :
    W.law (aside B.laws (x.via B.realTop)) True ≤
      W.law (aside B.laws (Prod.fst <$> x.serve B.idealTop fun _ => none)) True + .ofReal ((n : ℝ) ^ 2 / Fintype.card B.D) := by
  rw [law_aside, law_aside, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind, ← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  rw [mean_ind_true, mean_ind_true]
  have e₁ : Prod.fst <$> (x.via B.realTop).serve (drawing W.answer) s = (Prod.fst <$> x.serve (drawing W.answer) s).via B.real := by
    rw [serve_via, via_map, via_serve]
    congr 2; funext c t
    rcases c with c | c
    · simp only [Scheme.realTop, serve_call, drawing, via_sample]
    · simp only [Scheme.realTop, passes, drawing, via_map, via_call]
  have e₂ : Prod.fst <$> (Prod.fst <$> x.serve B.idealTop fun _ => none).serve (drawing W.answer) s =
      Prod.fst <$> (Prod.fst <$> x.serve (drawing W.answer) s).serve B.ideal fun _ => none := by
    rw [serve_map, serve_map, swap (t := drawing W.answer) (k' := B.ideal), Functor.map_map, Functor.map_map, Functor.map_map]
    rintro (c | c) k t
    · simp only [Scheme.idealTop, drawing, serve_map, serve_call, serve_sample, Functor.map_map]
    · simp only [Scheme.idealTop, passes, drawing, serve_map, serve_call, Functor.map_map]
  rw [e₁, e₂]
  refine h B ok _ n (Calls.map ?_) (Opened.Spend.map (Opened.Spend.serve ?_ b s))
  · refine (Calls.serve (k := 1) ?_ a s).mono (by simp)
    rintro (c | c) t
    exacts [Calls.sample _ _, ((Calls.call c).mono (by simp)).map]
  · rintro (c | c) t
    exacts [Opened.Spend.sample _ _, Opened.Spend.map (Opened.Spend.call le_rfl)]

/-- Private oracles join the family below. -/
theorem lazy_inner (μ : (z : Q') → PMF (R' z)) (ν : (z : Z) → PMF (V z)) (b : (c : Q) → σ → Prog Q' R' (R c × σ)) (x : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    lazy μ (Prod.fst <$> (aside ν x).serve b s) (fun _ => none) = lazy (both μ ν) (Prod.fst <$> x.serve (lift b) s) fun _ => none := by
  rw [aside_serve, map_aside, lazy_aside]
/-- A host may be read through a map of states, up to the form of draws. -/
theorem same_through {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (φ : σ → τ) (Inv : σ → Prop)
    (e : ∀ x s, Inv s → (h' x (φ s)).Same ((fun r => (r.1, φ r.2)) <$> h x s)) (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s))
    (p : Prog Q R α) (s : σ) (hs : Inv s) : (p.serve h' (φ s)).Same ((fun r => (r.1, φ r.2)) <$> p.serve h s) := by
  intro υ g u
  induction p using Prog.induction_do generalizing s u with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, lawWith_sample_seq, ih _ _ hs]
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind, lawWith_seq]
    rw [e x s hs υ g u, lawWith_map, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih _ _ (lawWith_leaves (keep x s hs) u r hr) _
/-- Spending under an invariant. -/
theorem spent_inv {w : Q → ℕ} {w' : Q' → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (Inv : σ → Prop) (hh : ∀ x s, Inv s → (h x s).Spent w' (w x))
    (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) {p : Prog Q R α} {m : ℕ} (hp : p.Spent w m) (s : σ) (hs : Inv s) : (p.serve h s).Spent w' m := by
  have bind {β γ : Type} {J : β → Prop} {x : Prog Q' R' β} {f : β → Prog Q' R' γ} {a b : ℕ} (hx : x.Spent w' a) (l : Leaves J x)
      (hf : ∀ r, J r → (f r).Spent w' b) : (x >>= f).Spent w' (a + b) := by
    induction x generalizing a with
    | ret y => exact Opened.Spend.mono (hf y l) (by omega)
    | draw q k ih => exact fun y => ih y (hx y) (l y)
    | ask z k ih => exact ⟨hx.1.trans (by omega), fun r => Opened.Spend.mono (ih r (hx.2 r) (l r)) (by have := hx.1; omega)⟩
  induction p generalizing m s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (hp b) s hs
  | ask x f ih => exact Opened.Spend.mono (bind (hh x s hs) (keep x s hs) fun r i => ih r.1 (hp.2 r.1) r.2 i) (by have := hp.1; omega)
/-- A call that costs more than the whole stock is not made. -/
theorem calls_of_spent {w : Q → ℕ} {o : Q → Bool} {p : Prog Q R α} {m : ℕ} (hp : p.Spent w m) (h : ∀ x, o x → m < w x) : p.Calls o 0 := by
  induction p generalizing m with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (hp b) h
  | ask x f ih =>
    have e : o x = false := by by_contra c; exact absurd hp.1 (not_le.2 (h x (by simpa using c)))
    exact ⟨by simp [e], fun r => by simpa [e] using ih r (hp.2 r) fun y c => (Nat.sub_le ..).trans_lt (h y c)⟩

end Top
end MoulinTables.Digest
