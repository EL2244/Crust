import MoulinTables.Proof.Engine.Digest.Plan

/-! # The general step under any host, and tools for both forms -/
noncomputable section
namespace MoulinTables.Digest
open Function Classical Common Common.Prog Layer
open MoulinTables.Run.Local (leaves_bind leaves_seq bind_leaves)
open MoulinCores.Run.Swap (lift aside_serve)
open scoped ENNReal
variable {Q Q' Z Z' C α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {A : C → Type}

theorem via_digests {Tag D : Type} (h : Tag → List D → Prog Q R D) (g : (x : Q) → Prog Q' R' (R x)) (f : Forest Tag) :
    (f.digests h).via g = f.digests fun t ds => (h t ds).via g := by
  induction f with
  | nil => rfl
  | cons t b r ib ir => simp only [Forest.digests, via_bind, via_map, ib, ir]
/-- A program on oracles in one order, with the answers of a host drawn, is a program with private oracles in another order under this host. -/
theorem regroup (W : Env Q R) (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (e : Z' → Z) (inj : Injective e) (k : ∀ z, V (e z) → V' z)
    (law : ∀ z, ν' z = (ν (e z)).map (k z)) (H : (c : C) → W.σ → Prog Z' V' (A c × W.σ)) (r : (c : C) → Prog (Q ⊕ Z) (Two R V) (A c))
    (pt : ∀ c s, ((H c s).via fun z => k z <$> call (e z)) = (r c).serve (drawing W.answer) s) (y : Prog C A α) :
    (W.start.bind fun s => lazy ν' (Prod.fst <$> y.serve H s) fun _ => none) = W.law (aside ν (y.via r)) := by
  rw [law_aside]
  refine congrArg _ (funext fun s => ?_)
  rw [← lazy_rename ν ν' e inj k law, via_map, via_serve, serve_via]
  simp only [pt]
theorem law_two (W : Env Q R) (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (y : Prog ((Q ⊕ Z) ⊕ Z') (Two (Two R V) V') α) :
    W.law (aside ν (aside ν' y)) = W.start.bind fun s => lazy (both ν ν') (Prod.fst <$> y.serve (lift (drawing W.answer)) s) fun _ => none := by
  simp only [law_aside, aside_serve, map_aside, lazy_aside]
theorem law_four {Z₃ Z₄ : Type} {V₃ : Z₃ → Type} {V₄ : Z₄ → Type} (W : Env Q R) (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (ν₃ : (z : Z₃) → PMF (V₃ z))
    (ν₄ : (z : Z₄) → PMF (V₄ z)) (y : Prog ((((Q ⊕ Z) ⊕ Z') ⊕ Z₃) ⊕ Z₄) (Two (Two (Two (Two R V) V') V₃) V₄) α) :
    W.law (aside ν (aside ν' (aside ν₃ (aside ν₄ y)))) = W.start.bind fun s =>
      lazy (both (both (both ν ν') ν₃) ν₄) (Prod.fst <$> y.serve (lift (lift (lift (drawing W.answer)))) s) fun _ => none := by
  simp only [law_aside, aside_serve, map_aside, lazy_aside]
/-- A host may be read through a map of states, where the two hosts agree in distribution. -/
theorem same_through {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (φ : σ → τ)
    (e : ∀ x s, (h' x (φ s)).Same ((fun r => (r.1, φ r.2)) <$> h x s)) (p : Prog Q R α) (s : σ) :
    (p.serve h' (φ s)).Same ((fun r => (r.1, φ r.2)) <$> p.serve h s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => exact .refl _
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind]; exact .right _ fun b => ih b s
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind]
    exact ((e x s).left _).trans (by rw [bind_map_left]; exact .right _ fun r => ih _ _)
theorem spent_leaves {w : Q → ℕ} {P : α → Prop} {x : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hx : x.Spent w a) (l : Leaves P x)
    (hf : ∀ r, P r → (f r).Spent w b) : (x >>= f).Spent w (a + b) := by
  induction x generalizing a with
  | ret r => exact Opened.Spend.mono (hf r l) (Nat.le_add_left ..)
  | draw q k ih => exact fun c => ih c (hx c) (l c)
  | ask z k ih => exact ⟨hx.1.trans (Nat.le_add_right ..), fun r => Opened.Spend.mono (ih r (hx.2 r) (l r)) (by have := hx.1; omega)⟩
/-- The cost of a served run, under an invariant of the host. -/
theorem spent_inv {w : Q → ℕ} {w' : Q' → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (Inv : σ → Prop)
    (hh : ∀ x s, Inv s → (h x s).Spent w' (w x) ∧ Leaves (fun r => Inv r.2) (h x s)) {p : Prog Q R α} {m : ℕ} (hp : p.Spent w m) {s : σ} (i : Inv s) :
    (p.serve h s).Spent w' m := by
  induction p generalizing m s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (hp b) i
  | ask x f ih => exact Opened.Spend.mono (spent_leaves (hh x s i).1 (hh x s i).2 fun r e => ih r.1 (hp.2 r.1) e) (by have := hp.1; omega)

namespace Scheme
variable (B : Scheme)
/-- The two hosts beside a family of calls that pass. -/
def realUp : (c : Q ⊕ B.Call) → Prog (Q ⊕ (B.A ⊕ B.Raw)) (Two R B.Below) (Two R B.Ans c)
  | .inl c => call (R := Two R B.Below) (.inl c)
  | .inr c => (B.real c).via fun z => call (R := Two R B.Below) (.inr z)
@[inherit_doc realUp] def idealUp : (c : Q ⊕ B.Call) → Forest.Seen B.Tag B.D → Prog (Q ⊕ (B.A ⊕ B.Raw)) (Two R B.Below) (Two R B.Ans c × Forest.Seen B.Tag B.D)
  | .inl c, k => (·, k) <$> call (R := Two R B.Below) (.inl c)
  | .inr c, k => (B.ideal c k).via fun z => call (R := Two R B.Below) (.inr z)
end Scheme
theorem still_right (h : (x : Q) → σ → PMF (R x × σ)) (x : Prog Z V α) (s : σ) :
    (x.via fun z => call (R := Two R V) (.inr z)).serve (drawing h) s = (·, s) <$> x := by
  rw [serve_via]; simp only [serve_call, drawing]; rw [serve_still call, via_self]
theorem hosted (hashed : Hashed) (B : Scheme) (ok : B.Ok) (W : Env Q R) (P : Prog (Q ⊕ B.Call) (Two R B.Ans) Prop) (n : ℕ)
    (s : P.Spent (Sum.elim (fun _ => 0) fun c => (B.stray c).toNat) 0) (w : P.Spent (Sum.elim (fun _ => 0) B.weight) n) :
    W.law (aside B.laws (P.via B.realUp)) True ≤
      W.law (aside B.laws (Prod.fst <$> P.serve B.idealUp fun _ => none)) True + .ofReal ((n : ℝ) ^ 2 / Fintype.card B.D) := by
  have cost {u : B.Call → ℕ} {m} (h : P.Spent (Sum.elim (fun _ => 0) u) m) (t : W.σ) : (Prod.fst <$> P.serve (drawing W.answer) t).Spent u m :=
    Opened.Spend.map (Opened.Spend.serve (by
      rintro (c | c) t
      exacts [Opened.Spend.sample _ _, Opened.Spend.map (Opened.Spend.call le_rfl)]) h t)
  rw [law_aside, law_aside, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind, ← mean_add_const]
  refine mean_mono _ fun t _ => ?_
  rw [mean_ind_true, mean_ind_true]
  have := hashed B ok _ n (Opened.Spend.calls (cost s t)) (cost w t)
  convert this using 3
  · rw [via_map, via_serve, serve_via]
    refine congrArg _ (congrArg (P.serve · t) (funext fun c => funext fun t => ?_))
    rcases c with c | c
    · simp only [Scheme.realUp, serve_call, drawing, via_sample]
    · simp only [Scheme.realUp, still_right, drawing, via_map, via_call]
  · simp only [serve_map, serve_serve_pair, Functor.map_map]
    have := serve_abs (h := fun (x : Q ⊕ B.Call) (u : W.σ × Forest.Seen B.Tag B.D) => (fun r => (r.1.1, r.1.2, r.2)) <$> (drawing W.answer x u.1).serve B.ideal u.2)
      (h' := fun x (u : Forest.Seen B.Tag B.D × W.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (B.idealUp x u.1).serve (drawing W.answer) u.2) Prod.swap (by
        rintro (c | c) ⟨t, k⟩
        · simp only [Scheme.idealUp, drawing, serve_map, serve_call, serve_sample, Functor.map_map, Prod.swap]
        · simp only [Scheme.idealUp, still_right, drawing, serve_map, serve_call, Functor.map_map, Prod.swap]) P (t, fun _ => none)
    rw [show ((fun _ => none, t) : Forest.Seen B.Tag B.D × W.σ) = Prod.swap (t, fun _ => none) from rfl, ← this, Functor.map_map]

end MoulinTables.Digest
