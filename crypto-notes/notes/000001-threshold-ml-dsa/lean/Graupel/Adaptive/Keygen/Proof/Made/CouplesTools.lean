import Graupel.Adaptive.Keygen.Proof.Made.Plan
import Graupel.Keygen.Links.Proof.Both
import Graupel.Keygen.Links.Proof.Planted
/-! # Keys from the KEM: tools for the coupling -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made.Coupling
open Classical Finset Function Common
open Graupel.Keygen.Links (Hosting)
open scoped ENNReal
section
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Two hosts that answer alike until the second is in a bad state, which it keeps. -/
theorem run_until {h : Hosting R σ} {h' : Hosting R τ} {Inv : σ → τ → Prop} {Bad : τ → Prop}
    (step : ∀ x s t, Inv s t → Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) (p : Prog Q R α) {s t} (e : Inv s t) :
    Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure (.inr ⟨rfl, e⟩)
  | draw l k ih =>
    simpa [lawWith] using (Coupled.refl l).bind (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t)
      fun b b' q => by subst q; exact ih b e
  | ask x k ih =>
    simpa [lawWith] using (step x s t e).bind (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' q => by
      rcases q with q | ⟨q, i⟩
      · exact .of_forall _ fun b hb _ => .inl (lawWith_inv stays _ q b hb)
      · rw [← q]; exact ih r.1 i
theorem both_left (g : Hosting R σ) (g' : Hosting R' τ) (p : Prog Q R α) (s : σ) (t : τ) :
    lawWith (Keygen.Links.both g g') (p.via fun z => call (R := Two R R') (.inl z)) (s, t) = (lawWith g p s).map fun r => (r.1, r.2, t) := by
  rw [lawWith_via]
  exact (lawWith_abs (h := g) (fun s => (s, t)) (fun x s => (lawWith_call (h := Keygen.Links.both g g') (.inl x) (s, t)).symm) p s).symm
theorem couple_bind {γ δ : Type} {Rel : α → β → Prop} {Rel' : γ → δ → Prop} {p : PMF α} {p' : PMF β} {f : α → PMF γ} {f' : β → PMF δ}
    (c : Coupled Rel 1 0 p p') (c' : ∀ a b, Rel a b → Coupled Rel' 1 0 (f a) (f' b)) : Coupled Rel' 1 0 (p.bind f) (p'.bind f') := by
  simpa using c.bind c'
/-- A family of programs as a fold. -/
theorem fold_succ {n : ℕ} (f : Fin (n + 1) → Prog Q R α) (l : List (Fin n)) (a : α) (g : Fin n → α) :
    (l.map Fin.succ).foldlM (fun g p => (update g p ·) <$> f p) (Fin.cons a g : Fin (n + 1) → α) =
      Fin.cons a <$> l.foldlM (fun g p => (update g p ·) <$> f p.succ) g := by
  induction l generalizing g with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, List.foldlM_cons, bind_map_left, _root_.map_bind, ← Fin.cons_update, ih]
theorem each_fold : ∀ {n : ℕ} (f : Fin n → Prog Q R α) (g : Fin n → α),
    each n f = (List.finRange n).foldlM (fun g p => (update g p ·) <$> f p) g
  | 0, _, g => congrArg pure (Subsingleton.elim ..)
  | n + 1, f, g => by
    rw [List.finRange_succ, List.foldlM_cons, bind_map_left, each]
    refine bind_congr fun a => ?_
    rw [← Fin.cons_self_tail g, Fin.update_cons_zero, fold_succ, ← each_fold, bind_pure_comp]
theorem serve_still {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {u : σ} : ∀ {n : ℕ} {f : Fin n → Prog Q R α} {g : Fin n → Prog Q' R' α},
    (∀ i, (f i).serve h u = (·, u) <$> g i) → (each n f).serve h u = (·, u) <$> each n g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, e => by
    simp only [each, serve_seq, e, bind_map_left, serve_still fun i => e (Fin.succ i), serve_pure, _root_.map_bind, map_pure]
theorem via_family {g : (x : Q) → Prog Q' R' (R x)} : ∀ {n : ℕ} (f : Fin n → Prog Q R α), (each n f).via g = each n fun i => (f i).via g
  | 0, _ => rfl
  | _ + 1, _ => by simp only [each, via_bind, via_family]; rfl
theorem foldl_update {ι κ : Type} {_ : DecidableEq ι} (T t : ι → β) (cell : κ → ι) (val : κ → β) (l : List κ) (e : ∀ o ∈ l, val o = T (cell o)) (z : ι) :
    l.foldl (fun t o => update t (cell o) (val o)) t z = if ∃ o ∈ l, cell o = z then T z else t z := by
  induction l generalizing t with
  | nil => simp
  | cons o l ih =>
    rw [List.foldl_cons, ih _ fun o m => e o (List.mem_cons_of_mem _ m)]
    by_cases m : ∃ o ∈ l, cell o = z
    · obtain ⟨y, a, b⟩ := m
      rw [if_pos ⟨y, a, b⟩, if_pos ⟨y, List.mem_cons_of_mem _ a, b⟩]
    · rw [if_neg m]
      by_cases q : cell o = z
      · rw [if_pos ⟨o, List.mem_cons_self, q⟩, ← q, update_self, e o List.mem_cons_self]
      · rw [update_of_ne (Ne.symm q), if_neg]
        rintro ⟨y, a, b⟩
        rcases List.mem_cons.1 a with rfl | a
        exacts [q b, m ⟨y, a, b⟩]
end
/-- The keys with number 0 from K, and all others from v. -/
def merged {m : ℕ} (K : RoundsKeyed.Keys m) (v : (Party × Party) × Fin (m + 1) → Key) : RoundsKeyed.Keys m :=
  (fun p b => if b = 0 then K.1 p b else v (p, b), K.2)
theorem mean_swap {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (f : A × B → A × B) (inv : Involutive f) (φ : A → ℝ≥0∞) :
    (mean (unif A) fun a => mean (unif B) fun b => φ (f (a, b)).1) = mean (unif A) φ :=
  (mean_unif_prod fun y => φ (inv.toPerm f y).1).symm.trans ((mean_unif_equiv inv.toPerm fun y => φ y.1).trans
    ((mean_unif_prod ..).trans (mean_congr _ fun _ _ => by dsimp only; exact mean_const ..)))
theorem mean_merged {m : ℕ} (φ : RoundsKeyed.Keys m → ℝ≥0∞) :
    (mean (unif _) fun K => mean (unif ((Party × Party) × Fin (m + 1) → Key)) fun v => φ (merged K v)) = mean (unif _) φ :=
  mean_swap (fun y => (merged y.1 y.2, fun c => if c.2 = 0 then y.2 c else y.1.1 c.1 c.2)) (fun y => by
    refine Prod.ext (Prod.ext (funext₂ fun p b => ?_) rfl) (funext fun c => ?_) <;> simp only [merged] <;> split_ifs <;> rfl) φ
end Graupel.Adaptive.Keygen.Made.Coupling
