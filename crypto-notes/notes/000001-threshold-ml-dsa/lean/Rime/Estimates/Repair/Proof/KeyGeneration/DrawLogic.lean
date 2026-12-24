import Common.Hops.Proof.LawVal
import Common.Tools.Prog
import Quantum.Proof.BaseServe
import Rime.Estimates.Repair.Proof.KeyGeneration.Box
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {Z S S' α β : Type} {V : Z → Type}

theorem val_bind (h : (z : Z) → S → PMF (V z × S)) (F : β → S → ℝ≥0∞) (p : Prog Z V α) (f : α → Prog Z V β) (t : S) :
    val h F (p >>= f) t = val h (fun a u => val h F (f a) u) p t := by
  show val h F (p.bind f) t = _
  induction p generalizing t with
  | ret a => rw [val_ret]; rfl
  | draw q k ih => simp only [Prog.bind, val_draw, ih]
  | ask z k ih => simp only [Prog.bind, val_ask, ih]
theorem val_pure (h : (z : Z) → S → PMF (V z × S)) (F : α → S → ℝ≥0∞) (a : α) (t : S) : val h F (pure a) t = F a t := val_ret ..
theorem val_map (h : (z : Z) → S → PMF (V z × S)) (F : β → S → ℝ≥0∞) (f : α → β) (p : Prog Z V α) (t : S) :
    val h F (f <$> p) t = val h (fun a => F (f a)) p t := by
  rw [map_eq_bind, val_bind]; simp only [val_pure]
theorem val_sample (h : (z : Z) → S → PMF (V z × S)) (F : α → S → ℝ≥0∞) (q : PMF α) (t : S) :
    val h F (sample q) t = avg q fun a => F a t := by rw [sample, val_draw]; simp only [val_ret]
theorem val_call (h : (z : Z) → S → PMF (V z × S)) (z : Z) (F : V z → S → ℝ≥0∞) (t : S) :
    val h F (call z) t = avg (h z t) fun r => F r.1 r.2 := by rw [call, val_ask]; simp only [val_ret]
theorem val_mono (h : (z : Z) → S → PMF (V z × S)) {F F' : α → S → ℝ≥0∞} (e : ∀ a u, F a u ≤ F' a u) (p : Prog Z V α) (t : S) :
    val h F p t ≤ val h F' p t := avg_le_avg fun _ _ => e ..
theorem val_const (h : (z : Z) → S → PMF (V z × S)) (c : ℝ≥0∞) (p : Prog Z V α) (t : S) : val h (fun _ _ => c) p t = c :=
  avg_const ..
theorem avg_add (p : PMF α) (F F' : α → ℝ≥0∞) : avg p (fun a => F a + F' a) = avg p F + avg p F' := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem val_add (h : (z : Z) → S → PMF (V z × S)) (F : α → S → ℝ≥0∞) (c : ℝ≥0∞) (p : Prog Z V α) (t : S) :
    val h (fun a u => F a u + c) p t = val h F p t + c := (avg_add ..).trans (congrArg _ (avg_const ..))
theorem val_via {Z' : Type} {V' : Z' → Type} (h : (z : Z') → S → PMF (V' z × S)) (r : (z : Z) → Prog Z' V' (V z))
    (F : α → S → ℝ≥0∞) (p : Prog Z V α) (t : S) : val h F (p.via r) t = val (fun z u => lawWith h (r z) u) F p t := by
  induction p generalizing t with
  | ret a => rw [val_ret]; exact val_ret ..
  | draw q k ih => simp only [Prog.via, val_draw, ih]
  | ask z k ih => rw [val_ask]; exact (val_bind h F (r z) _ t).trans (congrArg _ (funext fun r => ih ..))
def beside {Q σ : Type} {R : Q → Type} (h : (z : Z) → S → PMF (V z × S)) (g : (x : Q) → σ → Prog Z V (R x × σ)) (x : Q)
    (s : σ × S) : PMF (R x × σ × S) := (lawWith h (g x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem val_serve {Q σ : Type} {R : Q → Type} (h : (z : Z) → S → PMF (V z × S)) (g : (x : Q) → σ → Prog Z V (R x × σ))
    (F : α × σ → S → ℝ≥0∞) (p : Prog Q R α) (s : σ) (t : S) :
    val h F (p.serve g s) t = val (beside h g) (fun a u => F (a, u.1) u.2) p (s, t) := by
  induction p generalizing s t with
  | ret a => rw [val_ret]; exact val_ret ..
  | draw q k ih => simp only [Prog.serve, val_draw, ih]
  | ask z k ih =>
    rw [val_ask, beside, avg_map]; exact (val_bind h F (g z s) _ t).trans (congrArg _ (funext fun r => ih ..))
theorem avg_beside {Q σ : Type} {R : Q → Type} (h : (z : Z) → S → PMF (V z × S)) (g : (x : Q) → σ → Prog Z V (R x × σ)) (x : Q)
    (s : σ) (t : S) (F : R x × σ × S → ℝ≥0∞) : avg (beside h g x (s, t)) F = val h (fun r u => F (r.1, r.2, u)) (g x s) t := by
  rw [beside, avg_map]; rfl
def tabled (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) : PMF (V z × Tab V) := lazyT ν (call z) T
theorem lawWith_tabled (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) : lawWith (tabled ν) p T = lazyT ν p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => simp only [lawWith, lazyT_draw, ih]
  | ask z k ih => simp only [lawWith, ih]; exact (lazyT_bind (call z) k T).symm
theorem lazy_val (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) (T : Tab V) :
    lazy ν p T true = val (tabled ν) (fun b _ => indB b) p T := by
  rw [val, lawWith_tabled, lazy_eq_map, map_true]
theorem tabled_some {ν : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} {v} (e : T z = some v) (F : V z × Tab V → ℝ≥0∞) :
    avg (tabled ν z T) F = F (v, T) := by rw [tabled, call, lazyT_ask_some _ e]; exact avg_pure ..
theorem tabled_none {ν : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} (e : T z = none) (F : V z × Tab V → ℝ≥0∞) :
    avg (tabled ν z T) F = avg (ν z) fun v => F (v, update T z (some v)) := by
  rw [tabled, call, lazyT_ask_none _ e, avg_bind]; simp only [lazyT_ret, avg_pure]; rfl

variable (h : (z : Z) → S → PMF (V z × S)) (h' : (z : Z) → S' → PMF (V z × S'))
def Cq (A : S → S' → Prop) (B : α → S → S' → Prop) (p p' : Prog Z V α) : Prop := ∀ t t' (F : α → S → ℝ≥0∞) (F' : α → S' → ℝ≥0∞),
  A t t' → (∀ a u u', B a u u' → F a u ≤ F' a u') → val h F p t ≤ val h' F' p' t'
def Cp (D : Prop) (N A : S → S' → Prop) (B : α → S → S' → Prop) (p p' : OptionT (Prog Z V) α) : Prop :=
  ∀ t t' (F : Option α → S → ℝ≥0∞) (F' : Option α → S' → ℝ≥0∞), A t t' → (D → ∀ u, F none u = 0) →
  (∀ u u', N u u' → F none u ≤ F' none u') →
  (∀ a u u', B a u u' → F (some a) u ≤ F' (some a) u') → val h F p.run t ≤ val h' F' p'.run t'
variable {h h'} {D : Prop} {N A A' : S → S' → Prop} {B B' : α → S → S' → Prop} {C : β → S → S' → Prop}
theorem cq_pure {a : α} (e : ∀ t t', A t t' → B a t t') : Cq h h' A B (pure a) (pure a) := fun t t' F F' r k => by
  rw [val_pure, val_pure]; exact k _ _ _ (e _ _ r)
theorem cq_bind {p p' : Prog Z V α} {f f' : α → Prog Z V β} (e : Cq h h' A B p p') (e' : ∀ a, Cq h h' (B a) C (f a) (f' a)) :
    Cq h h' A C (p >>= f) (p' >>= f') := fun _ _ _ _ r k => by
  rw [val_bind, val_bind]; exact e _ _ _ _ r fun a u u' b => e' a _ _ _ _ b k
theorem cq_next {p p' : Prog Z V α} {f f' : α → Prog Z V β} (e : Cq h h' A (fun _ => A) p p') (e' : ∀ a, Cq h h' A C (f a) (f' a)) :
    Cq h h' A C (p >>= f) (p' >>= f') := cq_bind e e'
theorem cq_map {p p' : Prog Z V α} {f : α → β} (e : Cq h h' A (fun a => C (f a)) p p') : Cq h h' A C (f <$> p) (f <$> p') :=
  cq_bind e fun _ => cq_pure fun _ _ r => r
theorem cq_weak {p p' : Prog Z V α} (e : Cq h h' A' B' p p') (a : ∀ t t', A t t' → A' t t') (b : ∀ x t t', B' x t t' → B x t t') :
    Cq h h' A B p p' := fun _ _ _ _ r k => e _ _ _ _ (a _ _ r) fun _ _ _ c => k _ _ _ (b _ _ _ c)
theorem cq_sample (q : PMF α) : Cq h h' A (fun _ => A) (sample q) (sample q) := fun _ _ _ _ r k => by
  rw [val_sample, val_sample]; exact avg_le_avg fun _ _ => k _ _ _ r
theorem cq_ite {c : Prop} [Decidable c] {p p' q q' : Prog Z V α} (e : c → Cq h h' A B p p') (e' : ¬ c → Cq h h' A B q q') :
    Cq h h' A B (if c then p else q) (if c then p' else q') := by split_ifs with i; exacts [e i, e' i]
theorem cq_each {n : ℕ} {f f' : Fin n → Prog Z V α} (e : ∀ i, Cq h h' A (fun _ => A) (f i) (f' i)) :
    Cq h h' A (fun _ => A) (each n f) (each n f') := by
  induction n with
  | zero => exact cq_pure fun _ _ r => r
  | succ n ih => exact cq_next (e 0) fun _ => cq_next (ih fun i => e i.succ) fun _ => cq_pure fun _ _ r => r
theorem cq_via {Q : Type} {R : Q → Type} {r r' : (x : Q) → Prog Z V (R x)} (e : ∀ x, Cq h h' A (fun _ => A) (r x) (r' x))
    (p : Prog Q R α) : Cq h h' A (fun _ => A) (p.via r) (p.via r') := by
  induction p with
  | ret a => exact cq_pure fun _ _ r => r
  | draw q k ih => exact cq_next (p := sample q) (p' := sample q) (cq_sample q) ih
  | ask x k ih => exact cq_next (e x) ih
theorem cq_verdict {G : Setting} {T : Signer G} {c k l ctx M a b} {f f' : Bytes → Prog Z V Out}
    (e : ∀ y, Cq h h' A (fun _ => A) (f y) (f' y)) :
    Cq h h' A (fun _ => A) (verdict T c f k l ctx M a b) (verdict T c f' k l ctx M a b) := by
  have one (m y) : Cq h h' A (fun _ => A) (pointOf f k m y) (pointOf f' k m y) := by
    have rc (s) : Cq h h' A (fun _ => A) (recompute f k m s) (recompute f' k m s) :=
      cq_next (cq_next (e _) fun _ => cq_next (e _) fun _ => cq_pure fun _ _ r => r) fun _ =>
        cq_next (e _) fun _ => cq_pure fun _ _ r => r
    unfold pointOf
    cases Strong.sigDecode y with
    | none => exact cq_pure fun _ _ r => r
    | some s =>
      exact cq_next (cq_next (rc s) fun _ => cq_next (e _) fun _ => cq_pure fun _ _ r => r) fun _ => cq_next (rc s) fun _ => cq_pure fun _ _ r => r
  exact cq_next (one _ _) fun _ => cq_next (one _ _) fun _ => cq_pure fun _ _ r => r
theorem cp_pure {a : α} (e : ∀ t t', A t t' → B a t t') : Cp h h' D N A B (pure a) (pure a) := fun t t' F F' r _ _ k => by
  exact (val_pure ..).le.trans ((k _ _ _ (e _ _ r)).trans (val_pure h' F' (some a) t').ge)
theorem cp_lose {p' : OptionT (Prog Z V) α} (d : D) : Cp h h' D N A B failure p' := fun t _ F _ _ z _ _ =>
  (val_pure h F none t).le.trans ((z d t).le.trans zero_le)
theorem cp_fail (n : ∀ t t', A t t' → N t t') : Cp h h' D N A B failure failure := fun t t' F F' r _ z _ =>
  (val_pure h F none t).le.trans ((z _ _ (n _ _ r)).trans (val_pure h' F' none t').ge)
theorem cp_bind {p p' : OptionT (Prog Z V) α} {f f' : α → OptionT (Prog Z V) β} (e : Cp h h' D N A B p p')
    (e' : ∀ a, Cp h h' D N (B a) C (f a) (f' a)) : Cp h h' D N A C (p >>= f) (p' >>= f') := fun t t' F F' r z n k => by
  rw [OptionT.run_bind, OptionT.run_bind, Option.elimM, Option.elimM, val_bind, val_bind]
  exact e _ _ _ _ r (fun d u => (val_pure ..).trans (z d u))
    (fun u u' c => (val_pure ..).le.trans ((n u u' c).trans (val_pure h' F' none u').ge)) fun a u u' b => e' a _ _ _ _ b z n k
theorem cp_next {p p' : OptionT (Prog Z V) α} {f f' : α → OptionT (Prog Z V) β} (e : Cp h h' D N A (fun _ => A) p p')
    (e' : ∀ a, Cp h h' D N A C (f a) (f' a)) : Cp h h' D N A C (p >>= f) (p' >>= f') := cp_bind e e'
theorem cp_map {p p' : OptionT (Prog Z V) α} {f : α → β} (e : Cp h h' D N A (fun a => C (f a)) p p') :
    Cp h h' D N A C (f <$> p) (f <$> p') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact cp_bind e fun _ => cp_pure fun _ _ r => r
theorem cp_weak {p p' : OptionT (Prog Z V) α} (e : Cp h h' D N A' B' p p') (a : ∀ t t', A t t' → A' t t')
    (b : ∀ x t t', B' x t t' → B x t t') : Cp h h' D N A B p p' :=
  fun _ _ _ _ r z n k => e _ _ _ _ (a _ _ r) z n fun _ _ _ c => k _ _ _ (b _ _ _ c)
theorem cp_lift {p p' : Prog Z V α} (e : Cq h h' A B p p') : Cp h h' D N A B (OptionT.lift p) (OptionT.lift p') :=
  fun t t' F F' r _ _ k => by
    show val h F (p >>= _) t ≤ val h' F' (p' >>= _) t'
    rw [val_bind, val_bind]; exact e _ _ _ _ r fun a u u' b => by rw [val_pure, val_pure]; exact k _ _ _ b
theorem cp_ite {c : Prop} [Decidable c] {p p' q q' : OptionT (Prog Z V) α} (e : c → Cp h h' D N A B p p') (e' : ¬ c → Cp h h' D N A B q q') :
    Cp h h' D N A B (if c then p else q) (if c then p' else q') := by split_ifs with i; exacts [e i, e' i]
theorem cp_mapM {ι : Type} {l : List ι} {f f' : ι → OptionT (Prog Z V) α} (e : ∀ i, Cp h h' D N A (fun _ => A) (f i) (f' i)) :
    Cp h h' D N A (fun _ => A) (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact cp_pure fun _ _ r => r
  | cons i l ih => rw [List.mapM_cons, List.mapM_cons]; exact cp_next (e i) fun _ => cp_next ih fun _ => cp_pure fun _ _ r => r
theorem cp_of {p p' : OptionT (Prog Z V) α} {c : Prop} (i : ∀ t t', A t t' → c) (e : c → Cp h h' D N A B p p') : Cp h h' D N A B p p' :=
  fun t t' F F' r => e (i _ _ r) t t' F F' r
theorem cq_run {p p' : OptionT (Prog Z V) α} (e : Cp h h' False A A (fun _ => A) p p') : Cq h h' A (fun _ => A) p.run p'.run :=
  fun t t' F F' r k => e t t' F F' r False.elim (k none) fun a => k (some a)
variable {G : Setting} {T : Signer G} {h : (z : Ora T ⊕ Cell G) → S → PMF (Below T z × S)}
  {h' : (z : Ora T ⊕ Cell G) → S' → PMF (Below T z × S')}
theorem cp_up {p p' : Low T α} (e : Cq h h' A B p p') : Cp h h' D N A B (up p) (up p') := cp_lift e
theorem cp_must {c : Prop} {f f' : Unit → Act T β} (n : ∀ t t', A t t' → N t t') (e : c → Cp h h' D N A C (f ()) (f' ())) :
    Cp h h' D N A C (must c >>= f) (must c >>= f') := by
  by_cases i : c
  · simpa only [must, if_pos i, pure_bind] using e i
  · simp only [must, if_neg i]; exact cp_fail n
theorem cp_got {o : Option α} {f f' : α → Act T β} (n : ∀ t t', A t t' → N t t') (e : ∀ a, o = some a → Cp h h' D N A C (f a) (f' a)) :
    Cp h h' D N A C (got o >>= f) (got o >>= f') := by
  cases o with
  | none => exact cp_fail n
  | some a => exact e a rfl
theorem cp_got' {o : Option α} (n : ∀ t t', A t t' → N t t') : Cp h h' D N A (fun _ => A) (got o) (got o) := by
  cases o with
  | none => exact cp_fail n
  | some a => exact cp_pure fun _ _ r => r
theorem cp_discard {p p' : Act T α} (e : Cp h h' D N A (fun _ => A) p p') : Cp h h' D N A (fun _ => A) (discard p) (discard p') :=
  cp_map (f := fun _ => ()) e
end Rime.Estimates.Repair.Still.Keygen.Couple
