import Common.Oracle
/-! # Basic laws of programs

`Alike` relates two programs whose draws are written in other ways: a draw through a map, a certain draw, and a draw of a
draw. Such programs have one distribution under each host. -/
noncomputable section
namespace Common
open Classical Function
open scoped ENNReal
variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem Law.bind_assoc (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem Law.map_eq (f : α → β) (p : Prog Q R α) : f <$> p = p.bind fun a => .ret (f a) := rfl
theorem Law.map_bind (f : α → β) (p : Prog Q R α) (g : β → Prog Q R γ) : (f <$> p).bind g = p.bind fun a => g (f a) :=
  Law.bind_assoc p _ g
theorem Law.serve_bind {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p.bind f).serve h s = (p.serve h s).bind fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (congrArg _ (funext fun r : R x × σ => ih r.1 r.2)).trans (Law.bind_assoc ..).symm
instance lawful : LawfulMonad (Prog Q R) := by
  refine LawfulMonad.mk' (Prog Q R) ?_ ?_ ?_
  · intro α x
    induction x with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  · intro α β a f; rfl
  · intro α β γ x f g; exact Law.bind_assoc x f g
theorem bind_eq (p : Prog Q R α) (f : α → Prog Q R β) : p >>= f = p.bind f := rfl
theorem bind_ret (p : Prog Q R α) : p.bind .ret = p := bind_pure p

inductive Alike : Prog Q R α → Prog Q R α → Prop
  | ret (a : α) : Alike (.ret a) (.ret a)
  | ask (x : Q) {k k' : R x → Prog Q R α} : (∀ r, Alike (k r) (k' r)) → Alike (.ask x k) (.ask x k')
  | map {β γ : Type} (q : PMF β) (f : β → γ) {k : β → Prog Q R α} {k' : γ → Prog Q R α} :
      (∀ b ∈ q.support, Alike (k b) (k' (f b))) → Alike (.draw q k) (.draw (q.map f) k')
  | sure {β : Type} (b : β) (k : β → Prog Q R α) : Alike (.draw (PMF.pure b) k) (k b)
  | split {β γ : Type} (q : PMF β) (f : β → PMF γ) (k : γ → Prog Q R α) :
      Alike (.draw (q.bind f) k) (.draw q fun b => .draw (f b) k)
  | symm {p p' : Prog Q R α} : Alike p p' → Alike p' p
  | trans {p p' p'' : Prog Q R α} : Alike p p' → Alike p' p'' → Alike p p''

namespace Alike
theorem draw {β : Type} (q : PMF β) {k k' : β → Prog Q R α} (h : ∀ b ∈ q.support, Alike (k b) (k' b)) :
    Alike (.draw q k) (.draw q k') := by
  have := Alike.map q id h; rwa [PMF.map_id] at this
@[refl] theorem refl (p : Prog Q R α) : Alike p p := by
  induction p with
  | ret a => exact .ret a
  | draw q k ih => exact draw q fun b _ => ih b
  | ask x k ih => exact .ask x ih
theorem bind_left {p p' : Prog Q R α} (h : Alike p p') (f : α → Prog Q R β) : Alike (p.bind f) (p'.bind f) := by
  induction h with
  | ret a => exact refl _
  | ask x _ ih => exact .ask x ih
  | map q g _ ih => exact .map q g ih
  | sure b k => exact .sure b _
  | split q g k => exact .split q g _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
theorem bind_right (p : Prog Q R α) {f f' : α → Prog Q R β} (h : ∀ a, Alike (f a) (f' a)) :
    Alike (p.bind f) (p.bind f') := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact draw q fun b _ => ih b
  | ask x k ih => exact .ask x ih
theorem bind {p p' : Prog Q R α} {f f' : α → Prog Q R β} (h : Alike p p') (h' : ∀ a, Alike (f a) (f' a)) :
    Alike (p.bind f) (p'.bind f') := (bind_left h f).trans (bind_right p' h')
theorem fmap {p p' : Prog Q R α} (h : Alike p p') (f : α → β) : Alike (f <$> p) (f <$> p') := bind_left h _
theorem serve_left {p p' : Prog Q R α} (h : Alike p p') (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Alike (p.serve g s) (p'.serve g s) := by
  induction h generalizing s with
  | ret a => exact refl _
  | ask x _ ih => exact bind_right _ fun r => ih r.1 r.2
  | map q f _ ih => exact .map q f fun b hb => ih b hb s
  | sure b k => exact .sure b _
  | split q f k => exact .split q f _
  | symm _ ih => exact (ih s).symm
  | trans _ _ ih ih' => exact (ih s).trans (ih' s)
theorem serve_host (p : Prog Q R α) {g g' : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : ∀ x s, Alike (g x s) (g' x s))
    (s : σ) : Alike (p.serve g s) (p.serve g' s) := by
  induction p generalizing s with
  | ret a => exact refl _
  | draw q k ih => exact draw q fun b _ => ih b s
  | ask x k ih => exact bind (h x s) fun r => ih r.1 r.2
theorem serve {p p' : Prog Q R α} {g g' : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Alike p p')
    (h' : ∀ x s, Alike (g x s) (g' x s)) (s : σ) : Alike (p.serve g s) (p'.serve g' s) :=
  (serve_left h g s).trans (serve_host p' h' s)
end Alike
/-- Two binds agree if their continuations agree on the support. -/
theorem bind_congr_support {γ δ : Type} (p : PMF γ) {f g : γ → PMF δ} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext c
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]

theorem tsum_map_mul {β γ : Type} (q : PMF β) (f : β → γ) (g : γ → ℝ≥0∞) :
    ∑' c, q.map f c * g c = ∑' b, q b * g (f b) := by
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [tsum_eq_single (f b) fun c hc => by rw [if_neg hc, zero_mul], if_pos rfl]
theorem tsum_bind_mul {β γ : Type} (q : PMF β) (f : β → PMF γ) (g : γ → ℝ≥0∞) :
    ∑' c, q.bind f c * g c = ∑' b, q b * ∑' c, f b c * g c := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem tsum_support_congr {β : Type} (q : PMF β) {G G' : β → ℝ≥0∞} (h : ∀ b ∈ q.support, G b = G' b) :
    ∑' b, q b * G b = ∑' b, q b * G' b := tsum_congr fun b => by
  by_cases hb : b ∈ q.support
  · rw [h b hb]
  · rw [(PMF.apply_eq_zero_iff q b).2 hb, zero_mul, zero_mul]

namespace Alike
theorem lawWith_eq {p p' : Prog Q R α} (h : Alike p p') (g : (x : Q) → σ → PMF (R x × σ)) (s : σ) :
    lawWith g p s = lawWith g p' s := by
  induction h generalizing s with
  | ret a => rfl
  | @ask x k k' _ ih => exact congrArg _ (funext fun (r : R x × σ) => ih r.1 r.2)
  | map q f _ ih =>
    change q.bind _ = (q.map f).bind _
    rw [PMF.bind_map]; exact bind_congr_support q fun b hb => ih b hb s
  | sure b k => exact PMF.pure_bind _ _
  | split q f k => exact PMF.bind_bind _ _ _
  | symm _ ih => exact (ih s).symm
  | trans _ _ ih ih' => exact (ih s).trans (ih' s)
end Alike
/-- The mean of φ under a law. -/
def avg (p : PMF α) (φ : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * φ a
theorem avg_pure (a : α) (φ : α → ℝ≥0∞) : avg (.pure a) φ = φ a := by
  unfold avg
  rw [tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]
  simp
theorem avg_bind {β : Type} (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) :
    avg (p.bind f) φ = ∑' b, p b * avg (f b) φ := by
  unfold avg
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
/-- The table of a lazily sampled oracle. -/
abbrev Tab {Z : Type} (V : Z → Type) := (z : Z) → Option (V z)
section
variable {h : (x : Q) → σ → PMF (R x × σ)}
theorem lawWith_bind (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    lawWith h (p.bind f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_bind (a, s) fun r : α × σ => lawWith h (f r.1) r.2).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
theorem lawWith_map (g : α → β) (p : Prog Q R α) (s : σ) :
    lawWith h (g <$> p) s = (lawWith h p s).map fun r => (g r.1, r.2) := lawWith_bind p _ s
/-- A program served by a host of programs, under a host below, is the program under the joined host. -/
theorem lawWith_serve {g : (y : Q') → τ → PMF (R' y × τ)} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (t : τ) :
    lawWith g (p.serve h s) t = (lawWith (fun x (u : σ × τ) => (lawWith g (h x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2))
      p (s, t)).map fun r => ((r.1, r.2.1), r.2.2) := by
  induction p generalizing s t with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s t)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (lawWith_bind (h x s) _ t).trans ?_
    simp only [lawWith, PMF.map_bind, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
end
theorem each_apply {n : ℕ} (p : Fin n → PMF α) (v : Fin n → α) : each n p v = ∏ i, p i (v i) := by
  induction n with
  | zero => show PMF.pure Fin.elim0 v = _; simp [PMF.pure_apply, Subsingleton.elim v Fin.elim0]
  | succ n ih =>
    show ((p 0).bind fun a => (each n fun i => p i.succ).bind fun w => PMF.pure (Fin.cons a w)) v = _
    rw [PMF.bind_apply, tsum_eq_single (v 0) (fun a ha => by
      rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 (fun w => by
        rw [PMF.pure_apply, if_neg (fun h => ha (by rw [h]; simp))]; simp), mul_zero])]
    rw [PMF.bind_apply, tsum_eq_single (Fin.tail v) (fun w hw => by
      rw [PMF.pure_apply, if_neg (fun h => hw (by rw [h]; rfl)), mul_zero])]
    rw [PMF.pure_apply, if_pos (Fin.cons_self_tail v).symm, mul_one, ih, Fin.prod_univ_succ]
    rfl
theorem unif_pi {n : ℕ} [Fintype α] [Nonempty α] : unif (Fin n → α) = each n fun _ => unif α := by
  ext v
  rw [each_apply]
  simp [PMF.uniformOfFintype_apply, ENNReal.inv_pow]
end Common
