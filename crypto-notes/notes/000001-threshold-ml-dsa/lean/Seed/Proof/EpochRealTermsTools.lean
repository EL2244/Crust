import Seed.Proof.SessionHashed
/-! # Tools: results under allowed answers, draws that come first, and counts of loops -/
noncomputable section
namespace Seed.EpochReal
open Classical Finset Common
variable {Q Q' α β σ Ω St T : Type} {R : Q → Type} {R' : Q' → Type}

/-- Each path on which all answers meet ok ends in P. -/
def Under (ok : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Under ok P (k b)
  | .ask x k => ∀ r, ok x r → Under ok P (k r)
variable {ok : (x : Q) → R x → Prop} {ok' : (x : Q') → R' x → Prop} {P : α → Prop} {P' : β → Prop}
theorem Under.mono {P₁ : α → Prop} {p : Prog Q R α} (h : Under ok P p) (e : ∀ a, P a → P₁ a) : Under ok P₁ p := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r hr => ih r (h r hr)
theorem under_all (p : Prog Q R α) (e : ∀ a, P a) : Under ok P p := by
  induction p with
  | ret a => exact e a
  | draw q k ih => exact ih
  | ask x k ih => exact fun r _ => ih r
theorem Under.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Under ok P p) (hf : ∀ a, P a → Under ok P' (f a)) :
    Under ok P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r hr => ih r (h r hr)
theorem under_seq {p : Prog Q R α} {f : α → Prog Q R β} (hf : ∀ a, Under ok P' (f a)) : Under ok P' (p >>= f) :=
  (under_all (P := fun _ => True) p fun _ => trivial).bind fun a _ => hf a
theorem Under.map {p : Prog Q R α} {f : α → β} (h : Under ok P p) (hf : ∀ a, P a → P' (f a)) :
    Under ok P' (f <$> p) := by
  rw [← bind_pure_comp]
  exact h.bind hf
theorem under_call (x : Q) : Under ok (ok x) (call x : Prog Q R (R x)) := fun _ h => h
theorem Under.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    (hh : ∀ x s, I s → Under ok' (fun r => ok x r.1 ∧ I r.2) (h x s)) {p : Prog Q R α} (hp : Under ok P p) {s : σ}
    (hs : I s) : Under ok' (fun r => P r.1 ∧ I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact ⟨hp, hs⟩
  | draw q k ih => exact fun b => ih b (hp b) hs
  | ask x k ih => exact (hh x s hs).bind fun r hr => ih r.1 (hp r.1 hr.1) hr.2
theorem Under.via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, Under ok' (ok x) (g x)) {p : Prog Q R α}
    (hp : Under ok P p) : Under ok' P (p.via g) := by
  induction p with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact (hg x).bind fun r hr => ih r (hp r hr)
theorem under_mapM {ι : Type} {g : ι → Prog Q R α} {D : ι → α → Prop} (hg : ∀ i, Under ok (D i) (g i)) (l : List ι) :
    Under ok (fun u : List (ι × α) => ∀ y ∈ u, D y.1 y.2) (l.mapM fun i => (i, ·) <$> g i) := by
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons i l ih =>
    rw [List.mapM_cons]
    refine ((hg i).map (P' := fun y : ι × α => D y.1 y.2) fun _ h => h).bind fun y hy => ih.bind fun u hu => ?_
    exact List.forall_mem_cons.2 ⟨hy, hu⟩

variable [Fintype Ω] [Nonempty Ω] (h : Ω → (x : Q) → St → R x × St) (s : St)
theorem chance_under {p : Prog Q R α} (hp : Under (fun _ _ => True) P p) (E : α → Ω → St → Prop)
    (hE : ∀ a ω t, P a → ¬ E a ω t) : chance h s p E = 0 := by
  have : ∀ ω s, ((lawWith (fun x s => .pure (h ω x s)) p s).map fun r => E r.1 ω r.2) True = 0 := fun ω => by
    induction p with
    | ret a =>
      intro s
      change ((PMF.pure (a, s)).map _) True = 0
      rw [PMF.pure_map, PMF.pure_apply, if_neg fun e => hE a ω s hp (Eq.mp e trivial)]
    | draw q k ih =>
      intro s
      change ((q.bind _).map _) True = 0
      simp only [PMF.map_bind, PMF.bind_apply, fun b => ih b (hp b) s, mul_zero, tsum_zero]
    | ask x k ih =>
      intro s
      change (((PMF.pure _).bind _).map _) True = 0
      rw [PMF.pure_bind]
      exact ih _ (hp _ trivial) _
  simp only [chance, PMF.bind_apply, this, mul_zero, tsum_zero, ENNReal.toReal_zero]
theorem chance_map (p : Prog Q R α) (f : α → β) (E : β → Ω → St → Prop) :
    chance h s (f <$> p) E = chance h s p fun a => E (f a) := by
  have : ∀ ω, lawWith (fun x s => .pure (h ω x s)) (f <$> p) s =
      (lawWith (fun x s => .pure (h ω x s)) p s).map fun r => (f r.1, r.2) := fun ω => by
    rw [← bind_pure_comp, lawWith_seq]
    rfl
  simp only [chance, this, PMF.map_comp]
  rfl
theorem chance_first [Fintype T] [Nonempty T] (f : T → Prog Q R α) (E : α → Ω → St → Prop) :
    chance h s (sample (unif T) >>= f) E = Tree.mean T fun t => chance h s (f t) E := by
  simp only [chance, lawWith_sample_seq, PMF.map_bind]
  rw [PMF.bind_comm, PMF.bind_apply, Tree.toReal_unif _ fun _ => PMF.apply_ne_top _ _]
theorem chance_nonneg (p : Prog Q R α) (E : α → Ω → St → Prop) : 0 ≤ chance h s p E := ENNReal.toReal_nonneg

/-- On each path the weights of the calls sum to at most n. -/
def Costs (v : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, n => ∀ b, Costs v (k b) n
  | .ask x k, n => v x ≤ n ∧ ∀ r, Costs v (k r) (n - v x)
variable {v : Q → ℕ} {v' : Q' → ℕ} {o : Q → Bool} {o' : Q' → Bool} {a b k m : ℕ}
theorem Costs.mono {p : Prog Q R α} (h : Costs v p a) (l : a ≤ b) : Costs v p b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h x) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem Costs.bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Costs v p a) (hf : ∀ x, Costs v (f x) b) :
    Costs v (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x).mono (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show a + b - v x = a - v x + b by have := hp.1; omega]
theorem costs_pure (x : α) : Costs v (pure x : Prog Q R α) a := trivial
theorem Costs.map {p : Prog Q R α} {f : α → β} (hp : Costs v p a) : Costs v (f <$> p) a := by
  rw [← bind_pure_comp]
  exact hp.bind (b := 0) fun _ => trivial
theorem costs_call {x : Q} (h : v x ≤ a) : Costs v (call x : Prog Q R (R x)) a := ⟨h, fun _ => trivial⟩
theorem costs_ite {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : Costs v p a) (h' : Costs v p' a) :
    Costs v (if c then p else p') a := by split <;> assumption
theorem costs_mapM {g : β → Prog Q R α} (l : List β) (hg : ∀ b, Costs v (g b) k) :
    Costs v (l.mapM g) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons b l ih =>
    rw [List.mapM_cons]
    exact Costs.mono ((hg b).bind fun _ => ih.bind (b := 0) fun _ => costs_pure _) (by simp [Nat.add_mul, Nat.add_comm])
theorem costs_forM {g : β → Prog Q R Unit} (c : β → ℕ) (l : List β) (hg : ∀ b, Costs v (g b) (c b)) :
    Costs v (l.forM g) (l.map c).sum := by
  induction l with
  | nil => trivial
  | cons b l ih => exact ((hg b).bind fun _ => ih).mono (by simp)
/-- A host that pays k for each marked call. -/
theorem costs_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Costs v' (h x s) (k * (o x).toNat))
    {p : Prog Q R α} (hp : p.Calls o m) (s : σ) : Costs v' (p.serve h s) (k * m) := by
  induction p generalizing m s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (hp b) s
  | ask x f ih =>
    exact ((hh x s).bind fun r => ih r.1 (hp.2 r.1) r.2).mono (by rw [← Nat.mul_add, Nat.add_sub_cancel' hp.1])
/-- A host that answers each call within its weight. -/
theorem Costs.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls o' (v x)) {p : Prog Q R α}
    (hp : Costs v p m) (s : σ) : (p.serve h s).Calls o' m := by
  induction p generalizing m s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact .bind_le (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
theorem Costs.calls {p : Prog Q R α} (hp : Costs (fun x => (o x).toNat) p m) : p.Calls o m := by
  induction p generalizing m with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
end Seed.EpochReal
