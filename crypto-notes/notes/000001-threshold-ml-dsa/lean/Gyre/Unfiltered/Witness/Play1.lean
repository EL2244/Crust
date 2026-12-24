import Gyre.Unfiltered.Proof.Base1
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Witness
open Classical

variable {α β σ Q : Type} {n : ℕ} {h : Bytes → Out}

inductive Under (h : Bytes → Out) : Coin.P α → α → Prop
  | ret (a : α) : Under h (.ret a) a
  | coin {n : ℕ} {k : Fin (n + 1) → Coin.P α} {a : α} (i : Fin (n + 1)) : Under h (k i) a → Under h (.coin n k) a
  | ask {x : Bytes} {k : Out → Coin.P α} {a : α} : Under h (k (h x)) a → Under h (.ask x k) a

theorem Under.leaf {p : Coin.P α} {a : α} (u : Under h p a) : Leaf p a := by
  induction u with
  | ret a => exact .ret a
  | coin i _ ih => exact .coin i ih
  | ask _ ih => exact .ask _ ih

theorem Under.bind {p : Coin.P α} {f : α → Coin.P β} {a : α} {b : β} (u : Under h p a) (v : Under h (f a) b) :
    Under h (p >>= f) b := by
  induction u with
  | ret a => exact v
  | coin i _ ih => exact .coin i (ih v)
  | ask _ ih => exact .ask (ih v)

theorem Under.map {p : Coin.P α} (f : α → β) {a : α} (u : Under h p a) : Under h (f <$> p) (f a) := by
  rw [map_def]; exact u.bind (.ret _)

theorem Under.total (h : Bytes → Out) (p : Coin.P α) : ∃ a, Under h p a := by
  induction p with
  | ret a => exact ⟨a, .ret a⟩
  | coin n k ih => obtain ⟨a, u⟩ := ih 0; exact ⟨a, .coin 0 u⟩
  | ask x k ih => obtain ⟨a, u⟩ := ih (h x); exact ⟨a, .ask u⟩

theorem Under.unif [Fintype β] [Nonempty β] (b : β) : Under h (Coin.unif β) b := by
  unfold Coin.unif
  refine .coin (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm b) ?_
  rw [Equiv.symm_apply_apply]
  exact .ret b

theorem Under.call (x : Bytes) : Under h (Coin.call x) (h x) := .ask (.ret _)

theorem Under.support {p : Coin.P α} {a : α} (u : Under h p a) :
    ∀ T : Table, (∀ x o, T x = some o → o = h x) → a ∈ (Coin.law p T).support := by
  induction u with
  | ret a => intro T _; simp [Coin.law]
  | coin i _ ih =>
    intro T hT
    rw [Coin.law, PMF.mem_support_bind_iff]
    exact ⟨i, PMF.mem_support_uniformOfFintype i, ih T hT⟩
  | @ask x k a _ ih =>
    intro T hT
    rw [Coin.law]
    cases hx : T x with
    | some o => obtain rfl := hT x o hx; exact ih T hT
    | none =>
      refine (PMF.mem_support_bind_iff _ _ _).2 ⟨h x, PMF.mem_support_uniformOfFintype _, ih _ fun y o hy => ?_⟩
      by_cases e : y = x
      · subst e; rw [Function.update_self] at hy; exact (Option.some.inj hy).symm
      · rw [Function.update_of_ne e] at hy; exact hT y o hy

theorem Under.Pr_pos {p : Coin.P Bool} (u : Under h p true) : 0 < Coin.Pr p :=
  ENNReal.toReal_pos (u.support _ fun _ _ e => by cases e) (PMF.apply_ne_top _ _)

theorem leaf_of_law {p : Coin.P α} {a : α} : ∀ {T : Table}, a ∈ (Coin.law p T).support → Leaf p a := by
  induction p with
  | ret b => intro T ha; simp [Coin.law] at ha; subst ha; exact .ret _
  | coin n k ih =>
    intro T ha
    rw [Coin.law, PMF.mem_support_bind_iff] at ha
    obtain ⟨i, _, hi⟩ := ha
    exact .coin i (ih i hi)
  | ask x k ih =>
    intro T ha
    rw [Coin.law] at ha
    cases hx : T x with
    | some o => rw [hx] at ha; exact .ask o (ih o ha)
    | none =>
      rw [hx] at ha
      obtain ⟨o, _, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
      exact .ask o (ih o ho)

theorem Pr_zero {p : Coin.P Bool} (hp : ¬ Leaf p true) : Coin.Pr p = 0 := by
  have : Coin.law p (fun _ => none) true = 0 := by
    by_contra e; exact hp (leaf_of_law e)
  rw [Coin.Pr, this]; rfl

inductive Reach (h : Bytes → Out) : Circ Fq α → ℕ → Circ Fq α → Prop
  | refl (c : Circ Fq α) : Reach h c 0 c
  | fresh {n m : ℕ} {k : (Fin n → Fq) → Circ Fq α} {c : Circ Fq α} (v : Fin n → Fq) :
      Reach h (k v) (m + 1) c → Reach h (.ask (.fresh n) k) (m + 1) c
  | hash {m : ℕ} {x : Bytes} {k : Out → Circ Fq α} {c : Circ Fq α} :
      Reach h (k (h x)) (m + 1) c → Reach h (.ask (.hash x) k) (m + 1) c
  | reveal {n m : ℕ} {v : Fin n → Fq} {k : (Fin n → Fq) → Circ Fq α} {c : Circ Fq α} :
      Reach h (k v) m c → Reach h (.ask (.reveal n v) k) (m + 1) c
  | multiply {n m : ℕ} {x y l : Fin n → Fq} {k : (Fin n → Fq) → Circ Fq α} {c : Circ Fq α} :
      Reach h (k (x * y - l)) m c → Reach h (.ask (.multiply n x y l) k) (m + 1) c

theorem Reach.zero {c c' : Circ Fq α} (r : Reach h c 0 c') : c = c' := by cases r; rfl

theorem Reach.next {c c' : Circ Fq α} {m : ℕ} (r : Reach h c (m + 1) c') :
    ∃ v c₁, Under h (Unfiltered.next Coin.call c) (v, c₁) ∧ Reach h c₁ m c' := by
  generalize e : m + 1 = j at r
  induction r with
  | refl a => cases e
  | fresh v _ ih =>
    obtain ⟨w, c₁, u, r⟩ := ih e
    exact ⟨w, c₁, (Under.unif v).bind u, r⟩
  | hash _ ih =>
    obtain ⟨w, c₁, u, r⟩ := ih e
    exact ⟨w, c₁, (Under.call _).bind u, r⟩
  | reveal r _ => obtain rfl := Nat.succ.inj e; exact ⟨_, _, .ret _, r⟩
  | multiply r _ => obtain rfl := Nat.succ.inj e; exact ⟨_, _, .ret _, r⟩

def Ok (h : Bytes → Out) (G : α → Prop) (c : Circ Fq (Option α)) (m : ℕ) : Prop :=
  ∃ a, G a ∧ Reach h c m (.ret (some a))

variable {m : ℕ} {f : (Fin n → Fq) → Circ Fq (Option α)} {G : α → Prop}

theorem Ok.pure {a : α} (g : G a) : Ok h G (Pure.pure (some a)) 0 := ⟨a, g, .refl _⟩
theorem Ok.fresh (v : Fin n → Fq) (o : ∀ a, a = v → Ok h G (f a) (m + 1)) : Ok h G (Unfiltered.fresh n >>= f) (m + 1) :=
  let ⟨a, g, r⟩ := o v rfl; ⟨a, g, .fresh v r⟩
theorem Ok.reveal {v : Fin n → Fq} (o : ∀ a, a = v → Ok h G (f a) m) : Ok h G (Unfiltered.reveal v >>= f) (m + 1) :=
  let ⟨a, g, r⟩ := o v rfl; ⟨a, g, .reveal r⟩
theorem Ok.multiply {x y l : Fin n → Fq} (o : ∀ z, z = x * y - l → Ok h G (f z) m) :
    Ok h G (Unfiltered.multiply x y l >>= f) (m + 1) :=
  let ⟨a, g, r⟩ := o _ rfl; ⟨a, g, .multiply r⟩
theorem Ok.product {x y : Fin n → Fq} (o : ∀ z, z = x * y → Ok h G (f z) m) : Ok h G (Unfiltered.product x y >>= f) (m + 1) :=
  let ⟨a, g, r⟩ := o (fun i => (x * y - 0) i • (1 : Fq) + (0 : Fin n → Fq) i) (by funext i; simp)
  ⟨a, g, .fresh 0 (.multiply r)⟩
theorem Ok.differ {u b : Vec 6 Fq} {f : Vec 6 Fq → Circ Fq (Option α)} (o : ∀ z, Ok h G (f z) m) :
    Ok h G (Unfiltered.differ u b >>= f) (m + 1) :=
  let ⟨a, g, r⟩ := o _; ⟨a, g, .fresh 0 (.multiply r)⟩
theorem Ok.borrow {p u b l : Vec 6 Fq} {f : Vec 6 Fq → Circ Fq (Option α)} (o : ∀ z, Ok h G (f z) m) :
    Ok h G (Unfiltered.borrow p u b l >>= f) (m + 1) :=
  let ⟨a, g, r⟩ := o _; ⟨a, g, .fresh 0 (.multiply r)⟩

theorem passing_all {p : Fin n → Prop} (hp : ∀ i, p i) (hm : m ≤ n) :
    ∃ place, passing m p = some place ∧ ∀ i < n, place i = i := by
  unfold passing
  have : (List.finRange n).filter (fun i => decide (p i)) = List.finRange n :=
    List.filter_eq_self.2 fun i _ => decide_eq_true (hp i)
  simp only [this, List.length_map, List.length_finRange, hm, if_true]
  exact ⟨_, rfl, fun i hi => by simp [List.getD, hi]⟩

end Gyre.Unfiltered.Witness
