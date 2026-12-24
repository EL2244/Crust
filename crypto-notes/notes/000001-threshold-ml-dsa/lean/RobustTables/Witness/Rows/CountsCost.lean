import Common.Tools.Calls

/-! # Counts with weights

A call `x` costs `w x`. The rules below bound the cost of each path of a program, where draws stay inside their supports, and pass on the budget that is left. -/
noncomputable section
namespace RobustTables.Witness.Counts
open Common Finset Function Classical
variable {Q Q' α β σ ι ε : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ} {w' : Q' → ℕ}

/-- On each path the calls cost at most `n`, and the result meets `P` with a part of the budget that is left. -/
def Cost (w : Q → ℕ) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => ∃ m ≤ n, P a m
  | .draw p k, n, P => ∀ b ∈ p.support, Cost w (k b) n P
  | .ask x k, n, P => w x ≤ n ∧ ∀ r, Cost w (k r) (n - w x) P
/-- On each path the calls cost at most `n`. -/
abbrev Takes (w : Q → ℕ) (p : Prog Q R α) (n : ℕ) : Prop := Cost w p n fun _ _ => True

namespace Cost
variable {p : Prog Q R α} {P P' : α → ℕ → Prop} {a n : ℕ}
theorem mono (h : Cost w p a P) (l : a ≤ n) : Cost w p n P := by
  induction p generalizing a n with
  | ret x => exact h.imp fun m hm => ⟨hm.1.trans l, hm.2⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem imp (h : Cost w p n P) (i : ∀ x m, P x m → P' x m) : Cost w p n P' := by
  induction p generalizing n with
  | ret x => exact h.imp fun m hm => ⟨hm.1, i _ _ hm.2⟩
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem pure {x : α} (h : P x n) : Cost w (Pure.pure x : Prog Q R α) n P := ⟨n, le_rfl, h⟩
theorem bind {f : α → Prog Q R β} {P : β → ℕ → Prop} (h : Cost w p n fun x m => Cost w (f x) m P) : Cost w (p >>= f) n P := by
  induction p generalizing n with
  | ret x => obtain ⟨m, l, h⟩ := h; exact mono h l
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map {f : α → β} {P : β → ℕ → Prop} (h : Cost w p n fun x m => P (f x) m) : Cost w (f <$> p) n P := by
  rw [map_eq_pure_bind]; exact bind (h.imp fun _ _ => pure)
/-- A part that costs at most `a` leaves the rest of the budget. -/
theorem frame (h : Takes w p a) (l : a ≤ n) (hP : ∀ x, P x (n - a)) : Cost w p n P := by
  induction p generalizing a n with
  | ret x => exact ⟨_, Nat.sub_le _ _, hP x⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) l hP
  | ask x k ih =>
    have := h.1
    exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _) fun y => by rw [show n - w x - (a - w x) = n - a by omega]; exact hP y⟩
theorem call (x : Q) : Takes w (Common.call x : Prog Q R (R x)) (w x) := ⟨le_rfl, fun _ => pure trivial⟩
theorem sample {q : PMF α} (h : ∀ b ∈ q.support, P b n) : Cost w (Common.sample q : Prog Q R α) n P := fun b hb => pure (h b hb)
theorem seq {f : α → Prog Q R β} {b : ℕ} (h : Takes w p a) (hf : ∀ x, Takes w (f x) b) : Takes w (p >>= f) (a + b) :=
  bind (frame h (Nat.le_add_right ..) fun x => (hf x).mono (by omega))
theorem step {f : α → Prog Q R β} {P : β → ℕ → Prop} (h : Takes w p a) (l : a ≤ n) (hf : ∀ x, Cost w (f x) (n - a) P) : Cost w (p >>= f) n P :=
  bind (frame h l hf)
theorem each {k : ℕ} {f : Fin k → Prog Q R α} (hf : ∀ i, Takes w (f i) a) : Takes w (Common.each k f) (k * a) := by
  induction k with
  | zero => exact pure trivial
  | succ k ih => exact (seq (hf 0) fun _ => seq (ih fun i => hf i.succ) fun _ => pure (n := 0) trivial).mono (by ring_nf; rfl)
theorem each_sum {k : ℕ} {f : Fin k → Prog Q R α} {c : Fin k → ℕ} (hf : ∀ i, Takes w (f i) (c i)) : Takes w (Common.each k f) (∑ i, c i) := by
  induction k with
  | zero => exact pure trivial
  | succ k ih => exact (seq (hf 0) fun _ => seq (ih fun i => hf i.succ) fun _ => pure (n := 0) trivial).mono (by rw [Fin.sum_univ_succ]; rfl)
theorem mapM {f : ι → Prog Q R α} (hf : ∀ i, Takes w (f i) a) (l : List ι) : Takes w (l.mapM f) (l.length * a) := by
  induction l with
  | nil => exact pure trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact (seq (hf i) fun _ => seq ih fun _ => pure (n := 0) trivial).mono (by rw [List.length_cons]; ring_nf; rfl)
theorem forM {f : ι → Prog Q R Unit} (hf : ∀ i, Takes w (f i) a) (l : List ι) : Takes w (l.forM f) (l.length * a) := by
  induction l with
  | nil => exact pure trivial
  | cons i l ih => exact (seq (hf i) fun _ => ih).mono (by rw [List.length_cons]; ring_nf; rfl)
theorem foldlM {f : σ → ι → Prog Q R σ} (hf : ∀ s i, Takes w (f s i) a) (l : List ι) (s : σ) : Takes w (l.foldlM f s) (l.length * a) := by
  induction l generalizing s with
  | nil => exact pure trivial
  | cons i l ih => exact (seq (hf s i) fun s => ih s).mono (by rw [List.length_cons]; ring_nf; rfl)
/-- A host that answers each call within its weight keeps the budget. -/
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Takes w' (h x s) (w x)) (hp : Takes w p n) (s : σ) :
    Takes w' (p.serve h s) n := by
  induction p generalizing n s with
  | ret x => exact pure trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact bind (frame (hh x s) hp.1 fun r => ih r.1 (hp.2 r.1) r.2)
/-- With the weights 0 and 1 this is the count of marked calls. -/
theorem calls {o : Q → Bool} : Takes (fun x => (o x).toNat) p n ↔ Law.Calls o p n := by
  induction p generalizing n with
  | ret x => exact iff_of_true (pure trivial) trivial
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem lighter {v : Q → ℕ} (i : ∀ x, v x ≤ w x) (h : Takes w p n) : Takes v p n := by
  induction p generalizing n with
  | ret x => exact pure trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨(i x).trans h.1, fun r => (ih r (h.2 r)).mono (Nat.sub_le_sub_left (i x) _)⟩

variable {hash : Bytes → Prog Q R Out} {u : ℕ} (hh : ∀ x, Takes w (hash x) u)
include hh
theorem digest (pk : PK) (m : Bytes) : Takes w (Common.digest hash pk m) (2 * u) :=
  (seq (hh _) fun _ => seq (hh _) fun _ => pure (n := 0) trivial).mono (by omega)
theorem challengeOf (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Takes w (Common.challengeOf hash mu w1) (2 * u) :=
  (seq (hh _) fun _ => seq (hh _) fun _ => pure (n := 0) trivial).mono (by omega)
theorem accepts (ω : ℕ) (pk : PK) (m : Bytes) (sg : Sig) : Takes w (Common.accepts hash ω pk m sg) (4 * u) :=
  (seq (seq (seq (digest hh pk m) fun _ => seq (hh _) fun _ => pure (n := 0) trivial) fun _ => seq (hh _) fun _ => pure (n := 0) trivial)
    fun _ => pure (n := 0) trivial).mono (by omega)
end Cost

/-! ## Code that may end with an error -/
/-- The same, where `P` is asked of ordinary results alone. -/
def Pays (w : Q → ℕ) (x : ExceptT ε (Prog Q R) α) (n : ℕ) (P : α → ℕ → Prop) : Prop := Cost w x.run n fun r m => ∀ a, r = .ok a → P a m
namespace Pays
variable {x : ExceptT ε (Prog Q R) α} {P P' : α → ℕ → Prop} {a n : ℕ}
theorem mono (h : Pays w x a P) (l : a ≤ n) : Pays w x n P := Cost.mono h l
theorem imp (h : Pays w x n P) (i : ∀ x m, P x m → P' x m) : Pays w x n P' := Cost.imp h fun _ _ h a e => i _ _ (h a e)
theorem run (h : Pays w x n P) : Takes w x.run n := Cost.imp h fun _ _ _ => trivial
theorem pure {y : α} (h : P y n) : Pays w (Pure.pure y : ExceptT ε (Prog Q R) α) n P := Cost.pure fun _ e => by cases e; exact h
theorem throw (e : ε) : Pays w (throw e : ExceptT ε (Prog Q R) α) n P := Cost.pure fun _ e => nomatch e
theorem lift {p : Prog Q R α} (h : Cost w p n P) : Pays w (ExceptT.lift p : ExceptT ε (Prog Q R) α) n P :=
  Cost.map (h.imp fun _ _ h _ e => by cases e; exact h)
theorem bind {f : α → ExceptT ε (Prog Q R) β} {P : β → ℕ → Prop} (h : Pays w x n fun y m => Pays w (f y) m P) : Pays w (x >>= f) n P :=
  Cost.bind (Cost.imp h fun r _ h => by
    cases r with
    | ok y => exact h y rfl
    | error e => exact Cost.pure fun _ e => nomatch e)
theorem frame (h : Pays w x a fun _ _ => True) (l : a ≤ n) (hP : ∀ y, P y (n - a)) : Pays w x n P := Cost.frame h.run l fun _ y _ => hP y
theorem step {f : α → ExceptT ε (Prog Q R) β} {P : β → ℕ → Prop} (h : Pays w x a fun _ _ => True) (l : a ≤ n)
    (hf : ∀ y, Pays w (f y) (n - a) P) : Pays w (x >>= f) n P := bind (frame h l hf)
theorem forM {f : ι → ExceptT ε (Prog Q R) Unit} (hf : ∀ i, Pays w (f i) a fun _ _ => True) (l : List ι) :
    Pays w (l.forM f) (l.length * a) fun _ _ => True := by
  induction l with
  | nil => exact pure trivial
  | cons i l ih => exact bind (frame (hf i) (by rw [List.length_cons]; nlinarith) fun _ => ih.mono (by rw [List.length_cons, Nat.succ_mul]; omega))
theorem mapM {f : ι → ExceptT ε (Prog Q R) α} (hf : ∀ i, Pays w (f i) a fun _ _ => True) (l : List ι) :
    Pays w (l.mapM f) (l.length * a) fun _ _ => True := by
  induction l with
  | nil => exact pure trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact bind (frame (hf i) (by rw [List.length_cons]; nlinarith) fun _ =>
      bind ((ih.mono (by rw [List.length_cons, Nat.succ_mul]; omega)).imp fun _ _ _ => pure trivial))
end Pays

end RobustTables.Witness.Counts
