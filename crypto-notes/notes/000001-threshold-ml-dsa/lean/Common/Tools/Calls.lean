import Common.Tools.Prog
/-! # Counting calls

Rules for `Prog.Calls`, the bound on marked calls along every path: under binds, loops, and hosts whose answers make a
bounded number of calls of their own. -/
noncomputable section
namespace Common
open Classical Finset Function
variable {Q Q' α β σ ι : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ} {o : Q → Bool} {o' : Q' → Bool}

namespace Prog.Calls
theorem mono {p : Prog Q R α} {a b : ℕ} (h : p.Calls o a) (hab : a ≤ b) : p.Calls o b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h x) hab
  | ask x k ih => exact ⟨h.1.trans hab, fun r => ih r (h.2 r) (Nat.sub_le_sub_right hab _)⟩
theorem pure (a : α) (m : ℕ) : (Pure.pure a : Prog Q R α).Calls o m := trivial
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : p.Calls o a) (hf : ∀ x, (f x).Calls o b) :
    (p >>= f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact mono (hf x) (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]
/-- The form for a goal whose count is given. -/
theorem bind_le {p : Prog Q R α} {f : α → Prog Q R β} {a b m : ℕ} (hp : p.Calls o a) (hf : ∀ x, (f x).Calls o b)
    (l : a + b ≤ m) : (p >>= f).Calls o m := (hp.bind hf).mono l
theorem map {p : Prog Q R α} {f : α → β} {a : ℕ} (hp : p.Calls o a) : (f <$> p).Calls o a := by
  have := bind (f := fun x => Pure.pure (f x)) hp (fun x => pure (f x) 0)
  simpa using this
theorem of_map {p : Prog Q R α} {f : α → β} {a : ℕ} (hp : (f <$> p).Calls o a) : p.Calls o a := by
  induction p generalizing a with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem call (x : Q) : (Common.call x : Prog Q R (R x)).Calls o (o x).toNat := ⟨le_rfl, fun _ => trivial⟩
theorem call_one (x : Q) : (Common.call x : Prog Q R (R x)).Calls o 1 := (call x).mono (Bool.toNat_le _)
theorem call_zero {x : Q} (h : o x = false) (m : ℕ) : (Common.call x : Prog Q R (R x)).Calls o m :=
  (call x).mono (by simp [h])
theorem sample (p : PMF α) (m : ℕ) : (Common.sample p : Prog Q R α).Calls o m := fun _ => trivial
theorem sample_bind {p : PMF α} {f : α → Prog Q R β} {m : ℕ} (hf : ∀ x, (f x).Calls o m) :
    (Common.sample p >>= f).Calls o m := hf
theorem ite {c : Prop} [Decidable c] {p p' : Prog Q R α} {m : ℕ} (h : p.Calls o m) (h' : p'.Calls o m) :
    (if c then p else p').Calls o m := by split <;> assumption
theorem each {f : Fin n → Prog Q R α} {a : ℕ} (hf : ∀ i, (f i).Calls o a) : (Common.each n f).Calls o (n * a) := by
  induction n with
  | zero => exact pure _ _
  | succ n ih =>
    rw [show (n + 1) * a = a + (n * a + 0) by ring]
    exact bind (hf 0) fun _ => bind (ih fun i => hf i.succ) fun _ => pure _ _
theorem firstSome {p : Prog Q R (Option α)} {a : ℕ} (hp : p.Calls o a) (L : ℕ) :
    (Common.firstSome p L).Calls o (L * a) := by
  induction L with
  | zero => exact pure _ _
  | succ L ih => exact hp.bind_le (b := L * a) (fun x => by cases x; exacts [ih, pure _ _]) (by ring_nf; rfl)
/-- A smaller mark counts fewer calls. -/
theorem of_le {o₁ o₂ : Q → Bool} (h : ∀ x, o₁ x → o₂ x) {p : Prog Q R α} {a : ℕ} (hp : p.Calls o₂ a) : p.Calls o₁ a := by
  induction p generalizing a with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih =>
    have e : (o₁ x).toNat ≤ (o₂ x).toNat := by have := h x; cases _ : o₁ x <;> cases _ : o₂ x <;> simp_all
    exact ⟨e.trans hp.1, fun r => (ih r (hp.2 r)).mono (Nat.sub_le_sub_left e _)⟩
/-- Counts of two marks add up to a count of their union. -/
theorem or {o₁ o₂ : Q → Bool} {p : Prog Q R α} {a b : ℕ} (h₁ : p.Calls o₁ a) (h₂ : p.Calls o₂ b) :
    p.Calls (fun x => o₁ x || o₂ x) (a + b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h₁ x) (h₂ x)
  | ask x k ih =>
    have e₁ := h₁.1; have e₂ := h₂.1
    have e : (o₁ x || o₂ x).toNat ≤ (o₁ x).toNat + (o₂ x).toNat ∧ (o₁ x).toNat ≤ (o₁ x || o₂ x).toNat ∧
        (o₂ x).toNat ≤ (o₁ x || o₂ x).toNat ∧ (o₁ x || o₂ x).toNat ≤ 1 := by cases o₁ x <;> cases o₂ x <;> simp
    refine ⟨show (o₁ x || o₂ x).toNat ≤ a + b by omega, fun r => ?_⟩
    cases h : o₁ x
    · exact (ih r (h₁.2 r) (h₂.2 r)).mono (by simp only [h, Bool.false_or, Bool.toNat_false] at *; omega)
    · exact (ih r (h₁.2 r) (h₂.2 r)).mono (by simp only [h, Bool.true_or, Bool.toNat_true] at *; omega)
/-- With no mark, nothing counts. -/
theorem none (p : Prog Q R α) (m : ℕ) : p.Calls (fun _ => false) m := by
  induction p with
  | ret x => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨Nat.zero_le _, ih⟩
theorem law {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) : Law.Calls o p m := by
  induction p generalizing m with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩

/-- The host answers a call of the class `c i` by at most `k i` marked calls, and the program makes at most `m i` calls of
that class. -/
theorem serve_sum (I : Finset ι) (c : ι → Q → Bool) (k : ι → ℕ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Calls o' (∑ i ∈ I, k i * (c i x).toNat)) {p : Prog Q R α} {m : ι → ℕ}
    (hp : ∀ i ∈ I, p.Calls (c i) (m i)) (s : σ) : (p.serve h s).Calls o' (∑ i ∈ I, k i * m i) := by
  induction p generalizing m s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (fun i hi => hp i hi b) s
  | ask x f ih =>
    refine bind_le (hh x s) (fun r => ih r.1 (fun i hi => (hp i hi).2 r.1) r.2) ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => by rw [← Nat.mul_add, Nat.add_sub_cancel' (hp i hi).1]
/-- The host makes at most `k` marked calls for a call that `o` marks, and none for another. -/
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k m : ℕ} (hh : ∀ x s, (h x s).Calls o' (k * (o x).toNat))
    {p : Prog Q R α} (hp : p.Calls o m) (s : σ) : (p.serve h s).Calls o' (k * m) := by
  simpa using serve_sum (o' := o') {()} (fun _ => o) (fun _ => k) (by simpa using hh) (m := fun _ => m) (fun _ _ => hp) s
/-- Two classes of calls, such as hash queries and signing queries. -/
theorem serve_two {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k k' m m' : ℕ}
    (hh : ∀ x s, (h x s).Calls o' (if o x then k else k')) {p : Prog Q R α} (hp : p.Calls o m)
    (hp' : p.Calls (!o ·) m') (s : σ) : (p.serve h s).Calls o' (k * m + k' * m') := by
  have := serve_sum (o' := o') (univ : Finset Bool) (fun b x => if b then o x else !o x) (fun b => if b then k else k')
    (h := h) (fun x s => by have := hh x s; cases e : o x <;> simpa [e] using this)
    (p := p) (m := fun b => if b then m else m') (fun b _ => by cases b <;> simpa) s
  simpa using this
theorem via {g : (x : Q) → Prog Q' R' (R x)} {k m : ℕ} (hg : ∀ x, (g x).Calls o' (k * (o x).toNat))
    {p : Prog Q R α} (hp : p.Calls o m) : (p.via g).Calls o' (k * m) := by
  have := serve (h := fun x (s : Unit) => (·, s) <$> g x) (fun x _ => (hg x).map) hp ()
  rw [serve_still] at this
  exact this.of_map
theorem via_two {g : (x : Q) → Prog Q' R' (R x)} {k k' m m' : ℕ} (hg : ∀ x, (g x).Calls o' (if o x then k else k'))
    {p : Prog Q R α} (hp : p.Calls o m) (hp' : p.Calls (!o ·) m') : (p.via g).Calls o' (k * m + k' * m') := by
  have := serve_two (h := fun x (s : Unit) => (·, s) <$> g x) (fun x _ => (hg x).map) hp hp' ()
  rw [serve_still] at this
  exact this.of_map

/-! ## The verifier and the stock signer -/
variable {hash : Bytes → Prog Q R Out} {k : ℕ} (hh : ∀ x, (hash x).Calls o k)
include hh
theorem digest (pk : PK) (m : Bytes) : (Common.digest hash pk m).Calls o (2 * k) :=
  bind_le (hh _) (fun _ => bind (hh _) fun _ => pure _ 0) (by omega)
theorem recompute (pk : PK) (m : Bytes) (sg : Sig) : (Common.recompute hash pk m sg).Calls o (3 * k) :=
  bind_le (digest hh pk m) (fun _ => bind (hh _) fun _ => pure _ 0) (by omega)
theorem verify (pk : PK) (m : Bytes) (sg : Sig) : (Common.verify hash pk m sg).Calls o (4 * k) :=
  bind_le (recompute hh pk m sg) (fun _ => bind (hh _) fun _ => pure _ 0) (by omega)
theorem accepts (ω : ℕ) (pk : PK) (m : Bytes) (sg : Sig) : (Common.accepts hash ω pk m sg).Calls o (4 * k) :=
  bind_le (verify hh pk m sg) (fun _ => pure _ 0) (by omega)
theorem challengeOf (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : (Common.challengeOf hash mu w1).Calls o (2 * k) :=
  bind_le (hh _) (fun _ => bind (hh _) fun _ => pure _ 0) (by omega)
theorem attempt (ω : ℕ) (A : Mat) (s : Pair) (mu : Bytes) : (Stock.attempt hash ω A s mu).Calls o (2 * k) :=
  sample_bind fun _ => bind_le (challengeOf hh _ _) (fun _ => pure _ 0) (by omega)
theorem sign (ω L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) : (Stock.sign hash ω L a s m).Calls o ((2 * L + 2) * k) :=
  bind_le (digest hh _ m) (fun _ => firstSome (attempt hh ω _ s _) L) (by ring_nf; rfl)
end Prog.Calls
end Common
