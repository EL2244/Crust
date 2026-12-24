import GyreHelped.Statement.Blame
import GyreHelped.Proof.Layer.Starts
/-! # The wrapped forger starts at most one attempt for each prepared attempt

The reduction starts a wrapped attempt only in `learn` on the digits, which `simEngine` calls when the last honest signer of
an attempt sends round 1. So each prepared attempt starts at most one wrapped attempt. The count is by a potential: the
number of prepared attempts with an honest signer that has not yet sent round 1. Preparing an attempt raises it by at most
one, the message that starts a wrapped attempt lowers it by one, and no step raises it otherwise. The steps keep one fact that
the count needs: an honest signer that has sent round 1 has a binding for it. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open Layer (Owes Owes.mono Owes.pure Owes.bind countP_set_add)

section Tools
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}

theorem leaves_bind' {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)

theorem leaves_all' {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact fun r => ih r

/-- A part that owes at most `n` with its results in `P`, then a part whose count may use the credit of such a result. -/
theorem owes_calls_leaves {Ψ : α → ℕ} {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {m n : ℕ}
    (hp : Owes o Ψ p n) (hl : Leaves P p) (hf : ∀ a, P a → (f a).Calls o (m + Ψ a)) : (p >>= f).Calls o (m + n) := by
  induction p generalizing n with
  | ret a => exact (hf a hl).mono (Nat.add_le_add_left hp _)
  | draw q k ih => exact fun x => ih x (hp x) (hl x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_left _ _), fun r => ?_⟩
    have := ih r (hp.2 r) (hl r)
    rwa [show m + n - (o x).toNat = m + (n - (o x).toNat) by have := hp.1; omega]

/-- **A served program, counted by a potential on the states of an invariant.** -/
theorem calls_serve_potential_inv {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k : ℕ} (I : σ → Prop) (Φ : σ → ℕ)
    (hI : ∀ x s, I s → Leaves (fun r => I r.2) (h x s))
    (hh : ∀ x s, I s → Owes o' (fun r => Φ r.2) (h x s) (k * (o x).toNat + Φ s)) {p : Prog Q R α} {m : ℕ}
    (hp : p.Calls o m) (s : σ) (hs : I s) : (p.serve h s).Calls o' (k * m + Φ s) := by
  induction p generalizing m s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (hp b) s hs
  | ask x f ih =>
    have := owes_calls_leaves (f := fun r => (f r.1).serve h r.2) (m := k * (m - (o x).toNat)) (hh x s hs) (hI x s hs)
      fun r hr => ih r.1 (hp.2 r.1) r.2 hr
    refine this.mono (le_of_eq ?_)
    rw [← add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hp.1]

/-- Replacing one entry of a list changes a sum by the entry that leaves and the entry that comes. -/
theorem sum_set_add {γ : Type} (f : γ → ℕ) {l : List γ} {n : ℕ} {x : γ} (h : l[n]? = some x) (y : γ) :
    ((l.set n y).map f).sum + f x = (l.map f).sum + f y := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega
end Tools

section Count
variable {N r : ℕ}
/-- Some honest signer of the batch has not yet sent round 1 of the attempt. -/
def waits (C S : Finset (Fin N)) (t : Attempt N r) : Bool := decide (∃ i ∈ S \ C, t.sent i .digits = none)
/-- The prepared attempts of a batch that wait for round 1. -/
def Batch.waiting (C : Finset (Fin N)) (B : Batch N r) : ℕ := B.attempts.countP (waits C B.S)
/-- The prepared attempts of all batches that wait for round 1. -/
def waiting (C : Finset (Fin N)) (st : State N r) : ℕ := (st.map (Batch.waiting C)).sum
/-- An honest signer that has sent round 1 of an attempt has a binding for it. -/
def SentUnder (st : State N r) : Prop :=
  ∀ B ∈ st, ∀ t ∈ B.attempts, ∀ i, (t.sent i .digits).isSome → (t.under i).isSome

theorem waiting_set {C : Finset (Fin N)} {st : State N r} {b : ℕ} {B B' : Batch N r} (h : st[b]? = some B)
    (hB : B'.waiting C ≤ B.waiting C) : waiting C (st.set b B') ≤ waiting C st := by
  have := sum_set_add (Batch.waiting C) h B'
  simp only [waiting] at this ⊢
  omega

theorem waiting_set_drop {C : Finset (Fin N)} {st : State N r} {b : ℕ} {B B' : Batch N r} (h : st[b]? = some B)
    (hB : B'.waiting C + 1 ≤ B.waiting C) : waiting C (st.set b B') + 1 ≤ waiting C st := by
  have := sum_set_add (Batch.waiting C) h B'
  simp only [waiting] at this ⊢
  omega

theorem waiting_set_add {C : Finset (Fin N)} {st : State N r} {b : ℕ} {B B' : Batch N r} (h : st[b]? = some B)
    (hB : B'.waiting C ≤ B.waiting C + 1) : waiting C (st.set b B') ≤ 1 + waiting C st := by
  have := sum_set_add (Batch.waiting C) h B'
  simp only [waiting] at this ⊢
  omega

theorem Batch.waiting_put {C : Finset (Fin N)} {B B' : Batch N r} {a : ℕ} {t t' : Attempt N r} (ht : B.attempts[a]? = some t)
    (hS : B'.S = B.S) (hA : B'.attempts = B.attempts.set a t') (hw : waits C B.S t' = true → waits C B.S t = true) :
    B'.waiting C ≤ B.waiting C := by
  have e := countP_set_add (waits C B.S) ht t'
  have l : (waits C B.S t').toNat ≤ (waits C B.S t).toNat := by
    cases h' : waits C B.S t'
    · exact Nat.zero_le _
    · rw [hw h']
  simp only [Batch.waiting, hS, hA] at e ⊢
  omega

theorem Batch.waiting_put_drop {C : Finset (Fin N)} {B B' : Batch N r} {a : ℕ} {t t' : Attempt N r}
    (ht : B.attempts[a]? = some t) (hS : B'.S = B.S) (hA : B'.attempts = B.attempts.set a t')
    (hw : waits C B.S t = true) (hw' : waits C B.S t' = false) : B'.waiting C + 1 ≤ B.waiting C := by
  have e := countP_set_add (waits C B.S) ht t'
  rw [hw, hw'] at e
  simp only [Batch.waiting, hS, hA, Bool.toNat_true, Bool.toNat_false] at e ⊢
  omega

theorem find_some {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r} (h : find st b a = some (B, t)) :
    st[b]? = some B ∧ B.attempts[a]? = some t := by
  unfold find at h
  cases hb : st[b]? with
  | none => simp [hb] at h
  | some B₀ =>
    rw [hb] at h
    cases ha : B₀.attempts[a]? with
    | none => simp [ha] at h
    | some t₀ =>
      simp only [ha, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, ha⟩
end Count

section Engine
variable (H : Bytes → Out) (expandA : Rho → Mat) {N r : ℕ}

/-- The mark of the calls that start a wrapped attempt. -/
abbrev startsWrapped : (W H expandA).Q ⊕ prep.Ask → Bool := Sum.elim (fun _ => false) Wrapped.Prep.Ask.isAttempt

variable {H expandA}

theorem calls_learn (Γ : Setting N) (id : ℕ × ℕ) (d : Vec 6 Fq) (msg : Bytes) (c : Fin 256 → ℤ) (k : Kept) (row : Row) :
    (learn H expandA Γ id d msg c k row).Calls (startsWrapped H expandA) 1 := by
  cases row
  · exact Prog.Calls.bind (a := 1) (b := 0) (Prog.Calls.call_one _) fun w => by cases w <;> trivial
  · exact Prog.Calls.bind (a := 0) (b := 1) (Prog.Calls.call_zero rfl _) fun w => by cases w <;> trivial
  · trivial
  · trivial

theorem calls_learn_ne (Γ : Setting N) (id : ℕ × ℕ) (d : Vec 6 Fq) (msg : Bytes) (c : Fin 256 → ℤ) (k : Kept) {row : Row}
    (h : row ≠ .digits) : (learn H expandA Γ id d msg c k row).Calls (startsWrapped H expandA) 0 := by
  cases row
  · exact absurd rfl h
  · exact Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.call_zero rfl _) fun w => by cases w <;> trivial
  · trivial
  · trivial

variable (Γ : Setting N) (held : Fin N → Vec 5 Fq)

theorem calls_send (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (msg : Bytes)
    (c : Fin 256 → ℤ) (k : Kept) : ((simEngine H expandA Γ held).send id B t j row msg c k).Calls (startsWrapped H expandA) 1 := by
  dsimp only [simEngine]
  split
  · exact Prog.Calls.bind (a := 1) (b := 0) (calls_learn Γ id t.d msg c k row) fun _ =>
      Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.pure _ 0) fun _ => Prog.Calls.pure _ 0
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind (a := 0) (b := 1) (Prog.Calls.pure _ 0) fun _ => Prog.Calls.pure _ 1

theorem calls_send_zero (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (msg : Bytes)
    (c : Fin 256 → ℤ) (k : Kept) (h : row ≠ .digits ∨ ¬ ∀ i ∈ B.S.erase j \ Γ.C, (t.sent i row).isSome) :
    ((simEngine H expandA Γ held).send id B t j row msg c k).Calls (startsWrapped H expandA) 0 := by
  dsimp only [simEngine]
  split
  · rename_i hc
    have hr : row ≠ .digits := by
      rcases h with h | h
      · exact h
      · exact absurd hc h
    exact Prog.Calls.bind (a := 0) (b := 0) (calls_learn_ne Γ id t.d msg c k hr) fun _ =>
      Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.pure _ 0) fun _ => Prog.Calls.pure _ 0
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.pure _ 0) fun _ => Prog.Calls.pure _ 0
end Engine

section Pays
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool}

/-- On every path the marked calls of the program and the credit `Ψ` of its result sum to at most `n`, and the result
meets `P`. -/
def Pays (o : Q → Bool) (Ψ : α → ℕ) (P : α → Prop) : Prog Q R α → ℕ → Prop
  | .ret a, n => Ψ a ≤ n ∧ P a
  | .draw _ k, n => ∀ b, Pays o Ψ P (k b) n
  | .ask x k, n => (o x).toNat ≤ n ∧ ∀ r, Pays o Ψ P (k r) (n - (o x).toNat)

variable {Ψ : α → ℕ} {P : α → Prop}

theorem Pays.owes {p : Prog Q R α} {n : ℕ} (h : Pays o Ψ P p n) : Owes o Ψ p n := by
  induction p generalizing n with
  | ret a => exact h.1
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem Pays.leaves {p : Prog Q R α} {n : ℕ} (h : Pays o Ψ P p n) : Leaves P p := by
  induction p generalizing n with
  | ret a => exact h.2
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h.2 r)

theorem Pays.mono {p : Prog Q R α} {a b : ℕ} (h : Pays o Ψ P p a) (hab : a ≤ b) : Pays o Ψ P p b := by
  induction p generalizing a b with
  | ret x => exact ⟨le_trans h.1 hab, h.2⟩
  | draw q k ih => exact fun x => ih x (h x) hab
  | ask x k ih => exact ⟨h.1.trans hab, fun r => ih r (h.2 r) (Nat.sub_le_sub_right hab _)⟩

theorem Pays.pure {a : α} {n : ℕ} (h : Ψ a ≤ n) (hP : P a) : Pays o Ψ P (Pure.pure a : Prog Q R α) n := ⟨h, hP⟩

theorem Pays.bind {Ψ : β → ℕ} {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {a b n : ℕ} (hp : p.Calls o a)
    (hf : ∀ x, Pays o Ψ P (f x) b) (l : a + b ≤ n) : Pays o Ψ P (p >>= f) n := by
  refine Pays.mono ?_ l
  clear l
  induction p generalizing a with
  | ret x => exact (hf x).mono (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]

theorem Pays.bind0 {Ψ : β → ℕ} {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (hp : p.Calls o 0)
    (hf : ∀ x, Pays o Ψ P (f x) n) : Pays o Ψ P (p >>= f) n := Pays.bind hp hf (by omega)
end Pays

section Keep
variable {N r : ℕ}
/-- An honest signer that has sent round 1 of the attempt has a binding for it. -/
def AttOK (t : Attempt N r) : Prop := ∀ i, (t.sent i .digits).isSome → (t.under i).isSome

theorem sentUnder_iff {st : State N r} : SentUnder st ↔ ∀ B ∈ st, ∀ t ∈ B.attempts, AttOK t := Iff.rfl

theorem sentUnder_set {st : State N r} {b : ℕ} {B B' : Batch N r} (hst : SentUnder st) (hb : st[b]? = some B)
    (hA : ∀ t ∈ B'.attempts, t ∈ B.attempts ∨ AttOK t) : SentUnder (st.set b B') := by
  intro B₀ h₀ t ht
  rcases List.mem_or_eq_of_mem_set h₀ with h | rfl
  · exact hst B₀ h t ht
  · rcases hA t ht with h | h
    · exact hst B (List.mem_of_getElem? hb) t h
    · exact h

theorem mem_put {B : Batch N r} {a : ℕ} {t t' : Attempt N r} (h : t ∈ (B.put a t').attempts) : t ∈ B.attempts ∨ t = t' :=
  List.mem_or_eq_of_mem_set h

theorem attOK_of {t t' : Attempt N r} (h : AttOK t) (hs : ∀ i, t'.sent i .digits = t.sent i .digits)
    (hu : t'.under = t.under) : AttOK t' := fun i hi => by rw [hu]; exact h i (by rw [← hs]; exact hi)

theorem sent_send_ne (t : Attempt N r) (j : Fin N) {row : Row} (m : Msg N r) (h : row ≠ .digits) (i : Fin N) :
    (t.send j row m).sent i .digits = t.sent i .digits := by
  unfold Attempt.send
  by_cases e : i = j
  · subst e; simp only [update_self]; exact update_of_ne (Ne.symm h) _ _
  · simp only [update_of_ne e]
end Keep

section Step
variable {N r : ℕ}

theorem keep_batch {C : Finset (Fin N)} {st : State N r} {b : ℕ} {B B' : Batch N r} (hz : SentUnder st)
    (hb : st[b]? = some B) (hS : B'.S = B.S) (hA : B'.attempts = B.attempts) :
    waiting C (st.set b B') ≤ waiting C st ∧ SentUnder (st.set b B') := by
  refine ⟨waiting_set hb (le_of_eq ?_), sentUnder_set hz hb fun t ht => Or.inl (hA ▸ ht)⟩
  simp only [Batch.waiting, hS, hA]

theorem keep_put {C : Finset (Fin N)} {st : State N r} {b a : ℕ} {B B' : Batch N r} {t t' : Attempt N r}
    (hz : SentUnder st) (hb : st[b]? = some B) (ha : B.attempts[a]? = some t) (hS : B'.S = B.S)
    (hA : B'.attempts = B.attempts.set a t') (hs : ∀ i, t'.sent i .digits = t.sent i .digits) (hu : t'.under = t.under) :
    waiting C (st.set b B') ≤ waiting C st ∧ SentUnder (st.set b B') := by
  refine ⟨waiting_set hb (Batch.waiting_put ha hS hA fun h => ?_), sentUnder_set hz hb fun t₀ ht₀ => ?_⟩
  · simpa only [waits, hs] using h
  · rw [hA] at ht₀
    rcases List.mem_or_eq_of_mem_set ht₀ with h | rfl
    · exact Or.inl h
    · exact Or.inr (attOK_of (hz B (List.mem_of_getElem? hb) t (List.mem_of_getElem? ha)) hs hu)


theorem pays_keep_batch {Q : Type} {R : Q → Type} {o : Q → Bool} {γ κ : Type} {C : Finset (Fin N)} {st : State N r} {b : ℕ}
    {B B' : Batch N r} (y : γ) (k : κ) (hz : SentUnder st) (hb : st[b]? = some B) (hS : B'.S = B.S)
    (hA : B'.attempts = B.attempts) :
    Pays o (fun r : γ × State N r × κ => waiting C r.2.1) (fun r => SentUnder r.2.1)
      (Pure.pure (y, st.set b B', k) : Prog Q R _) (waiting C st) :=
  Pays.pure (keep_batch (C := C) hz hb hS hA).1 (keep_batch (C := C) hz hb hS hA).2

theorem pays_keep_put {Q : Type} {R : Q → Type} {o : Q → Bool} {γ κ : Type} {C : Finset (Fin N)} {st : State N r}
    {b a : ℕ} {B B' : Batch N r} {t t' : Attempt N r} (y : γ) (k : κ) (hz : SentUnder st) (hb : st[b]? = some B)
    (ha : B.attempts[a]? = some t) (hS : B'.S = B.S) (hA : B'.attempts = B.attempts.set a t')
    (hs : ∀ i, t'.sent i .digits = t.sent i .digits) (hu : t'.under = t.under) :
    Pays o (fun r : γ × State N r × κ => waiting C r.2.1) (fun r => SentUnder r.2.1)
      (Pure.pure (y, st.set b B', k) : Prog Q R _) (waiting C st) :=
  Pays.pure (keep_put (C := C) hz hb ha hS hA hs hu).1 (keep_put (C := C) hz hb ha hS hA hs hu).2

variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (held : Fin N → Vec 5 Fq)

theorem calls_load (S : Finset (Fin N)) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) :
    ((simEngine H expandA Γ held).load S sg co).Calls (startsWrapped H expandA) 0 := by
  dsimp only [simEngine]
  exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _

theorem calls_prepare (id : ℕ × ℕ) (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
    (k : Kept) : ((simEngine H expandA Γ held).prepare id B d sg co k).Calls (startsWrapped H expandA) 0 := by
  dsimp only [simEngine]
  exact Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.call_zero rfl _) fun _ =>
    Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _

theorem parties_pays (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × Kept) (hz : SentUnder z.1) :
    Pays (startsWrapped H expandA) (fun r => waiting Γ.C r.2.1) (fun r => SentUnder r.2.1)
      (parties (fun y => call (R := Below H expandA) (Sum.inl y)) Γ (simEngine H expandA Γ held) x z)
      (1 * (Sum.elim (fun _ => false) Ask.isPrepare x).toNat + waiting Γ.C z.1) := by
  obtain ⟨st, k⟩ := z
  rcases x with y | x
  · exact Empty.elim y
  cases x with
  | batch S honest sg co =>
    simp only [parties, Sum.elim_inr, Ask.isPrepare, Bool.toNat_false, mul_zero, zero_add]
    split
    · exact Pays.pure le_rfl hz
    · refine Pays.bind0 (Prog.Calls.sample _ _) fun _ => Pays.bind0 (Prog.Calls.sample _ _) fun _ => ?_
      refine Pays.bind0 (calls_load H expandA Γ held _ _ _) fun pub => Pays.pure ?_ ?_
      · simp [waiting, Batch.waiting]
      · intro B hB t ht
        rcases List.mem_append.1 hB with h | h
        · exact hz B h t ht
        · simp only [List.mem_singleton] at h; subst h; simp at ht
  | prepare b d sg co =>
    simp only [parties, Sum.elim_inr, Ask.isPrepare, Bool.toNat_true, mul_one]
    split
    · rename_i B hB
      split
      · refine Pays.bind0 (Prog.Calls.sample _ _) fun _ => Pays.bind0 (Prog.Calls.sample _ _) fun _ => ?_
        refine Pays.bind0 (calls_prepare H expandA Γ held _ _ _ _ _ _) fun pe => ?_
        obtain ⟨pub, e⟩ := pe
        refine Pays.pure ?_ ?_
        · refine waiting_set_add hB ?_
          simp only [Batch.waiting, List.countP_append]
          exact Nat.add_le_add_left ((List.countP_le_length).trans (by simp)) _
        · refine sentUnder_set hz hB fun t ht => ?_
          rcases List.mem_append.1 ht with h | h
          · exact Or.inl h
          · simp only [List.mem_singleton] at h; subst h; exact Or.inr fun i hi => by simp at hi
      · exact Pays.pure (Nat.le_add_left _ _) hz
    · exact Pays.pure (Nat.le_add_left _ _) hz
  | request b β =>
    simp only [parties, Sum.elim_inr, Ask.isPrepare, Bool.toNat_false, mul_zero, zero_add]
    split
    · rename_i B hB
      split
      · have := keep_batch (C := Γ.C) hz hB (B' := { B with requests := β :: B.requests }) rfl rfl
        exact Pays.pure this.1 this.2
      · exact Pays.pure le_rfl hz
    · exact Pays.pure le_rfl hz
  | bind b j β =>
    simp only [parties, Sum.elim_inr, Ask.isPrepare, Bool.toNat_false, mul_zero, zero_add]
    split
    · rename_i B hB
      split
      · have := keep_batch (C := Γ.C) hz hB (B' := { B with bindings := update B.bindings j (β :: B.bindings j) }) rfl rfl
        exact Pays.pure this.1 this.2
      · exact Pays.pure le_rfl hz
    · exact Pays.pure le_rfl hz
  | start b a β =>
    simp only [parties, Sum.elim_inr, Ask.isPrepare, Bool.toNat_false, mul_zero, zero_add]
    split
    · rename_i B t heq
      obtain ⟨hb, ha⟩ := find_some heq
      split
      · have := keep_put (C := Γ.C) hz hb ha (B' := B.put a { t with started := some β }) rfl rfl (fun _ => rfl) rfl
        exact Pays.pure this.1 this.2
      · exact Pays.pure le_rfl hz
    · exact Pays.pure le_rfl hz
  | first b a j =>
    simp only [parties, Sum.elim_inr, Ask.isPrepare, Bool.toNat_false, mul_zero, zero_add]
    split
    · rename_i B t heq
      obtain ⟨hb, ha⟩ := find_some heq
      split
      · rename_i β hβ
        split
        · rename_i hc
          have hok := hz B (List.mem_of_getElem? hb) t (List.mem_of_getElem? ha)
          have hsj : t.sent j .digits = none := by
            cases h : t.sent j .digits with
            | none => rfl
            | some _ =>
              have := hok j (by simp [h])
              rw [hc.2.2.1] at this
              simp at this
          have hwt : waits Γ.C B.S t = true := decide_eq_true ⟨j, hc.1, hsj⟩
          have ok' : ∀ m : Msg N r, SentUnder (st.set b { B.put a { t.send j .digits m with
              under := update t.under j (some β) } with top := update B.top j (max (B.top j) (a + 1)) }) := by
            intro m
            refine sentUnder_set hz hb fun t₀ ht₀ => ?_
            rcases List.mem_or_eq_of_mem_set ht₀ with h | rfl
            · exact Or.inl h
            · refine Or.inr fun i hi => ?_
              by_cases e : i = j
              · subst e; simp
              · simp only [Attempt.send, update_of_ne e] at hi ⊢
                exact hok i hi
          by_cases hall : ∀ i ∈ B.S.erase j \ Γ.C, (t.sent i .digits).isSome
          · have key : ∀ m : Msg N r, waiting Γ.C (st.set b { B.put a { t.send j .digits m with
                under := update t.under j (some β) } with top := update B.top j (max (B.top j) (a + 1)) }) + 1 ≤
                waiting Γ.C st := by
              intro m
              refine waiting_set_drop hb (Batch.waiting_put_drop ha rfl rfl hwt ?_)
              refine decide_eq_false fun ⟨i, hi, e⟩ => ?_
              by_cases e' : i = j
              · subst e'; simp [Attempt.send] at e
              · have := hall i (mem_sdiff.2 ⟨mem_erase.2 ⟨e', (mem_sdiff.1 hi).1⟩, (mem_sdiff.1 hi).2⟩)
                simp only [Attempt.send, update_of_ne e'] at e
                rw [e] at this
                simp at this
            refine Pays.bind (a := 1) (b := waiting Γ.C st - 1) (calls_send Γ held _ _ _ _ _ _ _ _) ?_ ?_
            · rintro ⟨m, e⟩
              exact Pays.pure (Nat.le_sub_of_add_le (key m)) (ok' m)
            · have := key 0
              omega
          · refine Pays.bind0 (calls_send_zero Γ held _ _ _ _ _ _ _ _ (Or.inr hall)) ?_
            rintro ⟨m, e⟩
            exact Pays.pure (waiting_set hb (Batch.waiting_put ha rfl rfl fun _ => hwt)) (ok' m)
        · exact Pays.pure le_rfl hz
      · exact Pays.pure le_rfl hz
    · exact Pays.pure le_rfl hz
  | second b a i s₁ =>
    simp only [parties, Sum.elim_inr, Ask.isPrepare, Bool.toNat_false, mul_zero, zero_add]
    split
    · rename_i B t heq
      obtain ⟨hb, ha⟩ := find_some heq
      split
      · split
        · split
          · refine Pays.bind0 (calls_send_zero Γ held _ _ _ _ _ _ _ _ (Or.inl (by decide))) ?_
            rintro ⟨m₂, e⟩
            refine Pays.bind0 (calls_send_zero Γ held _ _ _ _ _ _ _ _ (Or.inl (by decide))) ?_
            rintro ⟨m₃, e'⟩
            exact pays_keep_put _ _ hz hb ha rfl rfl
              (fun k => by rw [sent_send_ne _ _ _ (by decide), sent_send_ne _ _ _ (by decide)]; rfl) rfl
          · exact pays_keep_batch _ _ hz hb rfl rfl
        · exact Pays.pure le_rfl hz
      · exact Pays.pure le_rfl hz
    · exact Pays.pure le_rfl hz
  | third b a i s₂ s₃ =>
    simp only [parties, Sum.elim_inr, Ask.isPrepare, Bool.toNat_false, mul_zero, zero_add]
    split
    · rename_i B t heq
      obtain ⟨hb, ha⟩ := find_some heq
      split
      · split
        · split
          · split
            · refine Pays.bind0 (calls_send_zero Γ held _ _ _ _ _ _ _ _ (Or.inl (by decide))) ?_
              rintro ⟨m₄, e⟩
              exact pays_keep_put _ _ hz hb ha rfl rfl (fun k => by rw [sent_send_ne _ _ _ (by decide)]; rfl) rfl
            · exact pays_keep_put _ _ hz hb ha rfl rfl (fun k => rfl) rfl
          · exact pays_keep_batch _ _ hz hb rfl rfl
        · exact Pays.pure le_rfl hz
      · exact Pays.pure le_rfl hz
    · exact Pays.pure le_rfl hz
  | fourth b a i s₄ =>
    simp only [parties, Sum.elim_inr, Ask.isPrepare, Bool.toNat_false, mul_zero, zero_add]
    split
    · rename_i B t heq
      obtain ⟨hb, ha⟩ := find_some heq
      split
      · split
        · split
          · exact pays_keep_put _ _ hz hb ha rfl rfl (fun k => rfl) rfl
          · exact pays_keep_batch _ _ hz hb rfl rfl
        · exact Pays.pure le_rfl hz
      · exact Pays.pure le_rfl hz
    · exact Pays.pure le_rfl hz
  | deliver b a row j m =>
    simp only [parties, Sum.elim_inr, Ask.isPrepare, Bool.toNat_false, mul_zero, zero_add]
    split
    · rename_i B t heq
      obtain ⟨hb, ha⟩ := find_some heq
      split
      · split
        · split
          · exact pays_keep_put _ _ hz hb ha rfl rfl (fun k => rfl) rfl
          · exact pays_keep_batch _ _ hz hb rfl rfl
        · exact Pays.pure le_rfl hz
      · exact Pays.pure le_rfl hz
    · exact Pays.pure le_rfl hz
end Step

/-- **The wrapped forger starts at most one attempt for each prepared attempt.** -/
theorem startsFew : StartsFew := by
  intro H expandA N r T nb n F hF pk
  have first : ((F.first pk).via fun y => call (R := Below H expandA) (Sum.inl y)).Calls (startsWrapped H expandA) 0 :=
    Prog.Calls.via (o := fun _ : (W H expandA).Q => false) (o' := startsWrapped H expandA) (k := 0)
      (fun _ => Prog.Calls.call_zero rfl _) (Prog.Calls.none _ 0)
  refine Prog.Calls.bind_le first (fun r => ?_) (le_of_eq (zero_add n))
  obtain ⟨C, x⟩ := r
  refine Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.sample_bind fun held => Prog.Calls.map ?_)
  have := calls_serve_potential_inv (k := 1) (fun z : State N r × Kept => SentUnder z.1) (fun z => waiting C z.1)
    (fun x z hz => (parties_pays H expandA ⟨H, pk.1, pk.2, T, C⟩ held x z hz).leaves)
    (fun x z hz => (parties_pays H expandA ⟨H, pk.1, pk.2, T, C⟩ held x z hz).owes)
    ((hF x fun j => if j ∈ C then some (held j) else none).2) (([], ⟨0, 0, 0, 0, fun _ _ => none⟩) : State N r × Kept) (by intro B hB; simp at hB)
  simpa [waiting] using this
end GyreHelped.Blame
