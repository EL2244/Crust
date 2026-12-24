import GyreHelped.Statement.Layer
import Common.Tools.Calls
/-! # The online forger starts at most one attempt for each hand-off

The reduction asks the online game for an attempt only at the message of round 1 that makes the round sum, which is the
last message of round 1 that the honest signers of a nonce send. So each nonce starts at most one attempt, and there are at
most as many nonces as hand-offs. The count is by a potential on the state of the reduction: the number of nonces with an
honest signer that has not yet sent round 1. A hand-off raises it by at most one, the message that starts an attempt lowers
it by one, and no step raises it otherwise. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common

/-! ## Counts that depend on the result -/

section Owes
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}

/-- On every path the marked calls of the program and the credit `Ψ` of its result sum to at most `n`. -/
def Owes (o : Q → Bool) (Ψ : α → ℕ) : Prog Q R α → ℕ → Prop
  | .ret a, n => Ψ a ≤ n
  | .draw _ k, n => ∀ b, Owes o Ψ (k b) n
  | .ask x k, n => (o x).toNat ≤ n ∧ ∀ r, Owes o Ψ (k r) (n - (o x).toNat)

theorem Owes.mono {Ψ : α → ℕ} {p : Prog Q R α} {a b : ℕ} (h : Owes o Ψ p a) (hab : a ≤ b) : Owes o Ψ p b := by
  induction p generalizing a b with
  | ret x => exact le_trans h hab
  | draw q k ih => exact fun x => ih x (h x) hab
  | ask x k ih => exact ⟨h.1.trans hab, fun r => ih r (h.2 r) (Nat.sub_le_sub_right hab _)⟩

theorem Owes.pure {Ψ : α → ℕ} {a : α} {n : ℕ} (h : Ψ a ≤ n) : Owes o Ψ (Pure.pure a : Prog Q R α) n := h

/-- A first part with at most `a` marked calls, then a part that owes at most `b`. -/
theorem Owes.bind {Ψ : β → ℕ} {p : Prog Q R α} {f : α → Prog Q R β} {a b n : ℕ} (hp : p.Calls o a)
    (hf : ∀ x, Owes o Ψ (f x) b) (l : a + b ≤ n) : Owes o Ψ (p >>= f) n := by
  refine Owes.mono ?_ l
  clear l
  induction p generalizing a with
  | ret x => exact (hf x).mono (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]

/-- A part that owes at most `n`, then a part whose count may use the credit of the first result. -/
theorem Owes.calls {Ψ : α → ℕ} {p : Prog Q R α} {f : α → Prog Q R β} {m n : ℕ} (hp : Owes o Ψ p n)
    (hf : ∀ a, (f a).Calls o (m + Ψ a)) : (p >>= f).Calls o (m + n) := by
  induction p generalizing n with
  | ret a => exact (hf a).mono (Nat.add_le_add_left hp _)
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_left _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show m + n - (o x).toNat = m + (n - (o x).toNat) by have := hp.1; omega]

/-- **A served program, counted by a potential.** Let each answer of the host make at most `k` marked calls for a call
that `o` marks, plus the drop in `Φ`. Then a program with at most `m` such calls, served from `s`, makes at most `k m + Φ s`. -/
theorem calls_serve_potential {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k : ℕ} (Φ : σ → ℕ)
    (hh : ∀ x s, Owes o' (fun r => Φ r.2) (h x s) (k * (o x).toNat + Φ s)) {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m)
    (s : σ) : (p.serve h s).Calls o' (k * m + Φ s) := by
  induction p generalizing m s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (hp b) s
  | ask x f ih =>
    have := (hh x s).calls (f := fun r => (f r.1).serve h r.2) (m := k * (m - (o x).toNat)) fun r => ih r.1 (hp.2 r.1) r.2
    refine this.mono (le_of_eq ?_)
    rw [← add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hp.1]
end Owes

/-- Replacing one entry of a list changes a count by the entry that leaves and the entry that comes. -/
theorem countP_set_add {α : Type} (P : α → Bool) {l : List α} {n : ℕ} {r : α} (h : l[n]? = some r) (r' : α) :
    (l.set n r').countP P + (P r).toNat = l.countP P + (P r').toNat := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.countP_cons]
      cases P a <;> cases P r' <;> simp
    | succ n =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      simp only [List.set_cons_succ, List.countP_cons]
      omega

/-! ## The reduction -/

section Simulator
variable (H : Bytes → Out) (expandA : Rho → Mat) {L : LockField} {N : ℕ}

/-- The mark of the calls that start an attempt in the online game. -/
abbrev startsAttempt : (W H expandA).Q ⊕ Online.Ask → Bool := Sum.elim (fun _ => false) Online.Ask.isAttempt

/-- Some honest signer of the nonce has not yet sent round 1. -/
def SimNonce.waits (C : Finset (Fin N)) (r : SimNonce L N) : Bool := decide (∃ i ∈ r.S \ C, r.msg1 i = none)

/-- The number of nonces with an honest signer that has not yet sent round 1. -/
def Sim.waiting (C : Finset (Fin N)) (st : Sim L N) : ℕ := st.nonces.countP (SimNonce.waits C)

variable {H expandA}

/-- A nonce that waits after a change waited before it, so the count does not rise. -/
theorem waiting_set_le {C : Finset (Fin N)} {st : Sim L N} {n : ℕ} {r r' : SimNonce L N} (h : st.nonces[n]? = some r)
    (hw : ∀ i ∈ r'.S \ C, r'.msg1 i = none → ∃ i ∈ r.S \ C, r.msg1 i = none)
    (tb : D3 × Fin N × L.F → Option (Fin 640 → Fq)) :
    Sim.waiting C ⟨st.nonces.set n r', tb⟩ ≤ Sim.waiting C st := by
  have e := countP_set_add (SimNonce.waits C) h r'
  have l : (SimNonce.waits C r').toNat ≤ (SimNonce.waits C r).toNat := by
    by_cases w : ∃ i ∈ r'.S \ C, r'.msg1 i = none
    · obtain ⟨i, hi, e⟩ := w
      have : SimNonce.waits C r = true := decide_eq_true (hw i hi e)
      rw [this]; exact Bool.toNat_le _
    · have : SimNonce.waits C r' = false := decide_eq_false w
      rw [this]; exact Nat.zero_le _
  simp only [Sim.waiting] at e ⊢
  omega

/-- The message that makes round 1 sum ends the wait of its nonce. -/
theorem waiting_set_drop {C : Finset (Fin N)} {st : Sim L N} {n : ℕ} {r r' : SimNonce L N} (h : st.nonces[n]? = some r)
    (hw : ∃ i ∈ r.S \ C, r.msg1 i = none) (hw' : ∀ i ∈ r'.S \ C, r'.msg1 i ≠ none)
    (tb : D3 × Fin N × L.F → Option (Fin 640 → Fq)) :
    Sim.waiting C ⟨st.nonces.set n r', tb⟩ + 1 ≤ Sim.waiting C st := by
  have e := countP_set_add (SimNonce.waits C) h r'
  have a : SimNonce.waits C r = true := decide_eq_true hw
  have b : SimNonce.waits C r' = false := decide_eq_false fun ⟨i, hi, e⟩ => hw' i hi e
  rw [a, b] at e
  simp only [Sim.waiting, Bool.toNat_true, Bool.toNat_false] at e ⊢
  omega

/-- A part with no marked call, then a part that owes at most `n`. -/
theorem owes_bind0 {α β : Type} {Ψ : β → ℕ} {p : SimProg H expandA α} {f : α → SimProg H expandA β} {n : ℕ}
    (hp : p.Calls (startsAttempt H expandA) 0) (hf : ∀ x, Owes (startsAttempt H expandA) Ψ (f x) n) :
    Owes (startsAttempt H expandA) Ψ (p >>= f) n := Owes.bind hp hf (by omega)

/-- A step that keeps the signers and the messages of round 1 of a nonce does not raise the count. -/
theorem owes_set {β : Type} {C : Finset (Fin N)} {st : Sim L N} {n : ℕ} {r r' : SimNonce L N} (h : st.nonces[n]? = some r)
    (hS : r'.S = r.S) (hm : r'.msg1 = r.msg1) {b : β} {tb : D3 × Fin N × L.F → Option (Fin 640 → Fq)} :
    Owes (startsAttempt H expandA) (fun u : β × Sim L N => Sim.waiting C u.2)
      (pure (b, ⟨st.nonces.set n r', tb⟩) : SimProg H expandA _) (Sim.waiting C st) :=
  Owes.pure (waiting_set_le h (fun i hi e => ⟨i, hS ▸ hi, hm ▸ e⟩) tb)

/-- An ask of the online game that is no attempt is not marked. -/
theorem calls_online (x : Online.Ask) (h : x.isAttempt = false) :
    (call (R := Two (W H expandA).R Online.Ask.Reply) (Sum.inr x) : SimProg H expandA _).Calls
      (startsAttempt H expandA) 0 :=
  Prog.Calls.call_zero (Q := (W H expandA).Q ⊕ Online.Ask) (R := Two (W H expandA).R Online.Ask.Reply)
    (x := Sum.inr x) h 0

/-- The digest under the fixed hash calls nothing. -/
theorem calls_digest (pk : PK) (msg : Bytes) :
    (digest (fun x => (pure (H x) : SimProg H expandA Out)) pk msg).Calls (startsAttempt H expandA) 0 :=
  Prog.Calls.digest (k := 0) (fun _ => Prog.Calls.pure _ _) pk msg

/-- The reduction's own table of `G` calls nothing. -/
theorem calls_oracleAt {K : Type} (tab : K → Option (Fin 640 → Fq)) (k : K) :
    (oracleAt tab k : SimProg H expandA _).Calls (startsAttempt H expandA) 0 := by
  unfold oracleAt
  split
  · exact Prog.Calls.pure _ _
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _

variable (H expandA)

/-- Each step of the reduction starts at most as many online attempts as the count of waiting nonces drops, and only a
hand-off raises that count, by one. -/
theorem simulator_owes (T : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F)
    (held : Fin N → KeyShare L N) (x : (W H expandA).Q ⊕ Ask L N) (st : Sim L N) :
    Owes (startsAttempt H expandA) (fun r => Sim.waiting C r.2) (simulator H expandA L T pk C K held x st)
      (1 * (Sum.elim (fun _ => false) Ask.isHandoff x).toNat + Sim.waiting C st) := by
  rcases x with y | x
  · exact Empty.elim y
  cases x with
  | handoff d S named coord =>
    simp only [simulator, Sum.elim_inr, Ask.isHandoff, Bool.toNat_true]
    split
    · exact Owes.pure (Nat.le_add_left _ _)
    · refine owes_bind0 (calls_online _ rfl) fun _ => Owes.pure ?_
      simp only [Sim.waiting, List.countP_append, List.countP_cons, List.countP_nil]
      split <;> omega
  | round1 n j msg =>
    simp only [simulator, Sum.elim_inr, Ask.isHandoff, Bool.toNat_false, mul_zero, zero_add]
    split
    · rename_i r hr
      split
      · rename_i hj
        split
        · rename_i hall
          refine Owes.bind (a := 1) (b := Sim.waiting C st - 1) (Prog.Calls.call_one _) (fun w => ?_) ?_
          · refine owes_bind0 (Prog.Calls.pure _ _) fun y => Owes.pure (Nat.le_sub_of_add_le ?_)
            refine waiting_set_drop hr ⟨j, mem_sdiff.2 ⟨hj.1, hj.2.1⟩, hj.2.2⟩ (fun i hi => ?_) _
            by_cases e : i = j
            · subst e; simp
            · simp only [update_of_ne e, hall i (mem_erase.2 ⟨e, hi⟩)]; simp
          · have := waiting_set_drop (r' := { r with msg1 := fun _ => some msg }) hr
              ⟨j, mem_sdiff.2 ⟨hj.1, hj.2.1⟩, hj.2.2⟩ (fun i _ => by simp) st.table
            omega
        · refine owes_bind0 (Prog.Calls.sample _ _) fun _ => owes_bind0 (Prog.Calls.pure _ _) fun y => Owes.pure ?_
          refine waiting_set_le hr ?_ _
          intro i hi e
          refine ⟨i, hi, ?_⟩
          by_cases e' : i = j
          · subst e'; simp at e
          · simpa only [update_of_ne e'] using e
      · exact Owes.pure le_rfl
    · exact Owes.pure le_rfl
  | round2 n j e =>
    simp only [simulator, Sum.elim_inr, Ask.isHandoff, Bool.toNat_false, mul_zero, zero_add]
    split
    · rename_i r hr
      repeat' (first
        | split
        | with_reducible exact Owes.pure le_rfl
        | with_reducible refine owes_bind0 (calls_online _ rfl) fun _ => ?_
        | with_reducible refine owes_bind0 (calls_digest _ _) fun _ => ?_
        | with_reducible refine owes_bind0 (Prog.Calls.sample _ _) fun _ => ?_
        | with_reducible refine owes_bind0 (Prog.Calls.pure _ _) fun _ => ?_)
      all_goals (refine owes_set hr ?_ ?_ <;> rfl)
    · exact Owes.pure le_rfl
  | round3 n j psi psi' =>
    simp only [simulator, Sum.elim_inr, Ask.isHandoff, Bool.toNat_false, mul_zero, zero_add]
    split
    · rename_i r hr
      repeat' (first
        | split
        | with_reducible exact Owes.pure le_rfl
        | with_reducible refine owes_bind0 (calls_digest _ _) fun _ => ?_
        | with_reducible refine owes_bind0 (Prog.Calls.sample _ _) fun _ => ?_
        | with_reducible refine owes_bind0 (Prog.Calls.pure _ _) fun _ => ?_)
      all_goals (refine owes_set hr ?_ ?_ <;> rfl)
    · exact Owes.pure le_rfl
  | oracle d j g =>
    simp only [simulator, Sum.elim_inr, Ask.isHandoff, Bool.toNat_false, mul_zero, zero_add]
    exact owes_bind0 (calls_oracleAt _ _) fun _ => Owes.pure le_rfl

/-- **The online forger starts at most one attempt for each hand-off.** -/
theorem startsFew : StartsFew H expandA := by
  intro L N T n Q B hB pk
  have first : ((B.first pk).via fun y => call (R := Two (W H expandA).R Online.Ask.Reply) (Sum.inl y)).Calls
      (startsAttempt H expandA) 0 :=
    Prog.Calls.via (o := fun _ : (W H expandA).Q => false) (o' := startsAttempt H expandA) (k := 0)
      (fun _ => Prog.Calls.call_zero rfl _) (Prog.Calls.none _ 0)
  refine Prog.Calls.bind_le first (fun r => ?_) (le_of_eq (zero_add n))
  obtain ⟨⟨C, K⟩, x⟩ := r
  refine Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.sample_bind fun held => Prog.Calls.map ?_)
  simpa [Sim.waiting] using calls_serve_potential (k := 1) (Sim.waiting C)
    (simulator_owes H expandA T pk C K held) (hB x _).1 (⟨[], fun _ => none⟩ : Sim L N)
end Simulator

end GyreHelped.Layer
