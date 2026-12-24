import GyreHelped.Proof.Blame.SimStep
/-! # Public blame, simulation: what a run with opened rows keeps true

In a run whose engine opens rows as `oEngine` and `hEngine` do, only honest signers of a batch spend, send, take and drop,
in the order of the rounds. Each sum that a signer takes is the opened one. The digits are opened once every honest signer
has sent them, and the nonce, the rounding and (if the view passes) the mask once every honest signer has sent the nonce
row, under the one challenge that all honest signers share. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open scoped BigOperators

variable {N r : ℕ}

section Defs
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- What a run keeps true of one attempt of a batch with signers `S`, whose rows are `X` and whose opened rows are `o`. -/
structure AttH (S : Finset (Fin N)) (t : Attempt N r) (X : Row → Vec 6 Fq) (o : Row → Option (Vec 6 Fq)) : Prop where
  under : ∀ i, (t.under i).isSome → i ∈ S \ Γ.C
  sentDigits : ∀ i, (t.sent i .digits).isSome ↔ (t.under i).isSome
  sentPair : ∀ i, (t.sent i .nonce).isSome ↔ (t.sent i .rounding).isSome
  sentNonce : ∀ i, (t.sent i .nonce).isSome ↔ (t.took i .digits).isSome
  sentMask : ∀ i, (t.sent i .mask).isSome → (t.took i .nonce).isSome
  tookUnder : ∀ i, (t.took i .digits).isSome → (t.under i).isSome
  tookPair : ∀ i, (t.took i .nonce).isSome ↔ (t.took i .rounding).isSome
  tookNonce : ∀ i, (t.took i .nonce).isSome → (t.took i .digits).isSome
  tookMask : ∀ i, (t.took i .mask).isSome → (t.sent i .mask).isSome
  took : ∀ i row M, t.took i row = some M → o row = some M
  digits : o .digits = if ∀ i ∈ S \ Γ.C, (t.sent i .digits).isSome then some (X .digits) else none
  nonce : (∀ i ∈ S \ Γ.C, (t.sent i .nonce).isSome) → ∃ c, (∀ i ∈ S \ Γ.C, t.chalOf Γ i = c) ∧
    o .nonce = some (truthOf s₁ (X .nonce) .nonce c) ∧ o .rounding = some (X .rounding) ∧
    o .mask = if Passes t.d Γ.t c (Γ.view t.d c (X .digits) (truthOf s₁ (X .nonce) .nonce c) (X .rounding))
      then some (X .mask) else none
  shut : ¬ (∀ i ∈ S \ Γ.C, (t.sent i .nonce).isSome) → o .nonce = none ∧ o .rounding = none ∧ o .mask = none

/-- What a run keeps true of batch `b`, with the rows `X` and the opened rows `o`. -/
structure BatchH (b : ℕ) (B : Batch N r) (X : Hidden) (o : Opened) : Prop where
  card : B.S.card = Γ.T
  delta : ∀ i ∈ B.S ∩ Γ.C, B.pub.delta i = sh i - (B.sg i).rho
  order : ∀ i, (B.bindings i).Pairwise fun x y => y.counter < x.counter
  bound : ∀ a t, B.attempts[a]? = some t → AttBound Γ B a t
  cert : ∀ i, (B.cert (some i)).isSome → i ∈ B.S \ Γ.C
  att : ∀ a t, B.attempts[a]? = some t → AttH Γ s₁ B.S t (X (b, a)) (o (b, a))
  fresh : ∀ a, B.attempts.length ≤ a → o (b, a) = fun _ => none

/-- **What a run with opened rows keeps true.** -/
def InvH (z : State N r × (Hidden × Opened)) : Prop :=
  (∀ b B, z.1[b]? = some B → BatchH Γ sh s₁ b B z.2.1 z.2.2) ∧ ∀ b, z.1.length ≤ b → ∀ a, z.2.2 (b, a) = fun _ => none

theorem invH_nil : InvH Γ sh s₁ (([] : State N r), (0, fun _ _ => none)) :=
  ⟨fun b B h => by simp at h, fun _ _ _ => rfl⟩
end Defs

/-! ## What follows from the invariant -/

section Facts
variable {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {s₁ : Vec 5 Fq} {S : Finset (Fin N)} {t : Attempt N r}
  {X : Row → Vec 6 Fq} {o : Row → Option (Vec 6 Fq)}

/-- A signer that took a sum has spent the attempt. -/
theorem AttH.took_under (h : AttH Γ s₁ S t X o) {i : Fin N} {row : Row} (hi : (t.took i row).isSome) :
    (t.under i).isSome := by
  cases row
  · exact h.tookUnder i hi
  · exact h.tookUnder i (h.tookNonce i hi)
  · exact h.tookUnder i (h.tookNonce i ((h.tookPair i).2 hi))
  · exact h.tookUnder i (h.tookNonce i (h.sentMask i (h.tookMask i hi)))

/-- A signer that sent a message has spent the attempt. -/
theorem AttH.sent_under (h : AttH Γ s₁ S t X o) {i : Fin N} {row : Row} (hi : (t.sent i row).isSome) :
    (t.under i).isSome := by
  cases row
  · exact (h.sentDigits i).1 hi
  · exact h.tookUnder i ((h.sentNonce i).1 hi)
  · exact h.tookUnder i ((h.sentNonce i).1 ((h.sentPair i).2 hi))
  · exact h.tookUnder i (h.tookNonce i (h.sentMask i hi))

theorem AttH.sent_hon (h : AttH Γ s₁ S t X o) {i : Fin N} {row : Row} (hi : (t.sent i row).isSome) : i ∈ S \ Γ.C :=
  h.under i (h.sent_under hi)

theorem AttH.took_hon (h : AttH Γ s₁ S t X o) {i : Fin N} {row : Row} (hi : (t.took i row).isSome) : i ∈ S \ Γ.C :=
  h.under i (h.took_under hi)

/-- A signer that sent the mask row took the sums of the nonce and of the rounding. -/
theorem AttH.sent_mask (h : AttH Γ s₁ S t X o) {i : Fin N} (hi : (t.sent i .mask).isSome) :
    (t.took i .nonce).isSome ∧ (t.took i .rounding).isSome :=
  ⟨h.sentMask i hi, (h.tookPair i).1 (h.sentMask i hi)⟩

/-- Opened digits are the attempt's digits. -/
theorem AttH.open_digits (h : AttH Γ s₁ S t X o) {E : Vec 6 Fq} (hE : o .digits = some E) : E = X .digits := by
  rw [h.digits] at hE
  split at hE
  · exact (Option.some.inj hE).symm
  · cases hE

/-- A taken sum of the digits is the attempt's digits. -/
theorem AttH.took_digits (h : AttH Γ s₁ S t X o) {i : Fin N} {E : Vec 6 Fq} (hE : t.took i .digits = some E) :
    E = X .digits := h.open_digits (h.took i _ _ hE)

/-- **A signer whose view passes finds the mask opened.** -/
theorem AttH.mask_open (h : AttH Γ s₁ S t X o) {i : Fin N} {E M₂ M₃ : Vec 6 Fq} (hE : t.took i .digits = some E)
    (h₂ : o .nonce = some M₂) (h₃ : o .rounding = some M₃)
    (hp : Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E M₂ M₃)) : o .mask = some (X .mask) := by
  by_cases hall : ∀ i ∈ S \ Γ.C, (t.sent i .nonce).isSome
  · obtain ⟨c, hc, e₂, e₃, e₄⟩ := h.nonce hall
    rw [h₂] at e₂; rw [h₃] at e₃
    rw [hc i (h.took_hon (row := .digits) (by simp [hE])), h.took_digits hE, Option.some.inj e₂,
      Option.some.inj e₃] at hp
    rw [e₄, if_pos hp]
  · rw [(h.shut hall).1] at h₂; cases h₂

variable {b : ℕ} {B : Batch N r} {Xs : Hidden} {os : Opened}

theorem BatchH.hon_nonempty (hB : BatchH Γ sh s₁ b B Xs os) (hT : Γ.C.card < Γ.T) : (B.S \ Γ.C).Nonempty := by
  rw [Finset.sdiff_nonempty]
  intro h
  have := Finset.card_le_card h
  rw [hB.card] at this; omega

/-- The honest signers that spent an attempt did so under one binding. -/
theorem one_binding (hord : ∀ i, (B.bindings i).Pairwise fun x y => y.counter < x.counter) {a : ℕ}
    (hbd : AttBound Γ B a t) (hu : ∀ i, (t.under i).isSome → i ∈ B.S \ Γ.C) {i j : Fin N} {β β' : Binding}
    (hi : t.under i = some β) (hj : t.under j = some β') : β = β' := by
  obtain ⟨hβ, hf, -, hb, hnew⟩ := hbd i β hi
  obtain ⟨hβ', hf', -, hb', hnew'⟩ := hbd j β' hj
  have h1 : β' ∈ B.bindings i := hb' i (hu i (by simp [hi]))
  have h2 : β ∈ B.bindings j := hb j (hu j (by simp [hj]))
  by_contra hne
  rcases lt_trichotomy β.counter β'.counter with h | h | h
  · exact absurd (hnew β' h1 h) (not_lt.2 hf')
  · rcases pairwise_ne (hord i) hβ h1 hne with h' | h' <;> omega
  · exact absurd (hnew' β h2 h) (not_lt.2 hf)

/-- Two signers that spent an attempt under one binding and took the same digits share the challenge. -/
theorem chal_eq (hord : ∀ i, (B.bindings i).Pairwise fun x y => y.counter < x.counter) {a : ℕ}
    (hbd : AttBound Γ B a t) (hu : ∀ i, (t.under i).isSome → i ∈ B.S \ Γ.C) {i k : Fin N}
    (hi : (t.under i).isSome) (hk : (t.under k).isSome) (e : t.took i .digits = t.took k .digits) :
    t.chalOf Γ i = t.chalOf Γ k := by
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨β', hβ'⟩ := Option.isSome_iff_exists.1 hk
  simp only [Attempt.chalOf, e, hβ, hβ', one_binding hord hbd hu hβ hβ']

/-- **The honest signers that took the digits of an attempt share its challenge.** -/
theorem BatchH.chal_eq (hB : BatchH Γ sh s₁ b B Xs os) {a : ℕ} (ha : B.attempts[a]? = some t) {i k : Fin N}
    (hi : (t.took i .digits).isSome) (hk : (t.took k .digits).isSome) : t.chalOf Γ i = t.chalOf Γ k := by
  have hA := hB.att a t ha
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨E', hE'⟩ := Option.isSome_iff_exists.1 hk
  refine Blame.chal_eq hB.order (hB.bound a t ha) hA.under (hA.tookUnder i hi) (hA.tookUnder k hk) ?_
  rw [hE, hE', hA.took_digits hE, hA.took_digits hE']
end Facts

/-! ## Steps on one attempt -/

section Att
variable {Γ : Setting N} {s₁ : Vec 5 Fq} {S : Finset (Fin N)} {t t' : Attempt N r}
  {X : Row → Vec 6 Fq} {o : Row → Option (Vec 6 Fq)}

theorem AttH.congr (h : AttH Γ s₁ S t X o) (hd : t'.d = t.d) (hu : t'.under = t.under) (hs : t'.sent = t.sent)
    (ht : t'.took = t.took) : AttH Γ s₁ S t' X o := by
  have hc : ∀ i, t'.chalOf Γ i = t.chalOf Γ i := fun i => by simp only [Attempt.chalOf, hd, hu, ht]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hd, hu, hs, ht, hc]
  exacts [h.under, h.sentDigits, h.sentPair, h.sentNonce, h.sentMask, h.tookUnder, h.tookPair, h.tookNonce, h.tookMask,
    h.took, h.digits, h.nonce, h.shut]

theorem attH_new (hne : (S \ Γ.C).Nonempty) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r)
    (pub : AttPub N r) : AttH Γ s₁ S
      (⟨d, sg, co, pub, none, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩ : Attempt N r) X
      fun _ => none := by
  obtain ⟨k, hk⟩ := hne
  have hno : ¬ ∀ i ∈ S \ Γ.C, (none : Option (Msg N r)).isSome = true := fun h => by simpa using h k hk
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_,
    fun h => absurd h hno, fun _ => ⟨rfl, rfl, rfl⟩⟩
  exact (if_neg hno).symm

/-- After signer `j` sends a row, every honest signer has sent it exactly when `j` was the last. -/
theorem all_sent_iff {j : Fin N} {row : Row} (hj : (t'.sent j row).isSome)
    (hot : ∀ i, i ≠ j → t'.sent i row = t.sent i row) :
    (∀ i ∈ S \ Γ.C, (t'.sent i row).isSome) ↔ ∀ i ∈ S.erase j \ Γ.C, (t.sent i row).isSome := by
  constructor
  · intro h i hi
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hi
    obtain ⟨h3, h4⟩ := mem_erase.1 h1
    rw [← hot i h3]; exact h i (mem_sdiff.2 ⟨h4, h2⟩)
  · intro h i hi
    by_cases e : i = j
    · subst e; exact hj
    · rw [hot i e]; exact h i (mem_sdiff.2 ⟨mem_erase.2 ⟨e, (mem_sdiff.1 hi).1⟩, (mem_sdiff.1 hi).2⟩)

/-- Round 1 of signer `j`. -/
theorem AttH.first (h : AttH Γ s₁ S t X o) {j : Fin N} (hj : j ∈ S \ Γ.C) (hu : t.under j = none) (m : Msg N r)
    (β : Binding) {o' : Row → Option (Vec 6 Fq)}
    (ho : o' = if ∀ i ∈ S.erase j \ Γ.C, (t.sent i .digits).isSome then update o .digits (some (X .digits)) else o) :
    AttH Γ s₁ S { t.send j .digits m with under := update t.under j (some β) } X o' := by
  set t' : Attempt N r := { t.send j .digits m with under := update t.under j (some β) } with ht'
  have hs : ∀ i row, t'.sent i row = if i = j ∧ row = .digits then some m else t.sent i row := fun i row =>
    send_sent t j .digits m i row
  have hs' : ∀ i row, row ≠ .digits → t'.sent i row = t.sent i row := fun i row hr => by rw [hs]; simp [hr]
  have hu' : ∀ i, t'.under i = if i = j then some β else t.under i := fun i => by
    by_cases e : i = j
    · subst e; simp [t']
    · simp [t', e]
  have ht : t'.took = t.took := rfl
  have hsj : ¬ (t.sent j .digits).isSome := fun e => by simpa [hu] using (h.sentDigits j).1 e
  have hod : o .digits = none := by rw [h.digits, if_neg fun a => hsj (a j hj)]
  have hrow : ∀ row, row ≠ .digits → o' row = o row := fun row hr => by
    rw [ho]; split
    · exact update_of_ne hr _ _
    · rfl
  have hnn : ¬ ∀ i ∈ S \ Γ.C, (t.sent i .nonce).isSome := fun a => by
    simpa [hu] using h.sent_under (a j hj)
  refine ⟨fun i hi => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i hi => ?_, h.tookPair, h.tookNonce,
    fun i hi => ?_, fun i row M hM => ?_, ?_, fun a => ?_, fun _ => ?_⟩
  · rw [hu'] at hi; split at hi
    · rename_i e; exact e ▸ hj
    · exact h.under i hi
  · rw [hs, hu']; by_cases e : i = j
    · simp [e]
    · simp only [e, false_and, if_false]; exact h.sentDigits i
  · rw [hs' _ _ (by decide), hs' _ _ (by decide)]; exact h.sentPair i
  · rw [hs' _ _ (by decide)]; exact h.sentNonce i
  · rw [hs' _ _ (by decide)]; exact h.sentMask i
  · rw [hu']; split
    · rfl
    · exact h.tookUnder i hi
  · rw [hs' _ _ (by decide)]; exact h.tookMask i hi
  · have := h.took i row M hM
    by_cases e : row = .digits
    · subst e; rw [hod] at this; cases this
    · rw [hrow row e]; exact this
  · have hiff := all_sent_iff (S := S) (Γ := Γ) (t := t) (t' := t') (j := j) (row := .digits) (by rw [hs]; simp)
      (fun i e => by rw [hs]; simp [e])
    rw [ho]
    by_cases a : ∀ i ∈ S.erase j \ Γ.C, (t.sent i .digits).isSome
    · rw [if_pos a, if_pos (hiff.2 a)]; exact update_self ..
    · rw [if_neg a, if_neg fun a' => a (hiff.1 a')]; exact hod
  · exact absurd (fun i hi => by rw [← hs' i .nonce (by decide)]; exact a i hi) hnn
  · rw [hrow _ (by decide), hrow _ (by decide), hrow _ (by decide)]; exact h.shut hnn

/-- Round 2 of signer `i`, which takes the opened digits `E` and sends the nonce and rounding rows. -/
theorem AttH.second (h : AttH Γ s₁ S t X o) {i : Fin N} (hu : (t.under i).isSome) (hn : t.took i .digits = none)
    {E : Vec 6 Fq} (hE : o .digits = some E) (m₂ m₃ : Msg N r)
    (hone : ∀ k, (t.under k).isSome → t.took k .digits = some E →
      t.chalOf Γ k = (t.take i .digits E).chalOf Γ i)
    {o' : Row → Option (Vec 6 Fq)}
    (ho : o' = if ∀ k ∈ S.erase i \ Γ.C, (t.sent k .nonce).isSome then fun
      | .digits => o .digits
      | .nonce => some (truthOf s₁ (X .nonce) .nonce ((t.take i .digits E).chalOf Γ i))
      | .rounding => some (X .rounding)
      | .mask => if Passes t.d Γ.t ((t.take i .digits E).chalOf Γ i) (Γ.view t.d ((t.take i .digits E).chalOf Γ i)
          ((o .digits).getD 0) (truthOf s₁ (X .nonce) .nonce ((t.take i .digits E).chalOf Γ i)) (X .rounding))
          then some (X .mask) else none
      else o) :
    AttH Γ s₁ S (((t.take i .digits E).send i .nonce m₂).send i .rounding m₃) X o' := by
  set t' := ((t.take i .digits E).send i .nonce m₂).send i .rounding m₃ with ht'
  have hi := h.under i hu
  have hs : ∀ k row, t'.sent k row = if k = i ∧ row = .rounding then some m₃ else
      if k = i ∧ row = .nonce then some m₂ else t.sent k row := fun k row => by
    rw [ht', send_sent, send_sent, take_sent]
  have hs' : ∀ k row, k ≠ i → t'.sent k row = t.sent k row := fun k row e => by rw [hs]; simp [e]
  have hsd : ∀ k, t'.sent k .digits = t.sent k .digits := fun k => by rw [hs]; simp
  have hsm : ∀ k, t'.sent k .mask = t.sent k .mask := fun k => by rw [hs]; simp
  have ht : ∀ k row, t'.took k row = if k = i ∧ row = .digits then some E else t.took k row := fun k row =>
    take_took t i .digits E k row
  have ht' : ∀ k row, row ≠ .digits → t'.took k row = t.took k row := fun k row hr => by rw [ht]; simp [hr]
  have hun : t'.under = t.under := rfl
  have hnn : ¬ ∀ k ∈ S \ Γ.C, (t.sent k .nonce).isSome := fun a => by
    simpa [hn] using (h.sentNonce i).1 (a i hi)
  obtain ⟨o₂, o₃, o₄⟩ := h.shut hnn
  have hod : o' .digits = o .digits := by rw [ho]; split <;> rfl
  have hiff := all_sent_iff (S := S) (Γ := Γ) (t := t) (t' := t') (j := i) (row := .nonce) (by rw [hs]; simp)
    (fun k e => hs' k _ e)
  refine ⟨h.under, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k hk => ?_, fun k => ?_, fun k hk => ?_,
    fun k hk => ?_, fun k row M hM => ?_, ?_, fun a => ?_, fun a => ?_⟩
  · rw [hsd]; exact h.sentDigits k
  · by_cases e : k = i
    · subst e; rw [hs, hs]; simp
    · rw [hs' _ _ e, hs' _ _ e]; exact h.sentPair k
  · by_cases e : k = i
    · subst e; rw [hs, ht]; simp
    · rw [hs' _ _ e, ht]; simp only [e, false_and, if_false]; exact h.sentNonce k
  · rw [hsm, ht' _ _ (by decide)]; exact h.sentMask k
  · rw [ht] at hk; split at hk
    · rename_i e; exact e.1 ▸ hu
    · exact h.tookUnder k hk
  · rw [ht' _ _ (by decide), ht' _ _ (by decide)]; exact h.tookPair k
  · rw [ht' _ _ (by decide)] at hk; rw [ht]; split
    · rfl
    · exact h.tookNonce k hk
  · rw [ht' _ _ (by decide)] at hk; rw [hsm]; exact h.tookMask k hk
  · rw [ht] at hM; split at hM
    · rename_i e; rw [e.2, hod, hE, ← hM]
    · have := h.took k row M hM
      cases row
      · rw [hod]; exact this
      · rw [o₂] at this; cases this
      · rw [o₃] at this; cases this
      · rw [o₄] at this; cases this
  · rw [hod, h.digits]; simp only [hsd]
  · have hl := hiff.1 a
    refine ⟨(t.take i .digits E).chalOf Γ i, fun k hk => ?_, ?_, ?_, ?_⟩
    · by_cases e : k = i
      · subst e; rfl
      · have hk' : (t.took k .digits).isSome := (h.sentNonce k).1 (by rw [← hs' k _ e]; exact a k hk)
        obtain ⟨E', hE'⟩ := Option.isSome_iff_exists.1 hk'
        have : E' = E := by have := h.took k _ _ hE'; rw [hE] at this; exact (Option.some.inj this).symm
        rw [← hone k (h.tookUnder k hk') (this ▸ hE')]
        simp only [Attempt.chalOf, ht, e, false_and, if_false]; rfl
    · rw [ho, if_pos hl]
    · rw [ho, if_pos hl]
    · rw [ho, if_pos hl, hE, ← h.open_digits hE]; rfl
  · rw [ho, if_neg fun a' => a (hiff.2 a')]; exact ⟨o₂, o₃, o₄⟩

/-- Round 3 of signer `i`, which takes the opened nonce and rounding rows. -/
theorem AttH.third (h : AttH Γ s₁ S t X o) {i : Fin N} (hd : (t.took i .digits).isSome) {M₂ M₃ : Vec 6 Fq}
    (h₂ : o .nonce = some M₂) (h₃ : o .rounding = some M₃) :
    AttH Γ s₁ S ((t.take i .nonce M₂).take i .rounding M₃) X o := by
  set t' := (t.take i .nonce M₂).take i .rounding M₃ with ht'
  have ht : ∀ k row, t'.took k row = if k = i ∧ row = .rounding then some M₃ else
      if k = i ∧ row = .nonce then some M₂ else t.took k row := fun k row => by rw [ht', take_took, take_took]
  have htd : ∀ k, t'.took k .digits = t.took k .digits := fun k => by rw [ht]; simp
  have htm : ∀ k, t'.took k .mask = t.took k .mask := fun k => by rw [ht]; simp
  have hc : ∀ k, t'.chalOf Γ k = t.chalOf Γ k := fun k => by
    rw [ht', take_chalOf _ _ (by decide), take_chalOf _ _ (by decide)]
  refine ⟨h.under, h.sentDigits, h.sentPair, fun k => ?_, fun k hk => ?_, fun k hk => ?_, fun k => ?_, fun k hk => ?_,
    fun k hk => ?_, fun k row M hM => ?_, h.digits, fun a => ?_, h.shut⟩
  · rw [htd]; exact h.sentNonce k
  · rw [ht]; by_cases e : k = i
    · simp [e]
    · simp only [e, false_and, if_false]; exact h.sentMask k hk
  · rw [htd] at hk; exact h.tookUnder k hk
  · rw [ht, ht]; by_cases e : k = i
    · simp [e]
    · simp only [e, false_and, if_false]; exact h.tookPair k
  · rw [htd]; by_cases e : k = i
    · exact e ▸ hd
    · rw [ht] at hk; simp only [e, false_and, if_false] at hk; exact h.tookNonce k hk
  · rw [htm] at hk; exact h.tookMask k hk
  · rw [ht] at hM; split at hM
    · rename_i e; rw [e.2, h₃, ← hM]
    · split at hM
      · rename_i e; rw [e.2, h₂, ← hM]
      · exact h.took k row M hM
  · simp only [hc]; exact h.nonce a

/-- Signer `i` sends the mask row after round 3. -/
theorem AttH.sendMask (h : AttH Γ s₁ S t X o) {i : Fin N} (hn : (t.took i .nonce).isSome) (m : Msg N r) :
    AttH Γ s₁ S (t.send i .mask m) X o := by
  have hs : ∀ k row, row ≠ .mask → (t.send i .mask m).sent k row = t.sent k row := fun k row hr => by
    rw [send_sent]; simp [hr]
  refine ⟨h.under, fun k => ?_, fun k => ?_, fun k => ?_, fun k hk => ?_, h.tookUnder, h.tookPair, h.tookNonce,
    fun k hk => ?_, h.took, ?_, fun a => ?_, fun a => ?_⟩
  · rw [hs _ _ (by decide)]; exact h.sentDigits k
  · rw [hs _ _ (by decide), hs _ _ (by decide)]; exact h.sentPair k
  · rw [hs _ _ (by decide)]; exact h.sentNonce k
  · rw [send_sent] at hk; split at hk
    · rename_i e; exact e.1 ▸ hn
    · exact h.sentMask k hk
  · rw [send_sent]; split
    · rfl
    · exact h.tookMask k hk
  · simp only [hs _ _ (show Row.digits ≠ .mask by decide)]; exact h.digits
  · simp only [hs _ _ (show Row.nonce ≠ .mask by decide)] at a; exact h.nonce a
  · simp only [hs _ _ (show Row.nonce ≠ .mask by decide)] at a; exact h.shut a

/-- Round 4 of signer `i`, which takes the opened mask row. -/
theorem AttH.fourth (h : AttH Γ s₁ S t X o) {i : Fin N} (hm : (t.sent i .mask).isSome) {M : Vec 6 Fq}
    (h₄ : o .mask = some M) : AttH Γ s₁ S (t.take i .mask M) X o := by
  have ht : ∀ k row, row ≠ .mask → (t.take i .mask M).took k row = t.took k row := fun k row hr => by
    rw [take_took]; simp [hr]
  have hc : ∀ k, (t.take i .mask M).chalOf Γ k = t.chalOf Γ k := take_chalOf _ _ (by decide) _ _
  refine ⟨h.under, h.sentDigits, h.sentPair, fun k => ?_, fun k hk => ?_, fun k hk => ?_, fun k => ?_, fun k hk => ?_,
    fun k hk => ?_, fun k row M' hM => ?_, h.digits, fun a => ?_, h.shut⟩
  · rw [ht _ _ (by decide)]; exact h.sentNonce k
  · rw [ht _ _ (by decide)]; exact h.sentMask k hk
  · rw [ht _ _ (by decide)] at hk; exact h.tookUnder k hk
  · rw [ht _ _ (by decide), ht _ _ (by decide)]; exact h.tookPair k
  · rw [ht _ _ (by decide)] at hk ⊢; exact h.tookNonce k hk
  · rw [take_took] at hk; split at hk
    · rename_i e; exact e.1 ▸ hm
    · exact h.tookMask k hk
  · rw [take_took] at hM; split at hM
    · rename_i e; rw [e.2, h₄, ← hM]
    · exact h.took k row M' hM
  · simp only [hc]; exact h.nonce a
end Att

/-! ## Steps on a batch and on the state -/

section Batch
variable {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {s₁ : Vec 5 Fq} {b : ℕ} {B B' : Batch N r} {X X' : Hidden}
  {o o' : Opened}

/-- A batch with the same signers, coins, public values, bindings and attempts, whose marks only grow. -/
theorem BatchH.congr (hB : BatchH Γ sh s₁ b B X o) (hS : B'.S = B.S) (hsg : B'.sg = B.sg) (hpub : B'.pub = B.pub)
    (hbind : B'.bindings = B.bindings) (htop : ∀ i, B.top i ≤ B'.top i) (hatt : B'.attempts = B.attempts)
    (hcert : ∀ i, (B'.cert (some i)).isSome → i ∈ B.S \ Γ.C) : BatchH Γ sh s₁ b B' X o where
  card := hS ▸ hB.card
  delta := by rw [hS, hpub, hsg]; exact hB.delta
  order := hbind ▸ hB.order
  bound := fun a t ha => (hB.bound a t (hatt ▸ ha)).mono hS hbind htop
  cert := hS ▸ hcert
  att := fun a t ha => hS ▸ hB.att a t (hatt ▸ ha)
  fresh := hatt ▸ hB.fresh

/-- One attempt of a batch replaced, with the opened rows changed at that attempt alone. -/
theorem BatchH.put (hB : BatchH Γ sh s₁ b B X o) {a : ℕ} {t t' : Attempt N r} (ha : B.attempts[a]? = some t)
    (hA : AttH Γ s₁ B.S t' (X (b, a)) (o' (b, a))) (hS : B'.S = B.S) (hsg : B'.sg = B.sg) (hpub : B'.pub = B.pub)
    (hbind : B'.bindings = B.bindings) (htop : ∀ i, B.top i ≤ B'.top i) (hcert : B'.cert = B.cert)
    (hatt : B'.attempts = B.attempts.set a t') (hbd : AttBound Γ B' a t') (ho : ∀ id, id ≠ (b, a) → o' id = o id) :
    BatchH Γ sh s₁ b B' X o' := by
  have hal : a < B.attempts.length := (List.getElem?_eq_some_iff.1 ha).1
  have hget : ∀ a₀ u, B'.attempts[a₀]? = some u → (a₀ = a ∧ u = t') ∨ (a₀ ≠ a ∧ B.attempts[a₀]? = some u) := by
    intro a₀ u h
    rw [hatt] at h
    by_cases e : a₀ = a
    · subst e; rw [List.getElem?_set_self hal] at h; exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    · rw [List.getElem?_set_ne (Ne.symm e)] at h; exact Or.inr ⟨e, h⟩
  refine ⟨hS ▸ hB.card, by rw [hS, hpub, hsg]; exact hB.delta, hbind ▸ hB.order, fun a₀ u h => ?_,
    by rw [hS, hcert]; exact hB.cert, fun a₀ u h => ?_, fun a₀ h => ?_⟩
  · rcases hget a₀ u h with ⟨rfl, rfl⟩ | ⟨-, h'⟩
    · exact hbd
    · exact (hB.bound a₀ u h').mono hS hbind htop
  · rw [hS]
    rcases hget a₀ u h with ⟨rfl, rfl⟩ | ⟨e, h'⟩
    · exact hA
    · rw [ho _ fun e' => e (Prod.mk.inj e').2]; exact hB.att a₀ u h'
  · rw [hatt, List.length_set] at h
    rw [ho _ fun e' => by have := (Prod.mk.inj e').2; omega]; exact hB.fresh a₀ h

theorem BatchH.bind (hB : BatchH Γ sh s₁ b B X o) (j : Fin N) (β : Binding)
    (hc : ∀ β' ∈ B.bindings j, β'.counter < β.counter) (htop : B.top j ≤ β.first) :
    BatchH Γ sh s₁ b { B with bindings := update B.bindings j (β :: B.bindings j) } X o where
  card := hB.card
  delta := hB.delta
  order := fun i => by
    by_cases e : i = j
    · subst e; simp only [update_self]; exact List.Pairwise.cons (fun y hy => hc y hy) (hB.order i)
    · simp only [update_of_ne e]; exact hB.order i
  bound := fun a t ha i β₀ hu => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hB.bound a t ha i β₀ hu
    have grow : ∀ k, β₀ ∈ B.bindings k → β₀ ∈ update B.bindings j (β :: B.bindings j) k := fun k hk => by
      by_cases e : k = j
      · subst e; simp [hk]
      · simp [update_of_ne e, hk]
    refine ⟨grow i h1, h2, h3, fun k hk => grow k (h4 k hk), fun β' hβ' hlt => ?_⟩
    by_cases e : i = j
    · subst e
      simp only [update_self, List.mem_cons] at hβ'
      rcases hβ' with rfl | hβ'
      · omega
      · exact h5 β' hβ' hlt
    · simp only [update_of_ne e] at hβ'; exact h5 β' hβ' hlt
  cert := hB.cert
  att := hB.att
  fresh := hB.fresh

/-- A new attempt, whose rows are new. -/
theorem BatchH.prepare (hB : BatchH Γ sh s₁ b B X o) (hT : Γ.C.card < Γ.T) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r)
    (co : CoordAtt N r) (pub : AttPub N r) (rows : Row → Vec 6 Fq) :
    BatchH Γ sh s₁ b { B with attempts := B.attempts ++
      [⟨d, sg, co, pub, none, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩] }
      (update X (b, B.attempts.length) rows) o := by
  have hget : ∀ a u, (B.attempts ++ [(⟨d, sg, co, pub, none, fun _ => none, fun _ _ => none, fun _ _ => none,
      fun _ _ => none⟩ : Attempt N r)])[a]? = some u → (a < B.attempts.length ∧ B.attempts[a]? = some u) ∨
      (a = B.attempts.length ∧ u = ⟨d, sg, co, pub, none, fun _ => none, fun _ _ => none, fun _ _ => none,
        fun _ _ => none⟩) := by
    intro a u h
    rw [List.getElem?_append] at h
    split at h
    · rename_i e; exact Or.inl ⟨e, h⟩
    · rw [List.getElem?_singleton] at h
      split at h
      · exact Or.inr ⟨by omega, (Option.some.inj h).symm⟩
      · cases h
  refine ⟨hB.card, hB.delta, hB.order, fun a u h => ?_, hB.cert, fun a u h => ?_, fun a h => ?_⟩
  · rcases hget a u h with ⟨-, h'⟩ | ⟨-, rfl⟩
    · exact hB.bound a u h'
    · intro i β hu; cases hu
  · rcases hget a u h with ⟨hl, h'⟩ | ⟨rfl, rfl⟩
    · rw [update_of_ne fun e => by have := (Prod.mk.inj e).2; omega]; exact hB.att a u h'
    · rw [hB.fresh _ le_rfl]; exact attH_new (hB.hon_nonempty hT) d sg co pub
  · simp only [List.length_append, List.length_singleton] at h; exact hB.fresh a (by omega)

variable {st : State N r}

/-- Batch `b` replaced, with the rows and the opened rows changed at batch `b` alone. -/
theorem InvH.set (hz : InvH Γ sh s₁ (st, X, o)) (hb : st[b]? = some B) (hB' : BatchH Γ sh s₁ b B' X' o')
    (hX : ∀ b', b' ≠ b → ∀ a, X' (b', a) = X (b', a)) (ho : ∀ b', b' ≠ b → ∀ a, o' (b', a) = o (b', a)) :
    InvH Γ sh s₁ (st.set b B', X', o') := by
  have hbl : b < st.length := (List.getElem?_eq_some_iff.1 hb).1
  refine ⟨fun b₀ B₀ h₀ => ?_, fun b₀ h₀ a => ?_⟩
  · by_cases e : b₀ = b
    · subst e
      simp only [List.getElem?_set_self hbl, Option.some.injEq] at h₀; exact h₀ ▸ hB'
    · simp only [List.getElem?_set_ne (Ne.symm e)] at h₀
      have h := hz.1 b₀ B₀ h₀
      refine ⟨h.card, h.delta, h.order, h.bound, h.cert, fun a t ha => ?_, fun a ha => ?_⟩
      · show AttH Γ s₁ B₀.S t (X' (b₀, a)) (o' (b₀, a))
        rw [hX b₀ e, ho b₀ e]; exact h.att a t ha
      · show o' (b₀, a) = _
        rw [ho b₀ e]; exact h.fresh a ha
  · simp only [List.length_set] at h₀
    show o' (b₀, a) = _
    rw [ho b₀ (by omega)]; exact hz.2 b₀ h₀ a

theorem InvH.append (hz : InvH Γ sh s₁ (st, X, o)) (hB : BatchH Γ sh s₁ st.length B X o) :
    InvH Γ sh s₁ (st ++ [B], X, o) := by
  refine ⟨fun b₀ B₀ h₀ => ?_, fun b₀ h₀ a => hz.2 b₀ (by simp at h₀; show st.length ≤ b₀; omega) a⟩
  simp only [List.getElem?_append] at h₀
  split at h₀
  · exact hz.1 b₀ B₀ h₀
  · rw [List.getElem?_singleton] at h₀
    split at h₀
    · cases h₀; rw [show b₀ = st.length by omega]; exact hB
    · cases h₀

theorem openRow_ne (id id' : ℕ × ℕ) (h : id' ≠ id) (d : Vec 6 Fq) (c : Fin 256 → ℤ) (Y : Row → Vec 6 Fq) (row : Row) :
    openRow Γ s₁ id d c Y o row id' = o id' := by
  cases row <;> simp only [openRow, update_of_ne h]
end Batch

/-! ## Each step keeps the invariant -/

section Engine
variable {Q : Type} {R : Q → Type} (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- An engine that loads the corrupt holders' true offsets, draws new rows for each new attempt, opens rows at the last
honest message and accepts only an opened sum. -/
structure OpensRows (E : Engine Q R N r (Hidden × Opened)) : Prop where
  load : ∀ S sg co, Leaves (fun p : BatchPub N r => ∀ i ∈ S ∩ Γ.C, p.delta i = sh i - (sg i).rho) (E.load S sg co)
  prepare : ∀ id B d sg co z, Leaves (fun p : AttPub N r × (Hidden × Opened) =>
    ∃ rows, p.2 = (update z.1 id rows, z.2)) (E.prepare id B d sg co z)
  send : ∀ id B t j row msg c z, Leaves (fun p : Msg N r × (Hidden × Opened) =>
    p.2 = (z.1, if IsLast Γ B t j row then openRow Γ s₁ id t.d c (z.1 id) z.2 row else z.2))
    (E.send id B t j row msg c z)
  accepts : ∀ id row M z, E.accepts id row M z → z.2 id row = some M

theorem true_prepare_draws (A : Mat) (id : ℕ × ℕ) (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r)
    (co : CoordAtt N r) (X : Hidden) : Leaves (fun p : AttPub N r × Hidden => ∃ rows, p.2 = update X id rows)
      ((trueEngine (Q := Q) (R := R) A sh).prepare id B d sg co X) := by
  simp only [trueEngine]
  exact leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _)
    fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ⟨_, rfl⟩

theorem oEngine_opens (A : Mat) : OpensRows Γ sh s₁ (oEngine (Q := Q) (R := R) (r := r) Γ A sh s₁) where
  load := fun S sg co i hi => by
    show (if i ∈ S then _ else _) = _
    rw [if_pos (mem_inter.1 hi).1]
  prepare := fun id B d sg co z =>
    leaves_bind' (true_prepare_draws sh A id B d sg co z.1) fun p ⟨rows, h⟩ => ⟨rows, by show (p.2, z.2) = _; rw [h]⟩
  send := fun _ _ _ _ _ _ _ _ => rfl
  accepts := fun _ _ _ _ h => h

theorem hEngine_opens (A : Mat) : OpensRows Γ sh s₁ (hEngine (Q := Q) (R := R) (r := r) Γ A sh s₁) where
  load := fun S sg co =>
    leaves_bind' (leaves_all' (fun _ => trivial) _) fun δ _ => leaves_bind' (leaves_all' (fun _ => trivial) _)
      fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ i hi => by
        show (if i ∈ S \ Γ.C then δ i else (if i ∈ S then _ else _)) = _
        rw [if_neg fun h => (mem_sdiff.1 h).2 (mem_inter.1 hi).2, if_pos (mem_inter.1 hi).1]
  prepare := fun id B d sg co z =>
    leaves_bind' (true_prepare_draws sh A id B d sg co z.1) fun p ⟨rows, h⟩ =>
      leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _)
        fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ⟨rows, by show (p.2, z.2) = _; rw [h]⟩
  send := fun id B t j row msg c z => by
    simp only [hEngine]
    by_cases h : IsLast Γ B t j row
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; exact fun _ => rfl
  accepts := fun _ _ _ _ h => h
end Engine

section Keep
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) {Γ : Setting N}
  {sh : Fin N → Vec 5 Fq} {s₁ : Vec 5 Fq} {E : Engine Q R N r (Hidden × Opened)} {st : State N r} {X : Hidden}
  {o : Opened}

/-- A step that changes one attempt and keeps the batch's other records and the opened rows. -/
theorem InvH.put (hz : InvH Γ sh s₁ (st, X, o)) {b a : ℕ} {B : Batch N r} {t t' : Attempt N r}
    (hf : find st b a = some (B, t)) (hA : AttH Γ s₁ B.S t' (X (b, a)) (o (b, a))) (hu : t'.under = t.under) :
    InvH Γ sh s₁ (st.set b (B.put a t'), X, o) := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hB := hz.1 b B hb
  refine hz.set hb (hB.put ha hA rfl rfl rfl rfl (fun _ => le_rfl) rfl rfl ?_ fun _ _ => rfl) (fun _ _ _ => rfl)
    fun _ _ _ => rfl
  intro i β h; rw [hu] at h; exact hB.bound a t ha i β h

/-- An honest signer of the batch drops it. -/
theorem InvH.drop (hz : InvH Γ sh s₁ (st, X, o)) {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) {i : Fin N}
    (hi : i ∈ B.S \ Γ.C) (x : Stmt N r) : InvH Γ sh s₁ ((drop st b B i x).2, X, o) := by
  have hB := hz.1 b B hb
  refine hz.set hb (hB.congr rfl rfl rfl rfl (fun _ => le_rfl) rfl fun k hk => ?_) (fun _ _ _ => rfl) fun _ _ _ => rfl
  by_cases e : k = i
  · exact e ▸ hi
  · exact hB.cert k (by rwa [show ({ B with cert := update B.cert (some i) (some x) } : Batch N r).cert (some k) =
      B.cert (some k) from update_of_ne (fun h => e (Option.some.inj h)) _ _] at hk)

theorem invH_first (hE : OpensRows Γ sh s₁ E) (hz : InvH Γ sh s₁ (st, X, o)) (b a : ℕ) (j : Fin N) :
    Leaves (fun v => InvH Γ sh s₁ v.2) (parties up Γ E (.inr (.first b a j)) (st, X, o)) := by
  simp only [parties]
  split
  · rename_i B t hf
    obtain ⟨hb, ha⟩ := find_some hf
    have hB := hz.1 b B hb
    split
    · rename_i β hβ
      split
      · rename_i hc
        refine leaves_bind' (hE.send (b, a) B t j .digits β.msg 0 (X, o)) fun p hp => ?_
        obtain ⟨m, e⟩ := p
        simp only at hp; subst hp
        have htop : ∀ i, B.top i ≤ update B.top j (max (B.top j) (a + 1)) i := fun i => by
          by_cases e : i = j
          · subst e; simp
          · simp [e]
        have ho : ∀ id, id ≠ (b, a) →
            (if IsLast Γ B t j .digits then openRow Γ s₁ (b, a) t.d 0 (X (b, a)) o .digits else o) id = o id :=
          fun id h => by split; exacts [openRow_ne _ _ h _ _ _ _, rfl]
        refine hz.set hb (hB.put ha ((hB.att a t ha).first hc.1 hc.2.2.1 m β ?_) rfl rfl rfl rfl htop rfl rfl ?_ ho)
          (fun _ _ _ => rfl) fun b' h a' => ho _ fun e => h (Prod.mk.inj e).1
        · unfold IsLast; split
          · simp only [openRow, update_self]
          · rfl
        · intro i β₀ h
          by_cases e : i = j
          · subst e
            simp only [update_self, Option.some.injEq] at h; subst h
            refine ⟨List.mem_of_mem_head? hβ, hc.2.2.2.1, by simp, hc.2.2.2.2.1, fun β' hβ' hlt => ?_⟩
            exact absurd (head_max (hB.order i) hβ hβ') (not_le.2 hlt)
          · simp only [update_of_ne e] at h
            exact (hB.bound a t ha i β₀ h).imp id fun h' => h'.imp id fun h'' => ⟨h''.1.trans (htop i), h''.2⟩
      · exact hz
    · exact hz
  · exact hz

theorem invH_second (hE : OpensRows Γ sh s₁ E) (hz : InvH Γ sh s₁ (st, X, o)) (b a : ℕ) (i : Fin N)
    (s₀ : Vec 6 Fq × Tag r) :
    Leaves (fun v => InvH Γ sh s₁ v.2) (parties up Γ E (.inr (.second b a i s₀)) (st, X, o)) := by
  simp only [parties]
  split
  · rename_i B t hf
    obtain ⟨hb, ha⟩ := find_some hf
    have hB := hz.1 b B hb
    have hA := hB.att a t ha
    split
    · rename_i β s' hu hr
      have hu' : (t.under i).isSome := by simp [hu]
      split
      · rename_i hc
        split
        · rename_i hp
          have hEo : o (b, a) .digits = some s'.1 := hE.accepts _ _ _ _ hp.2
          refine leaves_bind' (hE.send (b, a) B (t.take i .digits s'.1) i .nonce β.msg _ (X, o)) fun p hp₂ => ?_
          obtain ⟨m₂, e₂⟩ := p
          simp only at hp₂; subst hp₂
          refine leaves_bind' (hE.send (b, a) B _ i .rounding β.msg _ _) fun p hp₃ => ?_
          obtain ⟨m₃, e₃⟩ := p
          simp only [openRow.eq_3 Γ s₁ _ _ _ _ _ .rounding (by decide) (by decide), ite_self] at hp₃; subst hp₃
          have ho : ∀ id, id ≠ (b, a) → (if IsLast Γ B (t.take i .digits s'.1) i .nonce then
              openRow Γ s₁ (b, a) (t.take i .digits s'.1).d ((t.take i .digits s'.1).chalOf Γ i) (X (b, a)) o .nonce
              else o) id = o id := fun id h => by split; exacts [openRow_ne _ _ h _ _ _ _, rfl]
          refine hz.set hb (hB.put ha (hA.second hu' hc.2 hEo m₂ m₃ (fun k hk hkE => ?_) ?_) rfl rfl rfl rfl
            (fun _ => le_rfl) rfl rfl (fun k β₀ h => hB.bound a t ha k β₀ h) ho) (fun _ _ _ => rfl)
            fun b' h a' => ho _ fun e => h (Prod.mk.inj e).1
          · obtain ⟨β', hβ'⟩ := Option.isSome_iff_exists.1 hk
            have e := one_binding hB.order (hB.bound a t ha) hA.under hβ' hu
            simp only [Attempt.chalOf, hkE, hβ', e, take_took, and_self, if_true]
            rw [show (t.take i .digits s'.1).under i = some β from hu]; rfl
          · unfold IsLast; rw [take_sent]; split
            · simp only [openRow, update_self]; rfl
            · rfl
        · exact hz.drop hb (hA.under i hu') _
      · exact hz
    · exact hz
  · exact hz

theorem invH_third (hE : OpensRows Γ sh s₁ E) (hz : InvH Γ sh s₁ (st, X, o)) (b a : ℕ) (i : Fin N)
    (s₂ s₃ : Vec 6 Fq × Tag r) :
    Leaves (fun v => InvH Γ sh s₁ v.2) (parties up Γ E (.inr (.third b a i s₂ s₃)) (st, X, o)) := by
  simp only [parties]
  split
  · rename_i B t hf
    obtain ⟨hb, ha⟩ := find_some hf
    have hA := (hz.1 b B hb).att a t ha
    split
    · rename_i β E₁ s₂' s₃' hu hE₁ hr₂ hr₃
      split
      · split
        · rename_i hp
          have h3 := hA.third (i := i) (by simp [hE₁]) (hE.accepts _ _ _ _ hp.2.2.1) (hE.accepts _ _ _ _ hp.2.2.2)
          split
          · refine leaves_bind' (hE.send (b, a) B _ i .mask β.msg _ (X, o)) fun p hp₄ => ?_
            obtain ⟨m₄, e₄⟩ := p
            simp only [openRow.eq_3 Γ s₁ _ _ _ _ _ .mask (by decide) (by decide), ite_self] at hp₄; subst hp₄
            exact hz.put hf (h3.sendMask (by simp [take_took]) m₄) rfl
          · exact hz.put hf h3 rfl
        · exact hz.drop hb (hA.under i (by simp [hu])) _
      · exact hz
    · exact hz
  · exact hz

theorem invH_fourth (hE : OpensRows Γ sh s₁ E) (hz : InvH Γ sh s₁ (st, X, o)) (b a : ℕ) (i : Fin N)
    (s₄ : Vec 6 Fq × Tag r) :
    Leaves (fun v => InvH Γ sh s₁ v.2) (parties up Γ E (.inr (.fourth b a i s₄)) (st, X, o)) := by
  simp only [parties]
  split
  · rename_i B t hf
    obtain ⟨hb, ha⟩ := find_some hf
    have hA := (hz.1 b B hb).att a t ha
    split
    · rename_i β m₀ v s₄' hu hm hv hr
      split
      · split
        · rename_i hp
          exact hz.put hf (hA.fourth (by simp [hm]) (hE.accepts _ _ _ _ hp.2)) rfl
        · exact hz.drop hb (hA.under i (by simp [hu])) _
      · exact hz
    · exact hz
  · exact hz

theorem invH_deliver (hz : InvH Γ sh s₁ (st, X, o)) (b a : ℕ) (row : Row) (j : Fin N) (m : Msg N r) :
    Leaves (fun v => InvH Γ sh s₁ v.2) (parties up Γ E (.inr (.deliver b a row j m)) (st, X, o)) := by
  simp only [parties]
  split
  · rename_i B t hf
    obtain ⟨hb, ha⟩ := find_some hf
    have hB := hz.1 b B hb
    split
    · split
      · split
        · exact hz.put hf ((hB.att a t ha).congr rfl rfl rfl rfl) rfl
        · refine hz.set hb (hB.congr rfl rfl rfl rfl (fun _ => le_rfl) rfl fun k hk => hB.cert k ?_) (fun _ _ _ => rfl)
            fun _ _ _ => rfl
          simpa using hk
      · exact hz
    · exact hz
  · exact hz

/-- **Each step of the parties with an engine that opens rows keeps the invariant.** -/
theorem parties_invH_of (hE : OpensRows Γ sh s₁ E) (hT : Γ.C.card < Γ.T) (x : Q₀ ⊕ Ask N r)
    (z : State N r × (Hidden × Opened)) (hz : InvH Γ sh s₁ z) :
    Leaves (fun v => InvH Γ sh s₁ v.2) (parties up Γ E x z) := by
  obtain ⟨st, X, o⟩ := z
  rcases x with y | x
  · exact leaves_map_all _ _ fun _ => hz
  cases x with
  | batch S honest sg co =>
    simp only [parties]
    split
    · exact hz
    · rename_i hS
      refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun sg₀ _ => ?_
      refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun co₀ _ => ?_
      refine leaves_bind' (hE.load S _ _) fun pub hpub => ?_
      refine hz.append ⟨not_not.1 hS, hpub, fun _ => List.Pairwise.nil, fun a t h => by simp at h,
        fun i h => by simp at h, fun a t h => by simp at h, fun a _ => hz.2 _ le_rfl a⟩
  | prepare b d sg co =>
    simp only [parties]
    split
    · rename_i B hb
      split
      · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun sg₀ _ => ?_
        refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun co₀ _ => ?_
        refine leaves_bind' (hE.prepare _ B d _ _ (X, o)) fun p ⟨rows, hp⟩ => ?_
        obtain ⟨pub, e⟩ := p
        simp only at hp; subst hp
        exact hz.set hb ((hz.1 b B hb).prepare hT d _ _ pub rows)
          (fun b' h a => update_of_ne (fun e => h (Prod.mk.inj e).1) _ _) fun _ _ _ => rfl
      · exact hz
    · exact hz
  | request b β =>
    simp only [parties]
    split
    · rename_i B hb
      split
      · exact hz.set hb ((hz.1 b B hb).congr rfl rfl rfl rfl (fun _ => le_rfl) rfl (hz.1 b B hb).cert)
          (fun _ _ _ => rfl) fun _ _ _ => rfl
      · exact hz
    · exact hz
  | bind b j β =>
    simp only [parties]
    split
    · rename_i B hb
      split
      · rename_i hc
        exact hz.set hb ((hz.1 b B hb).bind j β hc.2.2.2.1 hc.2.2.2.2) (fun _ _ _ => rfl) fun _ _ _ => rfl
      · exact hz
    · exact hz
  | start b a β =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · exact hz.put hf (((hz.1 b B (find_some hf).1).att a t (find_some hf).2).congr rfl rfl rfl rfl) rfl
      · exact hz
    · exact hz
  | first b a j => exact invH_first up hE hz b a j
  | second b a i s₀ => exact invH_second up hE hz b a i s₀
  | third b a i s₂ s₃ => exact invH_third up hE hz b a i s₂ s₃
  | fourth b a i s₄ => exact invH_fourth up hE hz b a i s₄
  | deliver b a row j m => exact invH_deliver up hz b a row j m

/-- **Each step of `hEngine`'s run keeps the invariant.** -/
theorem parties_invH (A : Mat) (hT : Γ.C.card < Γ.T) (x : Q₀ ⊕ Ask N r) (z : State N r × (Hidden × Opened))
    (hz : InvH Γ sh s₁ z) : Leaves (fun v => InvH Γ sh s₁ v.2) (parties up Γ (hEngine Γ A sh s₁) x z) :=
  parties_invH_of up (hEngine_opens Γ sh s₁ A) hT x z hz

/-- The same for `oEngine`'s run. -/
theorem parties_invO (A : Mat) (hT : Γ.C.card < Γ.T) (x : Q₀ ⊕ Ask N r) (z : State N r × (Hidden × Opened))
    (hz : InvH Γ sh s₁ z) : Leaves (fun v => InvH Γ sh s₁ v.2) (parties up Γ (oEngine Γ A sh s₁) x z) :=
  parties_invH_of up (oEngine_opens Γ sh s₁ A) hT x z hz
end Keep

/-- **The invariant on the support of each step of `hostH`**, as `Layer.lawWith_kernel` takes it. -/
theorem hostH_invH (H : Bytes → Out) (expandA : Rho → Mat) {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {s₁ : Vec 5 Fq}
    (hT : Γ.C.card < Γ.T) (x : (W H expandA).Q ⊕ Ask N r) (z : State N r × (Hidden × Opened)) (hz : InvH Γ sh s₁ z) :
    ∀ v ∈ (hostH H expandA Γ sh s₁ x z).support, InvH Γ sh s₁ v.2 :=
  leaves_law' (parties_invH _ _ hT x z hz)

end GyreHelped.Blame
