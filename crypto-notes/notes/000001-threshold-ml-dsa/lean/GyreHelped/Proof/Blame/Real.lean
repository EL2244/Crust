import GyreHelped.Proof.Blame.Algebra
import GyreHelped.Proof.Blame.Starts
/-! # Public blame: what every run of the game keeps true

The records of a run only grow: a batch keeps its signers, coins and public values, an attempt keeps each message, binding
and sum once it has one, and a certificate once published stays. Beside this, each run keeps these facts. The public values
are the true ones. An honest signer sends only the true message of its row, under its own challenge, and only after its
binding and, past round 1, after it has accepted the sum of the digits. The bindings of a signer have falling counters, an
attempt that a signer has spent lies at or above the first index of its binding and below its mark, and a newer binding of
the signer has a first index above the attempt. In a batch with an honest coordinator, a message is taken only when it is
due, an honest signer's binding is the one that the coordinator started, and the sum of the digits that a signer accepted
is the coordinator's. Each published statement is valid and fails its test. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open Layer (shamir weight)
open scoped BigOperators

variable {N r : ℕ}

/-! ## Growth -/

/-- The attempt `t'` keeps what `t` holds. -/
structure AGrows (t t' : Attempt N r) : Prop where
  d : t'.d = t.d
  sg : t'.sg = t.sg
  co : t'.co = t.co
  pub : t'.pub = t.pub
  started : ∀ β, t.started = some β → t'.started = some β
  under : ∀ i β, t.under i = some β → t'.under i = some β
  sent : ∀ i row m, t.sent i row = some m → t'.sent i row = some m
  took : ∀ i M, t.took i .digits = some M → t'.took i .digits = some M
  got : ∀ i row m, t.got i row = some m → t'.got i row = some m

theorem AGrows.refl (t : Attempt N r) : AGrows t t :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ _ _ h => h⟩

theorem AGrows.trans {t t' t'' : Attempt N r} (h : AGrows t t') (h' : AGrows t' t'') : AGrows t t'' :=
  ⟨h'.d.trans h.d, h'.sg.trans h.sg, h'.co.trans h.co, h'.pub.trans h.pub, fun β e => h'.started β (h.started β e),
    fun i β e => h'.under i β (h.under i β e), fun i row m e => h'.sent i row m (h.sent i row m e),
    fun i M e => h'.took i M (h.took i M e), fun i row m e => h'.got i row m (h.got i row m e)⟩

theorem AGrows.sum {t t' : Attempt N r} (h : AGrows t t') {S : Finset (Fin N)} {row : Row}
    {s : Vec 6 Fq × (Fin N → Tag r)} (hs : t.sum S row = some s) : t'.sum S row = some s := by
  unfold Attempt.sum at hs ⊢
  split at hs
  · rename_i hall
    have e : ∀ j ∈ S, t'.got j row = t.got j row := fun j hj => by
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (hall j hj)
      rw [hm, h.got j row m hm]
    have e1 : ∑ j ∈ S, ((t'.got j row).getD 0).1 = ∑ j ∈ S, ((t.got j row).getD 0).1 :=
      Finset.sum_congr rfl fun j hj => by rw [e j hj]
    have e2 : ∑ j ∈ S, ((t'.got j row).getD 0).2.1 = ∑ j ∈ S, ((t.got j row).getD 0).2.1 :=
      Finset.sum_congr rfl fun j hj => by rw [e j hj]
    rw [if_pos fun j hj => by rw [e j hj]; exact hall j hj, ← hs, h.pub, e1, e2]
  · simp at hs

theorem AGrows.chalOf {t t' : Attempt N r} (h : AGrows t t') (Γ : Setting N) {i : Fin N} (hu : (t.under i).isSome)
    (ht : (t.took i .digits).isSome) : t'.chalOf Γ i = t.chalOf Γ i := by
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 hu
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 ht
  simp only [Attempt.chalOf, hβ, hE, h.under i β hβ, h.took i E hE, h.d]

theorem AGrows.chal0 {t t' : Attempt N r} (h : AGrows t t') (Γ : Setting N) {S : Finset (Fin N)}
    (hs : (t.started).isSome) (hd : (t.sum S .digits).isSome) : t'.chal0 Γ S = t.chal0 Γ S := by
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hd
  simp only [Attempt.chal0, hβ, hE, h.started β hβ, h.sum hE, h.d]

/-! ## The statements of one batch -/

/-- The statement is valid, read in the batch. -/
def ValidB (Γ : Setting N) (B : Batch N r) : Stmt N r → Prop
  | .share _ a row c j m => j ∈ Γ.C ∨ ∃ t, B.attempts[a]? = some t ∧ t.sent j row = some m ∧
      c = rowChal row (t.chalOf Γ j)
  | .sum _ a row c i M tag => B.honest = true → ∃ t tags, B.attempts[a]? = some t ∧
      t.sum B.S row = some (M, tags) ∧ tag = tags i ∧ c = rowChal row (t.chal0 Γ B.S)
/-- The statement fails its test, read in the batch. -/
def FailsB (B : Batch N r) : Stmt N r → Prop
  | .share _ a row c j m => ∃ t, B.attempts[a]? = some t ∧ j ∈ B.S ∧ m.2.2 ≠ shareTag B t j row c m.1 m.2.1
  | .sum _ a row c i M tag => ∃ t, B.attempts[a]? = some t ∧ i ∈ B.S ∧ tag ≠ sumTag B t i row c M

theorem find_of {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hb : st[b]? = some B)
    (ha : B.attempts[a]? = some t) : find st b a = some (B, t) := by
  simp [find, hb, ha]

theorem valid_of {Γ : Setting N} {st : State N r} {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) {x : Stmt N r}
    (hx : x.batch = b) (hv : ValidB Γ B x) : Valid Γ st x := by
  cases x with
  | share b' a row c j m =>
    simp only [Stmt.batch] at hx; subst hx
    rcases hv with h | ⟨t, ha, hs, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨B, t, find_of hb ha, hs, hc⟩
  | sum b' a row c i M tag =>
    simp only [Stmt.batch] at hx; subst hx
    intro B' t' hf hh
    obtain ⟨hb', ha'⟩ := find_some hf
    rw [hb] at hb'; cases hb'
    obtain ⟨t, tags, ha, hs, htag, hc⟩ := hv hh
    rw [ha] at ha'; cases ha'
    exact ⟨tags, hs, htag, hc⟩

theorem fails_of {st : State N r} {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) {x : Stmt N r} (hx : x.batch = b)
    (hf : FailsB B x) : Fails st x := by
  cases x with
  | share b' a row c j m =>
    simp only [Stmt.batch] at hx; subst hx
    obtain ⟨t, ha, hj, h⟩ := hf
    exact ⟨B, t, find_of hb ha, hj, h⟩
  | sum b' a row c i M tag =>
    simp only [Stmt.batch] at hx; subst hx
    obtain ⟨t, ha, hi, h⟩ := hf
    exact ⟨B, t, find_of hb ha, hi, h⟩

/-! ## The invariant -/

/-- What a run keeps true of one attempt, read in its batch's fixed parts. -/
structure AttOk (Γ : Setting N) (B : Batch N r) (t : Attempt N r) : Prop where
  pub : ∃ X, t.pub = attPub B t.sg t.co X
  sent : ∀ j row m, t.sent j row = some m → j ∈ B.S \ Γ.C ∧ m = message B t j row (t.chalOf Γ j) ∧
    (t.under j).isSome ∧ (row ≠ .digits → (t.took j .digits).isSome) ∧ (row = .mask → (t.took j .nonce).isSome)
  under : ∀ i, (t.under i).isSome → i ∈ B.S \ Γ.C ∧ (t.sent i .digits).isSome
  got : B.honest = true → ∀ j row, (t.got j row).isSome → j ∈ B.S ∧ t.Due Γ B.S row
  coord : B.honest = true → ∀ i, (t.under i).isSome → t.under i = t.started
  coordTook : B.honest = true → ∀ i E, t.took i .digits = some E → (t.sum B.S .digits).map Prod.fst = some E
  tookUnder : ∀ i row, (t.took i row).isSome → (t.under i).isSome
  tookOrder : ∀ i row, (t.took i row).isSome → (t.took i .digits).isSome ∧ (row ≠ .digits → (t.took i .nonce).isSome)

/-- What a run keeps true of an attempt's bindings, read in its batch's bindings and marks. -/
def AttBound (Γ : Setting N) (B : Batch N r) (a : ℕ) (t : Attempt N r) : Prop :=
  ∀ i β, t.under i = some β → β ∈ B.bindings i ∧ β.first ≤ a ∧ a + 1 ≤ B.top i ∧ B.Bound Γ β ∧
    ∀ β' ∈ B.bindings i, β.counter < β'.counter → a < β'.first

/-- What a run keeps true of one batch. -/
structure BatchOk (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (b : ℕ) (B : Batch N r) : Prop where
  pub : B.pub = loadPub B.S B.sg B.co sh
  card : B.S.card = Γ.T
  order : ∀ i, (B.bindings i).Pairwise fun x y => y.counter < x.counter
  att : ∀ t ∈ B.attempts, AttOk Γ B t
  bound : ∀ a t, B.attempts[a]? = some t → AttBound Γ B a t
  cert : ∀ v x, B.cert v = some x → x.batch = b ∧ ValidB Γ B x ∧ FailsB B x

/-- What a run keeps true. -/
def Real (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (st : State N r) : Prop := ∀ b B, st[b]? = some B → BatchOk Γ sh b B

/-! ## What the invariant gives at the end of a run -/

theorem rowChal_idem (row : Row) (c : Fin 256 → ℤ) : rowChal row (rowChal row c) = rowChal row c := by
  unfold rowChal; split <;> simp

theorem message_rowChal (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) :
    message B t j row (rowChal row c) = message B t j row c := by
  simp only [message, rowChal_idem]

theorem pairwise_ne {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (hne : x ≠ y) : R x y ∨ R y x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact absurd rfl hne
    · exact Or.inl (h.1 y hy')
    · exact Or.inr (h.1 x hx')
    · exact ih h.2 hx' hy'

/-- **No certificate names an honest holder**, in a state that the invariant holds. -/
theorem not_framesHolder {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {st : State N r} (hR : Real Γ sh st) (x : Stmt N r)
    (j : Fin N) (hj : j ∉ Γ.C) : judge Γ st x ≠ some (some j) := by
  intro h
  unfold judge at h
  split at h
  · rename_i hvf
    obtain ⟨hv, hf⟩ := hvf
    cases x with
    | sum b a row c i M tag => simp [Stmt.author] at h
    | share b a row c j' m =>
      simp only [Stmt.author, Option.some.injEq] at h
      subst h
      rcases hv with hC | ⟨B, t, hfd, hs, hc⟩
      · exact hj hC
      obtain ⟨B', t', hfd', _, hne⟩ := hf
      rw [hfd] at hfd'; cases hfd'
      obtain ⟨hb, ha⟩ := find_some hfd
      have hB := hR b B hb
      have hA := hB.att t (List.mem_of_getElem? ha)
      obtain ⟨hjS, hm, -, -, -⟩ := hA.sent j' row m hs
      obtain ⟨X, hX⟩ := hA.pub
      subst hm; subst hc
      have := shareTag_message hB.pub hX (mem_sdiff.1 hjS).1 row (rowChal row (t.chalOf Γ j'))
      rw [message_rowChal] at this
      exact hne this.symm
  · simp at h

/-- **Each published statement is a certificate against its author**, in a state that the invariant holds. -/
theorem convicts_of {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {st : State N r} (hR : Real Γ sh st) :
    ∀ B ∈ st, ∀ v x, B.cert v = some x → judge Γ st x = some x.author := by
  intro B hB v x hx
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hB
  obtain ⟨hxb, hv, hf⟩ := (hR b B hb).cert v x hx
  simp [judge, valid_of hb hxb hv, fails_of hb hxb hf]

/-- **One binding for an attempt**, in a state that the invariant holds. -/
theorem oneBinding_of {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {st : State N r} (hR : Real Γ sh st) {b a : ℕ}
    {B : Batch N r} {t : Attempt N r} (hfd : find st b a = some (B, t)) {i j : Fin N} {β β' : Binding}
    (hi : t.under i = some β) (hj : t.under j = some β') : β = β' := by
  obtain ⟨hb, ha⟩ := find_some hfd
  have hB := hR b B hb
  have hA := hB.att t (List.mem_of_getElem? ha)
  obtain ⟨hβ, hf, -, hbd, hnew⟩ := hB.bound a t ha i β hi
  obtain ⟨hβ', hf', -, hbd', hnew'⟩ := hB.bound a t ha j β' hj
  have hiS := (hA.under i (by simp [hi])).1
  have hjS := (hA.under j (by simp [hj])).1
  have h1 : β' ∈ B.bindings i := hbd' i hiS
  have h2 : β ∈ B.bindings j := hbd j hjS
  by_contra hne
  rcases lt_trichotomy β.counter β'.counter with h | h | h
  · exact absurd (hnew β' h1 h) (not_lt.2 hf')
  · rcases pairwise_ne (hB.order i) hβ h1 hne with h' | h' <;> omega
  · exact absurd (hnew' β h2 h) (not_lt.2 hf)

/-! ## Keeping the invariant -/

theorem rowChal_ne {row : Row} (h : row ≠ .nonce) (c : Fin 256 → ℤ) : rowChal row c = 0 := by
  unfold rowChal; simp [h]

theorem sumTag_congr {B B' : Batch N r} {t t' : Attempt N r} (hS : B'.S = B.S) (hsg : B'.sg = B.sg) (hpub : B'.pub = B.pub)
    (htsg : t'.sg = t.sg) (htpub : t'.pub = t.pub) (i : Fin N) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) :
    sumTag B' t' i row c M = sumTag B t i row c M := by
  simp only [sumTag, hS, hsg, hpub, htsg, htpub]

theorem shareTag_congr {B B' : Batch N r} {t t' : Attempt N r} (hS : B'.S = B.S) (hco : B'.co = B.co)
    (hpub : B'.pub = B.pub) (htco : t'.co = t.co) (htpub : t'.pub = t.pub) (j : Fin N) (row : Row) (c : Fin 256 → ℤ)
    (M : Vec 6 Fq) (tags : Fin N → Tag r) : shareTag B' t' j row c M tags = shareTag B t j row c M tags := by
  simp only [shareTag, hS, hco, hpub, htco, htpub]

theorem message_congr {B B' : Batch N r} {t t' : Attempt N r} (hS : B'.S = B.S) (hsg : B'.sg = B.sg)
    (hpub : B'.pub = B.pub) (htsg : t'.sg = t.sg) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) :
    message B' t' j row c = message B t j row c := by
  simp only [message, hS, hsg, hpub, htsg]

theorem sum_isSome {t : Attempt N r} {S : Finset (Fin N)} {row : Row} :
    (t.sum S row).isSome ↔ ∀ j ∈ S, (t.got j row).isSome := by
  unfold Attempt.sum; split <;> simp_all

/-- In a batch with an honest coordinator, a sum of the digits that exists comes after the start. -/
theorem started_of_sum {Γ : Setting N} {B : Batch N r} {t : Attempt N r} (hA : AttOk Γ B t) (hh : B.honest = true)
    (hne : B.S.Nonempty) (hs : (t.sum B.S .digits).isSome) : t.started.isSome := by
  obtain ⟨j, hj⟩ := hne
  exact (hA.got hh j .digits (sum_isSome.1 hs j hj)).2

theorem Due_grows {Γ : Setting N} {B : Batch N r} {t t' : Attempt N r} (hA : AttOk Γ B t) (hh : B.honest = true)
    (hne : B.S.Nonempty) (hg : AGrows t t') {row : Row} (hd : t.Due Γ B.S row) : t'.Due Γ B.S row := by
  cases row with
  | digits =>
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 (show t.started.isSome from hd)
    show t'.started.isSome
    rw [hg.started β hβ]; rfl
  | nonce | rounding =>
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (show (t.sum B.S .digits).isSome from hd)
    show (t'.sum B.S .digits).isSome
    rw [hg.sum hs]; rfl
  | mask =>
    obtain ⟨v, hv, hp⟩ := hd
    have hs : (t.sum B.S .digits).isSome := by
      unfold Attempt.view0 at hv; cases h : t.sum B.S .digits <;> simp_all
    have e0 := hg.chal0 Γ (started_of_sum hA hh hne hs) hs
    refine ⟨v, ?_, by rw [e0, hg.d]; exact hp⟩
    unfold Attempt.view0 at hv ⊢
    cases h1 : t.sum B.S .digits with
    | none => simp [h1] at hv
    | some s1 =>
      cases h2 : t.sum B.S .nonce with
      | none => simp [h1, h2] at hv
      | some s2 =>
        cases h3 : t.sum B.S .rounding with
        | none => simp [h1, h2, h3] at hv
        | some s3 =>
          rw [hg.sum h1, hg.sum h2, hg.sum h3, e0, hg.d]
          simpa [h1, h2, h3] using hv

/-- Statements stay valid and failing while the batch's attempts grow. -/
theorem stmt_grows {Γ : Setting N} {B B' : Batch N r} (hS : B'.S = B.S) (hh : B'.honest = B.honest) (hsg : B'.sg = B.sg)
    (hco : B'.co = B.co) (hpub : B'.pub = B.pub) (hne : B.S.Nonempty)
    (hatt : ∀ (a : ℕ) (t : Attempt N r), B.attempts[a]? = some t → ∃ t', B'.attempts[a]? = some t' ∧ AGrows t t')
    (hok : ∀ t ∈ B.attempts, AttOk Γ B t) {x : Stmt N r} (hv : ValidB Γ B x) (hf : FailsB B x) :
    ValidB Γ B' x ∧ FailsB B' x := by
  cases x with
  | share b a row c j m =>
    obtain ⟨t, ha, hj, hne'⟩ := hf
    obtain ⟨t', ha', hg⟩ := hatt a t ha
    refine ⟨?_, ⟨t', ha', hS ▸ hj, by rwa [shareTag_congr hS hco hpub hg.co hg.pub]⟩⟩
    rcases hv with hC | ⟨t₀, ha₀, hs, hc⟩
    · exact Or.inl hC
    rw [ha] at ha₀; cases ha₀
    refine Or.inr ⟨t', ha', hg.sent j row m hs, ?_⟩
    by_cases hr : row = .nonce
    · subst hr
      obtain ⟨-, -, hu, ht, -⟩ := (hok t (List.mem_of_getElem? ha)).sent j .nonce m hs
      rw [hg.chalOf Γ hu (ht (by decide))]; exact hc
    · rw [rowChal_ne hr] at hc ⊢; exact hc
  | sum b a row c i M tag =>
    obtain ⟨t, ha, hi, hne'⟩ := hf
    obtain ⟨t', ha', hg⟩ := hatt a t ha
    refine ⟨fun hh' => ?_, ⟨t', ha', hS ▸ hi, by rwa [sumTag_congr hS hsg hpub hg.sg hg.pub]⟩⟩
    obtain ⟨t₀, tags, ha₀, hs, htag, hc⟩ := hv (hh ▸ hh')
    rw [ha] at ha₀; cases ha₀
    refine ⟨t', tags, ha', by rw [hS]; exact hg.sum hs, htag, ?_⟩
    by_cases hr : row = .nonce
    · subst hr
      have hA := hok t (List.mem_of_getElem? ha)
      have hsd : (t.sum B.S .digits).isSome := by
        obtain ⟨j, hj⟩ := hne
        exact (hA.got (hh ▸ hh') j .nonce (sum_isSome.1 (by simp [hs]) j hj)).2
      rw [hS, hg.chal0 Γ (started_of_sum hA (hh ▸ hh') hne hsd) hsd]; exact hc
    · rw [rowChal_ne hr] at hc ⊢; exact hc

theorem AttOk.congr {Γ : Setting N} {B B' : Batch N r} {t : Attempt N r} (hA : AttOk Γ B t) (hS : B'.S = B.S)
    (hh : B'.honest = B.honest) (hsg : B'.sg = B.sg) (hco : B'.co = B.co) (hpub : B'.pub = B.pub) : AttOk Γ B' t where
  pub := by obtain ⟨X, hX⟩ := hA.pub; exact ⟨X, by rw [hX]; simp only [attPub, hS, hsg, hco]⟩
  sent := fun j row m h => by
    rw [message_congr hS hsg hpub rfl, hS]; exact hA.sent j row m h
  under := fun i h => by rw [hS]; exact hA.under i h
  got := fun hh' j row h => by rw [hS]; exact hA.got (hh ▸ hh') j row h
  coord := fun hh' => hA.coord (hh ▸ hh')
  coordTook := fun hh' => by rw [hS]; exact hA.coordTook (hh ▸ hh')
  tookUnder := hA.tookUnder
  tookOrder := hA.tookOrder

theorem AttBound.mono {Γ : Setting N} {B B' : Batch N r} {a : ℕ} {t : Attempt N r} (h : AttBound Γ B a t)
    (hS : B'.S = B.S) (hbind : B'.bindings = B.bindings) (htop : ∀ i, B.top i ≤ B'.top i) : AttBound Γ B' a t := by
  intro i β hu
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i β hu
  refine ⟨hbind ▸ h1, h2, h3.trans (htop i), fun j hj => ?_, fun β' hβ' => h5 β' (hbind ▸ hβ')⟩
  rw [hbind]; exact h4 j (hS ▸ hj)

theorem BatchOk.put {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {b : ℕ} {B B' : Batch N r} {a : ℕ} {t t' : Attempt N r}
    (hB : BatchOk Γ sh b B) (hne : B.S.Nonempty) (ha : B.attempts[a]? = some t)
    (hS : B'.S = B.S) (hh : B'.honest = B.honest) (hsg : B'.sg = B.sg) (hco : B'.co = B.co) (hpub : B'.pub = B.pub)
    (hatt : B'.attempts = B.attempts.set a t') (hbind : B'.bindings = B.bindings) (htop : ∀ i, B.top i ≤ B'.top i)
    (hcert : B'.cert = B.cert) (hg : AGrows t t') (hok : AttOk Γ B t') (hbd : AttBound Γ B' a t') :
    BatchOk Γ sh b B' where
  pub := by rw [hpub, hS, hsg, hco]; exact hB.pub
  card := hS ▸ hB.card
  order := hbind ▸ hB.order
  att := fun t₀ h₀ => by
    rw [hatt] at h₀
    rcases List.mem_or_eq_of_mem_set h₀ with h | rfl
    · exact (hB.att t₀ h).congr hS hh hsg hco hpub
    · exact hok.congr hS hh hsg hco hpub
  bound := fun a₀ t₀ h₀ => by
    rw [hatt, List.getElem?_set] at h₀
    split at h₀
    · rename_i e; subst e
      split at h₀
      · cases h₀; exact hbd
      · simp at h₀
    · exact (hB.bound a₀ t₀ h₀).mono hS hbind htop
  cert := fun v x hx => by
    rw [hcert] at hx
    obtain ⟨h1, h2, h3⟩ := hB.cert v x hx
    refine ⟨h1, stmt_grows hS hh hsg hco hpub hne (fun a₀ t₀ h₀ => ?_) hB.att h2 h3⟩
    rw [hatt, List.getElem?_set]
    by_cases e : a = a₀
    · subst e; rw [ha] at h₀; cases h₀
      exact ⟨t', by simp [(List.getElem?_eq_some_iff.1 ha).1], hg⟩
    · exact ⟨t₀, by simp [e, h₀], AGrows.refl t₀⟩

theorem BatchOk.withCert {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {b : ℕ} {B : Batch N r} (hB : BatchOk Γ sh b B)
    (v : Party N) {x : Stmt N r} (hx : x.batch = b) (hv : ValidB Γ B x) (hf : FailsB B x) :
    BatchOk Γ sh b { B with cert := update B.cert v (some x) } where
  pub := hB.pub
  card := hB.card
  order := hB.order
  att := fun t h => (hB.att t h).congr rfl rfl rfl rfl rfl
  bound := hB.bound
  cert := fun v' y hy => by
    by_cases e : v' = v
    · subst e; simp only [update_self, Option.some.injEq] at hy; subst hy; exact ⟨hx, hv, hf⟩
    · simp only [update_of_ne e] at hy; exact hB.cert v' y hy

theorem BatchOk.requests {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {b : ℕ} {B : Batch N r} (hB : BatchOk Γ sh b B)
    (l : List Binding) : BatchOk Γ sh b { B with requests := l } :=
  ⟨hB.pub, hB.card, hB.order, fun t h => (hB.att t h).congr rfl rfl rfl rfl rfl, hB.bound, hB.cert⟩

theorem BatchOk.bind {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {b : ℕ} {B : Batch N r} (hB : BatchOk Γ sh b B)
    (j : Fin N) (β : Binding) (hc : ∀ β' ∈ B.bindings j, β'.counter < β.counter) (htop : B.top j ≤ β.first) :
    BatchOk Γ sh b { B with bindings := update B.bindings j (β :: B.bindings j) } where
  pub := hB.pub
  card := hB.card
  order := fun i => by
    by_cases e : i = j
    · subst e; simp only [update_self]; exact List.Pairwise.cons (fun y hy => hc y hy) (hB.order i)
    · simp only [update_of_ne e]; exact hB.order i
  att := fun t h => (hB.att t h).congr rfl rfl rfl rfl rfl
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

theorem Real.set {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {st : State N r} {b : ℕ} {B' : Batch N r}
    (hR : Real Γ sh st) (hB' : BatchOk Γ sh b B') : Real Γ sh (st.set b B') := by
  intro b₀ B₀ h₀
  rw [List.getElem?_set] at h₀
  split at h₀
  · rename_i e; subst e
    split at h₀
    · cases h₀; exact hB'
    · simp at h₀
  · exact hR b₀ B₀ h₀

theorem Real.append {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {st : State N r} {B : Batch N r}
    (hR : Real Γ sh st) (hB : BatchOk Γ sh st.length B) : Real Γ sh (st ++ [B]) := by
  intro b₀ B₀ h₀
  rw [List.getElem?_append] at h₀
  split at h₀
  · exact hR b₀ B₀ h₀
  · rename_i e
    rw [List.getElem?_singleton] at h₀
    split at h₀
    · cases h₀; rename_i e'; rw [show b₀ = st.length by omega]; exact hB
    · simp at h₀

/-! ## Each kind of step keeps the invariant -/

section Steps
variable {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {st : State N r}

theorem BatchOk.nonempty {b : ℕ} {B : Batch N r} (hB : BatchOk Γ sh b B) (hT : Γ.C.card < Γ.T) : B.S.Nonempty :=
  Finset.card_pos.1 (by rw [hB.card]; omega)

theorem real_batch (hz : Real Γ sh st) {S : Finset (Fin N)} (hS : S.card = Γ.T) (honest : Bool)
    (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) :
    Real Γ sh (st ++ [⟨S, honest, sg, co, loadPub S sg co sh, [], [], fun _ => [], 0, fun _ => none⟩]) :=
  hz.append ⟨rfl, hS, fun _ => List.Pairwise.nil, fun _ h => by simp at h, fun _ _ h => by simp at h,
    fun _ _ h => by simp at h⟩

/-- A new attempt with the true public values and no records. -/
theorem attOk_new (B : Batch N r) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) (X : Row → Vec 6 Fq) :
    AttOk Γ B ⟨d, sg, co, attPub B sg co X, none, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩ where
  pub := ⟨X, rfl⟩
  sent := fun _ _ _ h => by simp at h
  under := fun _ h => by simp at h
  got := fun _ _ _ h => by simp at h
  coord := fun _ _ h => by simp at h
  coordTook := fun _ _ _ h => by simp at h
  tookUnder := fun _ _ h => by simp at h
  tookOrder := fun _ _ h => by simp at h

theorem real_prepare (hz : Real Γ sh st) (hT : Γ.C.card < Γ.T) {b : ℕ} {B : Batch N r} (hb : st[b]? = some B)
    (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) (X : Row → Vec 6 Fq) :
    Real Γ sh (st.set b { B with attempts := B.attempts ++
      [⟨d, sg, co, attPub B sg co X, none, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩] }) := by
  have hB := hz b B hb
  refine hz.set ⟨hB.pub, hB.card, hB.order, fun t h => ?_, fun a t h => ?_, fun v x hx => ?_⟩
  · rcases List.mem_append.1 h with h | h
    · exact (hB.att t h).congr rfl rfl rfl rfl rfl
    · simp only [List.mem_singleton] at h; subst h; exact (attOk_new B d sg co X).congr rfl rfl rfl rfl rfl
  · rw [List.getElem?_append] at h
    split at h
    · exact (hB.bound a t h).mono rfl rfl fun _ => le_rfl
    · rw [List.getElem?_singleton] at h
      split at h
      · cases h; intro i β hu; simp at hu
      · simp at h
  · obtain ⟨h1, h2, h3⟩ := hB.cert v x hx
    refine ⟨h1, stmt_grows (B := B) (B' := { B with attempts := B.attempts ++
      [⟨d, sg, co, attPub B sg co X, none, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩] })
      rfl rfl rfl rfl rfl (hB.nonempty hT) (fun a t h => ⟨t, ?_, AGrows.refl t⟩) hB.att h2 h3⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem real_request (hz : Real Γ sh st) {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) (l : List Binding) :
    Real Γ sh (st.set b { B with requests := l }) := hz.set ((hz b B hb).requests l)

theorem real_bind (hz : Real Γ sh st) {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) (j : Fin N) (β : Binding)
    (hc : ∀ β' ∈ B.bindings j, β'.counter < β.counter) (htop : B.top j ≤ β.first) :
    Real Γ sh (st.set b { B with bindings := update B.bindings j (β :: B.bindings j) }) :=
  hz.set ((hz b B hb).bind j β hc htop)
end Steps

section Steps2
variable {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {st : State N r}

theorem message_digits (B : Batch N r) (t : Attempt N r) (j : Fin N) (c : Fin 256 → ℤ) :
    message B t j .digits c = message B t j .digits 0 := by
  rw [← message_rowChal B t j .digits c, ← message_rowChal B t j .digits 0, rowChal_ne (by decide), rowChal_ne (by decide)]

/-- Before the honest coordinator starts an attempt, it has taken no message of it. -/
theorem no_got {B : Batch N r} {t : Attempt N r} (hA : AttOk Γ B t) (hh : B.honest = true) (hne : B.S.Nonempty)
    (hs : t.started = none) (j : Fin N) (row : Row) : t.got j row = none := by
  cases h : t.got j row with
  | none => rfl
  | some m =>
    exfalso
    have hd := (hA.got hh j row (by simp [h])).2
    have hsd : ∀ {row}, t.Due Γ B.S row → (t.sum B.S .digits).isSome ∨ t.started.isSome := fun {row} hd => by
      cases row with
      | digits => exact Or.inr hd
      | nonce | rounding => exact Or.inl hd
      | mask =>
        obtain ⟨v, hv, -⟩ := hd
        unfold Attempt.view0 at hv; left; cases h1 : t.sum B.S .digits <;> simp_all
    rcases hsd hd with h1 | h1
    · have := started_of_sum hA hh hne h1; simp [hs] at this
    · simp [hs] at h1

theorem head_max {l : List Binding} (h : l.Pairwise fun x y => y.counter < x.counter) {β β' : Binding}
    (hβ : l.head? = some β) (hβ' : β' ∈ l) : β'.counter ≤ β.counter := by
  cases l with
  | nil => simp at hβ
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hβ; subst hβ
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hβ' with rfl | hm
    · exact le_rfl
    · exact (h.1 β' hm).le

theorem real_start (hz : Real Γ sh st) (hT : Γ.C.card < Γ.T) {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hfd : find st b a = some (B, t)) (β : Binding) (hh : B.honest = true) (hs : t.started = none) :
    Real Γ sh (st.set b (B.put a { t with started := some β })) := by
  obtain ⟨hb, ha⟩ := find_some hfd
  have hB := hz b B hb
  have hA := hB.att t (List.mem_of_getElem? ha)
  have hne := hB.nonempty hT
  refine hz.set (hB.put hne ha rfl rfl rfl rfl rfl rfl rfl (fun _ => le_rfl) rfl ?_ ?_ ?_)
  · exact ⟨rfl, rfl, rfl, rfl, fun β₀ h => by simp [hs] at h, fun _ _ h => h, fun _ _ _ h => h, fun _ _ h => h,
      fun _ _ _ h => h⟩
  · exact { pub := hA.pub, sent := hA.sent, under := hA.under
            got := fun _ j row h => by simp [no_got hA hh hne hs j row] at h
            coord := fun _ i h => by have := hA.coord hh i h; rw [hs] at this; simp [this] at h
            coordTook := hA.coordTook
            tookUnder := hA.tookUnder
            tookOrder := hA.tookOrder }
  · exact (hB.bound a t ha).mono rfl rfl fun _ => le_rfl

theorem real_first (hz : Real Γ sh st) (hT : Γ.C.card < Γ.T) {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hfd : find st b a = some (B, t)) {j : Fin N} {β : Binding} (hhead : (B.bindings j).head? = some β)
    (hj : j ∈ B.S \ Γ.C) (hu : t.under j = none) (hf : β.first ≤ a) (hbd : B.Bound Γ β)
    (hst : B.honest = true → t.started = some β) :
    Real Γ sh (st.set b { B.put a { t.send j .digits (message B t j .digits 0) with under := update t.under j (some β) }
      with top := update B.top j (max (B.top j) (a + 1)) }) := by
  obtain ⟨hb, ha⟩ := find_some hfd
  have hB := hz b B hb
  have hA := hB.att t (List.mem_of_getElem? ha)
  have hne := hB.nonempty hT
  have hsj : ∀ row, t.sent j row = none := fun row => by
    cases h : t.sent j row with
    | none => rfl
    | some m => have := (hA.sent j row m h).2.2.1; simp [hu] at this
  have htop : ∀ i, B.top i ≤ update B.top j (max (B.top j) (a + 1)) i := fun i => by
    by_cases e : i = j
    · subst e; simp
    · simp [update_of_ne e]
  refine hz.set (hB.put hne ha rfl rfl rfl rfl rfl rfl rfl htop rfl ?_ ?_ ?_)
  · refine ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun i β₀ h => ?_, fun i row m h => ?_, fun _ _ h => h, fun _ _ _ h => h⟩
    · have e : i ≠ j := by rintro rfl; simp [hu] at h
      simp [update_of_ne e, h]
    · have e : i ≠ j := by rintro rfl; simp [hsj row] at h
      simp [Attempt.send, update_of_ne e, h]
  · refine ⟨hA.pub, fun i row m h => ?_, fun i h => ?_, hA.got, fun hh i h => ?_, hA.coordTook, fun i row h => ?_,
      hA.tookOrder⟩
    · by_cases e : i = j
      · subst e
        by_cases er : row = .digits
        · subst er
          simp only [Attempt.send, update_self, Option.some.injEq] at h; subst h
          refine ⟨hj, ?_, by simp, fun h => absurd rfl h, fun h => absurd h (by decide)⟩
          rw [message_digits]; rfl
        · simp only [Attempt.send, update_self, update_of_ne er] at h; simp [hsj row] at h
      · simp only [Attempt.send, update_of_ne e] at h
        obtain ⟨h1, h2, h3, h4, h5⟩ := hA.sent i row m h
        refine ⟨h1, ?_, by simpa [update_of_ne e] using h3, fun hr => h4 hr, h5⟩
        rw [h2]; simp only [Attempt.chalOf, update_of_ne e]; rfl
    · by_cases e : i = j
      · subst e; exact ⟨hj, by simp [Attempt.send]⟩
      · simp only [update_of_ne e] at h
        obtain ⟨h1, h2⟩ := hA.under i h
        exact ⟨h1, by simpa [Attempt.send, update_of_ne e] using h2⟩
    · by_cases e : i = j
      · subst e; simp [Attempt.send, hst hh]
      · simp only [update_of_ne e] at h ⊢; exact hA.coord hh i h
    · by_cases e : i = j
      · subst e; simp
      · simp only [update_of_ne e]; exact hA.tookUnder i row h
  · intro i β₀ h
    by_cases e : i = j
    · subst e
      simp only [update_self, Option.some.injEq] at h; subst h
      refine ⟨List.mem_of_mem_head? hhead, hf, by simp, hbd, fun β' hβ' hlt => ?_⟩
      exact absurd (head_max (hB.order i) hhead hβ') (not_le.2 hlt)
    · simp only [update_of_ne e] at h
      exact (hB.bound a t ha i β₀ h).imp id fun h' => h'.imp id fun h'' => ⟨h''.1.trans (htop i), h''.2⟩
end Steps2

section Steps3
variable {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {st : State N r}

theorem send_sent (t : Attempt N r) (i : Fin N) (row : Row) (m : Msg N r) (k : Fin N) (row' : Row) :
    (t.send i row m).sent k row' = if k = i ∧ row' = row then some m else t.sent k row' := by
  unfold Attempt.send
  by_cases e : k = i
  · subst e; by_cases e' : row' = row
    · subst e'; simp
    · simp [e']
  · simp [e]

theorem take_took (t : Attempt N r) (i : Fin N) (row : Row) (M : Vec 6 Fq) (k : Fin N) (row' : Row) :
    (t.take i row M).took k row' = if k = i ∧ row' = row then some M else t.took k row' := by
  unfold Attempt.take
  by_cases e : k = i
  · subst e; by_cases e' : row' = row
    · subst e'; simp
    · simp [e']
  · simp [e]

/-- An attempt in which only signer `i`'s records of sums and messages change, and each new message is the true one under
the signer's challenge after the change. -/
theorem attOk_signer {B : Batch N r} {t t' : Attempt N r} (hA : AttOk Γ B t) {i : Fin N} (hi : (t.under i).isSome)
    (hd : t'.d = t.d) (hsg : t'.sg = t.sg) (hco : t'.co = t.co) (hpub : t'.pub = t.pub) (hst : t'.started = t.started)
    (hu : t'.under = t.under) (hgot : t'.got = t.got)
    (hsent : ∀ k row, k ≠ i → t'.sent k row = t.sent k row) (htook : ∀ k row, k ≠ i → t'.took k row = t.took k row)
    (hdig : t'.took i .digits = t.took i .digits ∨ (B.honest = true → ∀ E, t'.took i .digits = some E →
      (t.sum B.S .digits).map Prod.fst = some E))
    (hsd : t'.sent i .digits = t.sent i .digits) (htd : (t.took i .digits).isSome → t'.took i .digits = t.took i .digits)
    (hnew : ∀ row m, row ≠ .digits → t'.sent i row = some m → m = message B t i row (t'.chalOf Γ i) ∧
      (t'.took i .digits).isSome ∧ (row = .mask → (t'.took i .nonce).isSome))
    (htord : ∀ row, (t'.took i row).isSome → (t'.took i .digits).isSome ∧ (row ≠ .digits → (t'.took i .nonce).isSome)) :
    AttOk Γ B t' where
  pub := by rw [hpub, hsg, hco]; exact hA.pub
  sent := fun k row m h => by
    have hch : t'.chalOf Γ k = t.chalOf Γ k ∨ k = i := by
      by_cases e : k = i
      · exact Or.inr e
      · left; simp only [Attempt.chalOf, hd, hu, htook k .digits e]
    by_cases e : k = i
    · subst e
      have hk := (hA.under k hi).1
      by_cases er : row = .digits
      · subst er
        rw [hsd] at h
        obtain ⟨-, h2, -, -, -⟩ := hA.sent k .digits m h
        refine ⟨hk, ?_, by rw [hu]; exact hi, fun h => absurd rfl h, fun h => absurd h (by decide)⟩
        rw [h2, message_digits, message_digits B t' k (t'.chalOf Γ k), message_congr rfl rfl rfl hsg]
      · obtain ⟨h1, h2, h3⟩ := hnew row m er h
        exact ⟨hk, by rw [h1, message_congr rfl rfl rfl hsg], by rw [hu]; exact hi, fun _ => h2, h3⟩
    · rw [hsent k row e] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := hA.sent k row m h
      refine ⟨h1, ?_, by rw [hu]; exact h3, fun hr => by rw [htook k .digits e]; exact h4 hr,
        fun hr => by rw [htook k .nonce e]; exact h5 hr⟩
      rcases hch with hch | hch
      · rw [hch, h2, message_congr rfl rfl rfl hsg]
      · exact absurd hch e
  under := fun k h => by
    rw [hu] at h
    obtain ⟨h1, h2⟩ := hA.under k h
    refine ⟨h1, ?_⟩
    by_cases e : k = i
    · subst e; rw [hsd]; exact h2
    · rw [hsent k .digits e]; exact h2
  got := fun hh j row h => by
    rw [hgot] at h
    obtain ⟨h1, h2⟩ := hA.got hh j row h
    refine ⟨h1, ?_⟩
    have hsum : ∀ row, t'.sum B.S row = t.sum B.S row := fun row => by
      simp only [Attempt.sum, hgot, hpub]
    cases row with
    | digits => show t'.started.isSome; rw [hst]; exact h2
    | nonce | rounding => show (t'.sum B.S .digits).isSome; rw [hsum]; exact h2
    | mask =>
      obtain ⟨v, hv, hp⟩ := h2
      refine ⟨v, ?_, ?_⟩
      · simp only [Attempt.view0, Attempt.chal0, hsum, hst, hd] at hv ⊢; exact hv
      · simp only [Attempt.chal0, hsum, hst, hd]; exact hp
  coord := fun hh k h => by rw [hu, hst]; exact hA.coord hh k (hu ▸ h)
  coordTook := fun hh k E h => by
    have hsum : t'.sum B.S .digits = t.sum B.S .digits := by simp only [Attempt.sum, hgot, hpub]
    rw [hsum]
    by_cases e : k = i
    · subst e
      rcases hdig with hdig | hdig
      · rw [hdig] at h; exact hA.coordTook hh k E h
      · exact hdig hh E h
    · rw [htook k .digits e] at h; exact hA.coordTook hh k E h
  tookUnder := fun k row h => by
    rw [hu]
    by_cases e : k = i
    · subst e; exact hi
    · rw [htook k row e] at h; exact hA.tookUnder k row h
  tookOrder := fun k row h => by
    by_cases e : k = i
    · subst e; exact htord row h
    · rw [htook k row e] at h; rw [htook k .digits e, htook k .nonce e]; exact hA.tookOrder k row h
end Steps3

section Steps4
variable {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {st : State N r}

theorem take_sent (t : Attempt N r) (i : Fin N) (row : Row) (M : Vec 6 Fq) : (t.take i row M).sent = t.sent := rfl
theorem send_took (t : Attempt N r) (i : Fin N) (row : Row) (m : Msg N r) : (t.send i row m).took = t.took := rfl

theorem message_ne_nonce (B : Batch N r) (t : Attempt N r) (j : Fin N) {row : Row} (h : row ≠ .nonce) (c : Fin 256 → ℤ) :
    message B t j row c = message B t j row 0 := by
  rw [← message_rowChal B t j row c, ← message_rowChal B t j row 0, rowChal_ne h, rowChal_ne h]

theorem real_signer (hz : Real Γ sh st) (hT : Γ.C.card < Γ.T) {b a : ℕ} {B : Batch N r} {t t' : Attempt N r}
    (hfd : find st b a = some (B, t)) (hok : AttOk Γ B t') (hg : AGrows t t') (hu : t'.under = t.under) :
    Real Γ sh (st.set b (B.put a t')) := by
  obtain ⟨hb, ha⟩ := find_some hfd
  have hB := hz b B hb
  refine hz.set (hB.put (hB.nonempty hT) ha rfl rfl rfl rfl rfl rfl rfl (fun _ => le_rfl) rfl hg hok ?_)
  intro i β h
  rw [hu] at h
  exact hB.bound a t ha i β h

theorem real_cert (hz : Real Γ sh st) {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) (v : Party N) {x : Stmt N r}
    (hx : x.batch = b) (hv : ValidB Γ B x) (hf : FailsB B x) :
    Real Γ sh (st.set b { B with cert := update B.cert v (some x) }) := hz.set ((hz b B hb).withCert v hx hv hf)

/-- Round 2 that passes: the signer takes the sum of the digits and sends the next two rows. -/
theorem real_second {s₀} (hz : Real Γ sh st) (hT : Γ.C.card < Γ.T) {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hfd : find st b a = some (B, t)) {i : Fin N} {β : Binding} (hu : t.under i = some β) {s : Vec 6 Fq × Tag r}
    (hr : received B t .digits i s₀ = some s) (htk : t.took i .digits = none) (m₂ m₃ : Msg N r)
    (hm₂ : m₂ = message B t i .nonce ((t.take i .digits s.1).chalOf Γ i)) (hm₃ : m₃ = message B t i .rounding 0) :
    Real Γ sh (st.set b (B.put a (((t.take i .digits s.1).send i .nonce m₂).send i .rounding m₃))) := by
  obtain ⟨hb, ha⟩ := find_some hfd
  have hA := (hz b B hb).att t (List.mem_of_getElem? ha)
  have hno : ∀ row, row ≠ .digits → t.sent i row = none := fun row hrow => by
    cases h : t.sent i row with
    | none => rfl
    | some m => have := (hA.sent i row m h).2.2.2.1 hrow; simp [htk] at this
  refine real_signer hz hT hfd ?_ ?_ rfl
  · refine attOk_signer (i := i) hA (by simp [hu]) rfl rfl rfl rfl rfl rfl rfl
      (fun k row e => by simp [send_sent, take_sent, e]) (fun k row e => by simp [send_took, take_took, e])
      (Or.inr fun hh E h => ?_) (by simp [send_sent, take_sent])
      (fun h => by simp [htk] at h) (fun row m hrow h => ?_) (fun row hrow => ?_)
    · simp only [send_took, take_took, true_and, ite_true, Option.some.injEq] at h
      subst h
      unfold received at hr
      simp only [hh, ite_true, Option.map_eq_some_iff] at hr
      obtain ⟨s', hs', rfl⟩ := hr
      simp [hs']
    · simp only [send_sent, true_and] at h
      refine ⟨?_, by simp [send_took, take_took], fun h' => ?_⟩
      swap
      · subst h'; simp [take_sent, hno .mask (by decide)] at h
      by_cases e3 : row = .rounding
      · subst e3; simp only [ite_true, Option.some.injEq] at h; subst h
        rw [hm₃, message_ne_nonce B t i (by decide) (Attempt.chalOf _ _ _)]
      · by_cases e2 : row = .nonce
        · subst e2; simp only [show Row.nonce ≠ Row.rounding by decide, ite_false, ite_true, Option.some.injEq] at h
          subst h; rw [hm₂]; rfl
        · simp only [e3, e2, ite_false, take_sent] at h; simp [hno row hrow] at h
    · refine ⟨by simp [send_took, take_took], fun hr => ?_⟩
      simp only [send_took, take_took, true_and] at hrow
      rw [if_neg hr] at hrow
      have := (hA.tookOrder i row hrow).1; simp [htk] at this
  · refine ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, fun k row m h => ?_, fun k M h => ?_,
      fun _ _ _ h => h⟩
    · by_cases e : k = i
      · subst e
        by_cases er : row = .digits
        · subst er; simp [send_sent, take_sent, h]
        · simp [hno row er] at h
      · simp [send_sent, take_sent, e, h]
    · simp only [send_took, take_took]
      split_ifs with e
      · obtain ⟨rfl, -⟩ := e; simp [htk] at h
      · exact h

theorem take_chalOf (t : Attempt N r) (i : Fin N) {row : Row} (hr : row ≠ .digits) (M : Vec 6 Fq) (Γ : Setting N)
    (k : Fin N) : (t.take i row M).chalOf Γ k = t.chalOf Γ k := by
  simp only [Attempt.chalOf, take_took, Ne.symm hr, and_false, ite_false]; rfl

theorem send_chalOf (t : Attempt N r) (i : Fin N) (row : Row) (m : Msg N r) (Γ : Setting N) (k : Fin N) :
    (t.send i row m).chalOf Γ k = t.chalOf Γ k := rfl

/-- Round 3 or 4 that takes sums of rows other than the digits, and in round 3 sends the mask row if the test passes. -/
theorem real_takes (hz : Real Γ sh st) (hT : Γ.C.card < Γ.T) {b a : ℕ} {B : Batch N r} {t t' : Attempt N r}
    (hfd : find st b a = some (B, t)) {i : Fin N} (hu : (t.under i).isSome) (hE : (t.took i .digits).isSome)
    (hd : t'.d = t.d) (hsg : t'.sg = t.sg) (hco : t'.co = t.co) (hpub : t'.pub = t.pub) (hst : t'.started = t.started)
    (hu' : t'.under = t.under) (hgot : t'.got = t.got)
    (htook : ∀ k row, k ≠ i → t'.took k row = t.took k row) (htd : t'.took i .digits = t.took i .digits)
    (hnonce : (t.took i .nonce).isSome → (t'.took i .nonce).isSome)
    (hnon : ∀ row, (t'.took i row).isSome → row ≠ .digits → (t'.took i .nonce).isSome)
    (hsent : ∀ k row, (k ≠ i ∨ row ≠ .mask) → t'.sent k row = t.sent k row)
    (hmask : t'.sent i .mask = t.sent i .mask ∨
      (t.sent i .mask = none ∧ t'.sent i .mask = some (message B t i .mask 0) ∧ (t'.took i .nonce).isSome)) :
    Real Γ sh (st.set b (B.put a t')) := by
  obtain ⟨hb, ha⟩ := find_some hfd
  have hA := (hz b B hb).att t (List.mem_of_getElem? ha)
  have hch : t'.chalOf Γ i = t.chalOf Γ i := by simp only [Attempt.chalOf, hd, hu', htd]
  refine real_signer hz hT hfd ?_ ⟨hd, hsg, hco, hpub, fun β h => by rw [hst]; exact h, fun k β h => by rw [hu']; exact h,
    fun k row m h => ?_, fun k M h => ?_, fun k row m h => by rw [hgot]; exact h⟩ hu'
  · refine attOk_signer (i := i) hA hu hd hsg hco hpub hst hu' hgot (fun k row e => hsent k row (Or.inl e)) htook
      (Or.inl htd) (hsent i .digits (Or.inr (by decide))) (fun _ => htd) (fun row m hrow h => ?_)
      (fun row h => ⟨by rw [htd]; exact hE, hnon row h⟩)
    by_cases er : row = .mask
    · subst er
      rcases hmask with h' | ⟨-, h', hn⟩
      · rw [h'] at h
        obtain ⟨-, hm, -, hd', hn⟩ := hA.sent i .mask m h
        exact ⟨by rw [hm, hch], by rw [htd]; exact hd' hrow, fun _ => hnonce (hn rfl)⟩
      · rw [h'] at h; cases h
        exact ⟨by rw [message_ne_nonce B t i (by decide) (t'.chalOf Γ i)], by rw [htd]; exact hE, fun _ => hn⟩
    · rw [hsent i row (Or.inr er)] at h
      obtain ⟨-, hm, -, hd', hn⟩ := hA.sent i row m h
      exact ⟨by rw [hm, hch], by rw [htd]; exact hd' hrow, fun h' => absurd h' er⟩
  · by_cases e : k = i ∧ row = .mask
    · obtain ⟨rfl, rfl⟩ := e
      rcases hmask with h' | ⟨h', -⟩
      · rw [h']; exact h
      · rw [h] at h'; cases h'
    · rw [hsent k row (by tauto)]; exact h
  · by_cases e : k = i
    · subst e; rw [htd]; exact h
    · rw [htook k .digits e]; exact h

/-- The honest coordinator takes a message that is due. -/
theorem real_deliver (hz : Real Γ sh st) (hT : Γ.C.card < Γ.T) {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hfd : find st b a = some (B, t)) (hh : B.honest = true) {j : Fin N} (hj : j ∈ B.S) {row : Row}
    (hdue : t.Due Γ B.S row) (hg0 : t.got j row = none) (m : Msg N r) :
    Real Γ sh (st.set b (B.put a { t with got := update t.got j (update (t.got j) row (some m)) })) := by
  obtain ⟨hb, ha⟩ := find_some hfd
  have hB := hz b B hb
  have hA := hB.att t (List.mem_of_getElem? ha)
  have hne := hB.nonempty hT
  set t' : Attempt N r := { t with got := update t.got j (update (t.got j) row (some m)) }
  have hgot : ∀ k row' m', t.got k row' = some m' → t'.got k row' = some m' := fun k row' m' h => by
    by_cases e : k = j
    · subst e
      by_cases er : row' = row
      · subst er; rw [hg0] at h; cases h
      · simp [t', er, h]
    · simp [t', update_of_ne e, h]
  have hg : AGrows t t' := ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, fun _ _ _ h => h, fun _ _ h => h, hgot⟩
  refine real_signer hz hT hfd ?_ hg rfl
  refine ⟨hA.pub, hA.sent, hA.under, fun _ k row' h => ?_, hA.coord, fun hh' k E h => ?_, hA.tookUnder, hA.tookOrder⟩
  · by_cases e : k = j ∧ row' = row
    · obtain ⟨rfl, rfl⟩ := e; exact ⟨hj, Due_grows hA hh hne hg hdue⟩
    · have h' : (t.got k row').isSome := by
        by_cases e' : k = j
        · subst e'
          have er : row' ≠ row := fun h => e ⟨rfl, h⟩
          simpa [t', er] using h
        · simpa [t', update_of_ne e'] using h
      obtain ⟨h1, h2⟩ := hA.got hh k row' h'
      exact ⟨h1, Due_grows hA hh hne hg h2⟩
  · have := hA.coordTook hh' k E h
    obtain ⟨s, hs, hsE⟩ := Option.map_eq_some_iff.1 this
    rw [hg.sum hs]; simp [hsE]

theorem leaves_map_all {Q α β : Type} {R : Q → Type} {P : β → Prop} (f : α → β) (p : Prog Q R α) (h : ∀ a, P (f a)) :
    Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact fun v => ih v

theorem send_leaves {Q : Type} {R : Q → Type} (A : Mat) (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N)
    (row : Row) (msg : Bytes) (c : Fin 256 → ℤ) (X : Hidden) :
    Leaves (fun me : Msg N r × Hidden => me.1 = message B t j row c)
      ((trueEngine (Q := Q) (R := R) A sh).send id B t j row msg c X) := rfl

theorem prepare_leaves {Q : Type} {R : Q → Type} (A : Mat) (id : ℕ × ℕ) (B : Batch N r) (d : Vec 6 Fq)
    (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) (X : Hidden) :
    Leaves (fun pe : AttPub N r × Hidden => ∃ rows, pe.1 = attPub B sg co rows)
      ((trueEngine (Q := Q) (R := R) A sh).prepare id B d sg co X) := by
  simp only [trueEngine]
  exact leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _)
    fun _ _ => leaves_bind' (leaves_all' (fun _ => trivial) _) fun _ _ => ⟨_, rfl⟩

theorem valid_sum_drop {B : Batch N r} {t : Attempt N r} {b a : ℕ} (ha : B.attempts[a]? = some t) {row : Row} {i : Fin N}
    {s₀ s : Vec 6 Fq × Tag r} (hr : received B t row i s₀ = some s) {c : Fin 256 → ℤ}
    (hc : B.honest = true → c = rowChal row (t.chal0 Γ B.S)) : ValidB Γ B (.sum b a row c i s.1 s.2) := by
  intro hh
  unfold received at hr
  rw [if_pos hh] at hr
  obtain ⟨s', hs', he⟩ := Option.map_eq_some_iff.1 hr
  subst he
  exact ⟨t, s'.2, ha, hs', rfl, hc hh⟩

theorem fails_sum_drop (hz : Real Γ sh st) {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hfd : find st b a = some (B, t))
    {i : Fin N} (hu : (t.under i).isSome) {row : Row} {c : Fin 256 → ℤ} {M : Vec 6 Fq} {tag : Tag r}
    (hne : tag ≠ sumTag B t i row c M) : FailsB B (.sum b a row c i M tag) := by
  obtain ⟨hb, ha⟩ := find_some hfd
  have hA := (hz b B hb).att t (List.mem_of_getElem? ha)
  exact ⟨t, ha, (mem_sdiff.1 (hA.under i hu).1).1, hne⟩


theorem sumTag_ne_nonce (B : Batch N r) (t : Attempt N r) (i : Fin N) {row : Row} (h : row ≠ .nonce) (c : Fin 256 → ℤ)
    (M : Vec 6 Fq) : sumTag B t i row c M = sumTag B t i row 0 M := by
  simp only [sumTag, rowChal_ne h]

theorem took_of_viewOf {t : Attempt N r} {i : Fin N} {v : Gyre.Online.View} (h : t.viewOf Γ i = some v) :
    (t.took i .digits).isSome := by
  unfold Attempt.viewOf at h; cases e : t.took i .digits <;> simp_all

theorem parties_real_second {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)
    (hT : Γ.C.card < Γ.T) (b a : ℕ) (i : Fin N) (s₁ : Vec 6 Fq × Tag r) (z : State N r × Hidden) (hz : Real Γ sh z.1) :
    Leaves (fun r => Real Γ sh r.2.1) (parties up Γ (trueEngine A sh) (.inr (.second b a i s₁)) z) := by
  obtain ⟨st, X⟩ := z
  simp only [parties]
  split
  · rename_i B t hfd
    obtain ⟨hb, ha⟩ := find_some hfd
    split
    · rename_i β s hu hr
      split
      · rename_i hc
        split
        · refine leaves_bind' (send_leaves A _ _ _ _ _ _ _ _) fun me hme => ?_
          obtain ⟨m₂, e⟩ := me
          simp only at hme
          refine leaves_bind' (send_leaves A _ _ _ _ _ _ _ _) fun me' hme' => ?_
          obtain ⟨m₃, e'⟩ := me'
          simp only at hme'
          exact real_second hz hT hfd hu hr hc.2 m₂ m₃ (by rw [hme]; exact message_congr rfl rfl rfl rfl _ _ _)
            (by rw [hme']; exact (message_congr rfl rfl rfl rfl _ _ _).trans (message_ne_nonce B t i (by decide) _))
        · rename_i hne
          exact real_cert hz hb (some i) rfl (valid_sum_drop ha hr fun _ => (rowChal_ne (by decide) _).symm)
            (fails_sum_drop hz hfd (by simp [hu]) fun h => hne ⟨h, trivial⟩)
      · exact hz
    · exact hz
  · exact hz

theorem parties_real_third {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)
    (hT : Γ.C.card < Γ.T) (b a : ℕ) (i : Fin N) (s₂ s₃ : Vec 6 Fq × Tag r) (z : State N r × Hidden)
    (hz : Real Γ sh z.1) :
    Leaves (fun r => Real Γ sh r.2.1) (parties up Γ (trueEngine A sh) (.inr (.third b a i s₂ s₃)) z) := by
  obtain ⟨st, X⟩ := z
  simp only [parties]
  split
  · rename_i B t hfd
    obtain ⟨hb, ha⟩ := find_some hfd
    have hA := (hz b B hb).att t (List.mem_of_getElem? ha)
    split
    · rename_i β E₁ s₂' s₃' hu hE hr₂ hr₃
      split
      · rename_i hc
        have hmask0 : t.sent i .mask = none := by
          cases h : t.sent i .mask with
          | none => rfl
          | some m => have := (hA.sent i .mask m h).2.2.2.2 rfl; simp [hc.2] at this
        split
        · split
          · refine leaves_bind' (send_leaves A _ _ _ _ _ _ _ _) fun me hme => ?_
            obtain ⟨m₄, e⟩ := me
            simp only at hme; subst hme
            refine real_takes (i := i) hz hT hfd (by simp [hu]) (by simp [hE]) rfl rfl rfl rfl rfl rfl rfl
              (fun k row e => by simp [send_took, take_took, e]) (by simp [send_took, take_took])
              (fun _ => by simp [send_took, take_took]) (fun _ _ _ => by simp [send_took, take_took])
              (fun k row e => ?_) (Or.inr ⟨hmask0, ?_, ?_⟩)
            · rw [send_sent, take_sent, take_sent]
              simp only [ite_eq_right_iff, and_imp]
              intro h1 h2; subst h1; subst h2; simp at e
            · rw [send_sent]; simp only [and_self, ite_true, Option.some.injEq]
              exact (message_congr rfl rfl rfl rfl _ _ _).trans (message_ne_nonce B t i (by decide) _)
            · simp [send_took, take_took]
          · exact real_takes (i := i) hz hT hfd (by simp [hu]) (by simp [hE]) rfl rfl rfl rfl rfl rfl rfl
              (fun k row e => by simp [take_took, e]) (by simp [take_took])
              (fun _ => by simp [take_took]) (fun _ _ _ => by simp [take_took]) (fun k row _ => rfl) (Or.inl rfl)
        · rename_i hne
          have hch : B.honest = true → t.chalOf Γ i = t.chal0 Γ B.S := fun hh => by
            have h1 := hA.coord hh i (by simp [hu])
            have h2 := hA.coordTook hh i E₁ hE
            simp only [Attempt.chalOf, Attempt.chal0, ← h1, h2, hE]
          split
          · rename_i h₂
            refine real_cert hz hb (some i) rfl (valid_sum_drop ha hr₃ fun _ => (rowChal_ne (by decide) _).symm)
              (fails_sum_drop hz hfd (by simp [hu]) fun h => hne ⟨h₂, ?_, trivial, trivial⟩)
            rw [h, sumTag_ne_nonce B t i (by decide) (Attempt.chalOf Γ t i)]
          · rename_i h₂
            exact real_cert hz hb (some i) rfl (valid_sum_drop ha hr₂ fun hh => by rw [hch hh]; rfl)
              (fails_sum_drop hz hfd (by simp [hu]) h₂)
      · exact hz
    · exact hz
  · exact hz

theorem parties_real_fourth {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)
    (hT : Γ.C.card < Γ.T) (b a : ℕ) (i : Fin N) (s₄ : Vec 6 Fq × Tag r) (z : State N r × Hidden)
    (hz : Real Γ sh z.1) :
    Leaves (fun r => Real Γ sh r.2.1) (parties up Γ (trueEngine A sh) (.inr (.fourth b a i s₄)) z) := by
  obtain ⟨st, X⟩ := z
  simp only [parties]
  split
  · rename_i B t hfd
    obtain ⟨hb, ha⟩ := find_some hfd
    split
    · rename_i β m₀ v s₄' hu hsm hv hr
      split
      · rename_i hc
        split
        · exact real_takes (i := i) hz hT hfd (by simp [hu]) (took_of_viewOf hv) rfl rfl rfl rfl rfl rfl rfl
            (fun k row e => by simp [take_took, e]) (by simp [take_took]) (fun h => by simpa [take_took] using h)
            (fun _ _ _ => by
              have hA := (hz b B hb).att t (List.mem_of_getElem? ha)
              simpa [take_took] using (hA.sent i .mask m₀ hsm).2.2.2.2 rfl)
            (fun k row _ => rfl) (Or.inl rfl)
        · rename_i hne
          exact real_cert hz hb (some i) rfl (valid_sum_drop ha hr fun _ => (rowChal_ne (by decide) _).symm)
            (fails_sum_drop hz hfd (by simp [hu]) fun h => hne ⟨h, trivial⟩)
      · exact hz
    · exact hz
  · exact hz

theorem parties_real_deliver {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)
    (hT : Γ.C.card < Γ.T) (b a : ℕ) (row : Row) (j : Fin N) (m : Msg N r) (z : State N r × Hidden)
    (hz : Real Γ sh z.1) :
    Leaves (fun r => Real Γ sh r.2.1) (parties up Γ (trueEngine A sh) (.inr (.deliver b a row j m)) z) := by
  obtain ⟨st, X⟩ := z
  simp only [parties]
  split
  · rename_i B t hfd
    obtain ⟨hb, ha⟩ := find_some hfd
    split
    · rename_i m' hm'
      split
      · rename_i hc
        split
        · exact real_deliver hz hT hfd hc.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 m'
        · rename_i hne
          refine real_cert hz hb none rfl ?_ ⟨t, ha, hc.2.2.1, hne⟩
          by_cases hj : j ∈ Γ.C
          · exact Or.inl hj
          · right
            rw [if_neg hj] at hm'
            split at hm'
            · rename_i h2; exact ⟨t, ha, hm', h2.symm⟩
            · simp at hm'
      · exact hz
    · exact hz
  · exact hz
/-- **Each step of the game keeps the invariant.** -/
theorem parties_real {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat)
    (hT : Γ.C.card < Γ.T) (x : Q₀ ⊕ Ask N r) (z : State N r × Hidden) (hz : Real Γ sh z.1) :
    Leaves (fun r => Real Γ sh r.2.1) (parties up Γ (trueEngine A sh) x z) := by
  obtain ⟨st, X⟩ := z
  rcases x with y | x
  · exact leaves_map_all _ _ fun _ => hz
  cases x with
  | batch S honest sg co =>
    simp only [parties, trueEngine]
    split
    · exact hz
    · rename_i hS
      refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun sg₀ _ => ?_
      refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun co₀ _ => ?_
      exact real_batch hz (not_not.1 hS) _ _ _
  | prepare b d sg co =>
    simp only [parties]
    split
    · rename_i B hB
      split
      · refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun sg₀ _ => ?_
        refine leaves_bind' (leaves_all' (fun _ => trivial) _) fun co₀ _ => ?_
        refine leaves_bind' (prepare_leaves A _ _ _ _ _ _) fun pe hpe => ?_
        obtain ⟨pub, e⟩ := pe
        obtain ⟨rows, hrows⟩ := hpe
        simp only at hrows; subst hrows
        exact real_prepare hz hT hB d _ _ rows
      · exact hz
    · exact hz
  | request b β =>
    simp only [parties]
    split
    · rename_i B hB
      split
      · exact real_request hz hB _
      · exact hz
    · exact hz
  | bind b j β =>
    simp only [parties]
    split
    · rename_i B hB
      split
      · rename_i hc
        exact real_bind hz hB j β hc.2.2.2.1 hc.2.2.2.2
      · exact hz
    · exact hz
  | start b a β =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · rename_i hc
        exact real_start hz hT hfd β hc.1 hc.2.2.1
      · exact hz
    · exact hz
  | first b a j =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · rename_i β hhead
        split
        · rename_i hc
          refine leaves_bind' (send_leaves A _ _ _ _ _ _ _ _) fun me hme => ?_
          obtain ⟨m, e⟩ := me
          simp only at hme; subst hme
          exact real_first hz hT hfd hhead hc.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
        · exact hz
      · exact hz
    · exact hz
  | second b a i s₁ => exact parties_real_second up A hT b a i s₁ (st, X) hz
  | third b a i s₂ s₃ => exact parties_real_third up A hT b a i s₂ s₃ (st, X) hz
  | fourth b a i s₄ => exact parties_real_fourth up A hT b a i s₄ (st, X) hz
  | deliver b a row j m => exact parties_real_deliver up A hT b a row j m (st, X) hz
end Steps4
end GyreHelped.Blame
