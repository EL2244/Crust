import Refine.Nunatak.Proof.Moves
import Refine.Nunatak.Proof.Party.Parts
/-! # The relation inside a call

A call takes the session out of the party. Mid relates the party, that session, the notes and the model's records. It reads no
mark of the model, so it is kept by every step of the model that leaves the records alone (Keeps). -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

/-! ## The model's records -/

def SameN (k k' : Protocol.NonceRec) : Prop := k'.roles = k.roles ∧ k'.X = k.X ∧ k'.g = k.g
def SameR (r r' : Protocol.AttemptRec etaMac) : Prop := r'.batch = r.batch ∧ r'.nonce = r.nonce ∧ r'.P = r.P ∧
  r'.eta = r.eta ∧ r'.maskedW1 = r.maskedW1 ∧ r'.key = r.key ∧ r'.tag = r.tag
theorem SameN.refl (k) : SameN k k := ⟨rfl, rfl, rfl⟩
theorem SameR.refl (r) : SameR r r := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- The records keep their values, and the challenges of all attempts but j stay. -/
structure Keeps (st st' : MState) (j : Option ℕ) : Prop where
  batches : st'.batches = st.batches
  nonces : ∀ a : ℕ, ∀ k ∈ st.nonces[a]?, ∃ k' ∈ st'.nonces[a]?, SameN k k'
  attempts : ∀ a : ℕ, ∀ r ∈ st.attempts[a]?, ∃ r' ∈ st'.attempts[a]?, SameR r r' ∧ (j ≠ some a → r'.challenge = r.challenge)
variable {st st' : MState} {j : ℕ} {r r' : Protocol.AttemptRec etaMac} {k k' : Protocol.NonceRec}
theorem Keeps.refl (st : MState) (j) : Keeps st st j :=
  ⟨rfl, fun _ k h => ⟨k, h, .refl k⟩, fun _ r h => ⟨r, h, .refl r, fun _ => rfl⟩⟩
theorem Keeps.endSession (st : MState) (p : Party) (j) : Keeps st (st.endSession p) j :=
  ⟨rfl, fun _ k h => ⟨k.endBy p, by simp [State.endSession, Option.mem_def.1 h], rfl, rfl, rfl⟩,
    fun _ r h => ⟨r, h, .refl r, fun _ => rfl⟩⟩
theorem Keeps.put (f : st.find j = some (r, k)) (hr : SameR r r') (hk : SameN k k') (more : Log) (o : Option ℕ)
    (hc : o ≠ some j → r'.challenge = r.challenge) : Keeps st (st.put j r' k' more) o := by
  obtain ⟨fa, fn⟩ := find_iff.1 f
  have la := (List.getElem?_eq_some_iff.1 fa).1
  have ln := (List.getElem?_eq_some_iff.1 fn).1
  refine ⟨rfl, fun a k₁ h => ?_, fun a r₁ h => ?_⟩
  · by_cases e : r.nonce = a
    · subst e
      obtain rfl : k = k₁ := Option.some.inj (fn.symm.trans h)
      exact ⟨k', by simp [State.put, hr.2.1, ln], hk⟩
    · exact ⟨k₁, by simpa [State.put, hr.2.1, List.getElem?_set, e] using h, .refl _⟩
  · by_cases e : j = a
    · subst e
      obtain rfl : r = r₁ := Option.some.inj (fa.symm.trans h)
      exact ⟨r', by simp [State.put, la], hr, hc⟩
    · exact ⟨r₁, by simpa [State.put, List.getElem?_set, e] using h, .refl _, fun _ => rfl⟩
theorem Keeps.trans {st₁ st₂ st₃ : MState} {o} (h : Keeps st₁ st₂ o) (h' : Keeps st₂ st₃ o) : Keeps st₁ st₃ o := by
  refine ⟨h'.batches.trans h.batches, fun a k₁ e => ?_, fun a r₁ e => ?_⟩
  · obtain ⟨k₂, e₂, x⟩ := h.nonces a k₁ e
    obtain ⟨k₃, e₃, y⟩ := h'.nonces a k₂ e₂
    exact ⟨k₃, e₃, y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.trans x.2.2⟩
  · obtain ⟨r₂, e₂, ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩, x⟩ := h.attempts a r₁ e
    obtain ⟨r₃, e₃, ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩, y⟩ := h'.attempts a r₂ e₂
    exact ⟨r₃, e₃, ⟨b₁.trans a₁, b₂.trans a₂, b₃.trans a₃, b₄.trans a₄, b₅.trans a₅, b₆.trans a₆, b₇.trans a₇⟩,
      fun o => (y o).trans (x o)⟩
theorem Keeps.find {o a} (h : Keeps st st' o) (f : st.find a = some (r, k)) :
    ∃ r' k', st'.find a = some (r', k') ∧ SameR r r' ∧ SameN k k' ∧ (o ≠ some a → r'.challenge = r.challenge) := by
  obtain ⟨fa, fn⟩ := find_iff.1 f
  obtain ⟨r', e, x, y⟩ := h.attempts a r fa
  obtain ⟨k', e', z⟩ := h.nonces _ k fn
  exact ⟨r', k', find_iff.2 ⟨e, x.2.1 ▸ e'⟩, x, z, y⟩

section Setting
variable {K : Keys} (hr : SameR r r') (hk : SameN k k')
include hr hk
theorem v_same (c) : (K.at r' k').v c = (K.at r k).v c := by
  funext J; simp only [Setting.v, responseAt, hr.2.2.1, hk.1, hk.2.1, hk.2.2]
theorem HoldsAttempt.same {i h} (x : HoldsAttempt i (K.at r k) h) : HoldsAttempt i (K.at r' k') h := by
  obtain ⟨-, -, a₃, a₄, a₅, a₆, a₇⟩ := hr
  obtain ⟨-, b₂, b₃⟩ := hk
  have piece {a J} (y : HoldsPiece (K.at r k) h a J) : HoldsPiece (K.at r' k') h a J :=
    ⟨by simpa only [b₂] using y.xi, by simpa only [b₂] using y.dither, by simpa only [a₃] using y.mask,
      by simpa only [a₃, b₂, b₃] using y.xi2⟩
  exact ⟨piece x.own, piece x.common, by simpa only [b₃] using x.rounding, by simpa only [a₄] using x.eta,
    by simpa only [a₅] using x.masked, by simpa only [a₇] using x.tags, by simpa only [a₆] using x.keys⟩
theorem IsOwn.same {i o c} (x : IsOwn i (K.at r k) o c) : IsOwn i (K.at r' k') o c := by
  unfold IsOwn at *; rw [v_same hr hk]; exact x
theorem IsStarted.same {y log msg} (x : IsStarted (K.at r k) y log msg) : IsStarted (K.at r' k') y log msg :=
  ⟨⟨x.1.1, x.1.2.same hr hk⟩, x.2⟩
theorem IsAnswered.same {y log ch} (x : IsAnswered (K.at r k) y log ch) : IsAnswered (K.at r' k') y log ch :=
  ⟨⟨x.1.1, x.1.2.same hr hk⟩, x.2.1, x.2.2.1, x.2.2.2.same hr hk⟩
theorem IsOpened.same {y log msg ch hi} (x : IsOpened (K.at r k) y log msg ch hi) : IsOpened (K.at r' k') y log msg ch hi :=
  ⟨⟨x.1.1, x.1.2.same hr hk⟩, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.same hr hk⟩
theorem HasStep.same {y u msg sid tr} (hc : r'.challenge = r.challenge) (x : HasStep K y u msg sid tr r k) :
    HasStep K y u msg sid tr r' k' := by
  cases y <;> cases u <;> simp only [HasStep] at x ⊢
  · exact ⟨x.1, x.2.1, IsStarted.same hr hk x.2.2⟩
  · obtain ⟨a, b, ch, c, d⟩ := x; exact ⟨a, b, ch, hc ▸ c, IsOpened.same hr hk d⟩
  · obtain ⟨a, b, ch, c, d⟩ := x; exact ⟨a, b, ch, hc ▸ c, IsAnswered.same hr hk d⟩
end Setting

/-! ## The party -/

/-- x' differs from x in the marks spent, busy and used, the count made and the session alone. -/
structure Like (x x' : nunatak.party.Party) : Prop where
  fixed : { x' with nonces := x.nonces, attempts := x.attempts, made := x.made, signing := x.signing } = x
  nonces : x'.nonces.val.map (fun m => { m with spent := false, busy := false }) =
    x.nonces.val.map fun m => { m with spent := false, busy := false }
  attempts : x'.attempts.val.map (fun m => { m with used := false }) = x.attempts.val.map fun m => { m with used := false }
/-- The note holds the party's marks. -/
def Marks (x : nunatak.party.Party) (n : Note) : Prop :=
  marks x = (n.batches, n.nonces, n.attempts) ∧ x.made.val = n.made ∧ working x = n.working
variable {x x' x'' : nunatak.party.Party} {n : Note}
theorem Like.refl (x : nunatak.party.Party) : Like x x := ⟨rfl, rfl, rfl⟩
theorem Like.fields (h : Like x x') : x'.number = x.number ∧ x'.secret = x.secret ∧ x'.pk = x.pk ∧ x'.public = x.public ∧
    x'.t0 = x.t0 ∧ x'.seal = x.seal ∧ x'.batches = x.batches ∧ x'.preparing = x.preparing ∧ x'.seen = x.seen := by
  have := h.fixed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← this]
theorem Like.trans (h : Like x x') (h' : Like x' x'') : Like x x'' := by
  refine ⟨?_, h'.nonces.trans h.nonces, h'.attempts.trans h.attempts⟩
  have a := h.fields; have b := h'.fields
  cases x; cases x'; cases x''; simp_all
theorem Like.same (h : Like x x') : Same x x' ∧ x'.preparing = x.preparing :=
  ⟨⟨h.fields.2.2.1, h.fields.2.2.2.2.2.1, h.fields.2.1, h.fields.2.2.2.2.2.2.2.2⟩, h.fields.2.2.2.2.2.2.2.1⟩
theorem Same.refl (x : nunatak.party.Party) : Same x x := ⟨rfl, rfl, rfl, rfl⟩
theorem Same.trans (h : Same x x') (h' : Same x' x'') : Same x x'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩
theorem Like.signing (x : nunatak.party.Party) (s) : Like x { x with signing := s } := ⟨rfl, rfl, rfl⟩
theorem Like.key_held (h : Like x x') (ρ) : nunatak.party.Party.key_held x' ρ = nunatak.party.Party.key_held x ρ := by
  obtain ⟨a, b, -, c, d, -⟩ := h.fields
  simp only [nunatak.party.Party.key_held, nunatak.party.Party.piece_keys, a, b, c, d]
theorem Like.length (h : Like x x') : x'.attempts.val.length = x.attempts.val.length ∧
    x'.nonces.val.length = x.nonces.val.length :=
  ⟨by simpa using congrArg List.length h.attempts, by simpa using congrArg List.length h.nonces⟩
theorem Like.attempt (h : Like x x') {t : ℕ} {m'} (e : x'.attempts.val[t]? = some m') :
    ∃ m, x.attempts.val[t]? = some m ∧ { m' with used := false } = { m with used := false } := by
  have := congrArg (·[t]?) h.attempts
  simp only [List.getElem?_map, e, Option.map_some] at this
  obtain ⟨m, a, b⟩ := Option.map_eq_some_iff.1 this.symm
  exact ⟨m, a, b.symm⟩
theorem Like.ranges (h : Like x x') (a : Ranges x) : Ranges x' := by
  intro m' hm
  obtain ⟨t, ht⟩ := List.getElem?_of_mem hm
  obtain ⟨m, e, y⟩ := h.attempt ht
  have := a m (List.mem_of_getElem? e)
  simp only [nunatak.party.AttemptMark.mk.injEq] at y
  rw [h.fields.2.2.2.2.2.2.1, h.length.2, y.1, y.2.2.1]; exact this
theorem Marks.get (h : Marks x n) {t : ℕ} {m} (e : x.attempts.val[t]? = some m) :
    n.attempts[t]! = ⟨m.batch.val, m.number.val, m.nonce.val, m.used⟩ := by
  have : n.attempts = _ := (congrArg (·.2.2) h.1).symm
  simp [this, marks, List.getElem!_eq_getElem?_getD, e]
theorem Marks.length (h : Marks x n) : n.attempts.length = x.attempts.val.length ∧ n.nonces.length = x.nonces.val.length ∧
    n.batches.length = x.batches.val.length := by
  have := h.1
  simp only [marks, Prod.mk.injEq] at this
  obtain ⟨a, b, c⟩ := this
  simp [← a, ← b, ← c]
theorem Marks.nonceAt (h : Marks x n) {t : ℕ} (ht : t < x.attempts.val.length) : nonceAt x t = n.attempts[t]!.nonce := by
  rw [h.get (List.getElem?_eq_getElem ht)]; simp [Refine.Nunatak.nonceAt, ht]
theorem Marks.noteOf (h : Marks x n) : noteOf x = { n with session := none } := by
  have := h.1
  simp only [Refine.Nunatak.noteOf, this, h.2.1, h.2.2]
theorem Marks.session (h : Marks x n) (s s') : Marks { x with signing := s } { n with session := s' } := h
/-- A change of the marks of the nonce of attempt t. -/
theorem Marks.mark (h : Marks x n) {t : ℕ} (ht : t < x.attempts.val.length) (a b : Bool → Bool)
    (e : x'.nonces.val = x.nonces.val.modify (Refine.Nunatak.nonceAt x t) fun m => { m with spent := a m.spent, busy := b m.busy })
    (rest : { x' with nonces := x.nonces } = x) :
    Marks x' (n.mark t fun m => { m with spent := a m.spent, busy := b m.busy }) ∧ Like x x' := by
  have f : x' = { x with nonces := x'.nonces } := by rw [← rest]
  have m := h.1
  simp only [marks, Prod.mk.injEq] at m
  refine ⟨⟨?_, by rw [f]; exact h.2⟩, ⟨by rw [f], ?_, by rw [f]⟩⟩
  · rw [f]
    simp only [marks, Note.mark, ← m.1, ← m.2.1, ← h.nonceAt ht, e, Prod.mk.injEq, true_and, m.2.2, and_true]
    refine List.ext_getElem? fun c => ?_
    simp only [List.getElem?_map, List.getElem?_modify]
    cases x.nonces.val[c]? <;> simp <;> split <;> simp
  · rw [e]
    refine List.ext_getElem? fun c => ?_
    simp only [List.getElem?_map, List.getElem?_modify]
    cases x.nonces.val[c]? <;> simp <;> split <;> simp
theorem Marks.drop (h : Marks x n) {t : ℕ} (ht : t < x.attempts.val.length) (e : x'.nonces.val = dropIn x x.nonces.val t)
    (rest : { x' with nonces := x.nonces } = x) : Marks x' (n.drop t) ∧ Like x x' :=
  h.mark ht (fun _ => true) (fun _ => false) e rest
/-- Attempt t is marked used, and the count made moves. -/
theorem Marks.used (h : Marks x n) {t : ℕ} (e : x'.attempts.val = x.attempts.val.modify t ({ · with used := true }))
    (rest : { x' with attempts := x.attempts, made := x.made } = x) :
    Marks x' { n with attempts := n.attempts.modify t ({ · with used := true }), made := x'.made.val } ∧ Like x x' := by
  have f : x' = { x with attempts := x'.attempts, made := x'.made } := by rw [← rest]
  have m := h.1
  simp only [marks, Prod.mk.injEq] at m
  refine ⟨⟨?_, rfl, by rw [f]; exact h.2.2⟩, ⟨by rw [f], by rw [f], ?_⟩⟩
  · rw [f]
    simp only [marks, ← m.1, ← m.2.1, ← m.2.2, e, Prod.mk.injEq, true_and]
    refine List.ext_getElem? fun c => ?_
    simp only [List.getElem?_map, List.getElem?_modify]
    cases x.attempts.val[c]? <;> simp <;> split <;> simp
  · rw [e]
    refine List.ext_getElem? fun c => ?_
    simp only [List.getElem?_map, List.getElem?_modify]
    cases x.attempts.val[c]? <;> simp <;> split <;> simp

variable (O : Oracles) (K : Keys) (p : Party)
/-- Mirrors without the session. -/
structure Base (x : nunatak.party.Party) (N : Notes) (st : MState) : Prop where
  number : x.number.val = p
  pieces : ∀ J : Party, J ≠ p → IsPair (x.secret.s1.val[J.val]!).val (x.secret.s2.val[J.val]!).val (K.piece J) ∧
    bytes (x.secret.pair.val[J.val]!).val = K.pair J
  key : IsKey x.public K.a (image K.a.2 K.s) ∧ Below q x.t0.val (modq (low (image K.a.2 K.s)))
  marks : Marks x (N.party p)
  batches : ∀ b ∈ x.batches.val, ∃ B ∈ st.batches[N.names.batch (bytes b.sid.val)]?, ∃ i, HasBatch O K p N.link b B i
  nonces : ∀ m ∈ x.nonces.val, ∃ n ∈ st.nonces[N.names.nonce (oldName m.name)]?, ∃ i, HasNonce O K p m n i
  attempts : ∀ t, ∀ m ∈ x.attempts.val[t]?, ∃ b ∈ x.batches.val[m.batch.val]?,
    ∃ r ∈ st.attempts[N.names.attempt ((N.party p).id t)]?, some r.batch = st.batches[N.names.batch (bytes b.sid.val)]? ∧
      ∀ i, r.batch.roles (roleOf i) = p → HasAttempt O K (bytes b.sid.val) m r i
/-- One step of the session against its note. -/
def StepRel (x : nunatak.party.Party) (N : Notes) (st : MState) (msg : Bytes) (s : nunatak.party.Step) (u : Stage) : Prop :=
  (s = .Done ∧ u = .done) ∨ ∃ t ∈ u.attempt,
    ∃ r ∈ st.find (N.names.attempt ((N.party p).id t)), HasStep K s u msg ((N.party p).id t).1 x.public.tr r.1 r.2
/-- The relation inside a call, with the session y of the crate and z of the notes. -/
structure Mid (x : nunatak.party.Party) (y : nunatak.party.Signing) (z : Session) (N : Notes) (st : MState) : Prop where
  base : Base O K p x N st
  note : (N.party p).session = some z
  session : HasSession O K p x N st y z
variable {O K p} {N N' : Notes} {y y' : nunatak.party.Signing} {z z' : Session}
theorem Base.ranges (h : Base O K p x N st) (s : Sound p (N.party p) N.names st) : Ranges x := by
  intro m hm
  obtain ⟨t, ht⟩ := List.getElem?_of_mem hm
  obtain ⟨b, hb, -⟩ := h.attempts t m ht
  have l := (List.getElem?_eq_some_iff.1 ht).1
  obtain ⟨m', r₀, k₀, i₀, pl⟩ := s.placed (h.marks.length.1 ▸ l)
  have := (List.getElem?_eq_some_iff.1 pl.note).1
  rw [h.marks.get ht, h.marks.length.2.1] at this
  exact ⟨(List.getElem?_eq_some_iff.1 hb).1, this⟩
/-- Whether the batch in work names the nonce of attempt t. -/
theorem named_note (h : Base O K p x N st) (r : Ranges x) {t : ℕ} {a : nunatak.party.AttemptMark}
    (ha : x.attempts.val[t]? = some a) :
    nunatak.party.Party.named x a.nonce ⦃ b => b = true ↔ (N.party p).Named t ⦄ := by
  rw [named_eq h.marks.1 h.marks.2.2 r ha]; simp
theorem Mirrors.base (h : Mirrors O K p x N st) : Base O K p x N st :=
  ⟨h.number, h.pieces, h.key, h.marks, h.batches, h.nonces, h.attempts⟩
theorem Base.signing (h : Base O K p x N st) (s) : Base O K p { x with signing := s } N st :=
  ⟨h.number, h.pieces, h.key, h.marks, h.batches, h.nonces, h.attempts⟩
theorem Base.mirrors (h : Base O K p x N st) (a : x.signing = none) (b : (N.party p).session = none) : Mirrors O K p x N st :=
  ⟨h.number, h.pieces, h.key, h.marks, h.batches, h.nonces, h.attempts, by rw [a, b]; trivial⟩
theorem HasSession.like (h : HasSession O K p x N st y z) (l : Like x x') : HasSession O K p x' N st y z :=
  ⟨h.notes, (l.key_held _).trans h.key, l.fields.2.2.2.2.2.2.1 ▸ h.batches, l.fields.2.2.2.1 ▸ h.steps⟩
theorem Mirrors.mid (h : Mirrors O K p x N st) (e : x.signing = some y) :
    ∃ z, Mid O K p { x with signing := none } y z N st := by
  have s := h.session
  rw [e] at s
  cases o : (N.party p).session with
  | none => rw [o] at s; exact s.elim
  | some z => rw [o] at s; exact ⟨z, h.base.signing none, o, HasSession.like s (Like.signing x none)⟩
theorem Mirrors.noSession (h : Mirrors O K p x N st) (e : x.signing = none) : (N.party p).session = none := by
  have s := h.session
  rw [e] at s
  cases o : (N.party p).session with
  | none => rfl
  | some z => rw [o] at s; exact s.elim
theorem Mid.mirrors (h : Mid O K p x y z N st) : Mirrors O K p { x with signing := some y } N st :=
  ⟨h.base.number, h.base.pieces, h.base.key, h.base.marks, h.base.batches, h.base.nonces, h.base.attempts,
    by rw [h.note]; exact h.session.like (Like.signing x _)⟩
/-- The names of attempts follow the marks. -/
theorem id_of_marks {n n' : Note} (h : Marks x n) (h' : Marks x' n') (l : Like x x') (t : ℕ) : n'.id t = n.id t := by
  have b : n'.batches = n.batches := by
    have a := congrArg (·.1) h.1; have a' := congrArg (·.1) h'.1
    simp only [marks] at a a'; rw [← a, ← a', l.fields.2.2.2.2.2.2.1]
  cases e : x'.attempts.val[t]? with
  | none =>
    have c := List.getElem?_eq_none_iff.1 e
    simp only [Note.id, b, List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (h'.length.1 ▸ c : n'.attempts.length ≤ t),
      List.getElem?_eq_none (h.length.1 ▸ l.length.1 ▸ c : n.attempts.length ≤ t)]
  | some m' =>
    obtain ⟨m, e', y⟩ := l.attempt e
    simp only [nunatak.party.AttemptMark.mk.injEq] at y
    simp only [Note.id, b, h.get e', h'.get e, y.1, y.2.1]
/-- Base is kept when the marks move together and the records stay. -/
theorem Base.keep (h : Base O K p x N st) (l : Like x x') (m : Marks x' (N'.party p)) (names : N'.names = N.names)
    (link : N'.link = N.link) {o} (kp : Keeps st st' o) : Base O K p x' N' st' := by
  obtain ⟨a₁, a₂, -, a₃, a₄, -, a₅, -⟩ := l.fields
  refine ⟨a₁ ▸ h.number, by simpa only [a₂] using h.pieces, by simpa only [a₃, a₄] using h.key,
    m, fun b hb => ?_, fun m' hm => ?_, fun t m' hm => ?_⟩
  · obtain ⟨B, e, rest⟩ := h.batches b (a₅ ▸ hb)
    exact ⟨B, by simpa only [names, kp.batches] using e, by simpa only [link] using rest⟩
  · obtain ⟨c, hc⟩ := List.getElem?_of_mem hm
    have := congrArg (·[c]?) l.nonces
    simp only [List.getElem?_map, show x'.nonces.val[c]? = some m' from hc, Option.map_some] at this
    obtain ⟨m₀, e₀, y⟩ := Option.map_eq_some_iff.1 this.symm
    simp only [nunatak.party.NonceMark.mk.injEq] at y
    obtain ⟨k₀, e, i, w⟩ := h.nonces m₀ (List.mem_of_getElem? e₀)
    obtain ⟨k₁, e₁, s₁, s₂, s₃⟩ := kp.nonces _ k₀ e
    refine ⟨k₁, by simpa only [names, ← y.1] using e₁, i, ?_, ?_, ?_⟩
    · rw [s₁, ← y.2.1]; exact w.roles
    · rw [s₁, s₂, ← y.1]; exact w.pieces
    · rw [s₃, ← y.2.2.1]; exact w.rounding
  · obtain ⟨m₀, e₀, y⟩ := l.attempt hm
    simp only [nunatak.party.AttemptMark.mk.injEq] at y
    obtain ⟨y₁, y₂, -, y₄, y₅, -⟩ := y
    obtain ⟨b, hb, r₀, e, s, w⟩ := h.attempts t m₀ e₀
    obtain ⟨r₁, e₁, ⟨s₁, -, s₃, s₄, s₅, s₆, s₇⟩, -⟩ := kp.attempts _ r₀ e
    have id' : (N'.party p).id t = (N.party p).id t := id_of_marks h.marks m l t
    refine ⟨b, by simpa only [a₅, y₁] using hb, r₁, ?_, by simpa only [names, s₁, kp.batches] using s, fun i hi => ?_⟩
    · rw [names, id']; exact e₁
    · have w := w i (s₁ ▸ hi)
      exact ⟨by simpa only [s₁, s₃, y₂] using w.pieces, by simpa only [s₁, s₄, y₂] using w.eta,
        by simpa only [s₁, s₆, y₂] using w.key, by simpa only [s₅, y₄] using w.masked,
        by simpa only [s₇, y₅] using w.tags⟩
/-- A step's relation is kept when its attempt keeps its challenge. -/
theorem StepRel.keep {msg s u o} (h : StepRel K p x N st msg s u) (tr : x'.public = x.public)
    (id : ∀ t, (N'.party p).id t = (N.party p).id t) (names : N'.names = N.names) (kp : Keeps st st' o)
    (other : ∀ t ∈ u.attempt, o ≠ some (N.names.attempt ((N.party p).id t))) : StepRel K p x' N' st' msg s u := by
  rcases h with h | ⟨t, ht, ⟨r₀, k₀⟩, f, H⟩
  · exact .inl h
  · obtain ⟨r₁, k₁, f₁, a, b, c⟩ := kp.find f
    exact .inr ⟨t, ht, (r₁, k₁), by rw [names, id]; exact f₁, by rw [id, tr]; exact H.same a b (c (other t ht))⟩
/-- Mid is kept when the marks move together, the records stay, and the steps are related again. -/
theorem Mid.keep (h : Mid O K p x y z N st) (l : Like x x') (m : Marks x' (N'.party p)) (names : N'.names = N.names)
    (link : N'.link = N.link) {o} (kp : Keeps st st' o) (note : (N'.party p).session = some z')
    (same : { y' with steps := y.steps, released := y.released } = y)
    (same' : z'.msg = z.msg ∧ z'.width = z.width ∧ z'.roles = z.roles) (released : y'.released = z'.released)
    (steps : List.Forall₂ (StepRel K p x' N' st' z.msg) y'.steps.val z'.steps) : Mid O K p x' y' z' N' st' := by
  have f : y' = { y with steps := y'.steps, released := y'.released } := by rw [← same]
  obtain ⟨a, b, c, -, d⟩ := h.session.notes
  refine ⟨h.base.keep l m names link kp, note, ?_, ?_, ?_, same'.1 ▸ steps⟩
  · rw [same'.1, same'.2.1, same'.2.2]; refine ⟨?_, ?_, ?_, released, d⟩ <;> rw [f] <;> assumption
  · rw [l.key_held, f]; exact h.session.key
  · rw [l.fields.2.2.2.2.2.2.1, link, f]; exact h.session.batches
/-- All steps are kept if no challenge changes. -/
theorem Mid.steps_keep (h : Mid O K p x y z N st) (l : Like x x') (m : Marks x' (N'.party p)) (names : N'.names = N.names)
    {o} (kp : Keeps st st' o) (other : ∀ u ∈ z.steps, ∀ t ∈ u.attempt, o ≠ some (N.names.attempt ((N.party p).id t))) :
    List.Forall₂ (StepRel K p x' N' st' z.msg) y.steps.val z.steps := by
  have := h.session.steps
  refine List.forall₂_iff_get.2 ⟨this.length_eq, fun a b c => ?_⟩
  exact StepRel.keep ((List.forall₂_iff_get.1 this).2 a b c) l.fields.2.2.2.1 (id_of_marks h.base.marks m l) names kp
    (other _ (List.get_mem _ _))
theorem forall₂_set {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') (a : ℕ) {u v}
    (e : R u v) : List.Forall₂ R (l.set a u) (l'.set a v) := by
  refine List.forall₂_iff_get.2 ⟨by simpa using h.length_eq, fun c b d => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_set]
  split
  · exact e
  · exact (List.forall₂_iff_get.1 h).2 c (by simpa using b) (by simpa using d)
theorem StepRel.attempt {msg s u} (h : StepRel K p x N st msg s u) : Step.attempt s = u.attempt := by
  rcases h with ⟨rfl, rfl⟩ | ⟨t, -, r₀, -, H⟩
  · rfl
  · cases s <;> cases u <;> simp only [HasStep] at H <;> exact congrArg some H.1
/-- The step at a position is taken. -/
theorem Mid.take (h : Mid O K p x y z N st) {pos : ℕ} (e : y'.steps.val = y.steps.val.set pos .Done)
    (rest : { y' with steps := y.steps } = y) :
    Mid O K p x y' { z with steps := z.steps.set pos .done } (N.upd p (·.onSteps (·.set pos .done))) st := by
  have m : Marks x ((N.upd p (·.onSteps (·.set pos .done))).party p) := by rw [upd_party]; exact h.base.marks
  refine h.keep (.refl x) m rfl rfl (.refl st none) (by simp [Note.onSteps, Note.inSession, h.note]) (by rw [← rest])
    ⟨rfl, rfl, rfl⟩ (by rw [← rest] at h; exact h.session.notes.2.2.2.1) ?_
  rw [e]
  exact forall₂_set (h.steps_keep (.refl x) m rfl (.refl st none) fun _ _ _ _ => by simp) pos (.inl ⟨rfl, rfl⟩)

end Refine.Nunatak
