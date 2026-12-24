import GyreHelped.Engine.Proof.Basic
/-! # Controls: one process of a helper in a batch, and a holder's nonce struck at its take

A signing batch reads its streams by its run, task and list of nonces (`Slot`), so every process that joins one list of nonces
reads the same streams, and two such processes of one helper, driven alike, hold the same tapes (`held_same`), hence the same
nonce share `ξ` of each group. The game keeps one process of a helper in a batch in two ways, and each control removes one.

* **A joined process's own nonce is its number.** The join of process `n` needs the helper's entry of the list to be `n`.
  Without this test, two processes of one helper join one list (`joinLoose_two`), and hand off the same `ξ` under two
  labels, on two messages, which gives the key. With it, a helper has at most one process in a batch in every reached state
  (`one_process`).
* **A holder's nonce is struck at its take.** The take of a label strikes the holder's nonce that the label names. Without the
  strike, a holder takes two labels on one nonce (`acceptLoose_two`), so its rounds for two messages share one nonce. With it,
  a second take on that nonce is refused and changes nothing (`accept_struck`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common

variable {p : Setup} {L : Layer.LockField}

/-! ## One process of a helper in a batch -/

/-- Two processes of one party, in one run and one batch, with the same named streams, counts and deliveries, hold the same
tapes: streams are read by the run and the batch, not by the process. -/
theorem held_same {κ : ℕ} (ω : Table p L) {x y : Proc p κ} (hp : x.party = y.party) (hr : x.run = y.run)
    (hd : x.dealNamed = y.dealNamed) (ht : x.takeNamed = y.takeNamed) (hg : x.got = y.got) (hc : x.counts = y.counts)
    (d : Dealing p) (V : List (Input κ)) (k : ℕ) : x.held ω d V k = y.held ω d V k := by
  have hs : x.stream ω = y.stream ω := by
    funext d' k' a b; simp only [Proc.stream, hp, ht, hd, hr]
  have hss : x.streams ω = y.streams ω := by funext d' k' i j; simp only [Proc.streams, hs]
  simp only [Proc.held, hp, hss, hg, hc]

/-- The join without its test that the helper's entry of the list is the process's number. -/
def joinLoose (s : State p L) (n : ℕ) (ns : Fin p.M → Nonce p) : State p L :=
  match s.batches[n]? with
  | some x => if x.nonces = none then { s with batches := s.batches.set n { x with nonces := some ns } } else s
  | none => s

theorem joinLoose_at {s : State p L} {n : ℕ} {x : Proc p p.κ} (hx : s.batches[n]? = some x) (h0 : x.nonces = none)
    (ns : Fin p.M → Nonce p) : (joinLoose s n ns).batches[n]? = some { x with nonces := some ns } := by
  simp only [joinLoose, hx, h0, if_true]
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1]

theorem joinLoose_ne {s : State p L} {n m : ℕ} (h : m ≠ n) (ns : Fin p.M → Nonce p) :
    (joinLoose s n ns).batches[m]? = s.batches[m]? := by
  unfold joinLoose; split
  · split_ifs
    · exact List.getElem?_set_ne (Ne.symm h)
    · rfl
  · rfl

/-- **Control for the own nonce.** Without the test, two processes of one helper that have not joined join one list of nonces,
and both are then its members of that batch. -/
theorem joinLoose_two {s : State p L} {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) {x₁ x₂ : Proc p p.κ}
    (h₁ : s.batches[n₁]? = some x₁) (h₂ : s.batches[n₂]? = some x₂) (h₁0 : x₁.nonces = none) (h₂0 : x₂.nonces = none)
    (ns : Fin p.M → Nonce p) :
    ((joinLoose (joinLoose s n₁ ns) n₂ ns).batches[n₁]?).bind (·.nonces) = some ns ∧
      ((joinLoose (joinLoose s n₁ ns) n₂ ns).batches[n₂]?).bind (·.nonces) = some ns := by
  have e₂ : (joinLoose s n₁ ns).batches[n₂]? = some x₂ := by rw [joinLoose_ne (Ne.symm hne)]; exact h₂
  constructor
  · rw [joinLoose_ne hne, joinLoose_at h₁ h₁0]; rfl
  · rw [joinLoose_at e₂ h₂0]; rfl

/-- **Twin.** With the test, in every reached state, two processes of one helper that joined one list of nonces are one
process. -/
theorem one_process {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}
    (hB : Basic expandA sl ω s) {n₁ n₂ : ℕ} {x₁ x₂ : Proc p p.κ} (h₁ : s.batches[n₁]? = some x₁)
    (h₂ : s.batches[n₂]? = some x₂) (hp : x₁.party = x₂.party) {ns : Fin p.M → Nonce p} (hn₁ : x₁.nonces = some ns)
    (hn₂ : x₂.nonces = some ns) : n₁ = n₂ := by
  obtain ⟨j₁, hj₁, -, -, hns₁, -⟩ := hB.batches n₁ x₁ h₁
  obtain ⟨j₂, hj₂, -, -, hns₂, -⟩ := hB.batches n₂ x₂ h₂
  have : j₁ = j₂ := by rw [hj₁, hj₂] at hp; exact Sum.inl.inj hp
  subst this
  rw [← hns₁ ns hn₁, ← hns₂ ns hn₂]

/-! ## A holder's nonce struck at its take -/

section Accept
variable (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)

/-- The take of a label without the strike of the holder's nonce. -/
def acceptLoose (s : State p L) (i : Fin p.N) (lab : Label p) (named : ℕ → Fin p.M → Layer.Share L p.N) :
    Bool × State p L :=
  match s.nonces[(lab.req.nonces i).val]? with
  | some (i', true) =>
    if i ∉ p.Cs ∧ i' = i ∧ lab.req.Rules ∧ i ∈ lab.req.signers ∧
        (∀ a ∈ lab.req.senders, a ∉ p.Ch → (a, .label lab) ∈ s.said) ∧ lab.rid.run ∈ s.born ∧
        (holderKey expandA sl ω s i lab.rid.run).isSome then
      (true, { s with takes := s.takes ++ [(i, lab, named)] })
    else (false, s)
  | _ => (false, s)

/-- What the loose take tests of a label at a state. -/
def LooseOk (s : State p L) (i : Fin p.N) (lab : Label p) : Prop :=
  i ∉ p.Cs ∧ lab.req.Rules ∧ i ∈ lab.req.signers ∧ (∀ a ∈ lab.req.senders, a ∉ p.Ch → (a, .label lab) ∈ s.said) ∧
    lab.rid.run ∈ s.born ∧ (holderKey expandA sl ω s i lab.rid.run).isSome

/-- **Control for the strike.** Without the strike, a holder whose nonce is live takes two labels that name that nonce, one
after the other, when each meets the take's other tests. -/
theorem acceptLoose_two {s : State p L} {i : Fin p.N} {lab lab' : Label p} (named named' : ℕ → Fin p.M → Layer.Share L p.N)
    (he : lab'.req.nonces i = lab.req.nonces i) (hlive : s.nonces[(lab.req.nonces i).val]? = some (i, true))
    (h : LooseOk expandA sl ω s i lab)
    (h' : LooseOk expandA sl ω { s with takes := s.takes ++ [(i, lab, named)] } i lab') :
    (acceptLoose expandA sl ω s i lab named).1 = true ∧
      (acceptLoose expandA sl ω (acceptLoose expandA sl ω s i lab named).2 i lab' named').1 = true := by
  have h1 : acceptLoose expandA sl ω s i lab named = (true, { s with takes := s.takes ++ [(i, lab, named)] }) := by
    unfold acceptLoose; rw [hlive]; dsimp only
    rw [if_pos ⟨h.1, rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩]
  refine ⟨by rw [h1], ?_⟩
  rw [h1]
  have hlive' : ({ s with takes := s.takes ++ [(i, lab, named)] } : State p L).nonces[(lab'.req.nonces i).val]? =
      some (i, true) := by rw [he]; exact hlive
  unfold acceptLoose; rw [hlive']; dsimp only
  rw [if_pos ⟨h'.1, rfl, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2⟩]

/-- **Twin.** With the strike, once a holder's nonce is struck, a take of any label that names it is refused and changes
nothing. -/
theorem accept_struck {Q : Type} {R : Q → Type} (H : Bytes → Out) {s : State p L} {i : Fin p.N} {lab : Label p}
    (named : ℕ → Fin p.M → Layer.Share L p.N) (hs : s.nonces[(lab.req.nonces i).val]? = some (i, false)) :
    answer (Q := Q) (R := R) H expandA sl ω (.accept i lab named) s = pure (false, s) := by
  simp only [answer, answerWith, hs]

/-- The take strikes the nonce whenever the label meets the rules, whether or not it is taken. -/
theorem accept_strikes {Q : Type} {R : Q → Type} (H : Bytes → Out) {s : State p L} {i : Fin p.N} {lab : Label p}
    (named : ℕ → Fin p.M → Layer.Share L p.N) (hlive : s.nonces[(lab.req.nonces i).val]? = some (i, true))
    (hr : i ∉ p.Cs ∧ lab.req.Rules ∧ i ∈ lab.req.signers) :
    Leaves (fun y : Bool × State p L => y.2.nonces[(lab.req.nonces i).val]? = some (i, false))
      (answer (Q := Q) (R := R) H expandA sl ω (.accept i lab named) s) := by
  have hlt := (List.getElem?_eq_some_iff.1 hlive).1
  simp only [answer, answerWith, hlive]
  split_ifs with hc
  · exact List.getElem?_set_self hlt
  · exact List.getElem?_set_self hlt
  · exact absurd ⟨hr.1, trivial, hr.2.1, hr.2.2⟩ hc
end Accept
end GyreHelped.Engine.Witness
