import GyreHelped.Engine.Proof.OneLabel
/-! # A control for hand-offs: no majority rule on the senders

A sender and a signer test that the senders `H'` of a request number more than `(M + h)/2`. Then two requests share an honest
sender (`senders_meet`), which hands off each group once, so honest signers take at most one label on each group
(`GyreHelped.Engine.oneLabel`). This file removes that one clause from the tests (`Request.RulesNoMajority`) and keeps all
the others.

* **The copy.** `handoffState R` and `acceptState R` are what a hand-off and a take do to the state when they test the rules `R`.
  With the design's rules they are what the game does (`handoff_eq`, `accept_eq`).
* **Split senders.** With five helpers, one of them corrupt, the senders `{0, 1, 2}` and `{0, 3, 4}` meet every other clause and
  share only the corrupt helper (`split_rules`, `split_apart`). The design's rules refuse both (`split_refused`).
* **Two labels are taken.** In the copy, once the honest senders of two such requests stand at the pass of one batch with their
  keys, and an honest signer has two live nonces and its key, the hand-offs and two takes leave two labels taken on one group
  (`two_taken`). These premises are what an honest run up to the hand-off gives, and `Witness.two_taken_reached`
  (`Witness/RunSenders`) builds that run, at six helpers with no corrupt one and the senders `{0, 1, 2}` and `{3, 4, 5}`.
  Under the design's rules no reached state meets them (`not_two_ready`).
* **The step of the proof that fails.** A state of the five helpers meets every fact that the proof of one label keeps, with the
  weaker rules in place of the design's, and holds two labels taken on one group (`split_state`). With the design's rules no
  such state exists (`one_of_rules`). -/
noncomputable section
namespace GyreHelped.Engine.Witness.Senders
open Classical Finset Function Common

variable {p : Setup} {L : Layer.LockField}

/-! ## The rules without the majority clause -/

/-- The rules of a request without `2|H'| > M + h`. -/
def _root_.GyreHelped.Engine.Request.RulesNoMajority (rq : Request p) : Prop :=
  rq.groups ≠ [] ∧ rq.groups.Nodup ∧ #rq.signers = p.T ∧ rq.level ∈ p.levels ∧ p.D₀ + p.h + rq.level - 1 < #rq.senders

/-- The design's rules are these and the majority clause. -/
theorem rules_iff (rq : Request p) : rq.Rules ↔ rq.RulesNoMajority ∧ p.M + p.h < 2 * #rq.senders := by
  simp only [Request.Rules, Request.RulesNoMajority, and_assoc]

/-- **The twin, on sets.** Under the design's rules, the senders of two requests share an honest helper. -/
theorem senders_meet (hp : p.Ok) {rq rq' : Request p} (h : rq.Rules) (h' : rq'.Rules) :
    ∃ a ∈ rq.senders ∩ rq'.senders, a ∉ p.Ch :=
  Handoff.overlap p.M p.h rq.senders rq'.senders p.Ch hp.2.2.2.2.1 h.2.2.2.2.2 h'.2.2.2.2.2

/-! ## The copy of hand-offs and takes -/

section Copy
variable (R : Request p → Prop) (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)

/-- The label that process `x`, joined on `ns`, says on the request with its outputs `outs`. -/
def labelOf (x : Proc p p.κ) (ns : Fin p.M → Nonce p) (rq : Request p) (outs : Fin x.task.val → Circuit.Out p.κ Fq) : Label p :=
  ⟨⟨x.run, x.task, ns⟩, rq, rq.groups.map fun g =>
    ((if h : g < x.task.val then some (outs ⟨g, h⟩) else none).map pubOf).getD fun _ => (true, 0)⟩

/-- What a hand-off of process `n` does to the state when it tests the rules `R`. -/
def handoffState (n : ℕ) (rq : Request p) (s : State p L) : State p L :=
  match s.batches[n]? with
  | some x => match x.party, x.nonces with
    | .inl a, some ns => match x.signAt expandA ω x.view, helperKey expandA sl ω s a x.run with
      | .pass outs, some _ =>
        if R rq ∧ a ∈ rq.senders ∧ ∀ g ∈ rq.groups, g < x.task.val ∧ (n, g) ∉ s.spent then
          { s with spent := s.spent ++ rq.groups.map (n, ·), said := (a, .label (labelOf x ns rq outs)) :: s.said }
        else s
      | _, _ => s
    | _, _ => s
  | none => s

/-- What a take of holder `i` does to the state when it tests the rules `R`. -/
def acceptState (i : Fin p.N) (lab : Label p) (named : ℕ → Fin p.M → Layer.Share L p.N) (s : State p L) : State p L :=
  match s.nonces[(lab.req.nonces i).val]? with
  | some (i', true) => if i ∉ p.Cs ∧ i' = i ∧ R lab.req ∧ i ∈ lab.req.signers then
      let s := { s with nonces := s.nonces.set (lab.req.nonces i).val (i, false) }
      if (∀ a ∈ lab.req.senders, a ∉ p.Ch → (a, .label lab) ∈ s.said) ∧ lab.rid.run ∈ s.born ∧
          (holderKey expandA sl ω s i lab.rid.run).isSome then
        { s with takes := s.takes ++ [(i, lab, named)] } else s
    else s
  | _ => s
end Copy

section Tie
variable {Q : Type} {R' : Q → Type} (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)

/-- With the design's rules, the copy of a hand-off is the game's. -/
theorem handoff_eq (n : ℕ) (rq : Request p) (named : ℕ → Fin p.N → Layer.Share L p.N) (s : State p L) :
    Leaves (fun y => y.2 = handoffState Request.Rules expandA sl ω n rq s)
      (answer (Q := Q) (R := R') H expandA sl ω (.handoff n rq named) s) := by
  simp only [answer, answerWith, handoffState]
  split
  · rename_i x hx
    simp only [hx]
    split
    · rename_i a ns hpa hns
      simp only [hpa, hns]
      split
      · rename_i outs key h1 h2
        simp only [h1, h2]
        split_ifs
        · exact leaves_bind_all _ fun _ => rfl
        · exact rfl
      · rename_i hno
        split
        · rename_i outs key h1 h2; exact (hno outs key h1 h2).elim
        · exact rfl
    · rename_i hno
      split
      · rename_i a ns h1 h2; exact (hno a ns h1 h2).elim
      · exact rfl
  · rename_i hx
    simp only [hx]; exact rfl

/-- With the design's rules, the copy of a take is the game's. -/
theorem accept_eq (i : Fin p.N) (lab : Label p) (named : ℕ → Fin p.M → Layer.Share L p.N) (s : State p L) :
    Leaves (fun y => y.2 = acceptState Request.Rules expandA sl ω i lab named s)
      (answer (Q := Q) (R := R') H expandA sl ω (.accept i lab named) s) := by
  simp only [answer, answerWith, acceptState]
  split
  · rename_i i' hk
    simp only [hk]
    refine leaves_pure _ ?_
    split_ifs <;> rfl
  · rename_i hno
    split
    · rename_i i' hk; exact (hno i' hk).elim
    · exact rfl
end Tie

/-! ## Two labels are taken -/

/-- Honest signers took at most one label on each group of a batch: the first half of `OneLabel`'s conclusion. -/
def OneTaken (s : State p L) : Prop :=
  ∀ x ∈ s.takes, ∀ y ∈ s.takes, x.2.1.rid = y.2.1.rid → (∃ g ∈ x.2.1.req.groups, g ∈ y.2.1.req.groups) → x.2.1 = y.2.1

section Taken
variable (R : Request p → Prop) (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)

/-- Process `n` of helper `a`, a sender of the label, stands at the pass of its batch with its key, and would say the label. -/
def Ready (s : State p L) (lab : Label p) (n : ℕ) (a : Fin p.M) : Prop :=
  ∃ x ns outs key, s.batches[n]? = some x ∧ x.party = .inl a ∧ x.nonces = some ns ∧ x.signAt expandA ω x.view = .pass outs ∧
    helperKey expandA sl ω s a x.run = some key ∧ a ∈ lab.req.senders ∧ (∀ g ∈ lab.req.groups, g < x.task.val) ∧
    labelOf x ns lab.req outs = lab
/-- The hand-offs of the processes `ns`, one after the other, on one request. -/
def handoffs (rq : Request p) (ns : List ℕ) (s : State p L) : State p L :=
  ns.foldl (fun s n => handoffState R expandA sl ω n rq s) s

variable {R expandA sl ω}
theorem handoffState_ready {s : State p L} {lab : Label p} {n : ℕ} {a : Fin p.M} (hR : R lab.req)
    (h : Ready expandA sl ω s lab n a) (hs : ∀ g ∈ lab.req.groups, (n, g) ∉ s.spent) :
    handoffState R expandA sl ω n lab.req s =
      { s with spent := s.spent ++ lab.req.groups.map (n, ·), said := (a, .label lab) :: s.said } := by
  obtain ⟨x, ns, outs, key, hx, hpa, hns, hpass, hkey, ha, hg, hl⟩ := h
  simp only [handoffState, hx, hpa, hns, hpass, hkey]
  rw [if_pos ⟨hR, ha, fun g hg' => ⟨hg g hg', hs g hg'⟩⟩, hl]

theorem handoffs_ready {lab : Label p} (hR : R lab.req) : ∀ (c : List (ℕ × Fin p.M)) (s : State p L),
    (∀ y ∈ c, Ready expandA sl ω s lab y.1 y.2) → (c.map (·.1)).Nodup →
    (∀ y ∈ c, ∀ g ∈ lab.req.groups, (y.1, g) ∉ s.spent) →
    ∃ spent said, handoffs R expandA sl ω lab.req (c.map (·.1)) s = { s with spent := spent, said := said } ∧
      (∀ e ∈ s.said, e ∈ said) ∧ (∀ y ∈ c, (y.2, Said.label lab) ∈ said) ∧ ∀ e ∈ spent, e ∈ s.spent ∨ e.1 ∈ c.map (·.1)
  | [], s, _, _, _ => ⟨s.spent, s.said, rfl, fun _ h => h, fun _ h => by simp at h, fun _ h => .inl h⟩
  | y :: c, s, hr, hn, hs => by
    have e := handoffState_ready hR (hr y List.mem_cons_self) (hs y List.mem_cons_self)
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨spent, said, e', h1, h2, h3⟩ := handoffs_ready hR c
      { s with spent := s.spent ++ lab.req.groups.map (y.1, ·), said := (y.2, .label lab) :: s.said }
      (fun z hz => hr z (List.mem_cons_of_mem _ hz)) hn.2 fun z hz g hg hm => by
        rcases List.mem_append.1 hm with hm | hm
        · exact hs z (List.mem_cons_of_mem _ hz) g hg hm
        · obtain ⟨g', -, e⟩ := List.mem_map.1 hm
          exact hn.1 (List.mem_map.2 ⟨z, hz, (Prod.mk.inj e).1.symm⟩)
    refine ⟨spent, said, ?_, fun z hz => h1 z (List.mem_cons_of_mem _ hz), fun z hz => ?_, fun z hz => ?_⟩
    · simp only [handoffs, List.map_cons, List.foldl_cons] at e' ⊢
      rw [e, e']
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact h1 _ List.mem_cons_self
      · exact h2 z hz
    · rcases h3 z hz with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · obtain ⟨g, -, rfl⟩ := List.mem_map.1 h
          exact .inr List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ h)

theorem acceptState_ok {s : State p L} {i : Fin p.N} {lab : Label p} (nm : ℕ → Fin p.M → Layer.Share L p.N) (hR : R lab.req)
    (hi : i ∉ p.Cs) (hsg : i ∈ lab.req.signers) (hn : s.nonces[(lab.req.nonces i).val]? = some (i, true))
    (hsaid : ∀ a ∈ lab.req.senders, a ∉ p.Ch → (a, .label lab) ∈ s.said) (hb : lab.rid.run ∈ s.born)
    (hk : (holderKey expandA sl ω s i lab.rid.run).isSome) :
    acceptState R expandA sl ω i lab nm s =
      { s with nonces := s.nonces.set (lab.req.nonces i).val (i, false), takes := s.takes ++ [(i, lab, nm)] } := by
  simp only [acceptState, hn]
  rw [if_pos ⟨hi, trivial, hR, hsg⟩, if_pos ⟨hsaid, hb, hk⟩]

variable (expandA sl ω) in
/-- Two labels on one group of a batch are both ready: the processes `c₁` and `c₂`, all different, hold every honest sender of each
label, stand ready and have not spent its groups; an honest signer `i` of both has a live nonce for each, at two places, and the
key of the run, which counts. -/
structure TwoReady (s : State p L) (lab₁ lab₂ : Label p) (c₁ c₂ : List (ℕ × Fin p.M)) (i : Fin p.N) : Prop where
  ne : lab₁ ≠ lab₂
  rid : lab₁.rid = lab₂.rid
  group : ∃ g ∈ lab₁.req.groups, g ∈ lab₂.req.groups
  apart : ((c₁ ++ c₂).map (·.1)).Nodup
  ready₁ : ∀ y ∈ c₁, Ready expandA sl ω s lab₁ y.1 y.2
  ready₂ : ∀ y ∈ c₂, Ready expandA sl ω s lab₂ y.1 y.2
  cover₁ : ∀ a ∈ lab₁.req.senders, a ∉ p.Ch → ∃ n, (n, a) ∈ c₁
  cover₂ : ∀ a ∈ lab₂.req.senders, a ∉ p.Ch → ∃ n, (n, a) ∈ c₂
  unspent₁ : ∀ y ∈ c₁, ∀ g ∈ lab₁.req.groups, (y.1, g) ∉ s.spent
  unspent₂ : ∀ y ∈ c₂, ∀ g ∈ lab₂.req.groups, (y.1, g) ∉ s.spent
  honest : i ∉ p.Cs
  signer : i ∈ lab₁.req.signers ∧ i ∈ lab₂.req.signers
  live : s.nonces[(lab₁.req.nonces i).val]? = some (i, true) ∧ s.nonces[(lab₂.req.nonces i).val]? = some (i, true)
  places : lab₁.req.nonces i ≠ lab₂.req.nonces i
  born : lab₁.rid.run ∈ s.born
  key : (holderKey expandA sl ω s i lab₁.rid.run).isSome

/-- **The control.** Without the majority clause, when two labels are ready, their hand-offs and two takes leave both taken on one
group. -/
theorem two_taken {s : State p L} {lab₁ lab₂ : Label p} {c₁ c₂ : List (ℕ × Fin p.M)} {i : Fin p.N}
    (h : TwoReady expandA sl ω s lab₁ lab₂ c₁ c₂ i) (h₁ : lab₁.req.RulesNoMajority) (h₂ : lab₂.req.RulesNoMajority)
    (nm₁ nm₂ : ℕ → Fin p.M → Layer.Share L p.N) :
    ¬ OneTaken (acceptState Request.RulesNoMajority expandA sl ω i lab₂ nm₂
      (acceptState Request.RulesNoMajority expandA sl ω i lab₁ nm₁
        (handoffs Request.RulesNoMajority expandA sl ω lab₂.req (c₂.map (·.1))
          (handoffs Request.RulesNoMajority expandA sl ω lab₁.req (c₁.map (·.1)) s)))) := by
  have ap := h.apart
  rw [List.map_append, List.nodup_append] at ap
  obtain ⟨sp₁, sa₁, e₁, -, a₁, b₁⟩ := handoffs_ready (R := Request.RulesNoMajority) h₁ c₁ s h.ready₁ ap.1 h.unspent₁
  obtain ⟨sp₂, sa₂, e₂, k₂, a₂, -⟩ := handoffs_ready (R := Request.RulesNoMajority) h₂ c₂ { s with spent := sp₁, said := sa₁ }
    h.ready₂ ap.2.1 fun y hy g hg hm => by
      rcases b₁ _ hm with hm | hm
      · exact h.unspent₂ y hy g hg hm
      · exact ap.2.2 _ hm _ (List.mem_map.2 ⟨y, hy, rfl⟩) rfl
  have said₁ : ∀ a ∈ lab₁.req.senders, a ∉ p.Ch → (a, Said.label lab₁) ∈ sa₂ := fun a ha hc =>
    let ⟨n, hn⟩ := h.cover₁ a ha hc; k₂ _ (a₁ (n, a) hn)
  have said₂ : ∀ a ∈ lab₂.req.senders, a ∉ p.Ch → (a, Said.label lab₂) ∈ sa₂ := fun a ha hc =>
    let ⟨n, hn⟩ := h.cover₂ a ha hc; a₂ (n, a) hn
  have t₁ := acceptState_ok (R := Request.RulesNoMajority) (expandA := expandA) (sl := sl) (ω := ω)
    (s := { s with spent := sp₂, said := sa₂ }) nm₁ h₁ h.honest h.signer.1 h.live.1 said₁ h.born h.key
  have t₂ := acceptState_ok (R := Request.RulesNoMajority) (expandA := expandA) (sl := sl) (ω := ω)
    (s := { s with
      spent := sp₂, said := sa₂, nonces := s.nonces.set (lab₁.req.nonces i).val (i, false),
      takes := s.takes ++ [(i, lab₁, nm₁)] }) nm₂ h₂ h.honest h.signer.2
    ((List.getElem?_set_ne fun e => h.places (Fin.ext e)).trans h.live.2) said₂ (h.rid ▸ h.born) (h.rid ▸ h.key)
  rw [e₁, e₂]
  intro one
  rw [t₁, t₂] at one
  exact h.ne (one (i, lab₁, nm₁) (by simp) (i, lab₂, nm₂) (by simp) h.rid h.group)

/-- **The twin, on moves.** Under the design's rules, in a state that the game reaches, two labels are never both ready: they
share an honest sender, whose one process in the batch would have to hand off twice. -/
theorem not_two_ready (hp : p.Ok) {H : Bytes → Out} {s : State p L} (hs : Reached H expandA sl ω s) {lab₁ lab₂ : Label p}
    {c₁ c₂ : List (ℕ × Fin p.M)} {i : Fin p.N} (h₁ : lab₁.req.Rules) (h₂ : lab₂.req.Rules) :
    ¬ TwoReady expandA sl ω s lab₁ lab₂ c₁ c₂ i := by
  intro h
  obtain ⟨a, ha, hc⟩ := senders_meet hp h₁ h₂
  obtain ⟨n₁, m₁⟩ := h.cover₁ a (mem_inter.1 ha).1 hc
  obtain ⟨n₂, m₂⟩ := h.cover₂ a (mem_inter.1 ha).2 hc
  obtain ⟨x₁, ns₁, outs₁, key₁, hx₁, p₁, q₁, -, -, -, -, l₁⟩ := h.ready₁ _ m₁
  obtain ⟨x₂, ns₂, outs₂, key₂, hx₂, p₂, q₂, -, -, -, -, l₂⟩ := h.ready₂ _ m₂
  have o₁ := hs.labelInv.own n₁ x₁ ns₁ a hx₁ q₁ p₁
  have o₂ := hs.labelInv.own n₂ x₂ ns₂ a hx₂ q₂ p₂
  have e : ns₁ = ns₂ := by
    have r := h.rid
    rw [← l₁, ← l₂] at r
    exact congrArg Rid.nonces r
  have ap := h.apart
  rw [List.map_append, List.nodup_append] at ap
  exact ap.2.2 _ (List.mem_map.2 ⟨_, m₁, rfl⟩) _ (List.mem_map.2 ⟨_, m₂, rfl⟩) (by rw [← o₁, ← o₂, e])
end Taken

/-! ## Split senders among five helpers -/

/-- Five helpers, one lane, at most one corrupt helper, here helper 0; one holder with threshold one, in setting B. -/
abbrev five : Setup :=
  { M := 5, h := 1, κ := 1, N := 1, T := 1, levels := [1], settingA := false, Ch := {0}, Cs := ∅,
    runs := 1, procs := 5, groups := 1, len := 2 ^ 60 }
theorem five_ok : five.Ok := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, by simp, le_rfl⟩
  simp

/-- A request on group 0 for the one holder, with its nonce `k`, at level 1, from the senders `S`. -/
def req (k : Fin 5) (S : Finset (Fin 5)) : Request five := ⟨[0], {0}, fun _ => k, 1, S⟩
/-- The first request: senders 0, 1 and 2. -/
def req₁ : Request five := req 0 {0, 1, 2}
/-- The second request: senders 0, 3 and 4. -/
def req₂ : Request five := req 1 {0, 3, 4}

/-- Both requests meet every clause but the majority. -/
theorem split_rules : req₁.RulesNoMajority ∧ req₂.RulesNoMajority := by
  constructor <;> refine ⟨by simp [req₁, req₂, req], by simp [req₁, req₂, req], by decide, by decide, by decide⟩
/-- Their senders share the corrupt helper alone. -/
theorem split_apart : ∀ a ∈ req₁.senders ∩ req₂.senders, a ∈ five.Ch := by decide
/-- The design's rules refuse both. -/
theorem split_refused : ¬ req₁.Rules ∧ ¬ req₂.Rules :=
  ⟨fun h => absurd h.2.2.2.2.2 (by decide), fun h => absurd h.2.2.2.2.2 (by decide)⟩

/-! ## The step of the proof that fails -/

/-- The facts that the proof of one label keeps (`LabelInv`), with the rules `R` for a take. -/
structure LabelInvWith (R : Request p → Prop) (s : State p L) : Prop where
  own : ∀ (n : ℕ) (x : Proc p p.κ) (ns : Fin p.M → Nonce p) (a : Fin p.M), s.batches[n]? = some x → x.nonces = some ns →
    x.party = .inl a → (ns a).val = n
  said : ∀ a lab, (a, .label lab) ∈ s.said → ∀ g ∈ lab.req.groups, ((lab.rid.nonces a).val, g) ∈ s.spent
  labelOne : ∀ a lab lab', (a, .label lab) ∈ s.said → (a, .label lab') ∈ s.said → lab.rid = lab'.rid →
    (∃ g ∈ lab.req.groups, g ∈ lab'.req.groups) → lab = lab'
  takes : ∀ i lab nm, (i, lab, nm) ∈ s.takes → R lab.req ∧
    (∀ a ∈ lab.req.senders, a ∉ p.Ch → (a, .label lab) ∈ s.said) ∧ s.nonces[(lab.req.nonces i).val]? = some (i, false)
  takesNodup : (s.takes.map fun x => (x.1, x.2.1)).Nodup

/-- **The twin, on the facts.** With the design's rules, these facts give one label on each group. -/
theorem one_of_rules (hp : p.Ok) {s : State p L} (h : LabelInvWith Request.Rules s) : OneTaken s :=
  (LabelInv.oneLabel hp ⟨h.own, h.said, h.labelOne, h.takes, h.takesNodup⟩).1

/-- The batch of the five helpers, in which helper `a`'s nonce is `a`. -/
def rid₅ : Rid five := ⟨0, 1, id⟩
/-- The label of the first request. -/
def lab₁ : Label five := ⟨rid₅, req₁, []⟩
/-- The label of the second request. -/
def lab₂ : Label five := ⟨rid₅, req₂, []⟩
theorem lab_ne : lab₁ ≠ lab₂ := fun h => absurd (congrArg (·.req.senders) h) (by decide)

/-- Helpers 1 and 2 said the first label and helpers 3 and 4 the second, each spending group 0 once, and the holder took both. -/
def splitState (L : Layer.LockField) : State five L :=
  { (State.empty : State five L) with
    said := [(1, .label lab₁), (2, .label lab₁), (3, .label lab₂), (4, .label lab₂)],
    spent := [(1, 0), (2, 0), (3, 0), (4, 0)], nonces := [(0, false), (0, false)],
    takes := [(0, lab₁, fun _ _ => 0), (0, lab₂, fun _ _ => 0)] }

/-- **The control, on the facts.** Without the majority clause, a state meets every fact that the proof of one label keeps, and
two labels are taken on group 0 of one batch. -/
theorem split_state (L : Layer.LockField) :
    LabelInvWith Request.RulesNoMajority (splitState L) ∧ ¬ OneTaken (splitState L) := by
  have said : ∀ a lab, (a, Said.label lab) ∈ (splitState L).said →
      (a = 1 ∧ lab = lab₁) ∨ (a = 2 ∧ lab = lab₁) ∨ (a = 3 ∧ lab = lab₂) ∨ (a = 4 ∧ lab = lab₂) := by
    intro a lab h; simpa [splitState] using h
  refine ⟨⟨fun n x _ _ hx => by simp [splitState, State.empty] at hx, fun a lab h g hg => ?_,
    fun a lab lab' h h' _ _ => ?_, fun i lab nm h => ?_, ?_⟩, fun one => ?_⟩
  · rcases said a lab h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [lab₁, lab₂, req₁, req₂, req, List.mem_singleton] at hg <;> subst hg <;> simp [splitState, lab₁, lab₂, rid₅]
  · rcases said a lab h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases said _ lab' h' with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> first | rfl | exact absurd e (by decide)
  · have : (i = 0 ∧ lab = lab₁) ∨ (i = 0 ∧ lab = lab₂) := by
      simp only [splitState, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with h | h
      exacts [.inl ⟨h.1, h.2.1⟩, .inr ⟨h.1, h.2.1⟩]
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨split_rules.1, fun a ha hc => ?_, rfl⟩
      have : a = 1 ∨ a = 2 := by revert a; decide
      rcases this with rfl | rfl <;> simp [splitState]
    · refine ⟨split_rules.2, fun a ha hc => ?_, rfl⟩
      have : a = 3 ∨ a = 4 := by revert a; decide
      rcases this with rfl | rfl <;> simp [splitState]
  · simp [splitState, lab_ne]
  · exact lab_ne (one (0, lab₁, fun _ _ => 0) (by simp [splitState]) (0, lab₂, fun _ _ => 0) (by simp [splitState]) rfl
      ⟨0, by simp [lab₁, req₁, req], by simp [lab₂, req₂, req]⟩)
end GyreHelped.Engine.Witness.Senders
