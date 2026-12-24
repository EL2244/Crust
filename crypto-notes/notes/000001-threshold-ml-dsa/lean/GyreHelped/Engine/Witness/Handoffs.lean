import GyreHelped.Engine.Witness.Senders
import GyreHelped.Engine.Proof.Basic
import GyreHelped.Engine.Proof.Deal.Points
import Common.Tools.Prog
import Common.Tools.Ring
/-! # Controls for hand-offs and takes

`GyreHelped.Engine.Witness.Senders` removes the majority rule on the senders. This file removes other tests of a hand-off and of a
take, one at a time, on the same copies of the two moves. `GyreHelped.Engine.Witness.RunHandoffs` runs these controls from a state
that an honest run reaches.

* **Senders from outside the batch** (`Request.RulesWith`). A corrupt party from outside adds to the two counts on the senders and needs
  no entry in the log, so it is modelled by lower counts. With eleven helpers, two lanes and `h = 2`, one corrupt helper inside and one
  party outside let two requests meet every rule and share no honest sender (`outside_rules`, `outside_apart`, `outside_refused`), and two
  ready labels are both taken (`two_taken_of`). In the game the senders are helpers of the batch by their type.
* **No test that a group is unspent** (`unspent_two`). The same senders hand off one group under two labels, and both are taken. With
  the test, a second hand-off changes nothing (`spent_refused`).
* **No test of the senders' MACs** (`no_mac_two`). A signer takes any two labels with no hand-off at all. A message that an honest sender
  did not send hides one value for all lanes of a group, so two lanes cancel it (`unsent_shows`); at eight helpers two requests that
  meet the rules share one honest sender alone (`eight_rules`), and at the sizes of the cost tables they share
  at least `2κ - 1` (`Witness.shared_at_sizes`).
* **MACs without the public part** (`any_pub`). A signer takes any `D` and any void flags. With it, the public part of a taken label is
  that of each honest sender's own outputs (`taken_pub`).
* **No rules at one side.** A signer that skips them takes a label with no sender, and its share is zero (`no_rules_taken`,
  `no_senders_share`). A sender that skips them sends its bare point on a request with no signer (`no_signers_shows`).
* **Too few points for a product** (`product_misread`). Through at most `d₁ + d₂` helpers, some product of polynomials of degrees `d₁` and `d₂`
  is read wrongly at every lane. This covers a tag through too few senders (`few_senders_miss`) and a show at `M ≤ 2D₀`.
* **A level below the count of lanes** (`level_misses`). A well-formed level can carry another value at a lane that it does not cover.
  With `κ ≤ κ'` it carries the share's value at every lane (`level_covers`).

The twin of the controls in which two labels are taken is `GyreHelped.Engine.oneLabel`. -/
noncomputable section
namespace GyreHelped.Engine.Witness.Handoffs
open Classical Finset Function Common Polynomial Senders

variable {p : Setup} {L : Layer.LockField}

/-! ## Senders from outside the batch -/

/-- The rules of a request when `c` further senders, corrupt parties that are not helpers of the batch, count in `|H'|`. -/
def _root_.GyreHelped.Engine.Request.RulesWith (c : ℕ) (rq : Request p) : Prop :=
  rq.groups ≠ [] ∧ rq.groups.Nodup ∧ #rq.signers = p.T ∧ rq.level ∈ p.levels ∧
    p.D₀ + p.h + rq.level - 1 < #rq.senders + c ∧ p.M + p.h < 2 * (#rq.senders + c)
/-- With no party from outside, these are the design's rules. -/
theorem rulesWith_zero (rq : Request p) : rq.RulesWith 0 ↔ rq.Rules := Iff.rfl

section Taken
variable {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}
/-- Under any rules `R` that two ready labels meet, their hand-offs and two takes leave both taken on one group. -/
theorem two_taken_of {R : Request p → Prop} {s : State p L} {lab₁ lab₂ : Label p} {c₁ c₂ : List (ℕ × Fin p.M)} {i : Fin p.N}
    (h : TwoReady expandA sl ω s lab₁ lab₂ c₁ c₂ i) (h₁ : R lab₁.req) (h₂ : R lab₂.req)
    (nm₁ nm₂ : ℕ → Fin p.M → Layer.Share L p.N) :
    ¬ OneTaken (acceptState R expandA sl ω i lab₂ nm₂ (acceptState R expandA sl ω i lab₁ nm₁
      (handoffs R expandA sl ω lab₂.req (c₂.map (·.1)) (handoffs R expandA sl ω lab₁.req (c₁.map (·.1)) s)))) := by
  have ap := h.apart
  rw [List.map_append, List.nodup_append] at ap
  obtain ⟨sp₁, sa₁, e₁, -, a₁, b₁⟩ := handoffs_ready (R := R) h₁ c₁ s h.ready₁ ap.1 h.unspent₁
  obtain ⟨sp₂, sa₂, e₂, k₂, a₂, -⟩ := handoffs_ready (R := R) h₂ c₂ { s with spent := sp₁, said := sa₁ }
    h.ready₂ ap.2.1 fun y hy g hg hm => by
      rcases b₁ _ hm with hm | hm
      · exact h.unspent₂ y hy g hg hm
      · exact ap.2.2 _ hm _ (List.mem_map.2 ⟨y, hy, rfl⟩) rfl
  have t₁ := acceptState_ok (R := R) (expandA := expandA) (sl := sl) (ω := ω) (s := { s with spent := sp₂, said := sa₂ }) nm₁ h₁
    h.honest h.signer.1 h.live.1 (fun a ha hc => let ⟨n, hn⟩ := h.cover₁ a ha hc; k₂ _ (a₁ (n, a) hn)) h.born h.key
  have t₂ := acceptState_ok (R := R) (expandA := expandA) (sl := sl) (ω := ω)
    (s := { s with
      spent := sp₂, said := sa₂, nonces := s.nonces.set (lab₁.req.nonces i).val (i, false),
      takes := s.takes ++ [(i, lab₁, nm₁)] }) nm₂ h₂ h.honest h.signer.2
    ((List.getElem?_set_ne fun e => h.places (Fin.ext e)).trans h.live.2)
    (fun a ha hc => let ⟨n, hn⟩ := h.cover₂ a ha hc; a₂ (n, a) hn) (h.rid ▸ h.born) (h.rid ▸ h.key)
  rw [e₁, e₂]
  intro one
  rw [t₁, t₂] at one
  exact h.ne (one (i, lab₁, nm₁) (by simp) (i, lab₂, nm₂) (by simp) h.rid h.group)
end Taken

/-- Eleven helpers, two lanes, `h = 2`, and helper 0 corrupt, so that one more party may be corrupt; one holder, in setting B. -/
abbrev eleven : Setup :=
  { M := 11, h := 2, κ := 2, N := 1, T := 1, levels := [2], settingA := false, Ch := {0}, Cs := ∅,
    runs := 1, procs := 11, groups := 1, len := 2 ^ 60 }
theorem eleven_ok : eleven.Ok ∧ #eleven.Ch + 1 ≤ eleven.h := by
  refine ⟨⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, by simp, le_rfl⟩, by decide⟩
  simp
/-- The first request: helpers 0 to 5 as senders. -/
def low : Request eleven := ⟨[0], {0}, fun _ => 0, 2, {0, 1, 2, 3, 4, 5}⟩
/-- The second request: helpers 0 and 6 to 10 as senders. -/
def high : Request eleven := ⟨[0], {0}, fun _ => 1, 2, {0, 6, 7, 8, 9, 10}⟩
/-- With one party from outside, both requests meet every rule. -/
theorem outside_rules : low.RulesWith 1 ∧ high.RulesWith 1 := by
  constructor <;> refine ⟨by simp [low, high], by simp [low, high], by decide, by decide, by decide, by decide⟩
/-- Their senders in the batch share the corrupt helper alone. -/
theorem outside_apart : ∀ a ∈ low.senders ∩ high.senders, a ∈ eleven.Ch := by decide
/-- The design's rules refuse both. -/
theorem outside_refused : ¬ low.Rules ∧ ¬ high.Rules :=
  ⟨fun h => absurd h.2.2.2.2.2 (by decide), fun h => absurd h.2.2.2.2.2 (by decide)⟩

/-! ## Spent groups, MACs and the public part -/

section Moves
variable (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)
/-- A hand-off without the test that its groups are unspent. -/
def handoffAgain (rq : Request p) (s : State p L) (n : ℕ) : State p L :=
  match s.batches[n]? with
  | some x => match x.party, x.nonces with
    | .inl a, some ns => match x.signAt expandA ω x.view, helperKey expandA sl ω s a x.run with
      | .pass outs, some _ =>
        if rq.Rules ∧ a ∈ rq.senders ∧ ∀ g ∈ rq.groups, g < x.task.val then
          { s with spent := s.spent ++ rq.groups.map (n, ·), said := (a, .label (labelOf x ns rq outs)) :: s.said }
        else s
      | _, _ => s
    | _, _ => s
  | none => s
/-- A take with the test `mac` in place of the test of the senders' MACs. -/
def acceptBy (mac : Log p → Label p → Prop) (i : Fin p.N) (lab : Label p) (named : ℕ → Fin p.M → Layer.Share L p.N)
    (s : State p L) : State p L :=
  match s.nonces[(lab.req.nonces i).val]? with
  | some (i', true) => if i ∉ p.Cs ∧ i' = i ∧ lab.req.Rules ∧ i ∈ lab.req.signers then
      let s := { s with nonces := s.nonces.set (lab.req.nonces i).val (i, false) }
      if mac s.said lab ∧ lab.rid.run ∈ s.born ∧ (holderKey expandA sl ω s i lab.rid.run).isSome then
        { s with takes := s.takes ++ [(i, lab, named)] } else s
    else s
  | _ => s
/-- The game's test: every honest sender said the label. -/
def AllSaid (said : Log p) (lab : Label p) : Prop := ∀ a ∈ lab.req.senders, a ∉ p.Ch → (a, .label lab) ∈ said
/-- The test on a label without its public part. -/
def SaidSomePub (said : Log p) (lab : Label p) : Prop :=
  ∀ a ∈ lab.req.senders, a ∉ p.Ch → ∃ pub, (a, .label { lab with pub := pub }) ∈ said
/-- With the game's test, the copy is the game's take (`Senders.accept_eq`). -/
theorem acceptBy_allSaid (i : Fin p.N) (lab : Label p) (named : ℕ → Fin p.M → Layer.Share L p.N) (s : State p L) :
    acceptBy expandA sl ω AllSaid i lab named s = acceptState Request.Rules expandA sl ω i lab named s := by
  unfold acceptBy acceptState AllSaid
  split
  · rename_i i' hk
    simp only [hk]
  · rename_i hno
    split
    · rename_i i' hk; exact (hno i' hk).elim
    · rfl

/-- An honest signer of the label has a live nonce for it and the key of its run, which counts, and the label meets the rules. -/
structure CanTake (s : State p L) (i : Fin p.N) (lab : Label p) : Prop where
  rules : lab.req.Rules
  honest : i ∉ p.Cs
  signer : i ∈ lab.req.signers
  live : s.nonces[(lab.req.nonces i).val]? = some (i, true)
  born : lab.rid.run ∈ s.born
  key : (holderKey expandA sl ω s i lab.rid.run).isSome

variable {expandA sl ω}
theorem acceptBy_ok {mac : Log p → Label p → Prop} {s : State p L} {i : Fin p.N} {lab : Label p}
    (nm : ℕ → Fin p.M → Layer.Share L p.N) (h : CanTake expandA sl ω s i lab) (hm : mac s.said lab) :
    acceptBy expandA sl ω mac i lab nm s =
      { s with nonces := s.nonces.set (lab.req.nonces i).val (i, false), takes := s.takes ++ [(i, lab, nm)] } := by
  simp only [acceptBy, h.live]
  rw [if_pos ⟨h.honest, trivial, h.rules, h.signer⟩, if_pos ⟨hm, h.born, h.key⟩]
/-- Two takes of two labels on one group, on two nonces, when both pass the test `mac`. -/
theorem both_taken {mac : Log p → Label p → Prop} {s : State p L} {i : Fin p.N} {lab₁ lab₂ : Label p}
    (nm₁ nm₂ : ℕ → Fin p.M → Layer.Share L p.N) (h₁ : CanTake expandA sl ω s i lab₁) (h₂ : CanTake expandA sl ω s i lab₂)
    (m₁ : mac s.said lab₁) (m₂ : mac s.said lab₂) (ne : lab₁ ≠ lab₂) (rid : lab₁.rid = lab₂.rid)
    (group : ∃ g ∈ lab₁.req.groups, g ∈ lab₂.req.groups) (places : lab₁.req.nonces i ≠ lab₂.req.nonces i) :
    ¬ OneTaken (acceptBy expandA sl ω mac i lab₂ nm₂ (acceptBy expandA sl ω mac i lab₁ nm₁ s)) := by
  rw [acceptBy_ok nm₁ h₁ m₁, acceptBy_ok (s := { s with
      nonces := s.nonces.set (lab₁.req.nonces i).val (i, false), takes := s.takes ++ [(i, lab₁, nm₁)] }) nm₂
    ⟨h₂.rules, h₂.honest, h₂.signer, (List.getElem?_set_ne fun e => places (Fin.ext e)).trans h₂.live, h₂.born, h₂.key⟩ m₂]
  exact fun one => ne (one (i, lab₁, nm₁) (by simp) (i, lab₂, nm₂) (by simp) rid group)

/-- **No test of the senders' MACs.** A signer takes two labels on one group, whatever the senders said. -/
theorem no_mac_two {s : State p L} {i : Fin p.N} {lab₁ lab₂ : Label p} (nm₁ nm₂ : ℕ → Fin p.M → Layer.Share L p.N)
    (h₁ : CanTake expandA sl ω s i lab₁) (h₂ : CanTake expandA sl ω s i lab₂) (ne : lab₁ ≠ lab₂) (rid : lab₁.rid = lab₂.rid)
    (group : ∃ g ∈ lab₁.req.groups, g ∈ lab₂.req.groups) (places : lab₁.req.nonces i ≠ lab₂.req.nonces i) :
    ¬ OneTaken (acceptBy expandA sl ω (fun _ _ => True) i lab₂ nm₂ (acceptBy expandA sl ω (fun _ _ => True) i lab₁ nm₁ s)) :=
  both_taken nm₁ nm₂ h₁ h₂ trivial trivial ne rid group places

/-- **MACs without the public part.** Once the honest senders said a label, a signer takes it with any public part. -/
theorem any_pub {s : State p L} {i : Fin p.N} {lab : Label p} (nm : ℕ → Fin p.M → Layer.Share L p.N)
    (h : CanTake expandA sl ω s i lab) (hs : AllSaid s.said lab) (pub : List (Pub p)) :
    (i, { lab with pub := pub }, nm) ∈ (acceptBy expandA sl ω SaidSomePub i { lab with pub := pub } nm s).takes := by
  rw [acceptBy_ok (lab := { lab with pub := pub }) nm ⟨h.rules, h.honest, h.signer, h.live, h.born, h.key⟩
    fun a ha hc => ⟨lab.pub, hs a ha hc⟩]
  simp
/-- **The twin.** The public part of a taken label is that of the outputs with which each honest sender passed. -/
theorem taken_pub {s : State p L} (hB : Basic expandA sl ω s) {i : Fin p.N} {lab : Label p}
    {nm : ℕ → Fin p.M → Layer.Share L p.N} (h : (i, lab, nm) ∈ s.takes) {a : Fin p.M} (ha : a ∈ lab.req.senders) (hc : a ∉ p.Ch) :
    ∃ x ∈ s.member lab.rid a, ∃ outs, x.signAt expandA ω x.view = .pass outs ∧ lab.pub = lab.req.groups.map fun g =>
      (if h : g < x.task.val then some (pubOf (outs ⟨g, h⟩)) else none).getD fun _ => (true, 0) :=
  let ⟨x, hx, outs, h1, _, _, _, h2⟩ := (hB.said _ _ ((hB.takes i lab nm h).2.2.2.1 a ha hc)).2
  ⟨x, hx, outs, h1, h2⟩

/-- The label with its senders removed. -/
def noSenders (lab : Label p) : Label p := { lab with req := { lab.req with senders := ∅ } }
/-- **A signer that skips the rules** takes a label with no sender. -/
theorem no_rules_taken {s : State p L} {i : Fin p.N} {lab : Label p} (nm : ℕ → Fin p.M → Layer.Share L p.N)
    (h : CanTake expandA sl ω s i lab) :
    (i, noSenders lab, nm) ∈ (acceptState (fun _ => True) expandA sl ω i (noSenders lab) nm s).takes ∧ ¬ (noSenders lab).req.Rules := by
  rw [acceptState_ok (lab := noSenders lab) nm trivial h.honest h.signer h.live (by simp [noSenders]) h.born h.key]
  exact ⟨by simp, fun r => by simpa [noSenders] using r.2.2.2.2.2⟩
/-- Its share of each attempt of that label is zero, so round 2 sums to `8 c s₁` with no nonce. -/
theorem no_senders_share {Q : Type} {R : Q → Type} (lab : Label p) (g : ℕ) (l : Fin p.κ) (j : Fin p.N)
    (nm : ℕ → Fin p.M → Layer.Share L p.N) : shareOf (Q := Q) (R := R) (noSenders lab, g, l) j nm = pure 0 := by
  simp only [shareOf, noSenders, notMem_empty, if_false, each_pure, Deal.handoffHeld, sum_empty]
  rfl
/-- **A sender that skips the rules** sends its bare point on a request with no signer. -/
theorem no_signers_shows {N : ℕ} {V : Type} [AddCommGroup V] (w : V) (r : Fin N → V) : Deal.handoffSent ∅ w r = w := by
  simp [Deal.handoffSent]

theorem handoffsAgain_ready {lab : Label p} (hR : lab.req.Rules) : ∀ (c : List (ℕ × Fin p.M)) (s : State p L),
    (∀ y ∈ c, Ready expandA sl ω s lab y.1 y.2) →
    ∃ spent said, (c.map (·.1)).foldl (handoffAgain expandA sl ω lab.req) s = { s with spent := spent, said := said } ∧
      (∀ e ∈ s.said, e ∈ said) ∧ ∀ y ∈ c, (y.2, Said.label lab) ∈ said
  | [], s, _ => ⟨s.spent, s.said, rfl, fun _ h => h, fun _ h => by simp at h⟩
  | y :: c, s, hr => by
    have e : handoffAgain expandA sl ω lab.req s y.1 =
        { s with spent := s.spent ++ lab.req.groups.map (y.1, ·), said := (y.2, .label lab) :: s.said } := by
      obtain ⟨x, ns, outs, key, hx, hpa, hns, hpass, hkey, ha, hg, hl⟩ := hr y List.mem_cons_self
      simp only [handoffAgain, hx, hpa, hns, hpass, hkey]
      rw [if_pos ⟨hR, ha, hg⟩, hl]
    obtain ⟨spent, said, e', h1, h2⟩ := handoffsAgain_ready hR c
      { s with spent := s.spent ++ lab.req.groups.map (y.1, ·), said := (y.2, .label lab) :: s.said }
      fun z hz => hr z (List.mem_cons_of_mem _ hz)
    refine ⟨spent, said, by rw [List.map_cons, List.foldl_cons, e, e'], fun z hz => h1 z (List.mem_cons_of_mem _ hz), fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h1 _ List.mem_cons_self
    · exact h2 z hz

/-- **No test that a group is unspent.** Let the processes `c` hold every honest sender of two labels on one group and stand ready
for both. They hand off under both labels, and a signer takes both by the game's own take. -/
theorem unspent_two {s : State p L} {i : Fin p.N} {lab₁ lab₂ : Label p} {c : List (ℕ × Fin p.M)}
    (nm₁ nm₂ : ℕ → Fin p.M → Layer.Share L p.N) (h₁ : CanTake expandA sl ω s i lab₁) (h₂ : CanTake expandA sl ω s i lab₂)
    (r₁ : ∀ y ∈ c, Ready expandA sl ω s lab₁ y.1 y.2) (r₂ : ∀ y ∈ c, Ready expandA sl ω s lab₂ y.1 y.2)
    (cover : ∀ a ∈ lab₁.req.senders ∪ lab₂.req.senders, a ∉ p.Ch → ∃ n, (n, a) ∈ c) (ne : lab₁ ≠ lab₂) (rid : lab₁.rid = lab₂.rid)
    (group : ∃ g ∈ lab₁.req.groups, g ∈ lab₂.req.groups) (places : lab₁.req.nonces i ≠ lab₂.req.nonces i) :
    ¬ OneTaken (acceptState Request.Rules expandA sl ω i lab₂ nm₂ (acceptState Request.Rules expandA sl ω i lab₁ nm₁
      ((c.map (·.1)).foldl (handoffAgain expandA sl ω lab₂.req) ((c.map (·.1)).foldl (handoffAgain expandA sl ω lab₁.req) s)))) := by
  obtain ⟨sp₁, sa₁, e₁, -, a₁⟩ := handoffsAgain_ready h₁.rules c s r₁
  obtain ⟨sp₂, sa₂, e₂, k₂, a₂⟩ := handoffsAgain_ready h₂.rules c { s with spent := sp₁, said := sa₁ } r₂
  rw [e₁, e₂, ← acceptBy_allSaid, ← acceptBy_allSaid]
  exact both_taken (s := { s with spent := sp₂, said := sa₂ }) nm₁ nm₂ ⟨h₁.rules, h₁.honest, h₁.signer, h₁.live, h₁.born, h₁.key⟩
    ⟨h₂.rules, h₂.honest, h₂.signer, h₂.live, h₂.born, h₂.key⟩
    (fun a ha hc => let ⟨n, hn⟩ := cover a (mem_union_left _ ha) hc; k₂ _ (a₁ (n, a) hn))
    (fun a ha hc => let ⟨n, hn⟩ := cover a (mem_union_right _ ha) hc; a₂ (n, a) hn) ne rid group places
/-- Two requests on one group with all five helpers as senders meet the design's rules. -/
theorem same_senders_rules : (req 0 univ).Rules ∧ (req 1 univ).Rules := by
  constructor <;> refine ⟨by simp [req], by simp [req], by decide, by decide, by decide, by decide⟩
/-- **The twin.** With the test, a hand-off that names a spent group changes nothing. -/
theorem spent_refused {s : State p L} {n : ℕ} {rq : Request p} {g : ℕ} (hg : g ∈ rq.groups) (hs : (n, g) ∈ s.spent) :
    handoffState Request.Rules expandA sl ω n rq s = s := by
  unfold handoffState
  repeat' split
  all_goals first | rfl | (rename_i h; exact absurd hs (h.2.2 g hg).2)
end Moves

/-! ## An unsent message -/

/-- **An unsent message hides one value for all lanes.** The senders `H'` hold points `w` of a group's nonces `ξ`. Under a first label sender
`a₀` sends nothing, and the coordinator sums the other messages with round 2 of the signers `S` at the challenges `c`. Under a second label
round 2 opens `ξ + 8 c' s₁`. Then two lanes give an equation on `s₁` with no noise, in which no hidden value is left. Each honest helper
hands off a group once, so this case needs two lanes and two labels that share one honest sender alone. -/
theorem unsent_shows {M N κ : ℕ} {H' : Finset (Fin M)} {a₀ : Fin M} (ha : a₀ ∈ H') (S : Finset (Fin N)) (w : Fin M → Vec 5 Fq)
    (r : Fin M → Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq) (c c' : Fin κ → Fin 256 → ℤ) (s t : Fin κ) :
    let wt (a : Fin M) (l : Fin κ) := helperWeight H' a (lanePt l)
    let first (l : Fin κ) := ∑ a ∈ H'.erase a₀, wt a l • Deal.handoffSent S (w a) (r a) +
      ∑ j ∈ S, Deal.handoffHeld H' (r · j) l + 8 • scale (c l) s₁
    let second (l : Fin κ) := ∑ a ∈ H', wt a l • w a + 8 • scale (c' l) s₁
    wt a₀ t • (first s - second s) - wt a₀ s • (first t - second t) =
      wt a₀ t • 8 • scale (c s - c' s) s₁ - wt a₀ s • 8 • scale (c t - c' t) s₁ := by
  intro wt first second
  have e : ∀ l, first l - second l = 8 • scale (c l - c' l) s₁ - wt a₀ l • Deal.handoffSent S (w a₀) (r a₀) := fun l => by
    have h1 : ∑ a ∈ H'.erase a₀, wt a l • Deal.handoffSent S (w a) (r a) =
        ∑ a ∈ H', wt a l • Deal.handoffSent S (w a) (r a) - wt a₀ l • Deal.handoffSent S (w a₀) (r a₀) :=
      eq_sub_of_add_eq (sum_erase_add _ _ ha)
    have h2 : ∑ a ∈ H', wt a l • Deal.handoffSent S (w a) (r a) =
        ∑ a ∈ H', wt a l • w a - ∑ j ∈ S, Deal.handoffHeld H' (r · j) l := by
      simp only [Deal.handoffSent, Deal.handoffHeld, smul_sub, sum_sub_distrib, Finset.smul_sum, wt]
      rw [sum_comm]
    simp only [first, second, h1, h2, sub_scale, smul_sub]
    abel
  rw [e, e, smul_sub, smul_sub, smul_comm (wt a₀ t) (wt a₀ s)]
  abel
/-- Eight helpers, two lanes, and helper 0 corrupt. -/
abbrev eight : Setup :=
  { M := 8, h := 1, κ := 2, N := 1, T := 1, levels := [2], settingA := false, Ch := {0}, Cs := ∅,
    runs := 1, procs := 9, groups := 1, len := 2 ^ 60 }
/-- Two requests on the same groups meet the design's rules and share one honest sender alone. -/
theorem eight_rules : eight.Ok ∧ ∃ rq rq' : Request eight, rq.Rules ∧ rq'.Rules ∧ rq.groups = rq'.groups ∧
    (rq.senders ∩ rq'.senders) \ eight.Ch = {1} := by
  refine ⟨⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by simp,
    by decide, by simp, le_rfl⟩, ⟨[0], {0}, fun _ => 0, 2, {0, 1, 2, 3, 4}⟩, ⟨[0], {0}, fun _ => 1, 2, {0, 1, 5, 6, 7}⟩,
    ⟨by simp, by simp, by decide, by decide, by decide, by decide⟩, ⟨by simp, by simp, by decide, by decide, by decide, by decide⟩,
    rfl, by decide⟩

/-! ## Counts of points, and the level -/

theorem natDegree_vanishing {ι : Type} (J : Finset ι) (x : ι → Fq) : (∏ a ∈ J, (X - C (x a))).natDegree ≤ #J :=
  (natDegree_prod_le _ _).trans <| by
    simpa using sum_le_card_nsmul J (fun a => (X - C (x a)).natDegree) 1 fun a _ => natDegree_X_sub_C_le _
/-- **Too few points for a product.** Through at most `d₁ + d₂` helpers, some product of polynomials of degrees `d₁` and `d₂` is read wrongly
at every lane. -/
theorem product_misread {M κ d₁ d₂ : ℕ} (hM : M ≤ 1024) (hκ : κ ≤ 1024) (J : Finset (Fin M)) (hJ : #J ≤ d₁ + d₂) :
    ∃ P Q : Fq[X], P.natDegree ≤ d₁ ∧ Q.natDegree ≤ d₂ ∧ ∀ s, throughLanes κ J (toHelpers M (P * Q)) s ≠ toLanes κ (P * Q) s := by
  obtain ⟨J₁, h1, h2⟩ := exists_subset_card_eq (s := J) (n := min d₁ #J) (min_le_right _ _)
  refine ⟨∏ a ∈ J₁, (X - C (helperPt a)), ∏ a ∈ J \ J₁, (X - C (helperPt a)), (natDegree_vanishing _ _).trans (by omega),
    (natDegree_vanishing _ _).trans (by rw [card_sdiff_of_subset h1]; omega), fun s => ?_⟩
  rw [mul_comm, prod_sdiff h1, throughLanes_apply, sum_eq_zero fun a ha => ?_, Maps.toLanes_apply, eval_prod]
  · exact (prod_ne_zero_iff.2 fun a _ => by simpa [sub_ne_zero] using (Deal.helper_ne_lane hM hκ a s).symm).symm
  · rw [toHelpers_apply, eval_prod, prod_eq_zero ha (by simp), mul_zero]
/-- **Too few senders.** If `|H'| ≤ D₀ + h + κ' - 1`, some product of a level and a sharing is read wrongly at every lane. -/
theorem few_senders_miss (hp : p.Ok) {rq : Request p} (hl : 1 ≤ rq.level) (h : #rq.senders ≤ p.D₀ + p.h + rq.level - 1) :
    ∃ P Q : Fq[X], P.natDegree ≤ rq.level + p.h - 1 ∧ Q.natDegree ≤ p.D₀ ∧
      ∀ s, throughLanes p.κ rq.senders (toHelpers p.M (P * Q)) s ≠ toLanes p.κ (P * Q) s := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hp
  exact product_misread h4 (by unfold Geometry.D₀ at h3; omega) _ (by omega)

/-- A request that meets the rules has a level with `κ' + 2h ≤ M`, and with `κ ≤ κ'` it gives `2D₀ < M`, by the count of its senders alone. -/
theorem level_bound (hκ : 1 ≤ p.κ) {rq : Request p} (h : rq.Rules) :
    rq.level + 2 * p.h ≤ p.M ∧ (p.κ ≤ rq.level → 2 * p.D₀ < p.M) := by
  have h1 := h.2.2.2.2.1
  have h2 : #rq.senders ≤ p.M := (card_le_univ _).trans (by simp)
  unfold Geometry.D₀ at *
  omega

/-- **A level below the count of lanes.** For `h ≥ 1` and a level of `l < κ` lanes, the value 0 is well formed with a level whose
polynomial is not zero at lane `l`. So the tags of that lane read another key than the lock. -/
theorem level_misses {M h l κ : ℕ} (hh : 1 ≤ h) (hl : l < κ) (hκ : κ ≤ 1024) (J : Finset (Fin M)) : ∃ Q : Fq[X],
    Q.natDegree ≤ l + h - 1 ∧ Key.Formed h [l] J (0, fun _ j => Q.eval (helperPt j)) ∧ Q.eval (lanePt (⟨l, hl⟩ : Fin κ)) ≠ 0 := by
  have hd : (∏ s ∈ range l, (X - C (-(s : Fq)))).natDegree ≤ l + h - 1 :=
    (natDegree_vanishing _ _).trans (by rw [card_range]; omega)
  refine ⟨_, hd, ⟨0, by simp, by simp, fun l' hl' => ?_⟩, ?_⟩
  · obtain rfl := List.mem_singleton.1 hl'
    exact ⟨_, hd, fun _ _ => rfl, fun s hs => by rw [eval_prod, prod_eq_zero (mem_range.2 hs) (by simp), eval_zero]⟩
  · rw [eval_prod]
    refine prod_ne_zero_iff.2 fun s hs e => ?_
    have hs := mem_range.1 hs
    have : (s : Fq) = l := by simp only [eval_sub, eval_X, eval_C, lanePt] at e; linear_combination e
    exact absurd (natCast_inj_lt (by rw [Deal.q_val]; omega) (by rw [Deal.q_val]; omega) this) hs.ne
/-- **The twin.** A well-formed level of `l ≥ κ` lanes takes the share's value at each of the `κ` lanes. -/
theorem level_covers {M h l κ : ℕ} {levels : List ℕ} (hl : l ∈ levels) (hκ : κ ≤ l) {J : Finset (Fin M)}
    {x : (Fin M → Fq) × (ℕ → Fin M → Fq)} (hx : Key.Formed h levels J x) : ∃ P Q : Fq[X], P.natDegree ≤ h ∧
      (∀ j ∈ J, P.eval (helperPt j) = x.1 j) ∧ Q.natDegree ≤ l + h - 1 ∧ (∀ j ∈ J, Q.eval (helperPt j) = x.2 l j) ∧
      ∀ s : Fin κ, Q.eval (lanePt s) = P.eval 0 :=
  let ⟨P, h1, h2, h3⟩ := hx
  let ⟨Q, h4, h5, h6⟩ := h3 l hl
  ⟨P, Q, h1, h2, h4, h5, fun s => h6 s (s.2.trans_le hκ)⟩
end GyreHelped.Engine.Witness.Handoffs
