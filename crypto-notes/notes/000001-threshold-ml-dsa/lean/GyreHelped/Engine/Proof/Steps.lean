import GyreHelped.Engine.Statement.Claims
/-! # The steps of the proof, as statements

Every interface between the pieces of the engine's proof is a `Prop` here, so that each piece proves its own and the joined
claims follow by composition.

* **Growth and the facts with no algebra** (`Reaches`): later states extend earlier ones, luck stays, and every reached state
  meets `Basic`: processes are honest parties' and have joined as the rules say, each entry of the log was made by its author
  at a place of its own view, an echo passed only when every honest helper made it on the same view, a list or sealed list was
  accepted only as `Opens` says, a label was said only by a sender that passed and spent its groups, and each take met its rules.
* **Luck** (`Lucky`, `LuckBound`): an honest helper read a coin in the bad set of its batch at its view: the bad sets that
  `Check.Sound` gives for the batch in the clear on the lanes of the honest helpers' tapes, and at the degree test's coin the
  coins at which the first honest misfit survives (`Check.Combination`).
* **The invariant with no luck** (`Invariant`): in a reached state with no luck, every batch that an honest helper passed is true
  (`AllTrue`), the honest helpers that kept a run's key hold its `ρ` and `t` (`keyOf`), a run's dealings are well formed once an
  honest helper accepted its `ρ`, the kept `σᵢ` are right, and the outputs of a passed batch fit their degrees (`Holds`).
* **Hiding a coin before it opens** (`CoinHidden`): bijections of the table that change no answer until the coin opens, at most
  one of which makes a given list the coin's true opening. The hiding of a batch's held values is `Hide.Hides` (dealing).
* **One run at a time** (`PerRun`, `Counts`): for each `g`, the chance that the game is won under the `g`-th run that counts,
  with no luck, is at most the bare layer's against `toBare g n`; and `toBare` keeps its counts.

`Realizes` follows from `LuckBound`, `PerRun` and `Counts` (`Joins`), and `Correct` from `Invariant` and `LuckBound`. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField} {κ : ℕ}

/-! ## The real game on a given table -/

section Real
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The game's run on the table `ω`, with the private oracles drawn as they are read. -/
def real (𝒜 : Adversary p L) (ω : Table p L) : Prog Empty (fun _ => Unit) ((Run p × Bytes × Sig) × State p L) :=
  aside Oracle.law (𝒜.serve (answer H expandA sl ω) State.empty)
/-- Any number of moves. -/
abbrev Later (ω : Table p L) : State p L → State p L → Prop := Relation.ReflTransGen (Next H expandA sl ω)
end Real

/-! ## Growth -/

/-- A process and its later form: the same party, run, task and key, the same nonces once joined, and what was named, delivered,
counted and seen extends; a stopped process stays as it was. -/
structure Proc.Grows (x x' : Proc p κ) : Prop where
  same : x'.party = x.party ∧ x'.run = x.run ∧ x'.task = x.task ∧ x'.pk = x.pk
  nonces : ∀ ns, x.nonces = some ns → x'.nonces = some ns
  dealNamed : x.dealNamed <+: x'.dealNamed
  counts : x.counts <+: x'.counts
  takeNamed : x.takeNamed <+: x'.takeNamed
  got : x.got <+: x'.got
  view : x.view <+: x'.view
  halted : x.halted = true → x'.halted = true ∧ x'.dealNamed = x.dealNamed ∧ x'.counts = x.counts ∧
    x'.takeNamed = x.takeNamed ∧ x'.got = x.got ∧ x'.view = x.view
/-- `s'` extends `s`. The log grows at its head; the other lists at their ends; a nonce that is struck stays struck; a round that an
honest signer sent stays sent. -/
structure Extends (s s' : State p L) : Prop where
  batches : ∀ (n : ℕ) (x : Proc p p.κ), s.batches[n]? = some x → ∃ x' : Proc p p.κ, s'.batches[n]? = some x' ∧ Proc.Grows x x'
  keys : ∀ (n : ℕ) (x : Proc p 1), s.keys[n]? = some x → ∃ x' : Proc p 1, s'.keys[n]? = some x' ∧ Proc.Grows x x'
  said : s.said <:+ s'.said
  born : s.born <+: s'.born
  accepted : s.accepted <+: s'.accepted
  spent : s.spent <+: s'.spent
  nonces : s.nonces.length ≤ s'.nonces.length ∧ ∀ (k : ℕ) (i : Fin p.N), s.nonces[k]? = some (i, false) → s'.nonces[k]? = some (i, false)
  takes : s.takes <+: s'.takes
  msg1 : ∀ a j m, s.msg1 a j = some m → s'.msg1 a j = some m
  e2 : ∀ a j e, s.e2 a j = some e → s'.e2 a j = some e
  v3 : ∀ a j v, s.v3 a j = some v → s'.v3 a j = some v

/-! ## The facts with no algebra -/

/-- What the log's entries say. Each was made by an honest helper at a place of its own view: an echo at an echo, a sealed list
at a sealed list (its points, as sent), a label by a sender that passed, had its groups in range and spent them, with the
request's rules; and a last message to a holder at the last echo of key generation. -/
def Said.Made (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) (a : Fin p.M) : Said p → Prop
  | .echo rid V => ∃ x ∈ s.member rid a, V <+: x.view ∧ ∃ k, x.signAt expandA ω V = .echo k
  | .keyEcho r V => ∃ x ∈ s.keyProc (.inl a) r, V <+: x.view ∧ ∃ k, x.keyAt expandA sl ω V = .echo k
  | .sealed r V v => ∃ x ∈ s.keyProc (.inl a) r, V <+: x.view ∧ ∃ w k, x.keyAt expandA sl ω V = .sealed w k ∧
      v = w.map (·.1)
  | .label lab => ∃ x ∈ s.member lab.rid a, ∃ outs, x.signAt expandA ω x.view = .pass outs ∧ lab.req.Rules ∧
      a ∈ lab.req.senders ∧ (∀ g ∈ lab.req.groups, g < x.task.val ∧ ((lab.rid.nonces a).val, g) ∈ s.spent) ∧
      lab.pub = lab.req.groups.map fun g =>
        (if h : g < x.task.val then some (pubOf (outs ⟨g, h⟩)) else none).getD fun _ => (true, 0)
  | .toHolder r V _ => ∃ x ∈ s.keyProc (.inl a) r, V <+: x.view ∧ ∃ o, x.keyAt expandA sl ω V = .echo (.pass o)
/-- The facts of a reached state that need no algebra and no luck. -/
structure Basic (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) : Prop where
  /-- A batch process is an honest helper's, numbered below the cap; once joined, its own nonce is its number; before, it has
  done nothing; and its public key is the one that the helper kept of its run. -/
  batches : ∀ (n : ℕ) (x : Proc p p.κ), s.batches[n]? = some x → ∃ j, x.party = .inl j ∧ j ∉ p.Ch ∧ n < p.procs ∧
    (∀ ns, x.nonces = some ns → (ns j).val = n) ∧ (x.nonces = none → x.view = [] ∧ x.dealNamed = [] ∧ x.takeNamed = [] ∧ x.got = []) ∧
    ∃ o, helperKey expandA sl ω s j x.run = some o ∧ x.pk = (o.rho, o.t)
  /-- A process has what was named and delivered at each take of its view, and made a dealing before each take. -/
  counted : ∀ x ∈ s.batches, x.got.length = takesIn x.view ∧ x.takeNamed.length = takesIn x.view ∧
    takesIn x.view ≤ x.dealNamed.length ∧ takesIn x.view ≤ x.counts.length
  keyCounted : ∀ x ∈ s.keys, x.got.length = takesIn x.view ∧ x.takeNamed.length = takesIn x.view ∧
    takesIn x.view ≤ x.dealNamed.length ∧ takesIn x.view ≤ x.counts.length
  /-- A process of key generation is an honest party's, the only one of that party in its run, a helper's in setting A; a holder's
  process has no view. -/
  keys : ∀ (n : ℕ) (x : Proc p 1), s.keys[n]? = some x → ¬ x.party.Bad ∧ s.keyProc x.party x.run = some x ∧
    (p.settingA = true → x.party.isLeft) ∧ (x.party.isRight → x.view = [] ∧ x.got = [] ∧ x.dealNamed.length ≤ 1)
  /-- Each entry of the log was made as `Said.Made` says, by an honest helper. -/
  said : ∀ a e, (a, e) ∈ s.said → a ∉ p.Ch ∧ e.Made expandA sl ω s a
  /-- An echo passed only when every honest helper had made it on the same view. -/
  echoed : ∀ rid a x V, s.member rid a = some x → V ++ [.echoed] <+: x.view → ∀ b, b ∉ p.Ch → (b, .echo rid V) ∈ s.said
  keyEchoed : ∀ r a x V, s.keyProc (.inl a) r = some x → V ++ [.echoed] <+: x.view → ∀ b, b ∉ p.Ch → (b, .keyEcho r V) ∈ s.said
  /-- A list was accepted as `Opens` says, and its polynomials are those through the lists. -/
  listed : ∀ rid a x V ps, s.member rid a = some x → V ++ [.listed ps] <+: x.view → ∃ v k Ls,
    x.signAt expandA ω V = .list v k ∧ Opens a v Ls ∧ ps = polysOf p.M v.length Ls
  keyListed : ∀ r a x V ps, s.keyProc (.inl a) r = some x → V ++ [.listed ps] <+: x.view → ∃ v k Ls,
    x.keyAt expandA sl ω V = .list v k ∧ Opens a v Ls ∧ ps = polysOf p.M v.length Ls
  /-- A sealed list was accepted only on each other honest helper's entry made on the same view. -/
  keySealed : ∀ r a x V ps, s.keyProc (.inl a) r = some x → V ++ [.sealed ps] <+: x.view → ∃ v k Ls,
    x.keyAt expandA sl ω V = .sealed v k ∧ Opens a v Ls ∧ ps = polysOf p.M v.length Ls ∧
    ∀ b, b ∉ p.Ch → b ≠ a → (b, .sealed r V (Ls b)) ∈ s.said
  /-- A holder of setting B stored a key only on each honest helper's last message to it, made on the view that it read. -/
  accepted : ∀ i r rc, (i, r, rc) ∈ s.accepted → ∀ a, a ∉ p.Ch → (a, .toHolder r rc.view i) ∈ s.said
  /-- A spent group was spent by a label that its sender said. -/
  spent : ∀ n g, (n, g) ∈ s.spent → ∃ a lab, (a, .label lab) ∈ s.said ∧ (lab.rid.nonces a).val = n ∧ g ∈ lab.req.groups
  /-- Each take met its rules: an honest signer among the label's, the rules, every honest sender's label, a struck nonce. -/
  takes : ∀ i lab named, (i, lab, named) ∈ s.takes → i ∉ p.Cs ∧ lab.req.Rules ∧ i ∈ lab.req.signers ∧
    (∀ a ∈ lab.req.senders, a ∉ p.Ch → (a, .label lab) ∈ s.said) ∧ s.nonces[(lab.req.nonces i).val]? = some (i, false) ∧
    (holderKey expandA sl ω s i lab.rid.run).isSome
  /-- A nonce is a holder's: live or struck. -/
  nonces : ∀ (k : ℕ) (i : Fin p.N) (b : Bool), s.nonces[k]? = some (i, b) → i ∉ p.Cs
  /-- A round that an honest signer sent belongs to a take of its own. -/
  sent : ∀ a j, (s.msg1 a j).isSome → j ∉ p.Cs ∧ (s.took a j).isSome
  /-- An honest helper says at most one label on each group of a batch. -/
  labelOne : ∀ a lab lab', (a, .label lab) ∈ s.said → (a, .label lab') ∈ s.said → lab.rid = lab'.rid →
    (∃ g ∈ lab.req.groups, g ∈ lab'.req.groups) → lab = lab'
  /-- An honest signer takes each label once. -/
  takesNodup : (s.takes.map fun x => (x.1, x.2.1)).Nodup
  /-- A run counts after an honest helper's sealed list in it. -/
  born : ∀ r ∈ s.born, ∃ a V v, (a, .sealed r V v) ∈ s.said
  bornNodup : s.born.Nodup

/-! ## Luck -/

/-- The bad coins that `Check.Sound` gives for a batch in the clear on the tapes `τ`, `τ'`, as chosen. -/
def soundBad (g : Geometry) (n nC : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) {α : Type} (c : Circ g.κ (Fin g.κ → Fq) α) :
    List (Input g.κ) → Finset (Ext Fq) :=
  epsilon fun bad : List (Input g.κ) → Finset (Ext Fq) =>
    (∀ V, #(bad V) ≤ ((batch g LinearMap.id n nC τ τ' c).run V).budget (showCount V)) ∧
    ∀ V a, (batch g LinearMap.id n nC τ τ' c).run V = .pass a →
      (∀ V₀ ps, V₀ ++ [.listed ps] <+: V → ((batch g LinearMap.id n nC τ τ' c).run V₀).ListTrue ps) →
      (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀) →
      a = c.run.2 ∧ ∀ V₀ o, V₀ ++ [.shown o] <+: V → Input.echoed ∉ V₀ →
        ((batch g LinearMap.id n nC τ τ' c).run V₀).ShowTrue o
/-- The coins of a degree test that let a false point pass: if an honest helper's point of one of the program's `n` random
sharings misfits degree `d` among the honest helpers, the coins `δ` at which each coordinate of the test, as each honest helper
would send it after `δ`, fits `d` among the honest helpers. Otherwise none. -/
def degreeBad (d n : ℕ) (τ : Fin p.M → ℕ → Fq) (test : Ext Fq → Fin p.M → List Fq) : Finset (Ext Fq) :=
  if ∃ u < n, ¬ FitsOn p.honest d fun a => τ a u then univ.filter fun δ : Ext Fq => ∀ i < 16, FitsOn p.honest d fun a => ((test δ a).drop 48).getD i 0
  else ∅
/-- What honest helper `a` sends of the last opening after the degree test's coin `δ` at the view `V`. -/
def sentAfter {α : Type} (at' : Fin p.M → List (Input κ) → Plan κ Fq α) (V : List (Input κ)) (δ : Ext Fq) (a : Fin p.M) :
    List Fq :=
  match at' a (V ++ [.coin δ]) with | .list v _ => v.map (·.1) | _ => []
/-- The lists in the view `V` are true: each column of each list takes, at each honest helper that has a process in the batch,
the value that its plan sends at that place. -/
def ListsTrue {α : Type} (at' : Fin p.M → Option (List (Input κ) → Plan κ Fq α)) (V : List (Input κ)) : Prop :=
  ∀ V₀ ps, V₀ ++ [.listed ps] <+: V → ∀ b, b ∉ p.Ch → ∀ f ∈ at' b, ∃ v k, f V₀ = .list v k ∧
    ∀ i < v.length, (ps.getD i 0).eval (helperPt b) = (v.getD i (0, 0)).1
/-- The prefix of a view that ends with its sealed list number `i` (from 0), and that list's polynomials. -/
def sealedAt (V : List (Input 1)) (i : ℕ) : Option (List (Input 1) × List Fq[X]) :=
  ((V.inits.filterMap fun W => match W.getLast? with | some (.sealed ps) => some (W, ps) | _ => none))[i]?
/-- The coins of key generation's test of form that let a dealing that is not well formed on the honest helpers pass
(`Key.FormSound`), for the honest helpers' points `F` of the dealings; none if every dealt value is well formed. -/
def formBad (sl : Key.Slots L) (F : Fin p.M → Key.Forms Fq p.N p.M L.ℓ sl.d) : Finset (Ext Fq) :=
  let n := p.N * L.ℓ * sl.d
  let R (u : ℕ) : (Fin p.M → Fq) × (ℕ → Fin p.M → Fq) :=
    (fun b => Key.flat (F b).key u, fun l b => Key.flat ((F b).keyAt l) u)
  let mask : Ext ((Fin p.M → Fq) × (ℕ → Fin p.M → Fq)) :=
    fun k => (fun b => ∑ a, (F b).blind a k, fun l b => ∑ a, (F b).blindAt l a k)
  if (∃ u < n, ¬ Key.Formed p.h p.levels p.honest (R u)) ∨ ∃ k, ¬ Key.Formed p.h p.levels p.honest (mask k) then
    univ.filter fun δ : Ext Fq => ∀ k, Key.Formed p.h p.levels p.honest (combine mask R n δ k)
  else ∅
/-- The bad coins of run `r`'s key generation at the view `V`, for a coin of the tag `tag`: in batch 1, `Check.Sound`'s for
batch 1 in the clear and at its degree test `degreeBad`; at the test of form, `formBad`; in batch 2 (after `t`'s sealed list),
`Check.Sound`'s for batch 2 in the clear on the suffix of the view, on the lanes of the honest helpers' keys and of `s₁`, and
at its degree test `degreeBad`. Batch 1 runs after the dealing and the take of the forms. -/
def keyBad (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) (r : Run p) (V : List (Input 1))
    (tag : Tag) : Finset (Ext Fq) :=
  let held (k : ℕ) (b : Fin p.M) : ℕ → Fq :=
    ((s.keyProc (.inl b) r).map fun y => (y.held ω (.inr ()) y.view k).1).getD 0
  let J := p.h + 1
  let at' (b : Fin p.M) (V' : List (Input 1)) : Plan 1 Fq (KeyOut p L sl) :=
    ((s.keyProc (.inl b) r).map fun y => y.keyAt expandA sl ω V').getD .stop
  let F (b : Fin p.M) : Key.Forms Fq p.N p.M L.ℓ sl.d := ((s.keyProc (.inl b) r).map fun y => y.forms sl ω y.view).getD ⟨0, 0, 0, 0⟩
  if tag = .form then formBad sl F else
  match sealedAt V 0, sealedAt V 1 with
  | some (_, pr), some (W₁, _) =>
    let τφ := laneTape (κ := 1) (held 3)
    let τφ' := laneTape (κ := 1) (held 4)
    let Kφ : Fin p.N → Fin L.ℓ → Fin sl.d → Fin 1 → Fq := fun i a c => throughLanes 1 (p.J J) fun b => (F b).key i a c
    let s1φ : Vec 5 (Fin 1 → Fq) := fun i => throughLanes 1 (p.J J) fun b => ((batch1Out ω s b r).map (·.s1 i)).getD 0
    let A := expandA (Key.rhoOf (Key.atZero 32 pr))
    let W := V.drop W₁.length
    soundBad (Key.geo p.M p.h) (p.N * 256 * sl.d) (p.N * 256 * sl.d) τφ τφ'
        (Key.products LinearMap.id sl p.N Kφ (sl.baseAt A s1φ) τφ) W ∪
      if tag = .degree then degreeBad p.h (p.N * 256 * sl.d) (held 3) (sentAfter at' V) else ∅
  | _, _ =>
    let τφ := laneTape (κ := 1) (held 1)
    let τφ' := laneTape (κ := 1) (held 2)
    soundBad (Key.geo p.M p.h) Key.tapeLen Key.showLen τφ τφ' (Key.circuit LinearMap.id τφ) (V.drop 2) ∪
      if tag = .degree then degreeBad p.h Key.tapeLen (held 1) (sentAfter at' V) else ∅
/-- **Luck**: an honest helper read a coin in the bad set of its batch at its view, where every list of the view is true, so that the
coin's input is the one that the honest helpers' points fix. For a signing batch the bad sets are `Check.Sound`'s for the
batch in the clear on the lanes of the polynomials through all honest helpers' points of its tapes, and at the degree test's coin
those of `degreeBad`; for key generation, `keyBad`. -/
def Lucky (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) : Prop :=
  (∃ rid a x V r, a ∉ p.Ch ∧ s.member rid a = some x ∧ V ++ [.coin r] <+: x.view ∧
    ListsTrue (fun b => (s.member rid b).map fun y V' => (y.signAt expandA ω V').map id fun _ => ()) V ∧
    let τ := fun b => signTapes ω s rid b
    let τφ := laneTape (κ := p.κ) fun b => (τ b).1
    let τφ' := laneTape (κ := p.κ) fun b => (τ b).2
    let t := rid.task.val
    r ∈ soundBad p.toGeometry (t * Circuit.size p.κ) (t * Circuit.shows p.κ) τφ τφ'
        (Circuit.groups LinearMap.id t (expandA x.pk.1) τφ) V ∨
      (∃ k, x.signAt expandA ω V = .coin .degree k) ∧
      r ∈ degreeBad p.D₀ (t * Circuit.size p.κ) (fun b => (τ b).1)
        (sentAfter (fun b V' => ((s.member rid b).map fun y => (y.signAt expandA ω V').map id fun _ => ()).getD .stop) V)) ∨
  (∃ r a x V c tag k, a ∉ p.Ch ∧ s.keyProc (.inl a) r = some x ∧ V ++ [.coin c] <+: x.view ∧
    x.keyAt expandA sl ω V = .coin tag k ∧
    ListsTrue (fun b => (s.keyProc (.inl b) r).map fun y => y.keyAt expandA sl ω) V ∧
    c ∈ keyBad expandA sl ω s r V tag)


/-! ## Hiding a coin before it opens -/

/-- Every honest member of the signing batch has a view with which `W` begins. -/
def State.Before (s : State p L) (rid : Rid p) (W : List (Input p.κ)) : Prop :=
  ∀ a x, a ∉ p.Ch → s.member rid a = some x → x.view <+: W
/-- Every honest helper of the run's key generation has a view with which `W` begins. -/
def State.KeyBefore (s : State p L) (r : Run p) (W : List (Input 1)) : Prop :=
  ∀ a x, a ∉ p.Ch → s.keyProc (.inl a) r = some x → x.view <+: W
/-- The plan `f` of helper `b` opens a list after the echo on `W`, the list is followed by a coin, and `ps` takes `b`'s values. -/
def OpensCoin {κ : ℕ} {α : Type} (b : Fin p.M) (f : List (Input κ) → Plan κ Fq α) (W : List (Input κ)) (ps : List Fq[X]) :
    Prop :=
  (∃ t k, f (W ++ [.echoed, .listed ps]) = .coin t k) ∧ ∃ v k, f (W ++ [.echoed]) = .list v k ∧
    ∀ i < v.length, (ps.getD i 0).eval (helperPt b) = (v.getD i (0, 0)).1
/-- **A coin is hidden before it opens.** For each batch and view `W` there are `q^16` bijections of the table that change no
answer of the game while no honest helper of the batch has gone past `W`, and of which at most one makes a given list the true
opening of a coin after the echo on `W`. -/
def CoinHidden : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat), p.Ok →
  (∀ (rid : Rid p) (W : List (Input p.κ)), ∃ θ : Ext Fq → Table p L ≃ Table p L,
    (∀ Δ ω s mv, Reached H expandA sl ω s → Reached H expandA sl (θ Δ ω) s → s.Before rid W →
      answer (Q := Empty) (R := fun _ => Unit) H expandA sl (θ Δ ω) mv s = answer H expandA sl ω mv s) ∧
    ∀ ω s ps, (∀ Δ, Reached H expandA sl (θ Δ ω) s) → (∀ b, b ∉ p.Ch → (b, Said.echo rid W) ∈ s.said) →
      {Δ | ∀ b y, b ∉ p.Ch → s.member rid b = some y → OpensCoin b (y.signAt expandA (θ Δ ω)) W ps}.Subsingleton) ∧
  ∀ (r : Run p) (W : List (Input 1)), ∃ θ : Ext Fq → Table p L ≃ Table p L,
    (∀ Δ ω s mv, Reached H expandA sl ω s → Reached H expandA sl (θ Δ ω) s → s.KeyBefore r W →
      answer (Q := Empty) (R := fun _ => Unit) H expandA sl (θ Δ ω) mv s = answer H expandA sl ω mv s) ∧
    ∀ ω s ps, (∀ Δ, Reached H expandA sl (θ Δ ω) s) → (∀ b, b ∉ p.Ch → (b, Said.keyEcho r W) ∈ s.said) →
      {Δ | ∀ b y, b ∉ p.Ch → s.keyProc (.inl b) r = some y → OpensCoin b (y.keyAt expandA sl (θ Δ ω)) W ps}.Subsingleton

/-! ## The invariant with no luck -/

/-- Helper `b`'s points of run `r`'s dealings (its forms), as it holds them. -/
def keyForms (sl : Key.Slots L) (ω : Table p L) (s : State p L) (r : Run p) (b : Fin p.M) : Key.Forms Fq p.N p.M L.ℓ sl.d :=
  ((s.keyProc (.inl b) r).map fun x => x.forms sl ω x.view).getD ⟨0, 0, 0, 0⟩
/-- The dealings of run `r` are well formed on the honest helpers: each holder's key, value by value, and the sum of the helpers'
blinds, which is all that the test of form reads of them, in the share and each level (`Key.Formed`). The key that the helpers
hold for an honest holder may differ from its own: the coordinator can shift the points that it delivers from an honest dealer
along a form that the test accepts, and the simulator takes the gap (`keyOff`). -/
def FormsTrue (sl : Key.Slots L) (ω : Table p L) (s : State p L) (r : Run p) : Prop :=
  (∀ i e c, Key.Formed p.h p.levels p.honest
    (fun b => (keyForms sl ω s r b).key i e c, fun l b => (keyForms sl ω s r b).keyAt l i e c)) ∧
  ∀ e, Key.Formed p.h p.levels p.honest
    (fun b => ∑ a, (keyForms sl ω s r b).blind a e, fun l b => ∑ a, (keyForms sl ω s r b).blindAt l a e)
/-- An honest helper has accepted run `r`'s sealed list of `ρ`: every honest helper's points of it, so the test of form before it,
are on one view. -/
def RhoAccepted (s : State p L) (r : Run p) : Prop :=
  ∃ a x V ps, a ∉ p.Ch ∧ s.keyProc (.inl a) r = some x ∧ V ++ [.sealed ps] <+: x.view
/-- The secret `s₁` of run `r`, read at 0 through `J (h + 1)` at batch 1's last echo, as `keyOf` reads it. -/
def keySecret (ω : Table p L) (s : State p L) (r : Run p) : Vec 5 Fq :=
  fun i => ∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * ((batch1Out ω s j r).elim 0 (·.s1 i))
/-- Each `σᵢ` that the honest helpers keep of run `r`, read at 0 through `J (h + 1)`, is Layer's `σᵢ` of the key that the helpers
hold for `i` (its share at 0) and the run's secret, by the slots: `σᵢₖ = ∑ₚ w_{k,p} Kᵢ(slot p) Σ̂ₚ`. -/
def SigmaTrue (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) (r : Run p) : Prop :=
  ∀ i k, (∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 •
      ((helperHeld expandA sl ω s j r).map fun o => sl.elt (o.sigma i k)).getD 0) =
    ∑ q, sl.weight k q • ((fun e => sl.elt fun c => (honestPoly fun b => (keyForms sl ω s r b).key i e c).eval 0) (sl.slot q) *
      sl.base (keyOf expandA ω s r).1.2 (keySecret ω s r) q)
/-- The outputs of a signing batch that an honest helper passed, as every honest helper keeps them from its last echo, lie on
polynomials of degree at most `D₀` (`ξ`, `x`, `E`) and `D₀ + κ - 1` (the values of `m`), whose lanes are the outputs of the circuit run
in the clear on the lanes of the tapes. -/
def OutputsTrue (expandA : Rho → Mat) (ω : Table p L) (s : State p L) (rid : Rid p) (A : Mat) : Prop :=
  let out (b : Fin p.M) (g : Fin rid.task.val) : Option (Circuit.Out p.κ Fq) := (s.member rid b).bind fun x =>
    (lastOut (x.signAt expandA ω) x.view).bind fun o => if h : g.val < x.task.val then some (o ⟨g.val, h⟩) else none
  let clear := (Circuit.groups LinearMap.id rid.task.val A (laneTape fun b => (signTapes ω s rid b).1)).run.2
  ∀ g : Fin rid.task.val,
    (∀ k, (honestPoly fun b => ((out b g).map (·.xi k)).getD 0).natDegree ≤ p.D₀ ∧
      toLanes p.κ (honestPoly fun b => ((out b g).map (·.xi k)).getD 0) = (clear g).xi k) ∧
    (∀ k, (honestPoly fun b => ((out b g).map (·.x k)).getD 0).natDegree ≤ p.D₀ ∧
      toLanes p.κ (honestPoly fun b => ((out b g).map (·.x k)).getD 0) = (clear g).x k) ∧
    (∀ k, (honestPoly fun b => ((out b g).map (·.e k)).getD 0).natDegree ≤ p.D₀ ∧
      toLanes p.κ (honestPoly fun b => ((out b g).map (·.e k)).getD 0) = (clear g).e k) ∧
    ∀ k, (honestPoly fun b => ((out b g).map fun o => (o.m k).value).getD 0).natDegree ≤ p.D₀ + p.κ - 1 ∧
      toLanes p.κ (honestPoly fun b => ((out b g).map fun o => (o.m k).value).getD 0) = ((clear g).m k).value

/-- What holds in each reached state with no luck: the facts with no algebra; every passed batch true; the run's key as each
honest helper that kept it holds it; for each run whose `ρ` an honest helper accepted, its dealings well formed, and once every
honest helper has made its last echo, the `σᵢ` that they keep; and
for each signing batch that an honest helper passed, its outputs, and the run's key kept by every honest helper. -/
structure Holds (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) : Prop where
  basic : Basic expandA sl ω s
  true : AllTrue expandA ω s
  key : ∀ j r o, j ∉ p.Ch → helperKey expandA sl ω s j r = some o → ((o.rho, expandA o.rho), o.t) = keyOf expandA ω s r
  forms : ∀ r, RhoAccepted s r → FormsTrue sl ω s r
  sigma : ∀ r, (∀ j, j ∉ p.Ch → (helperHeld expandA sl ω s j r).isSome) → SigmaTrue expandA sl ω s r
  outputs : ∀ x ∈ s.batches, ∀ j ns, x.party = .inl j → j ∉ p.Ch → x.nonces = some ns → (x.signAt expandA ω x.view).Passed →
    OutputsTrue expandA ω s ⟨x.run, x.task, ns⟩ (expandA x.pk.1)
  stored : ∀ x ∈ s.batches, ∀ j ns, x.party = .inl j → j ∉ p.Ch → x.nonces = some ns → (x.signAt expandA ω x.view).Passed →
    ∀ b, b ∉ p.Ch → ∃ o, helperKey expandA sl ω s b x.run = some o ∧ (o.rho, o.t) = x.pk

/-! ## The steps -/

/-- **Growth and the facts with no algebra**. -/
def Reaches : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (ω : Table p L), p.Ok →
  (∀ s s', Reached H expandA sl ω s → Later H expandA sl ω s s' → Extends s s' ∧ (Lucky expandA sl ω s → Lucky expandA sl ω s')) ∧
  ∀ s, Reached H expandA sl ω s → Basic expandA sl ω s
/-- **The invariant with no luck**, from the claims of the check, the circuit, key generation and dealing. -/
def Invariant : Prop := Check.Sound → Check.Natural → Circuit.Natural → Circuit.Degrees → Key.Natural → Key.Products →
  Deal.FormsFit →
  ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat) (ω : Table p L)
    (s : State p L), p.Ok → Reached H expandA sl ω s → ¬ Lucky expandA sl ω s → Holds expandA sl ω s
/-- **The bound on luck**. -/
def LuckBound : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L) (Qc QG Qb Rk : ℕ), p.Ok → L.ℓ * sl.d ≤ 3124 → Bounded 𝒜 Qc QG Qb Rk →
  (Layer.W H expandA).Pr (do let (_, s, ω) ← play H expandA sl 𝒜; pure (Lucky expandA sl ω s)) ≤ luck p Qc Qb Rk
section PerRun
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The game won under the `g`-th run that counts, with no luck. -/
def gameAt (g n : ℕ) (𝒜 : Adversary p L) : (Layer.W H expandA).Prog Prop := do
  let ((r, m, σ), s, ω) ← play H expandA sl 𝒜
  let pk := keyOf expandA ω s r
  pure ((← accepts (Layer.W H expandA).hash 55 (PK.of pk.1 pk.2) m σ) ∧ s.born[g]? = some r ∧ ¬ s.Signed r m ∧
    (∀ r' ∈ s.born, (s.lanes r').length ≤ n) ∧ ¬ Lucky expandA sl ω s)
end PerRun
/-- **One run at a time**: won under the `g`-th run with no luck, at most as often as the bare layer against `toBare`. -/
def PerRun : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L)
    (g n Qc QG Qb Rk : ℕ), p.Ok → L.ℓ * sl.d ≤ 3124 → Bounded 𝒜 Qc QG Qb Rk →
  (Layer.W H expandA).Pr (gameAt H expandA sl g n 𝒜) ≤
    (Layer.W H expandA).Pr (Bare.game H expandA p.T p.Cs p.Cs' n (toBare H expandA sl g n 𝒜))
/-- **The simulator's counts**: at most `n` hand-offs and `Q_G` calls of `G`. -/
def Counts : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L) (g n Qc QG Qb Rk : ℕ), p.Ok → Bounded 𝒜 Qc QG Qb Rk → (toBare H expandA sl g n 𝒜).Bounds n QG
end GyreHelped.Engine
