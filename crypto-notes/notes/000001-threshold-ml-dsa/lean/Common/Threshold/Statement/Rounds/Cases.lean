import Common.Threshold.Statement.Rounds.Controls
import Common.Threshold.Statement.Schnorr
import Common.Threshold.Statement.Machines
/-! # Small schemes that test the goals of a session

A liar among votes, signers that hold nothing, resources that mark corrupt machines, and a computation with abort. In the
identifiable abort of Ishai, Ostrovsky and Zikas (ePrint 2015/325) the parties learn a corrupt name. Here a further call
shows that name to the coordinator too, which then meets local blame. A last claim shows that the premises of the general
controls can be met. -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness

/-! ## A liar among votes -/
section
variable {Q : Type} {R : Q → Type} {Γ : SigScheme Q R} (code : Ballot 2 → Bytes)
/-- A coordinator for the list of votes at 2 of 2. It asks both parties once, checks each vote, and leaves the findings to
`names`, which gets the parties whose votes fail. -/
def tally (names : Finset (Fin 2) → List (Finding (VoteTypes 2 Γ))) : Coordinator (votes (Γ := Γ) code fair) where
  Mem := Unit
  fresh := ()
  lead pub s t _ := match t with
    | .sign h P m => do
      let o ← call (Act.round (S := votes (Γ := Γ) code fair) fun _ => some (Nat.pair s 0, .inl (.sign ⟨h, P, m, 0⟩)))
      let got (c : Fin 2) : Option Γ.Sig := (o c).join.map (·.2.2.2)
      let ok ← (each 2 fun c => (got c).elim (pure True) (Γ.verify (pub c) (code (h.key, m)))).via fun x => call (Act.oracle x)
      pure ({ sig := some got, found := names {c | ¬ ok c} }, ())
    | _ => pure ({}, ())
/-- Party 1 is corrupt and sends `x` as its vote on `m`. -/
def badVoter (m : Bytes) (x : Γ.Sig) : Cheaters (votes (Γ := Γ) code fair) :=
  stubborn 0 (fun _ => .sign (pairRequest m 0).share univ m) fun c =>
    if c = 1 then some (some (some (0, 1, ((2, univ), m), x))) else none
/-- **One bad vote.** Let the verifier refuse `x`. A coordinator that blames party 0 at each bad vote frames it. One that
blames nobody leaves the session unexplained. Each request gets its reply, so a judge that convicts nobody leaves it
unproved, whatever the coordinator finds. -/
def BadVote : Prop := ∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R) (code : Ballot 2 → Bytes) (m : Bytes) (x : Γ.Sig) (k : ℕ),
  (∀ pk, Leaves Not (Γ.verify pk (code ((2, univ), m)) x)) →
  let M : Model (votes (Γ := Γ) code fair) := .static fun c => c.T - 1
  let gull := tally (Γ := Γ) code fun D => if D = ∅ then [] else [⟨{0}, false⟩]
  let meek := tally (Γ := Γ) code fun _ => []
  (FixedAndRandom fun E => gull.adv (badVoter code m x) M E {1} 1 (gull.framed M k) = 1 ∧
    meek.adv (badVoter code m x) M E {1} 1 (meek.unexplained M {} k) = 1) ∧
  ∀ names, FixedAndRandom fun E => (tally code names).adv (badVoter code m x) M E {1} 1 ((tally code names).unproved M {} k deaf) = 1
end

/-! ## Signers that say nothing -/
section
variable {X Y : Type} (f : X → Y) (keys : PMF X)
abbrev HollowTypes (X Y : Type) : Types := { Id := Fin 2, Card := Fin 2, Pub := Y, Key := Y, Msg := ℕ, Sig := X, Label := Unit }
/-- The set-up publishes `f x`, and a signature is a preimage of the key. The machines hold `x` and say nothing. -/
abbrev hollow : Scheme (HollowTypes X Y) Empty fun _ => Unit where
  In := Unit
  Out := Unit
  State := X
  setup := (fun x => (f x, fun _ => x, ())) <$> sample keys
  card _ i := i
  given y h := h = ⟨y, 2, univ, ()⟩
  coins := .pure ()
  step _ _ _ _ x := pure (((), []), x)
  ideal _ _ x _ := x.elim
  verify _ y _ x := pure (f x = y)
/-- The coordinator that asks nobody and inverts `f`. For a holding that was not given it names the pool as silent. -/
abbrev inverter : Coordinator (hollow f keys) where
  Mem := Unit
  fresh := ()
  lead y _ t _ := pure (match t with
    | .sign h P _ => if h = ⟨y, 2, univ, ()⟩ then { sig := if e : ∃ x, f x = y then some e.choose else none }
      else { found := P.toList.map fun c => ⟨{c}, true⟩ }
    | _ => {}, ())
/-- **The goals do not show that anyone signed.** The inverter meets the goals with error 0 and serves. Beside obedient
cheaters it is a forger at each level, with chance 1 and with no move. So the bound on forgery at this adversary is the
advantage of a reduction that contains the search. -/
def InverterForges : Prop := ∀ (X Y : Type) (f : X → Y) (keys : PMF X),
  let K := inverter f keys; let M : Model (hollow f keys) := .adaptive fun c => c.T - 1
  let B := obedient (S := hollow f keys) 0 fun y _ => .sign ⟨y, 2, univ, ()⟩ univ 0
  (∀ B C n, let a := K.adv B M .closed C n
    a (K.hung M {}) = 0 ∧ a (K.framed M 1) = 0 ∧ a (K.unexplained M {} 1) = 0 ∧ a (K.unproved M {} 1 deaf) = 0) ∧
  K.adv B M .closed ∅ 1 (K.served M {}) = 1 ∧ ∀ f₀, let origin (l : List (Record _)) := (l.head?.bind (·.task.old)).elim f₀.origin (·.1)
    Breaks M .closed ∅ (forger K B 1 origin f₀) ∧ ∀ x, (forger K B 1 origin f₀ x).Calls (fun _ => true) 0
/-- The coordinator that asks for a leak, and shows what it gets as the signature. -/
def thief : Coordinator ((hollow f keys).leaking id) where
  Mem := Unit
  fresh := ()
  lead _ s _ _ := (fun y => ({ sig := (y 0).bind Sum.getRight? }, ())) <$>
    call (Act.round (S := (hollow f keys).leaking id) fun _ => some (Nat.pair s 0, .inr (.inr ())))
/-- **A leak that the rule bars does not sign.** In the model of the claim on forgery, which allows no leak, the thief fails. -/
def ThiefFails : Prop := ∀ (X Y : Type) (f : X → Y) (keys : PMF X),
  let M : Model ((hollow f keys).leaking id) := { Model.static (fun c => c.T - 1) with allows _ _ _ x := x ≠ .inr (.inr ()) }
  once (thief f keys) M ∅ (fun y => .sign ⟨y, 2, univ, ()⟩ univ 0) 0 (fun _ => none) .closed ((thief f keys).failed M {}) = 1
end

/-! ## Resources that mark corrupt machines -/
section
variable {Id X O : Type} {RO : O → Type}
/-- A machine checks in, and the resource writes down whether it is corrupt. The network reads the list. -/
def audit (Id : Type) : Resource Id O RO where
  Shared := List (Id × Prop)
  Ask := Bool
  Ans x := match x with | true => Unit | false => List (Id × Prop)
  init := []
  serve bad c x z := pure <| match x, c with
    | true, some i => ((), (i, bad i) :: z) | true, none => ((), z) | false, some _ => ([], z) | false, none => (z, z)
/-- Private channels in a common form: a message to a corrupt receiver goes to a list that the network reads. -/
def tapped (Id X : Type) : Resource Id O RO where
  Shared := List (Id × X)
  Ask := Option (Id × X)
  Ans x := x.elim (List (Id × X)) fun _ => Unit
  init := []
  serve bad caller x q := match x with
    | some m => pure ((), if caller.isSome ∧ bad m.1 then m :: q else q)
    | none => pure (if caller.isNone then q else [], q)
/-- **Marks are seen.** The network's reading of each list is blind, and the audit even tells an honest caller nothing. Yet in
both a call of a machine reads who is corrupt, so a scheme over one of them serves no task (`NothingServed`). -/
def MarksAreUneven : Prop := ∀ (Id X O : Type) (RO : O → Type) [Nonempty Id] [Nonempty X],
  let Impartial (ρ : Resource Id O RO) := ∀ bad bad' i x z, ρ.serve bad (some i) x z = ρ.serve bad' (some i) x z
  (Discreet (audit (RO := RO) Id) ∧ (∀ bad bad' z, (audit (RO := RO) Id).serve bad none false z = (audit Id).serve bad' none false z) ∧
    ¬ Impartial (audit Id)) ∧ (∀ bad bad' z, (tapped (RO := RO) Id X).serve bad none none z = (tapped Id X).serve bad' none none z) ∧
    ¬ Impartial (tapped Id X)
end

/-! ## A computation with abort -/
abbrev JointTypes (N : ℕ) : Types := { Id := Fin N, Card := Fin N, Pub := Unit, Key := Unit, Msg := ℕ, Sig := Unit, Label := Unit }
section
variable (N : ℕ) (named : Bool)
abbrev together : Resource (Fin N) Empty fun _ => Unit := .compute (X := Unit) (fun _ => univ) (fun _ _ _ => ()) named
/-- The computation of all parties, with one more call, which leaves the state as it is. If `named` holds, it tells the
network, and so the coordinator, who aborted the session or, if it is open, a party that gave no input. No call of
`Resource.compute` does this, and the reports of parties do not replace it, since a corrupt party may report any name. -/
abbrev watched : Resource (Fin N) Empty fun _ => Unit where
  Shared := (together N named).Shared
  Ask := (together N named).Ask ⊕ ℕ
  Ans := Two (together N named).Ans fun _ => Option (Fin N)
  init := (together N named).init
  serve bad c x z := match x with
    | .inl x => (together N named).serve bad c x z
    | .inr sid => pure (if named ∧ c = none then (z.2 sid).getD (if h : ∃ i, z.1 sid i = none then some h.choose else none)
        else none, z)
/-- On a command to sign a party gives its input to the session with the number of its run, and on a message it reports
what the computation answers. All `N` parties are needed. The signature only stands for the output, and the verifier accepts
it always, so the claim below is about one coordinator, which signs only on a reported output. -/
abbrev joint : Scheme (JointTypes N) Empty fun _ => Unit where
  In := Unit
  Out := Option (Option (Fin N) ⊕ Unit)
  State := Unit
  Shared := (watched N named).Shared
  Ask := (watched N named).Ask
  Ans := (watched N named).Ans
  setup := pure ((), fun _ => (), (watched N named).init)
  card _ i := i
  given _ h := h = ⟨(), N, univ, ()⟩
  coins := .pure ()
  step _ run x _ _ := match x with
    | .inl (.sign _) => .ask (.inr (.inl (.input run ()))) fun _ => .ret ((none, []), ())
    | .inl _ => .ret ((none, []), ())
    | .inr _ => .ask (.inr (.inl (.output run))) fun y => .ret ((y, []), ())
  ideal := (watched N named).serve
  verify _ _ _ _ := pure True
def quiet {N : ℕ} (P : Finset (Fin N)) : List (Finding (JointTypes N)) := P.toList.map fun c => ⟨{c}, true⟩
/-- The coordinator asks for the inputs, releases the outputs and reads who is to blame. If nobody is, it asks for the
outputs, and names the parties that gave no reply. -/
abbrev releasing : Coordinator (joint N named) where
  Mem := ℕ
  fresh := 0
  lead _ s t k := match t with
    | .sign h P m => if h ≠ ⟨(), N, univ, ()⟩ then pure ({ found := quiet P }, k) else if P ≠ univ then pure ({}, k) else do
      let _ ← call (Act.round (S := joint N named) fun _ => some (Nat.pair s k, .inl (.sign ⟨h, P, m, ()⟩)))
      let _ ← call (Act.net (S := joint N named) (.inl (.release (Nat.pair s k))))
      let some j := (← call (Act.net (S := joint N named) (.inr (Nat.pair s k)))).join | do
        let o ← call (Act.round (S := joint N named) fun _ => some (Nat.pair s k, .inr ()))
        pure ({ sig := if ∃ c, o c = some (some (.inr ())) then some () else none, found := quiet {c | o c = none} }, k + 1)
      pure ({ found := quiet {j} }, k + 1)
    | _ => pure ({}, k)
end
/-- Cheaters that abort the session in the name of the corrupt party 1, which reports the abort. -/
def aborting : Cheaters (joint 2 false) :=
  let B := stubborn (S := joint 2 false) 0 (fun _ => .sign ⟨(), 2, univ, ()⟩ univ 0) fun c =>
    if c = 1 then some (some (some (.inl none))) else none
  { B with answer ask s := .ask (.ideal none (.inl (.abort (Nat.pair 0 0) 1))) fun _ => B.answer ask s }
/-- **An abort that is identified to the coordinator gives local blame.** Under adaptive corruption of all parties but one, no
cheaters frame a party or make a session of honest parties fail. If the computation shows who aborts, each failure is
explained by one name, in a finding of silence. If not, one corrupt party leaves a session of this coordinator unexplained.
No claim is made that each coordinator fails there. -/
def ShownAbortGivesBlame : Prop :=
  (∀ N named B C n, let K := releasing N named; let M : Model (joint N named) := .adaptive fun c => c.T - 1
    K.adv B M .closed C n (K.framed M 1) = 0 ∧ K.adv B M .closed C n (K.failed M {}) = 0 ∧
      (named → K.adv B M .closed C n (K.unexplained M {} 1) = 0)) ∧
  ∀ k, let M : Model (joint 2 false) := .adaptive fun c => c.T - 1
    (releasing 2 false).adv aborting M .closed {1} 1 ((releasing 2 false).unexplained M {} k) = 1

/-! ## The premises of the general controls can be met -/
/-- A scheme of three parties with a given key at threshold 2, whose machines note an erasure and an abort at each step. -/
abbrev burning : Scheme (JointTypes 3) Empty fun _ => Unit :=
  { joint 3 false with
    given _ h := h = ⟨(), 2, univ, ()⟩
    step _ _ _ _ _ := pure ((none, [.erased ⟨(), 2, univ, ()⟩, .abort]), ()) }
/-- A coordinator that polls all parties up to `n` times, signs if `signs` is set and each party replied, and ends with `v`. -/
def polling (signs : Bool) (v : Verdict (JointTypes 3)) (n : ℕ) : Coordinator burning where
  Mem := Unit
  fresh := ()
  makes _ _ := True
  lead _ s _ _ := n.rec (pure (v, ())) fun _ p => do
    let o ← call (Act.round (S := burning) fun _ => some (Nat.pair s 0, .inr ()))
    if signs ∧ ∀ c, (o c).isSome then pure ({ v with sig := some () }, ()) else p
/-- Under a rule that allows no step at all, polling coordinators meet the premises of the general controls: idle, in need
of each party, with a scapegoat outside the pool, with blame of all, with a ghost beside an honest party, and with a thin
key. The scheme notes no key, and the coordinator of the computation calls a resource on each path. -/
def ControlsApply : Prop :=
  let M : Model burning := { Model.static (fun c => c.T - 1) with allows _ _ _ _ := False }
  let t (P) (_ : Unit) : Task (JointTypes 3) := .sign ⟨(), 2, univ, ()⟩ P 0
  let u (_ : Unit) : Task (JointTypes 3) := .keygen ⟨2, univ, ()⟩ univ
  let off (j : Fin 3) := silentAt (S := burning) (· = j)
  ∀ n name, (∀ b v j P, Drives (polling b v n) M ∅ (t P) (fun _ => none) () ∧ Drives (polling b v n) M {j} (t P) (off j) () ∧
      Drives (polling b v n) M ∅ u (fun _ => none) () ∧ Drives (polling b v n) M {j} u (off j) ()) ∧
    (Ends (polling false {} n) (t univ) name (fun _ => none) (Void (S := burning) (t univ)) ∧
      Enough (polling false {} n) M ∅ (t univ) (fun _ => none) {}) ∧
    (Ends (polling true {} n) (t univ) name (off 2) (Void (S := burning) (t univ)) ∧
      Enough (polling true {} n) M {2} (t univ) (off 2) {}) ∧
    (Ends (polling true { found := [⟨{2}, false⟩] } n) (t {0, 1}) name (off 1) (fun pub v => Void (S := burning) (t {0, 1}) pub v ∧
      ∀ f ∈ v.found, Unfounded {1} (t {0, 1}) (off 1) 1 pub f) ∧ (t {0, 1} ()).Has {} fun _ => True) ∧
    Ends (polling true { found := quiet univ } n) (t univ) name (off 2) (fun pub v => ∃ f ∈ v.found, Unfounded {2} (t univ) (off 2) 1 pub f) ∧
    Ends (polling true { found := [⟨{0, 2}, false⟩] } n) (t {0, 1}) name (off 2)
      (fun pub v => ∃ f ∈ v.found, Unfounded {2} (t {0, 1}) (off 2) 2 pub f) ∧
    Ends (polling false { key := some ((), {0, 2}) } n) u name (off 2) (fun pub v => ∃ x ∈ v.key, #{c ∈ x.2 | ¬ Bad burning {2} pub c} < 2) ∧
    Keyless burning ∧ ∀ named, Nets ((releasing 2 named).lead () name (.sign ⟨(), 2, univ, ()⟩ univ 0) 0) ∧
      Drives (releasing 2 named) (.adaptive fun c => c.T - 1) ∅ (fun _ => .sign ⟨(), 2, univ, ()⟩ univ 0) (fun _ => none) ()
end Common.Threshold.Rounds
