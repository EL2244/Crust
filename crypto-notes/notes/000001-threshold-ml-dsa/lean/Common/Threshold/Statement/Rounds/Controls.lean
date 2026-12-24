import Common.Threshold.Statement.Rounds.General
import Common.Threshold.Statement.Idle
/-! # Useless coordinators and schemes lose the goals of a session

The controls hold whatever the machines note, and whatever the model's rule allows. So no early abort, erasure, cap on
steps or ban on approvals helps. Most are one session beside written cheaters, which obey except at the parties that they
keep silent or for which they tell a fixed lie. Each such control bounds its goal below by the chance that the set-up gives
a task that these cheaters can drive. `Statement/Rounds/Cases` shows that the premises can be met.

* Correctness: `SessionCounts`, `IdleLoses`, `RuleBinds`, `KeylessFails`.
* Robustness: `SessionCounts`, `NeedingAllStalls`, and `FlushIsAClock` with no clock.
* Blame: `ScapegoatsLose`, and `CredulousJudgesLose` for judges. True keys: `FalseKeyMisleads`.
* The positive claim: `NothingServed`, `PaddingServesNothing`, `NeverAdopts`.

*Limits.* The runs are a first session, on a key generation or a given key. The cards of silent and lying parties are fixed
before the set-up, so the controls that use them ask for cards such as indices. -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- Cheaters that pick the task `t` and obey, except at the parties for which `lie` names a reply, or `none` for silence.
They do not carry the requests to these parties. -/
def stubborn (name : ℕ) (t : τ.Pub → Task τ) (lie : τ.Card → Option (Option S.Out)) : Cheaters S :=
  { obedient name fun pub _ => t pub with
    answer ask s := (fun y => (fun c => (lie c).getD (y.1 c), y.2)) <$>
      (obedient name fun pub _ => t pub).answer (fun c => if (lie c).isSome then none else ask c) s }
/-- Silence at the parties of `Q`. -/
def silentAt (Q : τ.Card → Prop) (c : τ.Card) : Option (Option S.Out) := if Q c then some none else none
/-- Each result of the coordinator's program meets `V`, when the parties of `lie` give that reply or nothing. -/
def Beside (lie : τ.Card → Option (Option S.Out)) (V : α → Prop) : Prog (Act S) Act.Reply α → Prop
  | .ret a => V a
  | .draw _ k => ∀ b, Beside lie V (k b)
  | .ask (.round _) k => ∀ o, (∀ c, ∀ v ∈ lie c, o c = v ∨ o c = none) → Beside lie V (k o)
  | .ask (.oracle _) k | .ask (.net _) k => ∀ y, Beside lie V (k y)
/-- A machine of `C` carries the card. -/
def Bad (S : Scheme τ O RO) (C : Finset τ.Id) (pub : τ.Pub) (c : τ.Card) : Prop := ∃ i ∈ C, S.card pub i = c
variable (K : Coordinator S) (M : Model S) (C : Finset τ.Id) (t : τ.Pub → Task τ) (name : ℕ) (lie : τ.Card → Option (Option S.Out))
/-- The task is a key generation within the terms, or signing under a given key. Cards are distinct, a machine carries
each card of the committee, the committee bears the machines of `C`, and only these tell lies. -/
def Drives (pub : τ.Pub) : Prop := Injective (S.card pub) ∧ (∀ c o, lie c = some (some o) → Bad S C pub c) ∧
  ∃ k P, (t pub = .keygen k P ∧ K.makes pub k ∨ ∃ x m, t pub = .sign ⟨x, k⟩ P m ∧ S.given pub ⟨x, k⟩ ∧ K.signs pub m) ∧
    P ⊆ k.parties ∧ (∀ c ∈ k.parties, ∃ i, S.card pub i = c) ∧ M.tolerates k {c ∈ k.parties | Bad S C pub c}
/-- The chance that the set-up gives such a task. -/
abbrev drivable (E : Env O RO) : ℝ := E.Pr ((Drives K M C t lie ·.1) <$> S.setup)
/-- Each such task has enough parties that are honest and not kept silent. -/
def Enough (need : Need τ) : Prop := ∀ pub, Drives K M C t lie pub → (t pub).Has need fun c => lie c = none ∧ ¬ Bad S C pub c
/-- In its first session the coordinator's verdict meets `V`. -/
def Ends (V : τ.Pub → Verdict τ → Prop) : Prop := ∀ pub, Beside lie (V pub ·.1) (K.lead pub name (t pub) K.fresh)
/-- The verdict announces no key, and holds no signature or one that fails on each answer of the oracles. A well-formed wrong
signature passes on some answer of a hash, so `SessionCounts` is the control for a coordinator that outputs one. -/
def Void (pub : τ.Pub) (v : Verdict τ) : Prop :=
  v.key = none ∧ ∀ h P m, t pub = .sign h P m → ∀ x ∈ v.sig, Leaves Not (S.verify pub h.key m x)
/-- The chance of a goal in one session beside these cheaters. -/
abbrev once (E : Env O RO) (win : ℕ → Goal S (List (Record S))) : ℝ := K.adv (stubborn name t lie) M E C 1 win
/-- A judge that convicts nobody. -/
def deaf : Court S := ⟨fun _ _ _ => pure []⟩

/-- The last task is safe and done. -/
def Coordinator.finished (s : ℕ) := K.goal s M fun _ _ _ done => pure done

/-- **The session counts.** Let the verifier draw nothing, and let enough parties be honest and on time. Whatever the
coordinator does, the task is done or the session is stalled, with and without a clock. If nobody lies, is silent or is
corrupt, it is done or it fails. -/
def SessionCounts : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (M : Model S) C t
  name lie need, (∀ pub y m x, NoDraw (S.verify pub y m x)) → Enough K M C t lie need → FixedAndRandom fun E =>
    let a := once K M C t name lie E; let b := drivable K M C t lie E - a (K.finished M)
    b ≤ a (K.stalled M need) ∧ b ≤ a (K.hung M need) ∧ (C = ∅ → (∀ c, lie c = none) → b ≤ a (K.failed M need))
/-- **A coordinator that gives no result loses.** It may quit at once, poll, blame or make parties erase. With nobody
corrupt or late and enough parties in the task it fails, is stalled with and without a clock, explains nothing, proves nothing before a deaf judge, and
does not serve. -/
def IdleLoses : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (M : Model S) t name
  need k, let lie := fun _ => none
  Ends K t name lie (Void (S := S) t) → Enough K M ∅ t lie need →
  FixedAndRandom fun E => let a := once K M ∅ t name lie E; let b := drivable K M ∅ t lie E
    b ≤ a (K.failed M need) ∧ b ≤ a (K.stalled M need) ∧ b ≤ a (K.hung M need) ∧ b ≤ a (K.unexplained M need k) ∧
      b ≤ a (K.unproved M need k deaf) ∧ a (K.served M need) ≤ 1 - b
/-- **The model's rule binds the coordinator.** Let each step that the rule allows give the reply `q`. A coordinator that
gives no result on such replies fails, whatever a barred input, such as a leak, would have shown it. -/
def RuleBinds : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (M : Model S) t name
  need (q : S.Out), (∀ w i run x, M.allows w i run x → ∀ c z, Leaves (·.1.1 = q) (S.step i run x c z)) →
  Ends K t name (fun _ => some (some q)) (Void (S := S) t) → Enough K M ∅ t (fun _ => none) need →
  FixedAndRandom fun E => drivable K M ∅ t (fun _ => none) E ≤ once K M ∅ t name (fun _ => none) E (K.failed M need)
/-- **A coordinator that needs each party is not robust.** If it gives no result while the parties of `lie` are silent or
lie, it is stalled whenever enough other parties are honest. No term of the coordinator bars such a pool, so the error of
each claim of robustness at this need is as large. -/
def NeedingAllStalls : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (M : Model S) C t
  name lie need, Ends K t name lie (Void (S := S) t) → Enough K M C t lie need → FixedAndRandom fun E =>
    let b := drivable K M C t lie E
    b ≤ once K M C t name lie E (K.stalled M need) ∧ b ≤ once K M C t name lie E (K.hung M need) ∧
      ∀ keep aims ε, K.Claims M keep E aims ε → .stalled need ∈ aims ∨ .hung need ∈ aims → b ≤ ε (stubborn name t lie) C 1
/-- The finding names a card outside the task (with a machine or with none), more than `k` parties, or only honest parties,
which are on time too if it is of silence. -/
def Unfounded (k : ℕ) (pub : τ.Pub) (f : Finding τ) : Prop :=
  ¬ f.who ⊆ (t pub).parties ∨ k < #f.who ∨ ∀ c ∈ f.who, ¬ Bad S C pub c ∧ (f.silence → lie c = none)
/-- **A scapegoat explains nothing, and frames.** A session with unfounded findings alone is unexplained if it has no result
or, under a verifier that draws nothing, unless it is done. One unfounded finding frames, whenever it comes and whether or not the session signs. This covers blame of all at the
start, a scapegoat in or outside the task, a ghost beside an honest party, an empty finding, and a charge of cheating
against a late party. -/
def ScapegoatsLose : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S)
  (M : Model S) C t name lie need k, let a := once K M C t name lie; let b := drivable K M C t lie
  ((∀ pub, Drives K M C t lie pub → (t pub).Has need) →
    (Ends K t name lie (fun pub v => Void (S := S) t pub v ∧ ∀ f ∈ v.found, Unfounded C t lie k pub f) →
      FixedAndRandom fun E => b E ≤ a E (K.unexplained M need k)) ∧
    ((∀ pub y m x, NoDraw (S.verify pub y m x)) → Ends K t name lie (fun pub v => ∀ f ∈ v.found, Unfounded C t lie k pub f) →
      FixedAndRandom fun E => b E - a E (K.finished M) ≤ a E (K.unexplained M need k))) ∧
  (Ends K t name lie (fun pub v => ∃ f ∈ v.found, Unfounded C t lie k pub f) → FixedAndRandom fun E => b E ≤ a E (K.framed M k))
/-- No step notes a key. -/
def Keyless (S : Scheme τ O RO) : Prop := ∀ i run x c s, Leaves (fun r => ∀ k, Note.key k ∉ r.1.2) (S.step i run x c s)
/-- **A key generation after which nobody notes a key fails**, under each coordinator. The second part is the scheme that
asks a resource whether a machine is corrupt and then stops: one corrupt machine outside the committee is enough. -/
def KeylessFails : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (k : τ.Pub → Committee τ) (name : ℕ),
  (∀ pub, 0 < (k pub).T) → let t pub := Task.keygen (k pub) (k pub).parties
  (∀ (K : Coordinator S) (M : Model S), Keyless S →
    FixedAndRandom fun E => drivable K M ∅ t (fun _ => none) E ≤ once K M ∅ t name (fun _ => none) E (K.failed M {})) ∧
  ∀ (K : Coordinator (wary S)) (M : Model (wary S)) (C : Finset τ.Id), C.Nonempty → (∀ pub, ∀ c ∈ (k pub).parties, ¬ Bad S C pub c) →
    FixedAndRandom fun E => drivable K M C t (fun _ => none) E ≤ once K M C t name (fun _ => none) E (K.failed M {})
/-- **A thin or false key misleads.** A coordinator loses if it announces a key with fewer than `keep` honest holders, or a
key in a scheme that notes none, also where a late party excuses the session from the other goals. -/
def FalseKeyMisleads : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (M : Model S) C
  (k : τ.Pub → Committee τ) (P : τ.Pub → Finset τ.Card) name lie keep, let t pub := Task.keygen (k pub) (P pub)
  (Ends K t name lie (fun pub v => ∃ x ∈ v.key, #{c ∈ x.2 | ¬ Bad S C pub c} < keep (k pub)) ∨
    (∀ c D, M.tolerates c D → #D < c.T) ∧ Keyless S ∧ Ends K t name lie fun _ v => v.key ≠ none) →
  FixedAndRandom fun E => drivable K M C t lie E ≤ once K M C t name lie E (K.misled M keep)
/-- On each path the program calls a resource in the name of the network. -/
def Nets : Prog (Act S) Act.Reply α → Prop
  | .ret _ => False
  | .draw _ k => ∀ b, Nets (k b)
  | .ask (.net x) k => Blind x ∨ Nets (k none)
  | .ask (.oracle _) k | .ask (.round _) k => ∀ y, Nets (k y)
/-- **A call that delivers is a clock.** A coordinator that flushes channels or releases a computation loses the goal with
no clock, even if it signs. So does one that only reads, since each blind call counts as a wait for nothing. -/
def FlushIsAClock : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (M : Model S) t name
  need, (∀ pub, Nets (K.lead pub name (t pub) K.fresh)) → Enough K M ∅ t (fun _ => none) need →
  FixedAndRandom fun E => drivable K M ∅ t (fun _ => none) E ≤ once K M ∅ t name (fun _ => none) E (K.hung M need)
/-- **Empty schemes serve no task**, beside any cheaters. This holds if the verifier accepts nothing, if two machines share
a card, or if a machine's call of a resource reads who is corrupt. Such schemes may meet the other goals, since no session
counts, or since a marked party is always to blame. -/
def NothingServed : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (B : Cheaters S)
  (M : Model S) (E : Env O RO) C n need,
  ((∀ pub y m x, Leaves Not (S.verify pub y m x)) ∨ (∀ pub, ¬ Injective (S.card pub)) ∨ ¬ Impartial S) →
  K.adv B M E C n (K.served M need) = 0
/-- **A padded committee serves no task.** Let no step note a key, and let each given committee, if there is one, list a card
that no machine carries. Such a scheme may meet the other goals, since the missing party is always to blame. -/
def PaddingServesNothing : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S)
  (B : Cheaters S) (M : Model S) (E : Env O RO) C n (need : Need τ), (∀ c D, M.tolerates c D → #D < c.T) →
  (∀ c, c.T ≤ need.old c) → Keyless S → (∀ pub h, S.given pub h → ∃ c ∈ h.com.parties, ∀ i, S.card pub i ≠ c) →
  K.adv B M E C n (K.served M need) = 0
/-- **Adoption is not free.** A coordinator that announces no key on a task to adopt is not served after an adoption, whatever
its terms say. -/
def NeverAdopts : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (B : Cheaters S)
  (M : Model S) (E : Env O RO) C n need, (∀ pub s h P x m, Leaves (·.1.key = none) (K.lead pub s (.adopt h P x) m)) →
  K.adv B M E C n (K.servedAfter M need (· matches .adopt ..)) = 0
/-- **A judge that convicts without cause is slandered**, whatever the model's rule. One names a fixed honest party and
needs no move. The other names each party that replied, and needs one step. -/
def CredulousJudgesLose : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (M : Model S)
  C t k (i : τ.Id) (a : τ.Aux), i ∉ C → FixedAndRandom fun E => let b := drivable K M C t (fun _ => none) E
  b ≤ Court.slandered M k ⟨fun pub _ _ => pure [{S.card pub i}]⟩ E C (fun x => pure (t x.1, [])) ∧
  b ≤ Court.slandered M k ⟨fun _ _ es => pure (es.map fun e => {e.1})⟩ E C (fun x =>
    (fun y => (t x.1, (y.map fun y => (S.card x.1 i, (0, .inl (.other a)), y.1)).toList)) <$>
      call (R := Move.Reply) (Move.step (S := S) i 0 (.inl (.other a))))

/-- **The cheaters keep their other powers.** Each input to a run of another coordinator passes, so leaks, restores and other
faults of machines stay on during a session, and each opens the excuses. Over authentic links, a step in a run of the
coordinator that is not the open request is refused, so such a run does not start again. -/
def GuardPasses : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) s pub past i run x u,
  (K.link run ≠ s → K.guard s pub past (.step i run x) u = (·, u) <$> call (Move.step i run x)) ∧
  (K.authentic → K.link run = s → u (S.card pub i) ≠ some ((run, x), none) → K.guard s pub past (.step i run x) u = pure (none, u))
/-- **What the definitions read.** (1) A finding on a corrupt party of the task stands, also after an erasure under mobile
corruption. (2) A clean party that cannot serve may be named as silent, but not as a cheater. (3) A move that was made
frees the old holding and binds the holders that were named. A session that made nothing leaves each holder bound,
whatever it erased in the coordinator's runs. (4) A key that this coordinator moved away cannot be adopted again.
(5) Under mobile corruption a move is not done while a party of the pool that was ready keeps its share. (6) A move by
another coordinator excuses nobody if no run of a move noted the key and the unclean takers stay below the threshold, or if only machines outside the old committee were
told to move it, or only to a threshold of 0. (7) If no machine took a step for another coordinator, nobody has an excuse,
whatever the terms say. -/
def Readings : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (M : Model S) s
  (w : Log S) r l,
  (∀ i b, w.Corrupt i → S.card w.pub i ∈ r.task.parties → K.Stands s w r l 1 ⟨{S.card w.pub i}, b⟩) ∧
  (∀ c ∈ r.task.parties, w.Clean c → ¬ K.Able s w r l c → K.Stands s w r l 1 ⟨{c}, true⟩ ∧ ¬ K.Stands s w r l 1 ⟨{c}, false⟩) ∧
  ((∀ h P k Q D c, r.task = .reshare h P k Q → k ≠ h.com → r.Made w ⟨h.key, k⟩ D →
      ¬ Holds w (r :: l) h c ∧ (c ∈ D → Holds w (r :: l) ⟨h.key, k⟩ c)) ∧
    ∀ h c, (∀ h' D, ¬ r.Made w h' D) → (Holds w (r :: l) h c ↔ Holds w l h c)) ∧
  (∀ h P x c, r.task = .adopt h P x → c ∈ P → ∀ q ∈ l, ∀ P' k Q h' D, q.task = .reshare h P' k Q → q.Made w h' D →
    ¬ K.Able s w r l c) ∧
  (∀ h P k Q, M.mobile → r.task = .reshare h P k Q → k ≠ h.com → ∀ c ∈ P, K.Ready s w r l c →
    ¬ w.Party c (fun i => ∃ run, w.Noted i run (.erased h)) → Leaves Not (K.done s M w r l)) ∧
  (∀ c, (∀ i run h new a, w.Started i run (.reshare h new a) →
      #{d ∈ new.parties | ¬ w.Clean d} < new.T ∧ ¬ w.Noted i run (.key h.key)) ∨
    (∀ i run h new a, w.Started i run (.reshare h new a) → S.card w.pub i ∉ h.com.parties ∨ new.T = 0) →
    ¬ movedAway K.link s w r c) ∧
  ∀ c, w.Clean c → (∀ x ∈ r.task.old, c ∈ x.2 → r.Had w l x.1 c) →
    (∀ i run x o n, .step i run x o n ∈ w.events → K.link run = s) → K.Able s w r l c
end Common.Threshold.Rounds
