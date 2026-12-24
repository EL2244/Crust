import Common.Threshold.Statement.Guess
import Common.Threshold.Statement.Rounds.Frost
/-! # Blame by single names gives robustness with deadlines

A coordinator that names one party at each failure gives one that signs: repeat the task without the named parties. Each
attempt of the new coordinator is a session of the old one, beside cheaters that are written out here and run the given
cheaters once. If enough parties were ready and no signature came, then some attempt named one of them, or the last
attempt named nobody. A pool with fewer than `R` parties above the need gets up to `R` attempts, and a larger pool gets one.

That attempt need not be the last session of the life, and what happens after it can change how it reads: a party whose
reply was forged may be corrupted later, and a key may be born later. So the first claim reads blame in *some* signing
session, at the last state of the game (`ever`). It has two terms and no premise on corruption. The second claim passes from
some session to the last one, as a sum over the lengths of a life, under static corruption and dealt keys. The sum has
`n R` pairs of terms, so bounds on the last session lose that factor.

*Limits.* The inner coordinator must name single parties in signing: a true finding on a pair counts against it. Its blame
must be complete at the same need, so blame that is complete only for the whole group allows no retry. An attempt that
names nobody ends the session, so a signer that rejects must repeat inside the inner coordinator. The inner coordinator
calls no resource in the name of the network while it signs, since the cheaters learn of such a call only from the record.
This bars the coordinator over an ideal computation in `Statement/Rounds/Cases`. The verifier draws nothing. The verdict is
that of the last attempt. Blame and `served` are not claimed for the new coordinator, and the general claims do not bound
`refused` or `misled`, which the instance adds. A premise on the tasks that the cheaters pick does not carry to the written
cheaters, which pick smaller pools and blank tasks. The new coordinator claims nothing for tasks on keys, which it runs
once, as the old one does. No claim bounds `ever` for a scheme that makes or moves keys, and the calls of the written cheaters are not
counted. -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}
variable (K : Coordinator S) (B : Cheaters S) (M : Model S) (need : Need τ) (R : ℕ)

/-! ## The coordinator that tries again -/
/-- The parties that a finding names alone. -/
def Verdict.named (v : Verdict τ) : Finset τ.Card := (v.found.filter (#·.who ≤ 1)).foldr (·.who ∪ ·) ∅
/-- The task of the next attempt: the same message without the named parties, if there is no valid signature yet, a
party of the pool was named, enough parties are left, and the pool has fewer than `R` parties above the need. -/
def again (S : Scheme τ O RO) (need : Need τ) (R : ℕ) (pub : τ.Pub) (v : Verdict τ) : Task τ → Prog O RO (Option (Task τ))
  | .sign h P m => (fun ok : Prop => if ok ∨ Disjoint P v.named ∨ #(P \ v.named) < need.old h.com ∨ need.old h.com + R ≤ #P
      then none else some (.sign h (P \ v.named) m)) <$> v.sig.elim (pure False) (S.verify pub h.key m)
  | _ => pure none
/-- One attempt on the task `t` inside a session. It sends only the requests that fit `t`, notes them, and passes on only
the replies to requests of this attempt. -/
def Coordinator.within (s : ℕ) (t : Task τ) (past : List (Frame S)) :
    (x : Act S) → List (Frame S) → Prog (Act S) Act.Reply (x.Reply × List (Frame S))
  | .round ask, mine => do
    let ask c := (ask c).filter fun x => decide (K.Fits s t (mine ++ past) c x)
    let mine : List (Frame S) := t.parties.toList.filterMap (fun c => (ask c).map fun x => ⟨c, x, none, none⟩) ++ mine
    let o ← call (Act.round ask)
    pure (fun c => if mine.any (·.card = c) then o c else none, mine)
  | x, mine => (·, mine) <$> call x
/-- At most `j` attempts. The verdict is that of the last one. -/
def Coordinator.tries (pub : τ.Pub) (s : ℕ) : ℕ → Task τ → K.Mem × List (Frame S) →
    Prog (Act S) Act.Reply (Verdict τ × K.Mem × List (Frame S))
  | 0, _, z => pure ({}, z)
  | j + 1, t, (m, past) => do
    let ((v, m), mine) ← (K.lead pub s t m).serve (K.within s t past) []
    match ← (again S need R pub v t).via fun x => call (Act.oracle x) with
    | some t' => tries pub s j t' (m, mine ++ past)
    | none => pure (v, m, mine ++ past)
/-- The coordinator that repeats a signing task without the parties that `K` named. Its terms are those of `K` for signing. -/
abbrev Coordinator.retry : Coordinator S := { K with
  Mem := K.Mem × List (Frame S), fresh := (K.fresh, []), lead pub s t := K.tries need R pub s R t
  makes _ _ := False, moves _ _ := False, adopts := False }

/-! ## The cheaters against the inner coordinator -/
/-- A task with no party, which leaves the log as it is. -/
def Task.blank : Task τ → Task τ
  | .keygen c _ => .keygen c ∅
  | .reshare h .. | .adopt h .. | .prepare h _ | .sign h .. => .prepare h ∅
def Task.isSign : Task τ → Bool | .sign .. => true | _ => false
/-- What they keep of the outer life: the state of `B`, the number of tasks left, the mail, the records, and the task
under way with its rounds. -/
structure Outer where
  (b : B.σ) (pub : τ.Pub) (left : ℕ) (mail : Mail S) (past : List (Record S)) (now : Option (Task τ × List (List (Frame S))))
/-- They run `B` as in a life of `n` tasks of `K.retry`, and give `K` each attempt as a task. After the last one they give
blank tasks and make no move. -/
abbrev Coordinator.inner (n : ℕ) : Cheaters S where
  σ := Outer B
  name := B.name
  first x := ⟨B.first x, x.1, n, fun _ => none, [], none⟩
  pick l z := do
    let ended := z.now.bind fun y => l.head?.map (y, ·)
    match ← ended.elim (pure none) fun y => (again S need R z.pub y.2.verdict y.2.task).via fun x => call (Move.oracle x) with
    | some t => pure (t, z)
    | none =>
      let past := ended.elim z.past fun y => (if y.1.1.isSign then ⟨y.1.1, y.1.2, y.2.verdict⟩ else y.2) :: z.past
      match l, z.left with
      | r :: _, 0 => pure (r.task.blank, { z with now := none })
      | _, k => (fun y => (y.1.1, ⟨y.1.2, z.pub, k - 1, y.2, past, some (y.1.1, [])⟩)) <$>
          (B.pick past z.b).serve (K.guard B.name z.pub (past.flatMap (·.frames))) z.mail
  answer ask z := match z.now with
    | some (t, rs) => (fun y => (y.1, { z with b := y.2.1, mail := y.2.2.1, now := some (t, y.2.2.2) })) <$>
        K.host B z.pub t z.past (.round ask) (z.b, z.mail, rs)
    | none => pure (fun _ => none, z)

/-! ## The claims -/
/-- The goal is reached in some session of the life, read at the last state of the game. -/
def ever (win : ℕ → Goal S (List (Record S))) (s : ℕ) : Goal S (List (Record S)) := fun l g =>
  (fun ok => ∃ v ∈ ok, v) <$> l.tails.mapM (win s · g)
/-- The goal counts only if the task of the session meets `P`. -/
def only (P : Task τ → Prop) (win : ℕ → Goal S (List (Record S))) (s : ℕ) : Goal S (List (Record S)) := fun l g =>
  (· ∧ ∃ r ∈ l.head?, P r.task) <$> win s l g
/-- A pool to sign has fewer than `R` parties above the need, so that `R` attempts suffice. -/
def Task.Small : Task τ → Prop | .sign h P _ => #P < need.old h.com + R | _ => True
/-- The premises on the scheme and the inner coordinator. The verifier draws nothing, signing needs no call of a resource
by the coordinator, and a party that is excused in a pool is excused in the same or a larger one, on the same holding and message, whatever the rounds and verdicts of the two sessions. -/
structure Coordinator.Repeatable : Prop where
  verify : ∀ pub k m σ, NoDraw (S.verify pub k m σ)
  quiet : ∀ pub s h P m z, (K.lead pub s (.sign h P m) z).Calls (· matches .net _) 0
  excuses : ∀ s w (r r' : Record S) h P P' m c, r.task = .sign h P m → r'.task = .sign h P' m → P' ⊆ P →
    K.excuses s w r' c → K.excuses s w r c

/-- **Blame by single names gives robustness.** On a small pool, the coordinator that tries again stalls in the last of `n` tasks
at most as often as the inner one, in a life of `n R` sessions, has a finding that does not stand in some signing session,
plus as often as it leaves some signing session unexplained. -/
def RetryRobust : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (K : Coordinator S) (B : Cheaters S)
  (M : Model S) (need : Need τ) (C : Finset τ.Id) (n R : ℕ), K.Repeatable → 0 < R →
  FixedAndRandom fun E => (K.retry need R).adv B M E C n (only (·.Small need R) ((K.retry need R).stalled M need)) ≤
    K.adv (K.inner B need R n) M E C (n * R) (ever (only (·.isSign) (K.framed M 1))) +
      K.adv (K.inner B need R n) M E C (n * R) (ever (only (·.isSign) (K.unexplained M need 1)))
/-- **From some session to the last one.** Under static corruption, with dealt keys and excuses that later steps do not
take back, blame fails in some session of a life at most as often as it fails in the last session, summed over the
lengths of the life. This holds for each kind `P` of tasks. -/
def EverToLast : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (K : Coordinator S) (B : Cheaters S)
  (M : Model S) (need : Need τ) (C : Finset τ.Id) (n k : ℕ) (P : Task τ → Prop), S.Dealt → (∀ w i, ¬ M.corruptible w i) →
  ¬ M.mobile → (∀ pub k m σ, NoDraw (S.verify pub k m σ)) → (∀ s w e r c, K.excuses s w r c → K.excuses s (w.add e) r c) →
  FixedAndRandom fun E => ∀ win ∈ [only P (K.framed M k), only P (K.unexplained M need k)],
    K.adv B M E C n (ever win) ≤ ∑ j ∈ Icc 1 n, K.adv B M E C j win
/-- **The two together.** For a life of one task the sum has one pair of terms for each attempt. -/
def RetryRobustSum : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (K : Coordinator S) (B : Cheaters S)
  (M : Model S) (need : Need τ) (C : Finset τ.Id) (n R : ℕ), K.Repeatable → 0 < R →
  S.Dealt → (∀ w i, ¬ M.corruptible w i) → ¬ M.mobile → (∀ s w e r c, K.excuses s w r c → K.excuses s (w.add e) r c) →
  FixedAndRandom fun E => (K.retry need R).adv B M E C n (only (·.Small need R) ((K.retry need R).stalled M need)) ≤
    ∑ j ∈ Icc 1 (n * R), (K.adv (K.inner B need R n) M E C j (only (·.isSign) (K.framed M 1)) +
      K.adv (K.inner B need R n) M E C j (only (·.isSign) (K.unexplained M need 1)))
/-- **Rounds.** If each session of `K` takes `a` rounds at most, then a session with retries takes `R a` at most. -/
def RetryRounds : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (K : Coordinator S) (need : Need τ)
  (R a : ℕ), (∀ pub s t m, (K.lead pub s t m).Calls Act.isRound a) →
  ∀ pub s t z, ((K.retry need R).lead pub s t z).Calls Act.isRound (R * a)
/-- **The usual excuse meets the premises.** A party that a move of the key excuses in a smaller pool is excused in a larger
one, and later events do not take the excuse back. -/
def MovedAwayFits : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (link : ℕ → ℕ) (s : ℕ) (w : Log S)
  (r : Record S) (c : τ.Card), movedAway link s w r c → (∀ e, movedAway link s (w.add e) r c) ∧
    ∀ (r' : Record S) h P P' m, r.task = .sign h P m → r'.task = .sign h P' m → P ⊆ P' → movedAway link s w r' c
/-- **An instance.** The signer in the shape of FROST, with the coordinator that makes up to `N - T + 1` attempts, is robust:
under adaptive corruption no cheaters stall a session in which `T` parties were ready. This holds in the form of a claim
too, where the rule allows each step. A session takes at most two rounds for each attempt, which is 68 at 67 of 100. The
coordinator alone is stalled by one silent party (`Statement/Rounds/Frost`). -/
def FrostRetries : Prop := Frost.Always fun {_ _ _ _ _ N} Φ => let K := (Frost.coordinator Φ).retry {} (N - Φ.T + 1)
  (∀ rule (B : Cheaters (Frost.scheme Φ)) C n, Frost.Free B.name rule → let M := Frost.model Φ id rule
    FixedAndRandom fun E => K.adv B M E C n (K.stalled M {}) = 0) ∧
  (∀ keep, FixedAndRandom fun E => K.Claims (Frost.model Φ) keep E [.stalled {}] fun _ _ _ => 0) ∧
  ∀ pub s t z, (K.lead pub s t z).Calls Act.isRound ((N - Φ.T + 1) * 2)
/-- The premises of the form with a sum hold for that signer under static corruption. -/
def SumPremisesMet : Prop := Frost.Always fun Φ => let M := Model.static (S := Frost.scheme Φ) fun c => c.T - 1
  (Frost.coordinator Φ).Repeatable ∧ (Frost.scheme Φ).Dealt ∧ (∀ w i, ¬ M.corruptible w i) ∧ ¬ M.mobile ∧
    ∀ s w e r c, (Frost.coordinator Φ).excuses s w r c → (Frost.coordinator Φ).excuses s (w.add e) r c
end Common.Threshold.Rounds
