import Resets.Statement.Keyed
import Resets.Statement.Sealed
/-! # The sealed form with keys, tags and pads

The seal is now a one-time pad. A party hashes the sum of the tags that it expects from the other signers, which it can
compute from the keys that it shares with them, and adds the hash to its message. It sends its own tags beside the
message, so the echo takes no round. Messages are elements of one finite group, so their length is public. A message
opens for whoever holds the tags of all other signers. This is not the ideal seal of `Statement/Sealed`, which is a
step of the reduction here. The quorum of a header enters the budget alone, so the claim says most when the quorum is
the number of signers.

*What a round notes.* A round notes the releases that a public rule `tell` gives it when the sealed message leaves,
whatever the message holds. A rule that lists more than the protocol releases excuses more forgeries, so the claims at
release are only as tight as `tell`. A first round that the header fixes leaves in the clear, and notes its tokens too.
No sealed round notes a token, so level 3 asks no more than level 2 of a signer whose token comes from a sealed round.
Local outputs, which wait for the tags, are left out: signatures, blames and aborts. Steps note no key, so key generation
and resharing are outside.

*Limits.* The adversary is classical, so the bound sets no length of tags against quantum queries. Coins come from a
lasting key with no seed for each session, and a transcript stands where a real party holds its hash
(`Statement/Digests` hashes it). The machines are finitely many, and keys come from a sound set-up. The protocol's oracles
are random, as in `Statement/Sealed`, and the other limits are those of `Statement/Guarded`. -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O α : Type} {RO : O → Type} (P : Sessions τ O RO) (U : Headers τ) (K T : Type)

structure Sessions.Padder where (store : P.Store) (desk : P.Desk U) (mem : ℕ → P.Mem) (posted : Set (P.Node U))
/-- The uses of a party's keys: its coins, its tag for `j`, and its pad. -/
inductive Sessions.Need | coins (n : P.Node U) | give (j : τ.Id) (n : P.Node U) | pad (n : P.Node U)
variable {P U}
abbrev Sessions.Need.Ans : P.Need U → Type | .coins _ => P.Coins | .give .. => T | .pad _ => P.Out
variable {K T} (lead : U.Head → Option P.Round) (tell : τ.Id → P.Node U → List τ.Mark) [AddCommGroup P.Out] [AddCommGroup T]
/-- The transcript is a first round other than the one that the header fixes. -/
def Astray (n : P.Node U) : Prop := ∃ X X', n.2 = [X] ∧ lead n.1 = some X' ∧ X ≠ X'
def tokens (notes : List (Note τ)) : List (Note τ) := notes.filter fun | .token _ => true | _ => false
/-- One step of machine `i`. The last order asks for the tag for `j` on a transcript that was echoed. -/
def Sessions.Padder.act (i : τ.Id) (run : ℕ) (s : P.Padder U) : Command τ ⊕ (P.Order U ⊕ τ.Id × P.Node U) →
    Prog (O ⊕ P.Need U) (Two RO (Need.Ans T)) (((P.Said U ⊕ T) × List (Note τ)) × P.Padder U) :=
  let desk (x : Command τ ⊕ P.Order U) : Prog (O ⊕ P.Need U) (Two RO (Need.Ans T)) _ :=
    let (d, a, deed) := s.desk.take i run x
    match deed with
    | .none => pure ((.inl a, []), { s with desk := d })
    | .fresh p => pure ((.inl a, []), { s with desk := d, mem := update s.mem p P.fresh })
    | .clone p p' => pure ((.inl a, []), { s with desk := d, mem := update s.mem p' (s.mem p) })
    | .post n => pure <| if Astray lead n then ((.inl .refused, []), s) else
        ((.inl a, []), { s with desk := d, posted := insert n s.posted })
    | .run p H past X => do
      let c ← call (R := Two RO (Need.Ans T)) (.inr (.coins (H, X :: past)))
      let r ← onOracles (P.next i s.store (s.mem p) (U.number H) (X i) c)
      let pad ← if past = [] ∧ lead H = some X then pure 0 else call (R := Two RO (Need.Ans T)) (.inr (.pad (H, X :: past)))
      pure ((.inl (.ran H (r.1.1 + pad)), (tell i (H, X :: past)).map .release ++
        if past = [] ∧ lead H = some X then tokens r.1.2 else []), { s with desk := d, mem := update s.mem p r.2 })
  fun
  | .inl t => desk (.inl t)
  | .inr (.inl o) => desk (.inr o)
  | .inr (.inr (j, n)) => if n ∈ s.posted then
      (fun a => ((.inr a, []), s)) <$> call (R := Two RO (Need.Ans T)) (.inr (.give j n)) else pure ((.inl .refused, []), s)
/-- The sum of the values that the programs give. -/
def sumOver {Q : Type} {R : Q → Type} (f : τ.Id → Prog Q R T) : List τ.Id → Prog Q R T
  | [] => pure 0
  | j :: l => do pure ((← f j) + (← sumOver f l))
/-- The signers from which party `i` expects a tag. -/
def others (i : τ.Id) (n : P.Node U) : List τ.Id := ((U.signers n.1).erase i).toList
variable (P U K T) [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
/-- The new oracles: the keyed one of `Statement/Keyed`, and the hash that gives pads. -/
abbrev Sessions.More := (Slot τ × K ⊕ τ.Id × T) × P.Node U
abbrev Sessions.Value := Two (fun z : Slot τ × K => P.Val T z.1) fun _ : τ.Id × T => P.Out
abbrev Sessions.MoreVal := At (P.Value K T) (P.Node U)
def Sessions.value : (z : Slot τ × K ⊕ τ.Id × T) → PMF (P.Value K T z) | .inl z => P.val T z.1 | .inr _ => unif P.Out
abbrev Sessions.more (z : P.More U K T) : PMF (P.MoreVal U K T z) := P.value K T z.1
abbrev Sessions.padded : Scheme τ (O ⊕ P.More U K T) (Two RO (P.MoreVal U K T)) where
  In := P.Order U ⊕ τ.Id × P.Node U
  Out := P.Said U ⊕ T
  State := P.Padder U × (Slot τ → K)
  setup := do
    let r ← onOracles P.setup; let key ← sample (unif (Slot τ → K))
    pure (r.1, fun i => (⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, ∅⟩, holds K key i), ())
  card := P.card
  given := P.given
  coins := .pure ()
  step i run x _ s :=
    let keyed (t : Slot τ) (n : P.Node U) := call (R := Two RO (P.MoreVal U K T)) (.inr (.inl (t, s.2 t), n))
    onOracles <| (fun r => (r.1, r.2, s.2)) <$> (s.1.act lead tell i run x).via fun
    | .inl o => call (R := Two RO (P.MoreVal U K T)) (.inl o)
    | .inr (.coins n) => keyed (i, none) n
    | .inr (.give j n) => keyed (i, some j) n
    | .inr (.pad n) => do
      call (R := Two RO (P.MoreVal U K T)) (.inr (.inr (i, ← sumOver (fun j => keyed (j, some i) n) (others i n)), n))
  ideal _ _ x := x.elim
  verify p k m s := onOracles (P.verify p k m s)
  echo := P.echo

variable {P U K T lead tell}
/-- The log without the steps on tags, on which the budget is read. -/
def unpadded (w : Log (P.padded U K T lead tell)) : Log (P.guarded U) := ⟨w.pub, w.events.filterMap fun
  | .step i r (.inl t) (.inl a) n => some (.step i r (.inl t) a n)
  | .step i r (.inr (.inl o)) (.inl a) n => some (.step i r (.inr o) a n)
  | .corrupt i => some (.corrupt i)
  | _ => none⟩
/-- The goal, reached within the budget. -/
def withinPads (win : Goal (P.padded U K T lead tell) α) : Goal (P.padded U K T lead tell) α := fun a g => do
  pure ((← win a g) ∧ Budget (unpadded g.log))

/-! ## The reduction to the form with an ideal seal -/
/-- What the reduction keeps: desks, begun runs, echoed transcripts, the table of the keyed oracle, the table of the hash
for pads, and for each sealed round the value that was sent and the pad, once it is fixed. -/
structure Pads (P : Sessions τ O RO) (U : Headers τ) (K T : Type) where
  (desk : τ.Id → P.Desk U) (begun : List (τ.Id × ℕ)) (posted : Set (τ.Id × P.Node U))
  (table : (z : Slot τ × Option K × P.Node U) → Option (P.Val T z.1)) (hash : τ.Id × P.Node U × T → Option P.Out)
  (sent pad : τ.Id × P.Node U → Option P.Out)
variable (C : Finset τ.Id) (key : Slot τ → K)
/-- Reads a table, and draws a value for a new point. -/
def fetch {Q Z : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (t : (z : Z) → Option (V z)) :
    Prog Q R (V z × ((z : Z) → Option (V z))) := match t z with
  | some v => pure (v, t)
  | none => (fun v => (v, update t z (some v))) <$> sample (ν z)
/-- The place of the tag from `j` to `i` in the table. -/
def place (j i : τ.Id) (n : P.Node U) : Slot τ × Option K × P.Node U :=
  ((j, some i), if j ∈ C ∨ i ∈ C then some (key (j, some i)) else none, n)
/-- Opens the seals of party `i` up to a transcript, in order, with the echoes of the corrupt parties. -/
def openTo (i : τ.Id) (H : U.Head) : List P.Round → Prog (Move (P.sealed U lead)) Move.Reply (P.Out × List (Note τ))
  | [] => pure (0, [])
  | X :: past => do
    let _ ← openTo i H past
    C.toList.forM fun j => do
      let _ ← call (R := Move.Reply) (Move.ideal (S := P.sealed U lead) (some j) (.post (H, X :: past)))
    match ← call (R := Move.Reply) (Move.step (S := P.sealed U lead) i (X i).1 (.inr (.inr (H, X :: past)))) with
    | some (.ran _ y, notes) => pure (y, notes)
    | _ => pure (0, [])
/-- The reduction sends a uniform value for a sealed message. Once all honest tags for it have left, it opens the ideal
seal and sets the pad to fit. -/
def padder : (x : Move (P.padded U K T lead tell)) → Pads P U K T →
    Prog (Move (P.sealed U lead)) Move.Reply (x.Reply × Pads P U K T)
  | .oracle (.inl o), b => (·, b) <$> call (R := Move.Reply) (Move.oracle (S := P.sealed U lead) (.inl o))
  | .oracle (.inr (.inl z, n)), b => (fun r => (r.1, { b with table := r.2 })) <$>
      fetch (fun z => P.val T z.1) (z.1, some z.2, n) b.table
  | .oracle (.inr (.inr (i, k), n)), b =>
    let plain (b : Pads P U K T) := (fun r => (r.1, { b with hash := r.2 })) <$> fetch (fun _ => unif P.Out) (i, n, k) b.hash
    if i ∉ C ∧ ∀ j ∈ others i n, j ∉ C → b.table (place C key j i n) ≠ none then do
      let (k', t) ← (sumOver (fun j => call (R := fun _ => T) j) (others i n)).serve
        (fun j t => fetch (fun z => P.val T z.1) (place C key j i n) t) b.table
      let b := { b with table := t }
      if k ≠ k' then plain b else match b.pad (i, n), b.sent (i, n) with
        | some p, _ => pure (p, b)
        | none, some s => (fun y => (s - y.1, { b with pad := update b.pad (i, n) (some (s - y.1)) })) <$> openTo C i n.1 n.2
        | none, none => (fun p => (p, { b with pad := update b.pad (i, n) (some p) })) <$> sample (unif P.Out)
    else plain b
  | .corrupt _, b => pure (none, b)
  | .ideal _ x, _ => x.elim
  | .step i run x, b =>
    let no : Prog (Move (P.sealed U lead)) Move.Reply _ := pure (some (.inl .refused, []), b)
    let pass (y : Command τ ⊕ P.Order U) := call (R := Move.Reply) (Move.step (S := P.sealed U lead) i run (y.map id .inl))
    let next (y : Command τ ⊕ P.Order U) := { b with desk := update b.desk i ((b.desk i).take i run y).1
                                                     begun := if y.isLeft then (i, run) :: b.begun else b.begun }
    let said (b' : Pads P U K T) (r : Option (P.Said U × List (Note τ))) := (r.map fun a => (Sum.inl a.1, a.2), b')
    if i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun then pure (none, b) else match x with
    | .inl t => said (next (.inl t)) <$> pass (.inl t)
    | .inr (.inl o) => match ((b.desk i).take i run (.inr o)).2.2 with
      | .post n => if Astray lead n then no else said { next (.inr o) with posted := insert (i, n) b.posted } <$> pass (.inr o)
      | .run _ H past X => do
        let _ ← pass (.inr o)
        let n : P.Node U := (H, X :: past)
        let send (s : P.Out) (more) := some ((Sum.inl (.ran H s) : P.Said U ⊕ T), (tell i n).map Note.release ++ more)
        if past = [] ∧ lead H = some X then (fun y => (send y.1 (tokens y.2), next (.inr o))) <$> openTo C i H n.2 else
        (fun s => (send s [], { next (.inr o) with sent := update b.sent (i, n) (some s) })) <$>
          match b.pad (i, n), b.sent (i, n) with
          | some p, _ => (·.1 + p) <$> openTo C i H n.2
          | none, some s => pure s
          | none, none => sample (unif P.Out)
      | _ => said (next (.inr o)) <$> pass (.inr o)
    | .inr (.inr (j, n)) => if (i, n) ∈ b.posted then (fun r => (some (.inr r.1, []), { b with table := r.2 })) <$>
        fetch (fun z => P.val T z.1) (place C key i j n) b.table else no
def unpad (A : Adversary (P.padded U K T lead tell) α) : Adversary (P.sealed U lead) α := fun (pub, st) => do
  let key ← sample (unif (Slot τ → K))
  Prod.fst <$> (A (pub, fun i => (st i).map fun s =>
    (⟨s.store, ⟨[], fun _ => none⟩, fun _ => P.fresh, ∅⟩, holds K key i))).serve (padder C key)
    ⟨fun _ => ⟨[], fun _ => none⟩, [], ∅, fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
/-- On each store, memory, coins and answers of the oracles, also those that no run reaches, a step notes no key, and each release that it notes is one that
`tell` gives for its transcript. The rule reads the party and the transcript alone and calls no oracle, so where a step takes a mark from a hash or from its
memory, the rule must list each value that the mark can take. -/
def Tells (tell : τ.Id → P.Node U → List τ.Mark) : Prop := ∀ i s m H X past c,
  Leaves (fun r => (∀ k, .key k ∉ r.1.2) ∧ ∀ y, .release y ∈ r.1.2 → y ∈ tell i (H, X :: past))
    (P.next i s m (U.number H) (X i) c)
/-- The chance of a goal when all oracles are random. -/
def paddedAdv (M : Model (P.padded U K T lead tell)) (ν : (x : O) → PMF (RO x)) (win : Goal (P.padded U K T lead tell) α)
    (A : Adversary (P.padded U K T lead tell) α) : ℝ := (Env.random ν).Pr (aside (P.more U K T) (M.game C win A))
/-- The adversary makes at most `q` calls of the keyed oracle and at most `q'` calls of the hash for pads. -/
def Bounded (A : Adversary (P.padded U K T lead tell) α) (q q' : ℕ) : Prop := ∀ x,
  (A x).Calls (fun | .oracle (.inr (.inl _, _)) => true | _ => false) q ∧
  (A x).Calls (fun | .oracle (.inr (.inr _, _)) => true | _ => false) q'

/-- Let each quorum be at most the number of signers, so that at its largest the budget asks for one good signer. Within
the budget, an attack on the padded form with chosen strings and copies succeeds at most as often as the reduction's
attack on the plain protocol, plus the chances of guessing a key and a sum of tags. This holds for forgery counted at
approval at each level, for forgery counted at release at levels 0 to 2, and for recovery of a secret that the stores
fix. The reduction makes no more steps and calls than the adversary. These counts leave out its own work at a round or
at a call of the hash for pads: it adds one tag for each signer, and opens the ideal seals along one transcript with one
echo for each corrupt party. -/
def Padded : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ) (K T : Type)
  [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
  (lead : U.Head → Option P.Round) (tell : τ.Id → P.Node U → List τ.Mark) (f : Committee τ → ℕ)
  (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id) (q q' : ℕ), (∀ H, U.quorum H ≤ #(U.signers H)) → Tells tell →
  let G : Model (P.padded U K T lead tell) := .static f; let M : Model P.plain := .static f
  let ε : ℝ := q / Fintype.card K + q' / Fintype.card T
  (∀ (A : Adversary (P.padded U K T lead tell) (Forgery τ)) (l : Fin 5), Bounded A q q' → let B := unwrap C (unpad C A)
    paddedAdv C G ν (withinPads (G.unapproved l)) A ≤ M.adv (.random ν) C (M.unapproved l) B + ε ∧
    (l ≤ 2 → paddedAdv C G ν (withinPads (G.unanswered l)) A ≤ M.adv (.random ν) C (M.unanswered l) B + ε ∧
      paddedAdv C G ν (withinPads (G.unreleased l)) A ≤ M.adv (.random ν) C (M.unreleased l) B + ε)) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop)
    (A : Adversary (P.padded U K T lead tell) (Holding τ × β)), Bounded A q q' →
    paddedAdv C G ν (withinPads (G.recovered fun g => secret fun i => (g.state i).1.store)) A ≤
      M.adv (.random ν) C (M.recovered fun g => secret fun i => (g.state i).1) (unwrap C (unpad C A)) + ε) ∧
  ∀ (α : Type) (A : Adversary (P.padded U K T lead tell) α), Cheap A (unwrap C (unpad C A))
end Resets
