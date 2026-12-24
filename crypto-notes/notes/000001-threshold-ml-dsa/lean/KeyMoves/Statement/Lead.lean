import KeyMoves.Statement.Claims

/-! # Moves of a key on rows: an honest coordinator, keys and set-ups

A role is *good* if the coordinator has an authenticated link to its place, and this place runs the honest steps. A refused admission reads as lateness. The adversary may make a
good role late in any round, and a good place that refuses a step counts as silent. An adversary with *faults* may also make good places restart, erase, drop
a set-up or lose a sharing in its turns, and a *steady* one does not. A restart or an erasure ends the run at a place, which then refuses each later step.

The adversary speaks for each other role, also if its place is honest, so such a role may be identified. A message counts only if its signature or tag is
valid and its keys are known or were sent. After each round the adversary sees all values that were sent, and it may make all other acts that take no step in
the runs of good places with this coordinator. It also takes no step in two runs that need not be the coordinator's: after round 1 and its disputes, run 0 of a
good place that was late at the invitation, and the run whose number is the count of a good place when it refused the invitation.

Admission stands for the rules on ranks, tickets, jobs and the pace, which are no part of the model. Where the coordinator reads
the symbol of a stream or of a tag key, it stands in for the taker's own test, or for bytes that nobody can form. -/
namespace KeyMoves
open Finset Function Common
variable (T : Sorts)

/-- The adversary, with a memory `X`. It acts after each round, and its messages are read from its memory. `none` is silence. -/
structure Cheats (X : Type) where
  acts : X → List (Val T) → Environment T X
  late : X → Role → Bool
  faults : Bool := false
  keys : X → Role → Option (Nonce × (Role → Leaf T))
  /-- The roles that a role disputes, and the secret that it shows on a dispute. -/
  (disputes : X → Role → Option (List Role)) (coins : X → Role → Role → Option (Key T))
  /-- Whether it hands a valid tag toward a role, a complaint on a role with a key, and the halves at a disclosure. -/
  (tags : X → Role → Role → Bool) (complaint : X → Role → Option (Role × Key T)) (halves : X → Role → Option (Role → Key T))
  /-- In a set-up: parts, entries and whether it signs. -/
  (parts : X → ℕ → ℕ → Option (Wrap T)) (entries : X → ℕ → Option (ℕ → T.Name)) (signs : X → ℕ → Bool)
  /-- In a resharing: the hash of a seed with the deals, hashes of cells, values in check rings, vectors, and seed or salts at a disclosure. -/
  (deals : X → ℕ → Option (Key T × (Role → List (Cell T) × T.B))) (seals : X → ℕ → Option (ℕ → Seal T))
  (checks : X → Role → Option (List T.B)) (vector : X → ℕ → Option T.V) (early : X → Role → Option (ℕ → Key T))
/-- Code of the coordinator, over the memory of the adversary and the real world. -/
abbrev Led (X : Type) := StateT (X × State T × (ℕ → T.V)) (Tab T)
/-- Roles that are out, with `true` for identified and `false` for silent. -/
abbrev Found := List (Role × Bool)
/-- What rounds 0 and 1 leave: the roles that are out and those that go on, the list of senders, all leaves and the numbers of the good runs. -/
structure Talk where (found : Found) (cast : List Role) (list : List (Role × Nonce)) (leaf : Role → Role → Leaf T) (num : Role → ℕ)

variable {T} {X : Type} (D : Design T) (C : Picks T) (A : Cheats T X) (v : Invite T) (good : Role → Bool)
def Com.owner (K : Com T) (j : ℕ) : Place := ((K.line j).getD (0, 0)).1
def Invite.owner (l : Role) : Place := (v.side l.new).owner l.index
def old (j : ℕ) : Role := ⟨false, j⟩
def now : Led T X (State T) := (·.2.1) <$> get
def memory : Led T X X := (·.1) <$> get
/-- One act in the real world, with the values that it shows. -/
def doAct (x : Act T) : Led T X (Option (List (Val T))) := fun z => (fun r => (r.1.map (·.1), z.1, r.2)) <$> keyed (real D C) x z.2
/-- One act for each good role in the list that is not late, with the replies. -/
def doAll (l : List Role) (x : Role → Act T) : Led T X (List (Role × Option (List (Val T)))) := do
  let m ← memory; (l.filter good).mapM fun j => if A.late m j then pure (j, none) else (j, ·) <$> doAct D C (x j)
def refused (r : List (Role × Option (List (Val T)))) : Found := (r.filter (·.2.isNone)).map (·.1, false)
/-- A role with no message is silent, and one with a message that fails `ok` is identified. -/
def judge {M : Type} (l : List Role) (m : Role → Option M) (ok : Role → M → Bool) : Found :=
  l.filterMap fun j => match m j with | none => some (j, false) | some x => if ok j x then none else some (j, true)
/-- The act takes no step in the runs of good places with the numbers `num`, and it is no fault at a good place unless the adversary has faults. -/
def Free (num : Role → Option ℕ) : Act T → Bool
  | .restart p | .erase p .. | .dropSetup p _ | .lose p _ => A.faults ∨ ∀ j ∈ v.invited, good j → p ≠ v.owner j
  | .hear p n .. | .openCoins p n _ | .takeTask p n _ | .disclose p n | .complain p n _ | .send p n | .roots p n _ | .accept p n _ | .deal p n
  | .bind p n .. | .openCoin p n _ | .combine p n _ | .commit p n .. | .openShare p n | .echoShare p n _ | .passOffset p n _ | .confirm p n
  | .store p n .. => ∀ j ∈ v.invited, good j → p = v.owner j → num j ≠ some n
  | _ => true
/-- The turn of the adversary, which sees the replies `r`. -/
def gap (num : Role → Option ℕ) (r : List (Role × Option (List (Val T)))) : Led T X Unit := fun z =>
  (fun y => ((), y)) <$> (A.acts z.1 (r.flatMap fun y => y.2.getD [])).serve
    (fun x s => if Free A v good num x then keyed (real D C) x s else pure (none, s)) z.2

/-- Rounds 0 and 1 with their disputes. A sender with a missing or false leaf is out, and so is one with a false dispute. Shown coins put one end out.
A place goes under both its numbers. -/
def talk : Led T X (Talk T) := do
  let blank : Leaf T := ⟨old 0, old 0, 0, ⟨0, .own 0⟩, .own 0, .own 0⟩
  gap D C A v good (fun _ => none) []
  let x ← memory
  let opened ← (v.invited.filter fun j => good j ∧ A.late x j = false).mapM fun j => do
    let n := ((← now).place (v.owner j)).count; pure (j, n, ← doAct D C (.invite (v.owner j) v j.new))
  let n (j : Role) := ((opened.lookup j).map (·.1)).getD 0; let num (j : Role) := (opened.lookup j).map (·.1)
  gap D C A v good num []
  let st ← now; let x ← memory
  let sent (i : Role) : Option (Nonce × (Role → Leaf T)) := if good i then (((opened.lookup i).bind (·.2)).bind fun _ => (st.place (v.owner i)).runs (n i)).map
    fun r => ((v.owner i, n i), fun l => (r.out l).getD blank) else A.keys x i
  let nc (i : Role) := ((sent i).map (·.1)).getD (0, 0); let leaf (i l : Role) := ((sent i).map (·.2 l)).getD blank
  let out₀ := judge v.invited sent fun i _ => ∀ l ∈ v.peers i,
    (leaf i l).src = i ∧ (leaf i l).dst = l ∧ (leaf i l).ek = v.owner l ∧ st.Signed D (v.side i.new) i.index (.leaf v (nc i) (leaf i l))
  let here := v.invited.filter (· ∉ out₀.map (·.1)); let list := here.map fun i => (i, nc i)
  let r ← doAll D C A good here fun j => .hear (v.owner j) (n j) list (leaf · j)
  gap D C A v good num []
  let st ← now; let x ← memory
  let disputes (j : Role) := if good j then (r.lookup j).join.bind fun _ => ((st.place (v.owner j)).runs (n j)).map (·.disputed) else A.disputes x j
  let out₁ := judge here disputes fun j Z => ∀ i ∈ Z, i ∈ here ∧ i ∈ v.peers j ∧ st.Signed D (v.side j.new) j.index (.dispute v (nc i) (leaf i j))
  let fine := here.filter (· ∉ out₁.map (·.1))
  let pairs := fine.flatMap fun j => (((disputes j).getD []).filter (· ∈ fine)).map (·, j)
  let r ← (pairs.filter fun z => good z.1 ∧ A.late x z.1 = false).mapM fun z => (z, ·) <$> doAct D C (.openCoins (v.owner z.1) (n z.1) z.2)
  gap D C A v good num []
  let st ← now; let x ← memory
  let out₂ : Found := pairs.map fun (i, j) => match (if good i then (r.lookup (i, j)).join.map fun _ => (leaf i j).ct.secret else A.coins x i j) with
    | none => (i, false)
    | some s => (if st.Knows D s ∧ (leaf i j).ct = ⟨v.owner j, s⟩ ∧ ((leaf i j).half, (leaf i j).tagKey) = halves D s v (nc i) i j (leaf i j).ct then j else i, true)
  let out := out₀ ++ out₁ ++ out₂
  let twins := v.invited.filter fun i => i ∉ out.map (·.1) ∧ ∃ l ∈ out, (v.side l.1.new, l.1.index) = (v.side i.new, i.index)
  pure ⟨out ++ twins.map (·, false), v.invited.filter (· ∉ out.map (·.1) ++ twins), list, leaf, n⟩
/-- The run of a role as the coordinator forms it from leaves whose halves were shown. -/
def Talk.replay (y : Talk T) (t : Task T) (j : Role) : Run T := let rid := D.H (.rid t (D.H (.heard v y.list)))
  { invite := v, me := j, out := fun l => some (y.leaf j l), got := fun l => some (y.leaf l j), point := 0, rid, th := rid, task := some t }
/-- The tag from `i` to `l` that the coordinator hands on passes at `l`. For a good role `i` it must be a tag that was sent. -/
def Talk.valid (y : Talk T) (st : State T) (x : X) (s : ℕ) (th : T.Name) (i l : Role) (e : Entry T) : Bool := let w := Word.tag s i l th (y.leaf i l).ct e
  if good i then ((y.leaf l i).tagKey, D.H w) ∈ st.logs.tags else A.tags x i l ∧ st.Tagged D (y.leaf l i).tagKey w
/-- The good roles in `ls` with a false tag complain. `bad l i` says that the tag from `i` to `l` is false. A complaint identifies one end. -/
def complaints (y : Talk T) (ls : List Role) (bad : Role → Role → Bool) : Led T X Found := do
  let first (l : Role) := y.cast.find? (bad l)
  let no := refused (← doAll D C A good (ls.filter fun l => (first l).isSome) fun l => .complain (v.owner l) (y.num l) ((first l).getD l))
  let x ← memory
  let st ← now
  pure (no ++ (ls.filter (· ∉ no.map (·.1))).filterMap fun l => (if good l then (first l).map fun i => (i, (y.leaf l i).tagKey) else A.complaint x l).map fun z =>
    (if st.Knows D z.2 ∧ z.2 = (y.leaf l z.1).tagKey ∧ z.1 ∈ y.cast ∧ bad l z.1 then z.1 else l, true))
/-- Disclosure. Each half must have been shown and meet its hash. -/
def disclosure (y : Talk T) : Led T X Found := do
  let r ← doAll D C A good y.cast fun j => .disclose (v.owner j) (y.num j)
  gap D C A v good (fun j => some (y.num j)) []
  let st ← now; let x ← memory
  pure (judge y.cast (fun i => if good i then (r.lookup i).join.map fun _ l => (y.leaf i l).half else A.halves x i) fun i h =>
    ∀ l ∈ y.cast, l ∈ v.peers i → st.Knows D (h l) ∧ h l = (y.leaf i l).half)

/-- One set-up on the invited lines `I`, beside the good lines `G`. It gives the roles that are out, and perhaps a record on `L`,
which good lines that are late at Admit have not admitted. -/
def lead (K : Com T) (kind : Kind) (G I : Finset ℕ) : Led T X (Found × Option (Finset ℕ × T.Name)) := do
  let v : Invite T := .setup K kind I; let good (j : Role) : Bool := j.index ∈ G; let own := v.owner
  let y ← talk D C A v good
  let L := (y.cast.map (·.index)).toFinset; let F := D.forest K kind L; let t : Task T := .setup K kind L; let num (j : Role) := some (y.num j)
  let stop (out : Found) : Led T X (Found × Option (Finset ℕ × T.Name)) := pure (y.found ++ out, none)
  if ¬ F.Fits D L K kind then stop [] else
  let true_ (g x : ℕ) : Wrap T := let r := y.replay D v t (old g)
    ⟨r.stream D x g x, (F.part L g x).map (r.nodeKey D F (fun _ => .own 0) (F.nodes.length + 1))⟩
  -- The task and Send. A giver with a missing part, or one of another form, is out. If no good role is silent, a good giver is identified unless the part of the replay was sent.
  let no := refused (← doAll D C A good y.cast fun j => .takeTask (own j) (y.num j) t) ++ refused (← doAll D C A good y.cast fun j => .send (own j) (y.num j))
  gap D C A v good num []
  let st ← now; let m ← memory
  let given (g x : ℕ) := if g ∈ G then some (true_ g x) else A.parts m g x
  let part (g x : ℕ) : Wrap T := (given g x).getD ⟨.own 0, []⟩
  let lacks := ((rising L).flatMap fun x => judge (y.cast.filter (F.part L ·.index x ≠ []))
    (fun g => (given g.index x).filter fun w => w.stream = (true_ g.index x).stream ∧ (good g ∨ st.Wrapped D w))
    fun g w => w.keys.length = (F.part L g.index x).length ∧ (good g → w ∈ st.logs.wraps))
  if no ≠ [] then stop no else if lacks ≠ [] then stop lacks else
  let blamed ← complaints D C A v good y y.cast fun x g =>
    F.part L g.index x.index ≠ [] ∧ y.valid D A good st m 2 (y.replay D v t g).rid g x (.part (part g.index x.index)) = false
  if blamed ≠ [] then stop blamed else
  -- Roots.
  let no := refused (← doAll D C A good y.cast fun x => .roots (own x) (y.num x) (part · x.index))
  gap D C A v good num []
  let st ← now; let m ← memory
  let said (j : Role) := if good j then ((st.place (own j)).runs (y.num j)).map fun r l => (r.entry D F l).2 else A.entries m j.index
  let mute := no ++ judge y.cast said fun _ _ => true
  if mute ≠ [] then stop mute else
  let entry (j l : ℕ) : T.Name := ((said (old j)).map (· l)).getD (D.H .none)
  match (pairs L).find? fun z => entry z.1 z.2 ≠ entry z.2 z.1 with
  | some (a, b) =>
    -- Disclosure and replay: first the givers, then the ends of the pair.
    let shut ← disclosure D C A v good y
    let liars := y.cast.filter fun g : Role => ∃ x ∈ L, F.part L g.index x ≠ [] ∧ part g.index x ≠ true_ g.index x
    let formed (j l : ℕ) := let r := y.replay D v t (old j)
      let came (W : Finset ℕ) := (((rising L).flatMap fun g => (F.part L g j).zip (part g j).keys).lookup W).getD (.own 0)
      (Run.entry D { r with node := r.nodeKey D F came (F.nodes.length + 1) } F l).2
    stop (if shut ≠ [] then shut else if liars ≠ [] then liars.map (·, true) else
      ([(a, b), (b, a)].filter fun z => entry z.1 z.2 ≠ formed z.1 z.2).map (old ·.1, true))
  | none =>
    -- Accept and Admit.
    let entries := (pairs L).map fun z => (z, entry z.1 z.2); let heard := D.H (.heard v y.list); let su := suOf D K kind L heard entries
    let no := refused (← doAll D C A good y.cast fun j => .accept (own j) (y.num j) entries)
    gap D C A v good num []
    let st ← now; let m ← memory
    let mute := no ++ (y.cast.filter fun j => ¬ ((good j ∨ A.signs m j.index) ∧ st.Signed D K j.index (.claim K j.index .accept su))).map (·, false)
    if mute ≠ [] then stop mute else
    let no := refused (← doAll D C A good y.cast fun j => .admit (own j) kind L heard entries)
    pure (y.found ++ no, some (L, su))

/-- Runs until one gives a record, each without the lines that were out. A silent line is not invited again. -/
def leadOn (K : Com T) (kind : Kind) (G : Finset ℕ) : ℕ → Finset ℕ → Led T X (Option (Finset ℕ × T.Name))
  | 0, _ => pure none
  | m + 1, I => do
    match ← lead D C A K kind G I with
    | (_, some z) => pure (some z)
    | (out, none) => leadOn K kind G m (I \ (out.map (·.1.index)).toFinset)

end KeyMoves
