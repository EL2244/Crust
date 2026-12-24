import Gyre.Reshare.Statement
/-! # The late game with many committees and resharing

The parties of `Gyre.Reshare`, where digests stand for lists, parcels, transcripts, bodies, names and groups. Digests, hashed
keys, challenges, and the streams and pads of pairs with a corrupt end are values of public random oracles, whose inputs name members
by their numbers in the committee. A corrupt dealer's parcel and key reach a member at its test, which may come long after the challenge.
The points of honest dealers, the pads of honest pairs, tags, signatures and the shares that honest givers send are ideal. A newcomer
takes a share only from a committee within its bound. The adversary wins by a forgery, and also when the shares that honest givers of
such a committee send in one resharing lie on no polynomials of its degree. The reductions against quantum queries run this game around the adversary. -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open scoped BigOperators

/-- The types that the game reads through a few maps alone. `Key` is a key of a stream or a pad, `Node` an input of the hash, and `Context`,
`Spare` and `Aux` the rest of a task, of a hello and of a first transcript. `Digests` are the digests in a header, `Long` is a stream
and `Slot` the place of a pad. `kappa` is the hashed key in a parcel. With `r` rows in use, a member's points are `spread r` of its stream
plus `item r` of its parcel. `pick c M j` is the digest of member `j`'s parcel, `sized m` says that a header has `m` digests, and `coeff` reads the
coefficients of `Σ` from a header. A context names the committee that runs a task and the one that takes shares, and `setting` fixes the rows
from the context and the size of the task. -/
structure Kinds (p : Setup) where
  (Key Digest Node Context Spare Aux Parcel Digests Long Slot : Type) [finK : Fintype Key] [finD : Fintype Digest] [finL : Fintype Long]
  [finS : Fintype Slot] [inhK : Inhabited Key] [inhD : Inhabited Digest] [inhL : Inhabited Long]
  (kappa : Parcel → Digest) (item : ℕ → Parcel → Rows p Fq) (spread : ℕ → Long → Rows p Fq)
  (pick : Committee p → Members p → Party p → Digests → Option Digest) (sized : ℕ → Digests → Prop)
  (coeff : Committee p → Members p → Party p → (Fin (p.f + 1) → Ext Fq) ≃ (Fin (p.f + 1) → Ext Fq))
  (cuts : ∀ c M i v, (∀ e, c.f < e.val → v e = 0) ↔ c.cut (coeff c M i v) = coeff c M i v)
  (com next : Context → Committee p) (setting : Context → ℕ → ℕ)
attribute [instance] Kinds.finK Kinds.finD Kinds.finL Kinds.finS Kinds.inhK Kinds.inhD Kinds.inhL
variable {p : Setup} {κ : Kinds p}
abbrev Digests (κ : Kinds p) := κ.Digests
structure Head (κ : Kinds p) where (digests : Digests κ) (sums : Fin (p.f + 1) → Ext Fq)
inductive Job (κ : Kinds p)
  | keygen (c : κ.Context) | sign (c : κ.Context) (name : κ.Digest) (w B : ℕ) | reshare (c : κ.Context) (name : κ.Digest)
def Job.com : Job κ → Committee p | .keygen c | .sign c .. | .reshare c _ => κ.com c
def Job.name : Job κ → Option κ.Digest | .keygen _ => none | .sign _ a .. | .reshare _ a => some a
def Job.setting : Job κ → ℕ
  | .keygen c => κ.setting c 0 | .sign c _ _ B => κ.setting c (2 * B + 1) | .reshare c _ => κ.setting c (2 * (κ.next c).f + 2)
/-- The path of a sharing from its key generation: names, contexts, batches and transcripts. -/
inductive Line (κ : Kinds p)
  | born (name : κ.Digest) (c : κ.Context) (sid V : κ.Digest) (rho : Rho) (t : Vec 6 Fq)
  | moved (name : κ.Digest) (old : Line κ) (c : κ.Context) (sid V : κ.Digest)
def Line.name : Line κ → κ.Digest | .born a .. | .moved a .. => a
def Line.com : Line κ → Committee p | .born _ c .. => κ.com c | .moved _ _ c .. => κ.next c
def Line.key : Line κ → Rho × Vec 6 Fq | .born _ _ _ _ rho t => (rho, t) | .moved _ old .. => old.key
def Line.root : Line κ → Line κ | .moved _ old .. => old.root | a => a
def Line.sid : Line κ → κ.Digest | .born _ _ sid .. | .moved _ _ _ sid _ => sid
def Line.Fit : Line κ → Prop | .born _ c .. => (κ.com c).Fit | .moved _ old c .. => old.Fit ∧ (κ.next c).Fit
/-- The number of a member. -/
def num (c : Committee p) (j : Party p) : ℕ := (c.point j).val
abbrev Hellos (κ : Kinds p) := Party p → Option (κ.Digest × κ.Spare)
/-- What a member states to the others: a transcript, shares on a transcript, or a vote to disclose. -/
inductive Claim (κ : Kinds p) | vouch (V : κ.Digest) | shares (V body : κ.Digest) | vote
/-- What the parties hash. A first transcript comes with its committee and the count of listed members, which are not hashed. -/
inductive Datum (κ : Kinds p)
  | list (job : Job κ) (M : Hellos κ) (objections : Finset (Party p × Party p)) (key : Option (Rho × Vec 6 Fq)) | parcel (w : κ.Parcel)
  | dealt (sid : κ.Digest) (i : ℕ) (d : Digests κ)
  | first (sid : κ.Digest) (c : Committee p) (m : ℕ) (D : Finset (Party p)) (h : Party p → Option (Head κ)) (aux : κ.Aux)
  | next (V : κ.Digest) (e : Event p) | group (V : κ.Digest) (G : Finset ℕ) | body (v : List Fq)
  | name (sid V : κ.Digest) (rho : Rho) (t : Vec 6 Fq)
/-- How a datum is hashed, and the place of the pad of value `v` among `n` values and `m` dealers. Parties take `good` jobs alone. -/
structure Format (κ : Kinds p) where
  (code : Datum κ → Prog κ.Node (fun _ => κ.Digest) κ.Digest) (slot : (n m v : ℕ) → κ.Slot) (aux : Option (Rho × Vec 6 Fq) → κ.Aux)
  (good : Job κ → Prop)
def listed (M : Hellos κ) : Members p := fun i => (M i).map fun _ => 0
def count (M : Hellos κ) : ℕ := #{i | (M i).isSome}
def Head.sigma (k : Head κ) (c : Committee p) (M : Hellos κ) (i : Party p) : Fin (p.f + 1) → Ext Fq := κ.coeff c (listed M) i k.sums
/-- The kind of a job, as far as programs read it. -/
def Job.kind (rho : Rho) (t : Vec 6 Fq) (x : Job κ) : Reshare.Kind p :=
  let a : Reshare.Name p := .born x.com 0 (fun _ => none) [] rho t
  match x with | .keygen c => .keygen (κ.com c) | .sign _ _ w B => .sign a w B | .reshare c _ => .reshare a (κ.next c)
def rows (job : Job κ) (M : Hellos κ) : ℕ := min p.rows (p.used (some job.setting) (count M))

/-- The oracles. `pad` with no key serves an honest pair. -/
inductive In (κ : Kinds p)
  | hash (x : κ.Node) | kappa (k : κ.Key) (sid : κ.Digest) (i l : ℕ) | challenge (d : κ.Digest)
  | stream (k : κ.Key) (sid : κ.Digest) (i l : ℕ) | pad (k : Option κ.Key) (sid group : κ.Digest) (u : κ.Slot) (i l : ℕ)
abbrev In.Out : In κ → Type
  | .hash _ | .kappa .. => κ.Digest | .challenge _ => Ext Fq | .stream .. => κ.Long | .pad .. => Fq
def In.law : (x : In κ) → PMF x.Out
  | .hash _ | .kappa .. => unif κ.Digest | .challenge _ => unif (Ext Fq) | .stream .. => unif κ.Long | .pad .. => unif Fq
/-- A test brings the parcel and key of each corrupt dealer, and the pad key for each corrupt partner.
In `parts`, `groups` stands for a list of one entry for each value of the round, which the adversary writes out: `none` asks for nothing and gets 0,
places past the round are not read, and the move may be repeated. It is refused unless `F.slot` gives the values distinct places. This test reads public counts
alone, so it can be decided once for each length and number of dealers. -/
inductive Move (κ : Kinds p)
  | start (i : Party p) (job : Job κ) (ek : κ.Spare)
  | deal (n : ℕ) (M : Hellos κ) (objections : Finset (Party p × Party p)) (d : Digests κ)
  | test (n : ℕ) (D : Finset (Party p)) (h : Party p → Option (Head κ)) (w : Party p → Option (κ.Parcel × κ.Key)) (pads : Party p → κ.Key)
  | parts (n : ℕ) (groups : ℕ → Option (Finset (Party p))) | sums (n : ℕ) (o : List Fq) | coin (n : ℕ)
  | vouch (n : ℕ) | pass (n : ℕ) | release (n : ℕ) | take (n : ℕ) (P : List (Poly p)) | message (n : ℕ) (m : Bytes)
  | vote (n : ℕ) | disclose (n : ℕ)
  | receive (j : Party p) (job : Job κ) (sid V : κ.Digest) (J : Finset (Party p)) (v : Party p → List Fq)
/-- The dealers, the digest of the first transcript, the later events and the digest of the whole transcript. -/
structure Seen (κ : Kinds p) where (D : Finset (Party p)) (head : κ.Digest) (rest : View p) (V : κ.Digest)
/-- The public part of a process. -/
structure Face (κ : Kinds p) where
  (party : Party p) (job : Job κ) (line : Option (Line κ)) (hello : κ.Digest × κ.Spare) (batch : Option (κ.Digest × Hellos κ)) (own : Option (Head κ))
  (seen : Option (Seen κ)) (halted : Bool) (said : List (Claim κ × View p))
structure Proc (κ : Kinds p) extends Face κ where (points : Party p → Rows p Fq) (pads : Party p → κ.Key)
structure Share (κ : Kinds p) where (party : Party p) (line : Line κ) (s1 : Vec 5 Fq)
/-- An opening after a lock at its first release, with the count of attempts that begin there. -/
structure Mark (κ : Kinds p) where (job : Job κ) (line : Option (Line κ)) (sid V : κ.Digest) (count : ℕ)
/-- What honest code has hashed, with the digests and challenges that it got. No step reads this list. -/
inductive Entry (κ : Kinds p) | datum (a : Datum κ) (d : κ.Digest) | read (x : In κ) (y : x.Out)
structure State (κ : Kinds p) where
  (procs : List (Proc κ)) (disk : List (Share κ)) (first : List (Mark κ)) (disclosed : List (ℕ × κ.Digest))
  (gifts : List ((Party p × κ.Digest × κ.Digest) × List Fq)) (log : List (Entry κ))
/-- A move gives values, the face of the process after it, the kind of step that comes next and whether it has locked. -/
abbrev Reply (κ : Kinds p) := List Fq × Option (Face κ × ℕ × Bool)
abbrev Adversary (κ : Kinds p) := Prog (In κ ⊕ Move κ) (Two In.Out fun _ => Reply κ) (κ.Digest × Bytes × Sig)
/-- The polynomials and the nonce of each process. -/
abbrev Draws (κ : Kinds p) := Coins p × (Fin p.procs → κ.Digest)
def State.stored (s : State κ) (i : Party p) (name : κ.Digest) : Option (Share κ) := s.disk.find? fun x => x.party = i ∧ x.line.name = name
/-- The first process of `i` in the batch. -/
def State.member (s : State κ) (sid : κ.Digest) (i : Party p) : Option (Proc κ × ℕ) :=
  s.procs.zipIdx.find? fun y => y.1.party = i ∧ y.1.batch.map (·.1) = some sid
/-- The claim counts from `i`: it is listed, and corrupt or it made the claim. -/
def State.valid (s : State κ) (sid : κ.Digest) (M : Hellos κ) (y : Claim κ) (i : Party p) : Prop :=
  (M i).isSome ∧ (i ∈ p.C ∨ ∃ x ∈ s.member sid i, y ∈ x.1.said.map (·.1))

variable (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The public key that a task names, and the share of a process. -/
def Face.named (x : Face κ) : Option (Rho × Vec 6 Fq) := x.line.map (·.key)
def State.share (s : State κ) (x : Proc κ) : Vec 5 Fq := ((x.job.name.bind (s.stored x.party)).map (·.s1)).getD 0
/-- Where process `x` stands after the events `rest` under the dealers `D`. -/
def node (s : State κ) (x : Proc κ) (D : Finset (Party p)) (rest : View p) : Plan Fq × Bool :=
  (program Γ H E (x.batch.elim 0 (rows x.job ·.2) * (#D - x.job.com.f)) (s.share x) (tape x.job.com D x.points)
    (x.job.kind (x.named.getD 0).1 (x.named.getD 0).2)).run rest
def place (s : State κ) (x : Proc κ) : Plan Fq × Bool := x.seen.elim (.stop, false) fun V => node Γ H E s x V.D V.rest
def kind : Plan Fq → ℕ
  | .sum .. => 0 | .coin _ => 1 | .echo _ => 2 | .show .. => 3 | .tell .. => 4 | .lock _ => 5 | .ask _ => 6 | .store .. => 7 | .stop => 8

section Host
variable {Q σ : Type} {R : Q → Type}
/-- Honest code calls the layer below, hashes data and reads oracles. -/
abbrev Act (κ : Kinds p) (Q : Type) (R : Q → Type) := Prog (Q ⊕ Datum κ ⊕ In κ) (Two R (Two (fun _ => κ.Digest) In.Out))
def look (x : In κ) : Act κ Q R x.Out := call (R := Two R (Two (fun _ => κ.Digest) In.Out)) (.inr (.inr x))
def hash (a : Datum κ) : Act κ Q R κ.Digest := call (R := Two R (Two (fun _ => κ.Digest) In.Out)) (.inr (.inl a))
/-- What a process releases, given whether it has locked. -/
abbrev Hook (κ : Kinds p) (Q : Type) (R : Q → Type) (σ : Type) :=
  Bool → State κ → Proc κ → κ.Digest → Seen κ → Note → List Fq → σ → Prog Q R (List Fq × σ)
/-- The member with the lower number adds the pad of a pair. -/
def part (x : Proc κ) (sid V : κ.Digest) (G : Finset (Party p)) (u : κ.Slot) (a : Fq) : Act κ Q R Fq := do
  let c := x.job.com; let j := num c x.party
  let d ← hash (.group V (G.image (num c)))
  (G.erase x.party).toList.foldlM (fun a i => (fun (y : Fq) => if j < num c i then a + y else a - y) <$>
    look (.pad (if i ∈ p.C then some (x.pads i) else none) sid d u (min (num c i) j) (max (num c i) j))) (c.weight G x.party * a)
/-- The points of dealer `i` for `x`, if they pass. -/
def points (ω : Coins p) (s : State κ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (i : Party p) (k : Head κ)
    (w : Option (κ.Parcel × κ.Key)) : Act κ Q R (Option (Rows p Fq)) :=
  let com := x.job.com
  if i ∈ p.C then w.elim (pure none) fun w => do
    let d ← hash (.parcel w.1); let c : κ.Digest ← look (.kappa w.2 sid (num com i) (num com x.party))
    let v : Rows p Fq := κ.spread (rows x.job M) (← look (.stream w.2 sid (num com i) (num com x.party))) + κ.item (rows x.job M) w.1
    let γ : Ext Fq ← look (.challenge (← hash (.dealt sid (num com i) k.digests)))
    pure (if κ.pick com (listed M) x.party k.digests = some d ∧ c = κ.kappa w.1 ∧ κ.sized (count M) k.digests ∧ (∀ e, com.f < e.val → k.sums e = 0) ∧
      ∑ e, com.point x.party ^ e.val • k.sigma com M i e = total γ v then some v else none)
  else pure (((s.member sid i).filter (·.1.own = some k)).map fun y t => com.at (trim (rows x.job M) (dealt ω com y.2) t) x.party)

/-- One step of process `n`, which has joined the batch `sid` with the list `M`. -/
def step (hook : Hook κ Q R σ) (ω : Coins p) (n : ℕ) (x : Proc κ) (sid : κ.Digest) (M : Hellos κ) (mv : Move κ)
    (s : State κ) (z : σ) : Act κ Q R (List Fq × State κ × σ) :=
  let j := x.party; let com := x.job.com
  let (c, locked) := place Γ H E s x
  let put (y : Proc κ) : State κ := { s with procs := s.procs.set n y }
  let said (y : Claim κ) : Prop := y ∈ x.said.map (·.1)
  let say (y : Proc κ) (a : Claim κ) : Proc κ := { y with said := (a, x.seen.elim [] (·.rest)) :: y.said }
  match mv with
  | .vote _ => pure ([], if locked then s else put (say { x with halted := true } .vote), z)
  | .disclose _ => pure <| if said .vote ∧ com.T ≤ #{i | s.valid sid M .vote i} then
      ((List.ofFn (ω.of n)).flatMap List.ofFn, { s with disclosed := (num com j, sid) :: s.disclosed }, z) else ([], s, z)
  | .test _ D h w pads => if x.halted ∨ x.seen.isSome then pure ([], s, z) else do
      let v ← each p.N fun i => ((h i).filter fun k => (M i).isSome ∧ κ.sized (count M) k.digests ∧ ∀ e, com.f < e.val → k.sums e = 0).elim
        (pure none) fun k => points ω s x sid M i k (w i)
      if j ∈ D ∧ com.T ≤ #D ∧ ∀ i, if i ∈ D then (M i).isSome ∧ (v i).isSome else h i = none then
        (fun V => ([], put { x with points := fun i => (v i).getD 0, pads, seen := some ⟨D, V, [], V⟩ }, z)) <$> 
          hash (.first sid com (count M) D h (F.aux x.named))
      else pure ([], put { x with halted := true }, z)
  | mv => match x.halted, x.seen with
    | false, some V =>
      let next (y : Proc κ) (e : Event p) : Act κ Q R (Proc κ) :=
        (fun d => { y with seen := some { V with rest := V.rest ++ [e], V := d } }) <$> hash (.next V.V e)
      let go (e : Event p) : Act κ Q R (List Fq × State κ × σ) := (fun y => ([], put y, z)) <$> next x e
      let mark (k : ℕ) (t : State κ) : State κ :=
        if ∃ y ∈ s.first, y.job = x.job ∧ y.sid = sid ∧ y.V = V.V then t else { t with first := ⟨x.job, x.line, sid, V.V, k⟩ :: s.first }
      let give (v : List Fq) (note : Note) (told : Bool) : Act κ Q R (List Fq × State κ × σ) := do
        let (v, z) ← (hook locked s x sid V note v z).via fun a => call (R := Two R (Two (fun _ => κ.Digest) In.Out)) (.inl a)
        let y := say x (.shares V.V (← hash (.body v)))
        let s' := put (← if told then next y .told else pure y)
        pure (v, if locked then mark note.length s' else s', z)
      match mv, c with
      | .parts _ g, .sum v _ => if (∀ i < v.length, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * com.f + 1) ∧ Set.InjOn (F.slot v.length #V.D) (Set.Iio v.length) then
          (·, s, z) <$> (List.range v.length).mapM fun i =>
            match g i with | some G => if j ∈ G then part x sid V.V G (F.slot v.length #V.D i) (v.getD i 0) else pure 0 | none => pure 0
        else pure ([], s, z)
      | .sums _ o, .sum v _ => if o.length = v.length then go (.sums o) else pure ([], s, z)
      | .coin _, .coin _ => do go (.coin (← look (.challenge V.V)))
      | .vouch _, .echo _ => pure ([], put (say x (.vouch V.V)), z)
      | .pass _, .echo _ => if said (.vouch V.V) ∧ com.T ≤ #{i | s.valid sid M (.vouch V.V) i} then go .echoed else pure ([], s, z)
      | .message _ m, .ask _ => go (.message m)
      | .release _, .show v note _ => give v note false
      | .release _, .tell v _ => match x.job with
        | .reshare c _ => do
          let y ← next (say x (.shares V.V (← hash (.body [])))) .told
          pure ((p.C ∩ (κ.next c).members).toList.flatMap (slice v), mark 0 { put y with gifts := s.gifts ++ [((j, sid, V.V), v)] }, z)
        | _ => give v [] true
      | .take _ P, .show v _ k => do
        let d ← each p.N fun i => hash (.body (P.map (com.at · i)))
        let fits (i : Party p) := s.valid sid M (.shares V.V (d i)) i
        let o := P.map (· 0)
        if ¬ (P.length = v.length ∧ (∀ c ∈ P, com.cut c = c) ∧ fits j ∧ 2 * com.f + 1 ≤ #{i | fits i}) then return ([], s, z)
        let y ← next x (.shown o)
        let (.store rho t s1, .keygen c) := (k o, x.job) | pure ([], put y, z)
        let name ← hash (.name sid (y.seen.elim V.V (·.V)) rho t)
        pure ([], { put y with disk := s.disk ++ [⟨j, .born name c sid (y.seen.elim V.V (·.V)) rho t, s1⟩] }, z)
      | _, _ => pure ([], s, z)
    | _, _ => pure ([], s, z)
def Move.proc (s : State κ) : Move κ → ℕ
  | .start .. | .receive .. => s.procs.length
  | .deal n .. | .test n .. | .parts n _ | .sums n _ | .coin n | .vouch n | .pass n | .release n | .take n _ | .message n _
  | .vote n | .disclose n => n
/-- The vector that the honest giver `i` has sent in the batch at the transcript `V`. -/
def State.gift (s : State κ) (i : Party p) (sid V : κ.Digest) : Option (List Fq) := (s.gifts.find? (·.1 = (i, sid, V))).map (·.2)
/-- The public checks of a newcomer, with the context of the resharing and the path of the old sharing, which an honest giver holds. -/
def State.welcome (s : State κ) (j : Party p) (job : Job κ) (sid V : κ.Digest) (J : Finset (Party p)) : Option (κ.Context × Line κ) :=
  match job with
  | .reshare c _ => if j ∉ p.C ∧ j ∈ (κ.next c).members ∧ job.com.Fit ∧ J ⊆ job.com.members ∧ ∀ i ∈ J, i ∈ p.C ∨ (s.gift i sid V).isSome then
      ((s.procs.find? fun x => x.party ∈ J ∧ x.job = job ∧ x.batch.map (·.1) = some sid).bind (·.line)).map (c, ·) else none
  | _ => none
/-- A newcomer stores its share under the new name. -/
def settle (s : State κ) (j : Party p) (c : κ.Context) (old : Line κ) (sid V : κ.Digest) (v : Vec 5 Fq) : Act κ Q R (State κ) :=
  (fun a => { s with disk := s.disk ++ [⟨j, .moved a old c sid V, v⟩] }) <$> hash (.name sid V old.key.1 old.key.2)
/-- A listed honest party is named by the hello of one of its processes, and an objection has a corrupt end. -/
def drive (hook : Hook κ Q R σ) (ω : Draws κ) (mv : Move κ) (s : State κ) (z : σ) : Act κ Q R (List Fq × State κ × σ) :=
  match mv, s.procs[mv.proc s]? with
  | .start i job ek, _ =>
    let line := (job.name.bind (s.stored i)).map (·.line)
    let fresh : Prop := match job with | .reshare c _ => (κ.next c).Ok | _ => True
    pure ([], if i ∉ p.C ∧ s.procs.length < p.procs ∧ F.good job ∧ job.com.Ok ∧ 1 ≤ job.com.f ∧ fresh ∧ i ∈ job.com.members ∧
        (job.name.isSome → ∃ a ∈ line, a.com = job.com) then
      { s with procs := s.procs ++ [⟨⟨i, job, line, (if h : s.procs.length < p.procs then ω.2 ⟨_, h⟩ else default, ek), none, none, none, false, []⟩, 0, default⟩] } else s, z)
  | .receive j job sid V J v, _ => do
    let some (c, old) := s.welcome j job sid V J | pure ([], s, z)
    let some a := pick job.com J fun i => if i ∈ p.C then v i else slice ((s.gift i sid V).getD []) j | pure ([], s, z)
    (fun t => ([1], t, z)) <$> settle s j c old sid V a
  | .deal n M obj d, some x =>
    let com := x.job.com
    if x.batch = none ∧ M x.party = some x.hello ∧ (∀ i, (M i).isSome → i ∈ com.members) ∧ com.T ≤ count M ∧ count M ≤ com.T + com.f ∧
        (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs, y.party = i ∧ y.job = x.job ∧ y.hello = m) ∧
        (∀ a ∈ obj, (M a.1).isSome ∧ (M a.2).isSome ∧ (a.1 ∈ p.C ∨ a.2 ∈ p.C)) ∧ κ.sized (count M) d then do
      let sid ← hash (.list x.job M obj x.named)
      let k : Head κ := ⟨d, (κ.coeff com (listed M) x.party).symm
        (header (rows x.job M) (dealt ω.1 com n) (← look (.challenge (← hash (.dealt sid (num com x.party) d))))).sigma⟩
      pure ((p.C ∩ com.members).toList.flatMap fun i => List.ofFn fun t => com.at (trim (rows x.job M) (dealt ω.1 com n) t) i,
        { s with procs := s.procs.set n { x with batch := some (sid, M), own := some k } }, z)
    else pure ([], s, z)
  | mv, some x => x.batch.elim (pure ([], s, z)) fun b => step F Γ H E hook ω.1 (mv.proc s) x b.1 b.2 mv s z
  | _, none => pure ([], s, z)
def below (x : In κ) : Prog (Q ⊕ In κ) (Two R In.Out) x.Out := call (R := Two R In.Out) (.inr x)
/-- Data are hashed by the format, and each read but a pad is listed. -/
def resolve : (x : Q ⊕ Datum κ ⊕ In κ) → List (Entry κ) →
    Prog (Q ⊕ In κ) (Two R In.Out) (Two R (Two (fun _ => κ.Digest) In.Out) x × List (Entry κ))
  | .inl a, l => (·, l) <$> call (R := Two R In.Out) (.inl a)
  | .inr (.inl a), l => (fun d => (d, .datum a d :: l)) <$> (F.code a).via fun x => below (.hash x)
  | .inr (.inr x), l => (fun y => (y, if x matches .pad .. then l else .read x y :: l)) <$> below x
/-- The adversary reads the pad of an honest pair once an end has disclosed. -/
def answer (hook : Hook κ Q R σ) (ω : Draws κ) : (x : In κ ⊕ Move κ) → State κ × σ →
    Prog (Q ⊕ In κ) (Two R In.Out) (Two In.Out (fun _ => Reply κ) x × State κ × σ)
  | .inl (.pad none sid d u i l), s =>
    if (i, sid) ∈ s.1.disclosed ∨ (l, sid) ∈ s.1.disclosed then (·, s) <$> below (.pad none sid d u i l) else pure ((0 : Fq), s)
  | .inl x, s => (·, s) <$> below x
  | .inr mv, s => (fun (y, l) => ((y.1, (y.2.1.procs[mv.proc s.1]?).map fun x =>
      (x.toFace, kind (place Γ H E y.2.1 x).1, (place Γ H E y.2.1 x).2)), { y.2.1 with log := l }, y.2.2)) <$>
    (drive F Γ H E hook ω mv s.1 s.2).serve (resolve F) s.1.log
def play (hook : Hook κ Q R σ) (z : σ) (𝒜 : Adversary κ) : Prog Q R (Draws κ × (κ.Digest × Bytes × Sig) × State κ × σ) := do
  let ω ← sample (unif (Draws κ))
  (ω, ·) <$> aside In.law (𝒜.serve (answer F Γ H E hook ω) (⟨[], [], [], [], [], []⟩, z))
end Host

/-! ## The game and the reduction -/
def State.born (s : State κ) : List κ.Digest :=
  (s.first.reverse.filterMap fun x => match x.job with | .keygen _ => some x.sid | _ => none).eraseDups
/-- No honest holder has sent shares from a fit committee in the tree to an unfit one. -/
def State.Protects (s : State κ) (root : Line κ) : Prop :=
  ∀ x ∈ s.first, ∀ c a, x.job = .reshare c a → ∀ old ∈ x.line, old.root = root → old.Fit → (κ.next c).Fit
def State.Excused (s : State κ) (root : Line κ) (m : Bytes) : Prop := ∃ c a w B sid V, ∃ line : Line κ, line.root = root ∧ line.Fit ∧
  line.com.Ok ∧ line.com.T ≤ #(p.C ∩ line.com.members) + #{j | ∃ x ∈ s.procs, x.party = j ∧ x.job = .sign c a w B ∧ x.line = some line ∧
    x.batch.map (·.1) = some sid ∧ ∃ rest, (Claim.vouch V, rest ++ [.message m]) ∈ x.said}
/-- In some resharing by a committee within its bound, the slices for one party in the vectors that honest members have sent at one
transcript lie on no polynomials of that committee's degree. -/
def State.Disagree (s : State κ) : Prop := ∃ x ∈ s.procs, ∃ c a sid V, ∃ j : Party p, x.job = .reshare c a ∧ x.job.com.Fit ∧
  x.batch.map (·.1) = some sid ∧ ¬ ∃ P : Fin (5 * 256) → Poly p, ∀ k, x.job.com.cut (P k) = P k ∧
    ∀ i, ∀ v ∈ s.gift i sid V, x.job.com.at (P k) i = (slice v j).getD k 0
/-- In a run whose nonces differ, the adversary wins by the rule of `Gyre.Reshare.game`, or when honest givers disagree. -/
def game (NG N : ℕ) (𝒜 : Adversary κ) : Prog Empty (fun _ => Unit) Prop := do
  let (ω, (name, m, σ), s, _) ← play F Γ H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
  let some k := s.disk.find? (·.line.name = name) | pure (Function.Injective ω.2 ∧ s.Disagree)
  pure (Function.Injective ω.2 ∧
    (((← accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 (.of (k.line.key.1, E k.line.key.1) k.line.key.2) m σ) ∧
      k.line.Fit ∧ s.Protects k.line.root ∧ ¬ s.Excused k.line.root m ∧ s.born.length ≤ NG ∧ (s.first.map (·.count)).sum ≤ N) ∨ s.Disagree))
section Reduction
variable {Q : Type} {R : Q → Type}
def sharesAt (s : State κ) (V : Seen κ) (x : Proc κ) : List Fq :=
  match (node Γ H E s x V.D V.rest).1 with | .show v .. => v | .tell v _ => v | _ => []
/-- `Gyre.Reshare.moved`, on the members that accepted the same dealings. -/
def moved (s : State κ) (x : Proc κ) (sid : κ.Digest) (V : Seen κ) (o : List Fq) : List Fq :=
  let G : Finset (Party p) := {a | ∃ y ∈ s.member sid a, y.1.seen.map (·.head) = some V.head}
  (sharesAt Γ H E s V x).mapIdx fun i a => a + (∏ c ∈ x.job.com.padded, (1 - x.job.com.point x.party * (x.job.com.point c)⁻¹)) *
    (o.getD i 0 - ∑ b ∈ G, x.job.com.weight G b * ((s.member sid b).elim [] fun y => sharesAt Γ H E s V y.1).getD i 0)
abbrev Script (κ : Kinds p) := List (κ.Digest × View p × List Fq)
def script (head : κ.Digest) (os : List (List (List Fq))) : Script κ → ℕ → View p → Script κ
  | z, 0, V => (os.find? (Γ.joint < ·.length)).elim z fun o => (head, V, o.getD Γ.joint []) :: z
  | z, k + 1, V => let o := os.flatMap (·.getD (Γ.joint - (k + 1)) [])
    script head os ((head, V, o) :: z) k (V ++ [.shown o])
/-- `Gyre.Reshare.planted` for key generation number `g`. -/
def planted (g N : ℕ) (rho : Rho) (t : Vec 6 Fq) (attempt : List Fq × Bytes → Prog Q R (List (List Fq))) :
    Hook κ Q R (Script κ × ℕ) := fun locked s x sid V note v z =>
  if ¬ locked then pure (v, z) else match x.job with
  | .keygen _ => pure (if (s.born ++ [sid])[g]? ≠ some sid ∨ sid ∈ s.born.take g then v else moved Γ H E s x sid V <|
      if V.rest.getLast? = some .echoed then List.ofFn fun k : Fin 16 => ((nth rho (2 * k)).val + 256 * (nth rho (2 * k + 1)).val : ℕ)
      else List.ofFn t, z)
  | .reshare .. => pure (v, z)
  | .sign .. => if s.born[g]? ≠ x.line.map (·.root.sid) ∨ ¬ ∃ a ∈ x.line, a.Fit then pure (v, z) else do
      let z ← if note = [] ∨ (∃ o, (V.head, V.rest, o) ∈ z.1) ∨ N < z.2 + note.length then pure z
        else (fun os => (script Γ V.head os z.1 Γ.joint V.rest, z.2 + note.length)) <$> note.mapM attempt
      pure (moved Γ H E s x sid V ((z.1.find? fun y => y.1 = V.head ∧ y.2.1 = V.rest).elim [] (·.2.2)), z)
end Reduction
/-- The forger of the online game. -/
def toOnline (g N : ℕ) (𝒜 : Adversary κ) : Online.Forger (.plain H E) := fun pk =>
  (·.2.1.2) <$> play F gyre H E (planted gyre H E g N pk.1.1 pk.2 fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Online.Shown) (Sum.inr (d, x.2))) ([], 0) 𝒜
end Gyre.Records.Late
