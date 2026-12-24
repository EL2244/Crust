import Seed.Statement.Values
import Seed.Statement.Kem
import Seed.Statement.Dealing
/-! # A member of the seed's session, as a machine

One function for each of the steps 1 to 10 of the session. A step takes the member's state and the posts of the last
round, one for each sender at most, and gives the next state and post, or none if the member aborts. The caller has
dropped each post with another context or a false signature. Digests, the KEM, the hash tables, the decoders and the
layout of columns are parameters. The state keeps each value that a step has fixed, also after the code erases it. -/
noncomputable section
namespace Seed.Session
open Classical Finset
variable {F S U V P : Type} [Field F]

/-- The value at x of the polynomial of degree at most f with coefficients c. -/
def at' {M : Type} [AddCommGroup M] [Module F M] (f : ℕ) (c : ℕ → M) (x : F) : M := ∑ k ∈ range (f + 1), x ^ k • c k
/-- A decoder accepts, place by place, only a polynomial of degree at most f on which 2f + 1 senders lie. -/
def Sound {I : Type} (f : ℕ) (dec : (F → Option (I → F)) → Option (F → I → F)) : Prop :=
  ∀ posts W, dec posts = some W → ∀ i, (∃ c, ∀ x, W x i = at' f c x) ∧
    ∃ J : Finset F, #J = 2 * f + 1 ∧ ∀ h ∈ J, ∃ y ∈ posts h, y i = W h i

/-- The types of the session: weights, columns, the KEM's, signature keys, shared keys, and digests by kind. -/
structure Types where
  (G Col Sd Cn EK DK Ct Vk Key K Run PartD Id Counted FileId Echoed SliceD Root : Type)
  k : ℕ

variable (p : Setup F S U V P) (τ : Types)
abbrev Blind := Fin τ.k → F
abbrev Point := p.Row × Blind (F := F) τ
/-- The join list: each member's keys for the session. -/
abbrev Joins := F → Option (τ.EK × τ.Vk)
/-- A ciphertext and, for a member that is not streamed, its point less its stream. -/
abbrev Part := τ.Ct × Option (Point p τ)
/-- The digests of the parts, and the response by its values at 0 and at the streamed members. -/
abbrev Dealing := (F → τ.PartD) × (F → Blind (F := F) τ)
abbrev Pairs := (v : V) → p.Pair v
abbrev File := F → Option (τ.Ct × Pairs p)
abbrev Entries := (v : V) → F → p.Pair v
abbrev Shown := V × F × Fin p.w → F
abbrev Slice := τ.Col → F

/-- The table: the head, the listed files' ciphertexts and an entry for each address. -/
structure Table (Run Ct : Type) where
  s : S
  run : Run
  (dealers listed : Finset F)
  coin : p.Coin
  capsule : F → F → Option Ct
  entry : (v : V) → F → F → p.Pair v

inductive Body
  | join (ek : τ.EK) (vk : τ.Vk) | deal (d : Dealing (F := F) τ) | state (x : F → Option (Bool × τ.Id))
  | answer (x : F → Option (τ.Cn × Option (Point p τ))) | file (x : File p τ) | echo | coin (x : Option p.Coin)
  | spread (x : Option ((F → τ.SliceD) × Shown p)) | gather (x : Option (Slice (F := F) τ)) | «show» (x : τ.Root)
inductive Ctx | sid (s : S) | run (r : τ.Run) | counted (c : τ.Counted) | echoed (e : τ.Echoed)
inductive Step | join | deal | state | answer | file | echo | coin | spread | gather | «show»
/-- A post as one reader gets it: the signed body, and the part or slice for this reader if one came. -/
abbrev Inbox := F → Option (Body p τ × Option (Part p τ) × Option (Slice (F := F) τ))
/-- A member's post: its context, its body, and its parts or slices for all readers. -/
abbrev Post := Ctx (S := S) τ × Body p τ × (F → Option (Part p τ)) × (F → Option (Slice (F := F) τ))

/-- What all parties share: digests, the KEM, the check's matrices, orders, decoders and the layout of columns. -/
structure Plan where
  run : S → Joins (F := F) τ → τ.Run
  part : Option (Part p τ) → τ.PartD
  id : τ.Run → F → Dealing (F := F) τ → τ.Id
  counted : τ.Run → (F → Option τ.Id) → τ.Counted
  fileId : τ.Counted → F → File p τ → τ.FileId
  echoed : τ.Counted → (F → Option τ.FileId) → τ.Echoed
  slice : Option (Slice (F := F) τ) → τ.SliceD
  root : Table p τ.Run τ.Ct → τ.Root
  kem : Kem τ.Sd τ.Cn τ.EK τ.DK τ.Ct τ.Key
  longKey : P → τ.EK
  check : τ.G → p.Row →ₗ[F] Blind (F := F) τ
  streamed : S → Finset F → F → Finset F
  low : ℕ → Finset F → Finset F
  decCoin : S → (F → Option p.Coin) → Option (F → p.Coin)
  decShown : S → Finset F → (F → Option (Shown p)) → Option (F → Shown p)
  decCol : S → Finset F → (F → Option (Slice (F := F) τ)) → Option (F → Slice (F := F) τ)
  flat : (s : S) → Finset F → Entries p →ₗ[F] (Fin (p.f s + 1) → Slice (F := F) τ)
  unflat : (s : S) → Finset F → (Fin (p.f s + 1) → Slice (F := F) τ) → Entries p

/-- What one process reads: its place, secrets and coins, and the tables of H. Coins are drawn under the run's name. -/
structure Env where
  s : S
  me : F
  own : τ.Key
  seed : τ.Sd
  vk : τ.Vk
  dealCoins : τ.Run → F → τ.Cn
  fileCoins : τ.Run → F → τ.Cn
  part : τ.Run → p.Coin
  blind : τ.Run → Blind (F := F) τ
  key : τ.Run → V → F → F → τ.Key → τ.K
  pad : τ.Run → (v : V) → F → F → τ.K → p.Pair v
  stream : τ.Run → F → F → τ.Key → Point p τ
  weigh : τ.Run → F → (F → τ.PartD) → τ.G

/-- held has each dealer's post with the member's point, if it passed. tally has the count of goods and the
complainers. counted has the posts that count, files the listed files, and passed says that T echoes came. -/
structure Member where
  last : Option Step := none
  joins : Joins (F := F) τ := fun _ => none
  held : F → Option (Dealing (F := F) τ × Option p.Row) := fun _ => none
  tally : F → ℕ × Finset F := fun _ => (0, ∅)
  counted : F → Option (Dealing (F := F) τ) := fun _ => none
  files : F → Option (File p τ) := fun _ => none
  passed : Bool := false
  coin : Option p.Coin := none
  shown : F → Shown p := 0
  table : Option (Table p τ.Run τ.Ct) := none

variable {p τ} (q : Plan p τ) (e : Env p τ) (m : Member p τ)
/-- The check value of a pad and its mask under the coin g. -/
def tag (g : p.Coin) {v : V} (y : p.Pair v) : p.Tag := y.2 + p.mac v g y.1
/-- The parties of the committee at which x has a value. -/
def dom {α : Type} (s : S) (x : F → Option α) : Finset F := {j ∈ p.committee s | (x j).isSome}
def runOf : τ.Run := q.run e.s m.joins
def members : Finset F := dom (p := p) e.s m.joins
def dealers : Finset F := dom (p := p) e.s m.counted
def missing : Finset F := p.committee e.s \ dealers e m
def nodes (i : F) : Finset F := insert 0 (q.streamed e.s (members e m) i)
/-- The pads and masks of all rows at the address (j, h) under a secret. -/
def pairs (j h : F) (κ : τ.Key) : Pairs p := fun v => e.pad (runOf q e m) v j h (e.key (runOf q e m) v j h κ)

/-! ## Dealing -/
def capsule (j : F) : Option (τ.Ct × τ.Key) := (m.joins j).map fun x => q.kem.encaps x.1 (e.dealCoins (runOf q e m) j)
def streamTo (j : F) : Point p τ := ((capsule q e m j).map fun c => e.stream (runOf q e m) e.me j c.2).getD 0
/-- The point at x of the dealer's polynomials: its values at 0, and the streams at the streamed members. -/
def sharing (x : F) : Point p τ := through (nodes q e m e.me) (fun j => if j = 0 then
  ((pairs q e m e.me 0 e.own, e.part (runOf q e m)), e.blind (runOf q e m)) else streamTo q e m j) x
def parts (j : F) : Option (Part p τ) := if j ∈ (members e m).erase e.me then (capsule q e m j).map fun c =>
  (c.1, if j ∈ nodes q e m e.me then none else some (sharing q e m j - streamTo q e m j)) else none
def dealing : Dealing (F := F) τ :=
  let g := e.weigh (runOf q e m) e.me fun j => q.part (parts q e m j)
  (fun j => q.part (parts q e m j),
    fun x => if x ∈ nodes q e m e.me then (sharing q e m x).2 + q.check g (sharing q e m x).1 else 0)
/-- Check: member j's point under dealer i's post d, from a shared key and the rest of the part, if it passes. -/
def checked (i j : F) (d : Dealing (F := F) τ) (κ : τ.Key) (rest : Option (Point p τ)) : Option p.Row :=
  let y := e.stream (runOf q e m) i j κ + rest.getD 0
  if (rest = none ↔ j ∈ nodes q e m i) ∧
    through (nodes q e m i) d.2 j = y.2 + q.check (e.weigh (runOf q e m) i d.1) y.1 then some y.1 else none
/-- A dealer's post with the member's point, and the member's verdict: good, a complaint, or nothing. -/
def receive (x : Inbox p τ) (i : F) : Option ((Dealing (F := F) τ × Option p.Row) × Option Bool) :=
  match x i with
  | some (.deal d, part, _) =>
    if i ∉ members e m then none else if i = e.me then some ((d, some (sharing q e m e.me).1), some true) else
    match part.filter fun y => q.part (some y) = d.1 e.me with
    | some y => let r := checked q e m i e.me d (q.kem.decaps (q.kem.keygen e.seed).2 y.1) y.2
      some ((d, r), some r.isSome)
    | none => some ((d, none), none)
  | _ => none
/-- The members whose statement says b on dealer i's post d. -/
def said (x : Inbox p τ) (i : F) (d : Dealing (F := F) τ) (b : Bool) : Finset F :=
  {j ∈ members e m | ∃ y a c, x j = some (.state y, a, c) ∧ y i = some (b, q.id (runOf q e m) i d)}
/-- Dealer i's answer to j's complaint passes. -/
def reopens (x : Inbox p τ) (i j : F) (d : Dealing (F := F) τ) : Prop := ∃ y a c r k, x i = some (.answer y, a, c) ∧
  y j = some r ∧ m.joins j = some k ∧ q.part (some ((q.kem.encaps k.1 r.1).1, r.2)) = d.1 j ∧
  (checked q e m i j d (q.kem.encaps k.1 r.1).2 r.2).isSome

/-! ## What a member computes from its points -/
def share (i : F) : Option p.Row := (m.held i).bind (·.2)
/-- The member holds a point of each counted dealer. If it does not, it abstains from all steps that read points. -/
def Whole : Prop := ∀ i ∈ dealers e m, (share m i).isSome
/-- The member's point of the sharings of P(j) and its mask. -/
def column (j : F) : Pairs p := through (q.low (p.T e.s) (dealers e m)) (fun i => ((share m i).getD 0).1) j
def countedCtx : τ.Counted := q.counted (runOf q e m) fun i => (m.counted i).map (q.id (runOf q e m) i)
def echoCtx : τ.Echoed := q.echoed (countedCtx q e m) fun h => (m.files h).map (q.fileId (countedCtx q e m) h)
def fileOf : File p τ := fun j => if j ∈ missing e m ∧ Whole e m then
  let c := q.kem.encaps (q.longKey (p.party e.s j)) (e.fileCoins (runOf q e m) j)
  some (c.1, column q e m j - pairs q e m j e.me c.2) else none
def entries (g : p.Coin) : Entries p := fun v j => if j ∈ dealers e m then
  ((column q e m j v - ((share m j).getD 0).1 v).1, tag g (((share m j).getD 0).1 v)) else 0
def slices (g : p.Coin) (j : F) : Option (Slice (F := F) τ) := if j ∈ members e m then
  some (∑ l, (Dealing.basis (p.f e.s) l).eval j • q.flat e.s (dealers e m) (entries q e m g) l) else none
def shownOf (g : p.Coin) : Shown p := fun y => if y.2.1 ∈ missing e m then tag g (column q e m y.2.1 y.1) y.2.2 else 0
/-- The member's points of the tails of P(0), which it keeps for the keys phase once T echoes came. -/
def carry : Option ((v : V) → p.Tail v) := if m.passed ∧ Whole e m then some fun v => (column q e m 0 v).1.2 else none
def tableOf (g : p.Coin) (y : Entries p) : Table p τ.Run τ.Ct where
  s := e.s
  run := runOf q e m
  dealers := dealers e m
  listed := dom (p := p) e.s m.files
  coin := g
  capsule j h := ((m.files h).bind (· j)).map (·.1)
  entry v j h := if h = 0 then y v j else
    let o := (((m.files h).bind (· j)).map (·.2 v)).getD 0
    (o.1, (fun l => m.shown h (v, j, l)) - tag g o)

/-! ## The steps -/
abbrev Out (p : Setup F S U V P) (τ : Types) := Option (Member p τ × Post p τ)
def plain (m : Member p τ) (c : Ctx (S := S) τ) (b : Body p τ) : Out p τ := some (m, c, b, fun _ => none, fun _ => none)
def join : Out p τ := plain { m with last := some .join } (.sid e.s) (.join (q.kem.keygen e.seed).1 e.vk)
def deal (x : Inbox p τ) : Out p τ :=
  let m := { m with last := some .deal, joins := fun j => match x j with
    | some (.join ek vk, _) => if j ∈ p.committee e.s then some (ek, vk) else none | _ => none }
  if p.T e.s ≤ #(members e m) ∧ m.joins e.me = some ((q.kem.keygen e.seed).1, e.vk) then
    some (m, .run (runOf q e m), .deal (dealing q e m), parts q e m, fun _ => none) else none
def state (x : Inbox p τ) : Out p τ :=
  plain { m with last := some .state, held := fun i => (receive q e m x i).map (·.1) } (.run (runOf q e m))
    (.state fun i => (receive q e m x i).bind fun r => r.2.map (·, q.id (runOf q e m) i r.1.1))
/-- Fixes the dealers from the tally, and posts a file if a party is missing and else the echo. -/
def settle : Out p τ :=
  let m := { m with counted := fun i =>
    ((m.held i).map (·.1)).filter fun _ => p.T e.s ≤ (m.tally i).1 ∧ (m.tally i).2 = ∅ }
  if #(dealers e m) < p.T e.s then none
  else if missing e m = ∅ then plain { m with last := some .echo } (.echoed (echoCtx q e m)) .echo
  else plain { m with last := some .file } (.counted (countedCtx q e m)) (.file (fileOf q e m))
def answer (x : Inbox p τ) : Out p τ :=
  let m := { m with tally := fun i => match m.held i with
    | some d => (#(said q e m x i d.1 true), (said q e m x i d.1 false).erase i) | none => (0, ∅) }
  if ∀ i, (m.tally i).2 = ∅ then settle q e m else
  plain { m with last := some .answer } (.run (runOf q e m)) (.answer fun j =>
    if j ∈ (m.tally e.me).2 ∧ #(m.tally e.me).2 ≤ p.f e.s then
      (parts q e m j).map fun y => (e.dealCoins (runOf q e m) j, y.2) else none)
def file (x : Inbox p τ) : Out p τ := settle q e { m with tally := fun i =>
  ((m.tally i).1, {j ∈ (m.tally i).2 | ¬ ∃ d ∈ m.held i, reopens q e m x i j d.1}) }
def echo (x : Inbox p τ) : Out p τ :=
  let whole (h : F) : Option (File p τ) := match x h with
    | some (.file y, _) => if h ∈ members e m ∧ dom (p := p) e.s y = missing e m then some y else none | _ => none
  let listed := q.low (2 * p.f e.s + 1) (dom (p := p) e.s whole)
  let m := { m with last := some .echo, files := fun h => if h ∈ listed then whole h else none }
  if #(dom (p := p) e.s whole) < 2 * p.f e.s + 1 then none else plain m (.echoed (echoCtx q e m)) .echo
def coin (x : Inbox p τ) : Out p τ :=
  if #{j ∈ members e m | ∃ a, x j = some (.echo, a)} < p.T e.s then none else
  plain { m with last := some .coin, passed := true } (.echoed (echoCtx q e m))
    (.coin (if Whole e m then some (∑ i ∈ dealers e m, ((share m i).getD 0).2) else none))
def spread (x : Inbox p τ) : Out p τ :=
  (q.decCoin e.s fun h => match x h with | some (.coin y, _) => y | _ => none).map fun W =>
    let g := W 0
    ({ m with last := some .spread, coin := some g }, .echoed (echoCtx q e m),
      .spread (if Whole e m then some (fun j => q.slice (slices q e m g j), shownOf q e m g) else none),
      fun _ => none, if Whole e m then slices q e m g else fun _ => none)
def gather (x : Inbox p τ) : Out p τ :=
  (if missing e m = ∅ then some 0 else
    q.decShown e.s (missing e m) fun h => match x h with | some (.spread y, _) => y.map (·.2) | _ => none).bind fun W =>
  plain { m with last := some .gather, shown := W } (.echoed (echoCtx q e m))
    (.gather ((q.decCol e.s (dealers e m) fun h => match x h with
      | some (.spread (some y), _, c) => c.filter fun z => q.slice (some z) = y.1 e.me | _ => none).map (· 0)))
def «show» (x : Inbox p τ) : Out p τ :=
  (q.decCol e.s (dealers e m) fun h => match x h with | some (.gather y, _) => y | _ => none).bind fun W =>
  m.coin.bind fun g =>
    let t := tableOf q e m g (q.unflat e.s (dealers e m) fun l => W (-((l.val : F) + 1)))
    plain { m with last := some .show, table := some t } (.sid e.s) (.show (q.root t))

/-- The context of the member's last post, under which it reads the next posts. -/
def context : Ctx (S := S) τ := match m.last with
  | some .deal | some .state | some .answer => .run (runOf q e m)
  | some .file => .counted (countedCtx q e m)
  | some .echo | some .coin | some .spread | some .gather => .echoed (echoCtx q e m)
  | _ => .sid e.s
/-- One round: the step after the last one. -/
def round (x : Inbox p τ) : Out p τ := match m.last with
  | none => join q e m | some .join => deal q e m x | some .deal => state q e m x | some .state => answer q e m x
  | some .answer => file q e m x | some .file => echo q e m x | some .echo => coin q e m x
  | some .coin => spread q e m x | some .spread => gather q e m x | some .gather => «show» q e m x
  | some .show => none

/-! ## Votes, read against a table -/
namespace Table
variable (t : Table p τ.Run τ.Ct) (pad : τ.Run → (v : V) → F → F → τ.K → p.Pair v) (v : V)
def places (j : F) : Finset F := if j ∈ t.dealers then {0} else t.listed
def Passes (j : F) (J : Finset F) (ks : F → τ.K) : Prop := J ⊆ t.places j ∧
  #J = (if j ∈ t.dealers then 1 else p.f t.s + 1) ∧ ∀ h ∈ J, tag t.coin (pad t.run v j h (ks h)) = (t.entry v j h).2
def read (j : F) (J : Finset F) (ks : F → τ.K) : p.Pad v :=
  through J (fun h => (pad t.run v j h (ks h)).1 + (t.entry v j h).1) 0
def opened (signers : Finset F) (J : F → Finset F) (ks : F → F → τ.K) : p.Pad v :=
  through signers (fun j => t.read pad v j (J j) (ks j)) 0
end Table
end Seed.Session
