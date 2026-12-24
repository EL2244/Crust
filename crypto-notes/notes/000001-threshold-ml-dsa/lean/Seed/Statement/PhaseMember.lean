import Seed.Statement.Values
import Seed.Statement.Kem
import Seed.Statement.Dealing
/-! # A member of the keys phase, as a machine

One function for each step of a batch, with the replay of a void batch. A step takes the member's state and a delivery
of posts, and gives the next state and post. A member that waits or aborts posts nothing, and it keeps what it has
noted. The caller has dropped each post with a false signature. Digests, the KEM, the hash tables, the decoders, the
layout of lists and the linear forms that give keys are parameters. The state keeps values that the code erases. -/
noncomputable section
namespace Seed.Phase
open Classical Finset
variable {F : Type} [Field F]

/-- W is a polynomial function of degree at most d. -/
def Low {M : Type} [AddCommGroup M] [Module F M] (d : ℕ) (W : F → M) : Prop :=
  ∃ c : ℕ → M, ∀ x, W x = ∑ k ∈ range (d + 1), x ^ k • c k

/-- Weights, columns, places of a dealt vector, shared values, digits, places of the tails, batch seeds,
the KEM's types, digests by kind and malformed bodies.
k is the number of rows of the check on degrees. -/
structure Types where
  (G Col I V Dg Tl Bs Sd Cn EK DK Ct Key Name Run PartD Id Counted SliceD Read Go Root Junk : Type)
  (k f : ℕ)

variable (F) (τ : Types)
abbrev Blind := Fin τ.k → F
abbrev Point := (τ.I → F) × Blind F τ
/-- A ciphertext and, for each sharing in which the member is not streamed, its point less its stream. The sharing
false holds uniform values at degree f, and the sharing true zeros at degree 2f. -/
abbrev Part := τ.Ct × (Bool → Option (Point F τ))
/-- The digests of the parts, and the two responses by their values at the nodes. -/
abbrev Dealing := (F → τ.PartD) × (Bool → F → Blind F τ)
abbrev Shares := Bool → τ.I → F
/-- A list that is opened is cut into f + 1 rows. -/
abbrev Slot := Fin (τ.f + 1) × τ.Col
abbrev Slice := τ.Col → F

inductive Step | join | deal | state | spread | gather | decide | reveal | digits | spreadKeys | gatherKeys | «show»
inductive Body
  | join (ek : τ.EK) | deal (d : Dealing F τ) | state (x : F → Option (Bool × τ.Id)) | spread (x : F → τ.SliceD)
  | gather (x : Option (τ.Read × Option (Slice F τ))) | decide (x : Option τ.Go) | reveal (s : τ.Bs)
  | digits (x : τ.Dg → F) | spreadKeys (x : Option (F → τ.SliceD)) | gatherKeys (x : Option (Slice F τ))
  | «show» (x : τ.Root) | malformed (s : Step) (u : τ.Junk)
inductive Ctx | name (n : τ.Name) | run (r : τ.Run) | counted (c : τ.Counted) | go (g : τ.Go) | sid
/-- A post as one reader gets it: the signed body, and the part or slice that came for this reader. -/
abbrev Got := Body F τ × Option (Part F τ) × Option (Slice F τ)
/-- The first and the second post of each sender for each step. In a delivery each post carries its context. -/
abbrev Posts := (Step → F → Option (Got F τ)) × (Step → F → Option (Body F τ))
abbrev Inbox := (Step → F → Option (Ctx τ × Got F τ)) × (Step → F → Option (Ctx τ × Body F τ))
/-- A member's post: its context, its body, and its parts or slices for all readers. -/
abbrev Post := Ctx τ × Body F τ × (F → Option (Part F τ)) × (F → Option (Slice F τ))

/-- What all parties share. junk gives the digest of a malformed dealing, junky marks digests of slices that do not
unpack, and blank is the seed that a malformed one stands for. For the active set A, place gives the place and the power
at which a value is extracted, and mask those of a slot's zero. square names the value whose square a slot holds. From
the squares and the digits, lin and const give the list that opens: t and the offsets. -/
structure Plan where
  committee : Finset F
  T : ℕ
  timely : Bool
  name : Fin (τ.f + 2) → Finset F → τ.Name
  run : τ.Name → (F → Option τ.EK) → τ.Run
  part : Option (Part F τ) → τ.PartD
  id : τ.Run → F → Dealing F τ → τ.Id
  junk : τ.Run → F → τ.Junk → τ.Id
  junky : τ.SliceD → Prop
  blank : τ.Bs
  counted : τ.Run → (F → Option τ.Id) → τ.Counted
  slice : Option (Slice F τ) → τ.SliceD
  read : τ.Counted → (F → Option (F → τ.SliceD)) → τ.Read
  go : τ.Counted → (Slot τ → F) → τ.Go
  root : (Slot τ → F) → (τ.Dg → F) → (Slot τ → F) → τ.Root
  kem : Kem τ.Sd τ.Cn τ.EK τ.DK τ.Ct τ.Key
  check : Finset F → Bool → τ.G → (τ.I → F) →ₗ[F] Blind F τ
  streamed : Finset F → ℕ → F → Finset F
  place : Finset F → τ.V → τ.I × ℕ
  mask : Finset F → Slot τ → τ.I × ℕ
  square : Slot τ → Option τ.V
  digit : τ.Dg → τ.V
  lin : (Slot τ → F) → (τ.Dg → F) → ((τ.V → F) × (τ.Tl → F)) →ₗ[F] (Slot τ → F)
  const : (Slot τ → F) → (τ.Dg → F) → Slot τ → F
  decDigits : (F → Option (τ.Dg → F)) → Option (F → τ.Dg → F)
  decCol : Option (Slot τ → F) → (F → Option (Slice F τ)) → Option (F → Slice F τ)

/-- The tables of H. A batch seed gives its owner's coins. -/
structure Tables where
  kemSeed : τ.Name → F → τ.Bs → τ.Sd
  coins : τ.Run → F → τ.Bs → F → τ.Cn
  values : τ.Run → F → τ.Bs → τ.I → F
  blind : τ.Run → F → τ.Bs → Blind F τ
  stream : τ.Run → Bool → F → F → τ.Key → Point F τ
  weigh : τ.Run → Bool → F → (F → τ.PartD) → τ.G
/-- A member's point, its batch seeds, and its points of the tails if it holds them. -/
structure Env where
  me : F
  seed : τ.Name → τ.Bs
  tails : Option (τ.Tl → F)
/-- What all know of a batch's dealings before they start. -/
structure Frame where
  name : τ.Name
  active : Finset F
  joins : F → Option τ.EK

/-- `out` is the set X. `seen` holds the first posts that came up to the decision, `twice` the senders of second posts,
and `found` the named and the silent parties of the last replay.
`went` says that T votes to go on came. -/
structure Member where
  batch : Fin (τ.f + 2) := 0
  out : Finset F
  last : Option Step := none
  joins : Option (F → Option τ.EK) := none
  held : F → Option (Dealing F τ) := fun _ => none
  shares : F → Option (Shares F τ) := fun _ => none
  values : Option (τ.V → F) := none
  squares : Option (Slot τ → F) := none
  went : Bool := false
  digits : Option (τ.Dg → F) := none
  opened : Option (Slot τ → F) := none
  seen : Step → F → Option (Ctx τ × Body F τ) := fun _ _ => none
  twice : Finset F := ∅
  found : Option (Finset F × Finset F) := none

variable {F τ}
def Body.step : Body F τ → Step
  | .join _ => .join | .deal _ => .deal | .state _ => .state | .spread _ => .spread | .gather _ => .gather
  | .decide _ => .decide | .reveal _ => .reveal | .digits _ => .digits | .spreadKeys _ => .spreadKeys
  | .gatherKeys _ => .gatherKeys | .show _ => .show | .malformed s _ => s

/-! ## Dealing, from a seed -/
section Dealing
variable (q : Plan F τ) (H : Tables F τ) (fr : Frame F τ)
def Frame.run : τ.Run := q.run fr.name fr.joins
def degree (τ : Types) (κ : Bool) : ℕ := if κ then 2 * τ.f else τ.f
def nodes (κ : Bool) (i : F) : Finset F := insert 0 (q.streamed fr.active (degree τ κ) i)
def keyPair (n : τ.Name) (i : F) (s : τ.Bs) : τ.EK × τ.DK := q.kem.keygen (H.kemSeed n i s)
variable (i : F) (s : τ.Bs)
def capsule (j : F) : Option (τ.Ct × τ.Key) := (fr.joins j).map fun ek => q.kem.encaps ek (H.coins (fr.run q) i s j)
def streamTo (κ : Bool) (j : F) : Point F τ :=
  ((capsule q H fr i s j).map fun c => H.stream (fr.run q) κ i j c.2).getD 0
/-- The point at x of the dealer's polynomials: its values at 0, and the streams at the streamed members. -/
def sharing (κ : Bool) (x : F) : Point F τ := through (nodes q fr κ i) (fun j => if j = 0 then
  (if κ then 0 else (H.values (fr.run q) i s, H.blind (fr.run q) i s)) else streamTo q H fr i s κ j) x
def parts (j : F) : Option (Part F τ) := if j ∈ fr.active.erase i then (capsule q H fr i s j).map fun c =>
  (c.1, fun κ => if j ∈ nodes q fr κ i then none else some (sharing q H fr i s κ j - streamTo q H fr i s κ j)) else none
def dealing : Dealing F τ :=
  (fun j => q.part (parts q H fr i s j), fun κ x => if x ∈ nodes q fr κ i then (sharing q H fr i s κ x).2 +
    q.check fr.active κ (H.weigh (fr.run q) κ i fun j => q.part (parts q H fr i s j)) (sharing q H fr i s κ x).1 else 0)
/-- Check: member j's points under dealer i's post d, from its part and its seed, if both pass. A response for zeros
is read with the value 0 at 0. -/
def checked (d : Dealing F τ) (j : F) (sj : τ.Bs) (y : Part F τ) : Option (Shares F τ) :=
  let pt κ := H.stream (fr.run q) κ i j (q.kem.decaps (keyPair q H fr.name j sj).2 y.1) + (y.2 κ).getD 0
  if ∀ κ, (y.2 κ = none ↔ j ∈ nodes q fr κ i) ∧
    through (nodes q fr κ i) (fun x => if κ ∧ x = 0 then 0 else d.2 κ x) j =
      (pt κ).2 + q.check fr.active κ (H.weigh (fr.run q) κ i d.1) (pt κ).1 then some fun κ => (pt κ).1 else none
end Dealing

/-! ## What a member computes from its points -/
section Points
variable (q : Plan F τ) (A : Finset F)
def extract (sh : F → Option (Shares F τ)) (κ : Bool) (pl : τ.I × ℕ) : F :=
  ∑ i ∈ A, i ^ pl.2 * ((sh i).map (· κ pl.1)).getD 0
def valuesOf (sh : F → Option (Shares F τ)) (v : τ.V) : F := extract A sh false (q.place A v)
/-- The points of a^2 + ζ. -/
def maskedOf (sh : F → Option (Shares F τ)) (s : Slot τ) : F :=
  ((q.square s).map fun v => valuesOf q A sh v ^ 2 + extract A sh true (q.mask A s)).getD 0
def slices (y : Slot τ → F) (j : F) : Option (Slice F τ) :=
  if j ∈ A then some fun c => ∑ l, (Dealing.basis τ.f l).eval j * y (l, c) else none
/-- The values at 0 by interpolation, if the slices of all of A came and lie on polynomials of degree at most 2f. -/
def result (y : F → Option (Slice F τ)) : Option (Slice F τ) :=
  if ∃ W : F → Slice F τ, Low (2 * τ.f) W ∧ ∀ j ∈ A, y j = some (W j) then
    some (through A (fun j => (y j).getD 0) 0) else none
def listOf (W : F → Slice F τ) (s : Slot τ) : F := W (-((s.1.val : F) + 1)) s.2
end Points

variable (q : Plan F τ) (H : Tables F τ) (e : Env F τ) (m : Member F τ)
def nameOf : τ.Name := q.name m.batch m.out
def active : Finset F := q.committee \ m.out
def frameOf : Frame F τ := ⟨nameOf q m, active q m, m.joins.getD fun _ => none⟩
def runOf : τ.Run := (frameOf q m).run q
def countedOf : τ.Counted := q.counted (runOf q m) fun i => (m.held i).map (q.id (runOf q m) i)
def seedOf : τ.Bs := e.seed (nameOf q m)
/-- The context under which the member reads the posts of a step. -/
def context : Step → Ctx τ
  | .join | .decide | .reveal => .name (nameOf q m)
  | .deal | .state => .run (runOf q m)
  | .spread | .gather => .counted (countedOf q m)
  | .digits | .spreadKeys | .gatherKeys => .go (q.go (countedOf q m) (m.squares.getD 0))
  | .show => .sid

/-- The posts under the context c, and those that the member reads, each step under its context. -/
def under (x : Inbox F τ) (c : Ctx τ) : Posts F τ :=
  (fun s j => ((x.1 s j).filter (·.1 = c)).map (·.2), fun s j => ((x.2 s j).filter (·.1 = c)).map (·.2))
def view (x : Inbox F τ) : Posts F τ := (fun s => (under x (context q m s)).1 s, fun s => (under x (context q m s)).2 s)

/-! ## The replay of a void batch -/
section Replay
/-- Named, silent and absent parties. An absent party is a silent one whose post did not come at all. -/
abbrev Found (F : Type) := Finset F × Finset F × Finset F
variable (sd : F → Option τ.Bs)
/-- Compares what came with the post b j that j's seed gives under the context c. -/
def compare (s : Step) (c : Ctx τ) (b : F → Option (Body F τ)) : Found F :=
  let lack := {j ∈ active q m | m.seen s j = none ∨ b j = none}
  ({j ∈ active q m | ∃ x ∈ m.seen s j, ∃ y ∈ b j, x ≠ (c, y)}, lack, lack)
/-- The digest under which the members sign after the dealings, from the dealings that came. -/
def recorded : τ.Counted := q.counted (runOf q m) fun i => if i ∈ active q m then match m.seen .deal i with
  | some (_, .deal d) => some (q.id (runOf q m) i d) | some (_, .malformed _ u) => some (q.junk (runOf q m) i u)
  | _ => none else none
def trueDeal (i : F) : Option (Dealing F τ) := (sd i).map (dealing q H (frameOf q m) i)
/-- Member j's points of dealer i's true dealing. -/
def trueShare (j i : F) : Option (Shares F τ) := (sd i).bind fun si => (sd j).bind fun sj =>
  if i = j then some fun κ => (sharing q H (frameOf q m) i si κ i).1 else
    (parts q H (frameOf q m) i si j).bind (checked q H (frameOf q m) i (dealing q H (frameOf q m) i si) j sj)
def trueSlices (j : F) : F → Option (Slice F τ) := slices (active q m) (maskedOf q (active q m) (trueShare q H m sd j))
def entry (j i : F) : Option (Bool × τ.Id) := match m.seen .state j with | some (_, .state y) => y i | _ => none
def trueId (i : F) : Option τ.Id := (trueDeal q H m sd i).map (q.id (runOf q m) i)
/-- A complaint names its maker if the check passes, and any other entry but good is a lack. -/
def statements : Found F :=
  ({j ∈ active q m | ∃ i ∈ active q m, ∃ y ∈ trueId q H m sd i, entry m j i = some (false, y) ∧
      (trueShare q H m sd j i).isSome},
    {j ∈ active q m | ∃ i ∈ active q m, ∀ b, ∀ y ∈ trueId q H m sd i, entry m j i ≠ some (b, y)},
    {j ∈ active q m | m.seen .state j = none})
def trueRead : τ.Read := q.read (recorded q m) fun j =>
  if j ∈ active q m then some fun r => q.slice (trueSlices q H m sd j r) else none
/-- A result on the true slices names its maker if it differs, and one on other slices is a lack. -/
def results : Found F :=
  let absent := {r ∈ active q m | m.seen .gather r = none ∨ result (active q m) (trueSlices q H m sd · r) = none}
  ({r ∈ active q m \ absent | ∃ c y, m.seen .gather r = some (c, .gather (some (trueRead q H m sd, y))) ∧
      y ≠ result (active q m) (trueSlices q H m sd · r)},
    absent ∪ {r ∈ active q m | ∀ c y, m.seen .gather r ≠ some (c, .gather (some (trueRead q H m sd, y)))}, absent)
/-- The replay stops at the first step that shows a fault. two holds the senders of second seeds. -/
def replay (two : Finset F) : Found F :=
  let first := compare q m .join (.name (nameOf q m)) fun j => (sd j).map fun s => .join (keyPair q H (nameOf q m) j
      s).1
  let bad := {j ∈ active q m | ∃ c u, m.seen .join j = some (c, .malformed .join u)}
  let whole := ∀ j ∈ active q m, ∀ i ∈ active q m, (trueShare q H m sd j i).isSome
  (([(m.twice ∪ two ∪ bad ∪ first.1, first.2)] ++ if m.joins = none then [] else
    [compare q m .deal (.run (runOf q m)) fun i => (trueDeal q H m sd i).map .deal, statements q H m sd] ++
      if ¬ whole then [] else [compare q m .spread (.counted (recorded q m)) fun j =>
        some (.spread fun r => q.slice (trueSlices q H m sd j r)), results q H m sd]).find? (· ≠ (∅, ∅, ∅))).getD (∅,
            ∅, ∅)
end Replay

/-! ## The steps -/
abbrev Out (F : Type) [Field F] (τ : Types) := Option (Member F τ × Option (Post F τ))
/-- Posts b for all readers alike, as the step s. -/
def post (m : Member F τ) (s : Step) (b : Body F τ) (ps : F → Option (Part F τ) := fun _ => none)
    (sl : F → Option (Slice F τ) := fun _ => none) : Out F τ :=
  some ({ m with last := some s }, some (context q m s, b, ps, sl))
def pause : Out F τ := some (m, none)
variable (x : Step → F → Option (Got F τ))
/-- The number of active parties that signed this decision. -/
def votes (g : Option τ.Go) : ℕ := #{j ∈ active q m | ∃ a, x .decide j = some (.decide g, a)}
def void : Out F τ := post q m .decide (.decide none)
def reveal : Out F τ := post q m .reveal (.reveal (seedOf q e m))
def join : Out F τ := if m.batch.val ≤ τ.f ∧ #m.out ≤ τ.f ∧ e.me ∈ active q m then
  post q m .join (.join (keyPair q H (nameOf q m) e.me (seedOf q e m)).1) else none
def joinsIn (j : F) : Option τ.EK :=
  if j ∈ active q m then match x .join j with | some (.join ek, _) => some ek | _ => none else none
def deal : Out F τ :=
  if ∃ j ∈ active q m, joinsIn q m x j = none then void q m else
  if joinsIn q m x e.me ≠ some (keyPair q H (nameOf q m) e.me (seedOf q e m)).1 then pause m else
  let m := { m with joins := some (joinsIn q m x) }
  post q m .deal (.deal (dealing q H (frameOf q m) e.me (seedOf q e m))) (parts q H (frameOf q m) e.me (seedOf q e m))
/-- A dealer's post, the member's points if they pass, and whether the part came. -/
def receive (i : F) : Option (Dealing F τ × Option (Shares F τ) × Bool) :=
  if i ∉ active q m then none else match x .deal i with
  | some (.deal d, y, _) =>
    if i = e.me then some (d, some fun κ => (sharing q H (frameOf q m) i (seedOf q e m) κ i).1, true)
    else if q.part y = d.1 e.me then some (d, y.bind (checked q H (frameOf q m) i d e.me (seedOf q e m)), true)
    else some (d, none, false)
  | _ => none
def state : Out F τ :=
  post q { m with
      held := fun i => (receive q H e m x i).map (·.1), shares := fun i => (receive q H e m x i).bind (·.2.1) }
    .state (.state fun i => (receive q H e m x i).bind fun r =>
      if r.2.2 then some (r.2.1.isSome, q.id (runOf q m) i r.1) else none)
def spread : Out F τ :=
  if ∀ i ∈ active q m, (m.shares i).isSome ∧ ∃ d ∈ m.held i, ∀ j ∈ active q m,
    ∃ y a, x .state j = some (.state y, a) ∧ y i = some (true, q.id (runOf q m) i d) then
    let sl := slices (active q m) (maskedOf q (active q m) m.shares)
    post q { m with values := some (valuesOf q (active q m) m.shares) } .spread (.spread fun j => q.slice (sl j))
      (fun _ => none) sl
  else void q m
/-- The slice that the digest y names came, or bytes that do not unpack came in its place. -/
def Came (y : τ.SliceD) (a : Option (Part F τ)) (c : Option (Slice F τ)) : Prop :=
  q.slice c = y ∨ (c = none ∧ a.isSome ∧ q.junky y)
def gather : Out F τ :=
  let heads j := if j ∈ active q m then match x .spread j with | some (.spread y, _) => some y | _ => none else none
  post q m .gather (.gather (
    if ∀ j ∈ active q m, ∃ y a c, x .spread j = some (.spread y, a, c) ∧ Came q (y e.me) a c then
    some (q.read (countedOf q m) heads, result (active q m) fun j => (x .spread j).bind (·.2.2)) else none))
/-- The squares, from the results that came. -/
def decoded : Option (Slot τ → F) :=
  (q.decCol none fun j => if j ∈ active q m then
    match x .gather j with | some (.gather (some (_, y)), _) => y | _ => none else none).map
      fun W s => if (q.square s).isSome then listOf W s else 0
/-- The seed leaves only on T voids, and the digits only on T goes. Squares may come from late results. -/
def follow : Out F τ :=
  if q.T ≤ votes q m x none then reveal q e m else match m.values, m.squares <|> decoded q m x with
  | some a, some y => if q.T ≤ votes q m x (some (q.go (countedOf q m) y)) then
      post q { m with squares := some y, went := true } .digits (.digits fun l => a (q.digit l))
    else pause { m with squares := some y }
  | _, _ => pause m
def decide : Out F τ := match decoded q m x with
  | some y => post q { m with squares := some y } .decide (.decide (some (q.go (countedOf q m) y)))
  | none => if ¬ q.timely ∧ ∃ j ∈ active q m, x .gather j = none then follow q e m x else void q m
def spreadKeys : Out F τ :=
  (q.decDigits fun j => if j ∈ active q m then match x .digits j with | some (.digits y, _) => some y | _ => none
    else none).bind fun W => m.values.bind fun a => m.squares.bind fun y =>
    let sl := (e.tails.map fun t => slices (active q m) (q.lin y (W 0) (a, t) + q.const y (W 0))).getD fun _ => none
    post q { m with digits := some (W 0) } .spreadKeys (.spreadKeys (e.tails.map fun _ j => q.slice (sl j)))
      (fun _ => none) sl
def gatherKeys : Out F τ :=
  let W := q.decCol m.squares fun j => if j ∈ active q m then match x .spreadKeys j with
    | some (.spreadKeys (some y), _, c) => c.filter fun z => q.slice (some z) = y e.me | _ => none else none
  if ¬ q.timely ∧ W = none then none else post q m .gatherKeys (.gatherKeys (W.map (· 0)))
def «show» : Out F τ :=
  (q.decCol m.squares fun j => if j ∈ active q m then
    match x .gatherKeys j with | some (.gatherKeys y, _) => y | _ => none else none).bind fun W =>
    m.squares.bind fun y => m.digits.bind fun w =>
    post q { m with opened := some (listOf W) } .show (.show (q.root y w (listOf W)))

/-- A post of an active party, or a part or slice that a post names, did not come. -/
def Lacking (s : Step) : Prop := ∃ j ∈ active q m, match x s j with
  | none => True | some (.deal d, y, _) => q.part y ≠ d.1 e.me | some (.spread y, a, c) => ¬ Came q (y e.me) a c
  | some (.malformed t _, a, _) => (t = .deal ∨ t = .spread) ∧ a = none | _ => False
/-- Keeps the first post of each active sender for the step s under the context c, and marks it if another comes. -/
def note (x : Inbox F τ) (c : Ctx τ) (s : Step) : Member F τ := { m with
  seen := Function.update m.seen s fun j => m.seen s j <|> if j ∈ active q m then ((under x c).1 s j).map (c, ·.1)
      else none
  twice := m.twice ∪ {j ∈ active q m | ∃ a ∈ (under x c).1 s j, (∃ b ∈ (under x c).2 s j, a.1 ≠ b) ∨ ∃ b ∈ m.seen s j,
      (c, a.1) ≠
      b} }
/-- Notes posts that came late. After a deadline only second posts count, and none if a post has come from an active party that missed it. -/
def late (x : Inbox F τ) (c : Ctx τ) (s : Step) : Member F τ :=
  if ¬ q.timely ∨ ∀ j ∈ active q m, ((under x c).1 s j).isSome → (m.seen s j).isSome then note q m x c s else m
/-- All decisions in the delivery are noted, and all results under the recorded digest once the member holds the joins, so that members read them at one place of the log. -/
def catchUp (x : Inbox F τ) : Member F τ :=
  let m := note q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) .decide
  let J := joinsIn q m (under x (.name (nameOf q m))).1
  if m.joins = none ∧ (q.timely ∨ ∃ j ∈ active q m, J j = none) then m else
  let m := { m with joins := m.joins <|> some J }
  let m := late q (late q m x (.run (runOf q m)) .deal) x (.run (runOf q m)) .state
  note q (late q m x (.counted (recorded q m)) .spread) x (.counted (recorded q m)) .gather
def seedsIn (j : F) : Option τ.Bs := if j ∈ active q m then
  match x .reveal j with | some (.reveal s, _) => some s | some _ => some q.blank | none => none else none
/-- Replays the batch and turns to the next one. With no deadline it waits for the posts of parties not named. -/
def blame (x : Inbox F τ) : Out F τ :=
  let n := catchUp q m x; let v := view q m x
  let y := replay q H n (seedsIn q m v.1) {j ∈ active q m | ∃ a ∈ v.1 .reveal j, ∃ b ∈ v.2 .reveal j, a.1 ≠ b}
  if ¬ q.timely ∧ ¬ y.2.2 ⊆ y.1 then pause n else
  some ({ batch := m.batch + 1, out := m.out ∪ y.1 ∪ if q.timely then y.2.1 else ∅, found := some (y.1, y.2.1) }, none)
def Step.noted : Step → Bool | .join | .deal | .state | .spread | .gather | .decide => true | _ => false
def Step.early : Step → Bool | .join | .deal | .state | .spread => true | _ => false
/-- One round. With no deadline a lack is no fault: the member waits, unless T parties have decided the batch. -/
def round (x : Inbox F τ) : Out F τ := match m.last with
  | none => join q H e m
  | some s =>
    let y := (view q m x).1; let m := if s.noted then note q m x (context q m s) s else m
    if ¬ q.timely ∧ s.early ∧ Lacking q e m y s then follow q e m y else match s with
    | .join => deal q H e m y | .deal => state q H e m y | .state => spread q m y | .spread => gather q e m y
    | .gather => decide q e m y | .decide => follow q e m y | .reveal => blame q H m x
    | .digits => spreadKeys q e m y | .spreadKeys => gatherKeys q e m y | .gatherKeys => «show» q m y
    | .show => none
end Seed.Phase
