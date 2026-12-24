import Refine.Seed.Proof.BatchTop.RareRound
import Refine.Seed.Proof.BatchTop.Base

/-! # The cells that a call of the code's game names -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}

variable (G) in
/-- The inputs of the game's digests, of the table of H(post; ·) and of the table of H(batch; ·). -/
abbrev Cell := In (frame G).toCore Dig ⊕ (Dig × Fin 256 × Head) ⊕ (Fin (st.f.val + 2) × Finset F)
/-- The draws with the digests h, and the two tables of h. -/
def yOf (y : Y G) (h : Cell G → Dig) : Y G := (y.1, y.2.1, fun i => h (.inl i), y.2.2.2)
def tOf (h : Cell G → Dig) : Posts := fun a => h (.inr (.inl a))
def nOf (h : Cell G → Dig) : Names st := fun a => h (.inr (.inr a))
def valOf (g : In (frame G).toCore Dig → Dig) (T : Posts) (Nm : Names st) : Cell G → Dig := Sum.elim g (Sum.elim T Nm)
theorem valOf_of (y : Y G) (h : Cell G → Dig) : valOf (yOf y h).2.2.1 (tOf h) (nOf h) = h :=
  funext fun a => by rcases a with _ | _ | _ <;> rfl

variable (h : In (frame G).toCore Dig → Dig) (T : Posts) (Nm : Names st) (vk : Holder → Vk)
variable (G) in
def tabCell (c : Dig) (j : ℕ) (head : List ℕ) : Option (Cell G) :=
  if e : head.length < 2 ^ 64 then some (.inr (.inl (c, .ofNat 256 j, ⟨⟨_, e⟩, toBlock _ head⟩))) else none
/-- The cell of H(post; ·) on a head, read in the state m. -/
def postCell (m : Member F (τ G)) (c : Dig) (j : ℕ) (head : List ℕ) : Option (Cell G) :=
  ((postIn h m c j head).map .inl).or (tabCell G c j head)
theorem tabled_eq (c j head) : tabled T c j head = ((tabCell G c j head).map (valOf h T Nm)).getD 0 := by
  unfold tabled tabCell; split <;> rfl
theorem post_eq (known m c j head) :
    (reading h T known m).S.post c j head = ((postCell h m c j head).map (valOf h T Nm)).getD 0 := by
  show ((postIn h m c j head).map h).getD (tabled T c j head) = _
  rw [postCell, tabled_eq h T Nm]
  cases postIn h m c j head <;> rfl
/-- The digest of a context. -/
def ctxDig (k : Ctx (τ G)) : Dig := match k with
  | .name n => Nm n | .run r => r | .counted c => c | .go g => g | .sid => dig st.sid
theorem ctxDig_eq (m : Member F (τ G)) (k) : contextOf st (ctxDown Nm m k) = ctxDig Nm k := by cases k <;> rfl
/-- The calls under which a body is read, and party i's post x of the step s as the game's body, read in the state m. -/
def plain : Calls := { G.base with S := { G.base.S with part := fun _ => h (.part none) } }
def bodyAt (m : Member F (τ G)) (s : Step) (i : F) (x : Log.Message) : Body F (τ G) :=
  bodyUp h x.id i (bodyOf (plain h) st (proc G 0) (bare m) s i x).1

/-- What holds of each state of a member, whatever the digests. -/
structure Sound (m : Member F (τ G)) : Prop where
  ranks : Ranks m
  held : ∀ i ∉ committee st \ m.out, m.held i = none
  joins : ∀ J ∈ m.joins, (∀ i, (J i).isSome ↔ i ∈ committee st \ m.out) ∧
    ∀ i, ∀ ek ∈ J i, G.base.S.kemValid (ofBlock ek)
  squared : m.went → m.squares.isSome
def Inv (g : Ghost G) : Prop := (∀ j, Sound (g.σ.mem j)) ∧ ∀ j ∉ committee st, (g.σ.mem j).values = none

variable (G) in
def markCells : List (Cell G) :=
  [.inl (.part none), .inl (.part (some (failing G))), .inl (.slice none), .inl (.slice (some 0))]
variable (y : Y G) (known : List (Part F (τ G))) (m : Member F (τ G)) (t : Trail) (j : F) (b : List ℕ)
/-- The inputs of the digests that name the contexts of m. -/
def ctxCells : List (Cell G) :=
  let q := (host y).plan
  [.inr (.inr (m.batch, m.out)), .inl (.run (nameOf q m, (frameOf q m).joins)),
    .inl (.counted (runOf q m, fun i => (m.held i).map (q.id (runOf q m) i))), .inl (.go (countedOf q m, m.squares.getD 0))]
/-- The digests of the dealings that m has noted. -/
def notedIds (i : F) : Option Dig :=
  let q := (host y).plan
  if i ∈ active q m then match m.seen .deal i with
    | some (_, .deal d) => some (q.id (runOf q m) i d) | some (_, .malformed _ u) => some (q.junk (runOf q m) i u)
    | _ => none else none
def recCells : List (Cell G) :=
  let q := (host y).plan
  [.inl (.run (nameOf q m, (frameOf q m).joins)), .inl (.counted (runOf q m, notedIds y m))]
/-- The states that the two first readings of a delivery give. -/
def first : Member F (τ G) :=
  catchUp (host y).plan m (inboxAt y.2.2.1 T Nm vk known m t j b (context (host y).plan m))
def second : Member F (τ G) :=
  catchUp (host y).plan m (inboxAt y.2.2.1 T Nm vk known m t j b (context (host y).plan (first T Nm vk y known m t j b)))
/-- The heads of the delivery, under the context k s of each step s. -/
def headCells (k : Step → Ctx (τ G)) : List (Cell G) := steps.flatMap fun s =>
  ((Log.entriesFrom b 0).getD []).filterMap fun e => postCell h m (ctxDig Nm (k s)) (e.sender % 256) (Log.within b e.head)
def inCells (i : Inbox F (τ G)) : List (Cell G) := steps.flatMap fun s =>
  (parties st).filterMap fun l => ((i.1 s l).bind (·.2.2.2)).map fun z => .inl (.slice (some z))
def heldCells : List (Cell G) :=
  (parties st).filterMap fun l => (m.held l).map fun d => .inl (.id (runOf (host y).plan m, l, d))
/-- The heads of a dealing and of a post of slices. -/
def dealHead (l : F) (d : Dealing F (τ G)) : List ℕ := [18, st.n.val] ++
  (parties st).flatMap (fun r => Log.bytesOf (d.1 r)) ++ packF (responses (st := st) (committee st \ m.out) l d).flatten
def spreadHead (sl : F → Option (Columns st → F)) : List ℕ := [20, st.n.val] ++
  (parties st).flatMap fun r => Log.bytesOf ((sl r).elim (h (.part none)) fun z => h (.slice (some z)))
/-- The slices and heads that the shown seeds give in a replay on the inbox i. -/
def replayCells (i : Inbox F (τ G)) : List (Cell G) :=
  let q := (host y).plan; let H := (host y).tablesOf m i; let n := catchUp q m i; let sd := seedsIn q m (view q m i).1
  if m.last = some .reveal then (parties st).flatMap fun l =>
    (parties st).map (fun r => .inl (.slice (trueSlices q H n sd l r))) ++
    ((sd l).bind fun s => tabCell G (Nm (m.batch, m.out)) l.val ([17, 0] ++ ofBlock (keyPair q H (nameOf q m) l s).1)).toList ++
    ((trueDeal q H n sd l).bind fun d => postCell y.2.2.1 m (runOf q n) l.val (dealHead m l d)).toList ++
    (tabCell G (recorded q n) l.val (spreadHead y.2.2.1 (trueSlices q H n sd l))).toList
  else []
/-- The cells of a post: its context, its slices and its head. -/
def outCells : Outcome G → List (Cell G)
  | .moves m' (some o) => ctxCells y m' ++ (parties st).map (fun l => .inl (.slice (o.2.2.2 l))) ++
      (postCell y.2.2.1 m (ctxDig Nm o.1) j.val (headOf y.2.2.1 T known m j m' o)).toList
  | _ => []
variable (g : Ghost G)
/-- The cells that a call names. -/
def cells : CCall G → List (Cell G)
  | .round j b =>
    let b := Rust.nats b.val; let m := g.σ.mem j; let t := g.trail j; let i := inboxOf T Nm vk j b y g
    markCells G ++ ctxCells y m ++ ctxCells y (first T Nm vk y g.known m t j b) ++
      recCells y (second T Nm vk y g.known m t j b) ++ headCells y.2.2.1 Nm m b (contexts T Nm vk g.known m t j b y) ++
      inCells i ++ heldCells y m ++ replayCells Nm y m i ++ outCells T Nm y g.known m j (outcome T Nm vk j b y g)
  | .fix k _ => (parties st).filterMap fun l => tabCell G (dig st.sid) l.val ([27, 0] ++ Log.bytesOf (rootOf G k))
  | .signPost _ c l head _ => (tabCell G c l head).toList
  | _ => []
/-- The state without what no answer reads. -/
def strip : Ghost G := { g with
  met := False, forged := False
  σ := { g.σ with late := false, jammed := false, board := fun _ _ => none, final := fun _ => none, fixed := [] } }
/-- One call of the machine's game. -/
def play (sd : Holder → Key) (c : CCall G) : c.Reply × Ghost G :=
  (answer T Nm vk y g sd ((asked T Nm vk y g c).map (signWith G sd)).join c,
    strip (moved T Nm vk y g (fun _ _ => False) c))

/-- The post o, which party j makes as it moves from m to m', has a head from which each reader of the same batch and
squares reads its body. -/
def Back (m' : Member F (τ G)) (o : Post F (τ G)) (s : Step) : Prop :=
  let hd := headOf h T known m j m' o
  (∀ v ∈ hd, v < 256) ∧ hd.length < 2 ^ 64 ∧ hd.head? = some (number s) ∧ Batch.Proof.Formed st.n.val hd ∧
  (number s ∈ [18, 20, 25] ∨ hd.getD 1 0 = 0) ∧ ∀ (r : Member F (τ G)) (x : Log.Message),
    (s = .deal ∨ s = .state → r.out = m'.out) → (s = .gatherKeys → r.squares.getD 0 = m'.squares.getD 0) →
    x.parts = Log.digestsIn hd (hd.getD 1 0) → x.body = hd.drop (2 + 48 * hd.getD 1 0) → bodyAt h r s j x = o.2.1

end Refine.Seed.BatchTop.Proof.Cells
