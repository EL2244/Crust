import MoulinUnaided.Statement.EngineShared
import MoulinUnaided.Whole.Commit.Relaxed
import MoulinUnaided.Whole.Commit.Store
import MoulinUnaided.Whole.Commit.Toss
import MoulinUnaided.Whole.Numbered
/-! # Public elements and commitment keys from the oracle G
This module defines a layer that takes the public elements, the engine's escrow matrices and the keys of the lattice
commitment from the oracle G, under the empty seed or under the CRS seed of a stored share. The CRS seed of a stored
share is the total of toss 2 in the key generation or resharing run that wrote the share. G is ideal: under one seed
it returns one uniform block that holds all elements, including elements that no step reads. Beyond the protocol, the
adversary may call G under the empty seed or under any seed. The module also defines a layer in front of a game with
trapdoors in commitment keys and in names of escrow matrices, with ideal tosses 1 to 3 and a toss 4 that the
coordinator names. It states, without proof, a claim that bounds the distance between the whole protocol and that game
behind the layer. -/
open _root_.Common Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Finset
open _root_.Common (ofCoins Two Near)
open _root_.Common (Layer Game Gains Sends Nothing onBelow)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Trap Value Bits Pledge Notes Reply entry com piece reader comKeys challenged p)
open MoulinUnaided.Whole.SeedLayer (Cells keyOf cellsOf place relabel lower Taking pulled Narrow)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered numbers Store store upTo Suits)
variable {G : Setup} {F : Face G} {α β ι κ X : Type}

/-- The coefficients of stride `d` of a ring element, modulo `N`. There are 16384 / `d` of them. -/
abbrev Vals (d N : ℕ) := Fin (16384 / d) → ZMod N
/-- The ring element whose coefficients of stride `d` are the values `v`. -/
def raised {d N : ℕ} (v : Vals d N) : O := poly d (nth fun k => ((v k).val : ℤ))
/-- The coefficients of stride `d` of `x`, modulo `N`. -/
def valsOf (d N : ℕ) (x : O) : Vals d N := fun k => (co x (d * k) : ℤ)
/-- One escrow matrix as values. It has 32 by 6 entries. Each entry is a ring element, given by its coefficients of stride
16 modulo Q0. -/
abbrev Wide := Fin 32 → Fin 6 → Vals 16 Q0
/-- The public elements as values: 176 elements a_k, one element ka, the elements ca, cb and cm, and a 6 by 6 matrix A_e. -/
abbrev Bare := (Fin 176 → Vals 1 Q) × (Fin 1 → Vals 1 Q) × Vals 1 Q0 × Vals 1 Q0 × Vals 1 Q × (Fin 6 → Fin 6 → Vals 16 Q0)
instance : NeZero Q0 := ⟨by norm_num⟩
instance : NeZero Q := ⟨by norm_num⟩
/-- The value of G under one seed. It holds commitment keys at 256 places, escrow matrices at 128 places, and the other
public elements. -/
abbrev Block := (Fin 256 → Cells) × (Fin 128 → Wide) × Bare
instance : Fintype Block := have : Finite Cells := inferInstance; have : Finite Wide := inferInstance
  have : Finite Bare := inferInstance; .ofFinite _
/-- The commitment keys in block `b`. They are taken at the places for new parties if `new` holds. -/
def Block.keys (b : Block) (new : Bool) : ComKeys G := fun j => keyOf (b.1 (place new j))
/-- The place of party `j` among 128, which is its point minus one. -/
def rank (j : Party G) : Fin 128 := .ofNat 128 (G.point j - 1)
/-- The public elements of a run. The escrow matrices come from the block `b`, and the other elements come from the block
`c`. -/
def Block.str (c b : Block) : Crs G := let y := c.2.2
  ⟨fun k => raised (y.1 k), fun r => raised (y.2.1 r), raised y.2.2.1, raised y.2.2.2.1, raised y.2.2.2.2.1,
    fun i e => raised (y.2.2.2.2.2 i e), fun j g e => raised (b.2.1 (rank j) g e)⟩
/-- The face `F`, extended so that the adversary can also call G under the empty seed or under a seed. Such a call returns
a block. -/
abbrev upper (F : Face G) : Face G := ⟨F.Q ⊕ Option Piece, F.W, F.I, F.T, Two F.R fun _ => Block,
  Sum.elim F.outer fun _ => True, fun v x => relabel (fun y => Coin.call (Sum.inl y)) (F.box v x)⟩

/-- The state of the layer. It holds the notes on tosses and the keys of each run. It also holds each run's pieces with
their commitments, one count of all key generation or resharing runs that the first honest party i_0 of their task started, and the runs that had
a moment, oldest first. Finally, it holds each run's total of toss 2 and, for each pass of the final check, the
committee, the CRS seed and the moment of the stored share. -/
structure Book (G : Setup) (ι : Type) where
  (notes : Notes G) (rings : List (ℕ × KeyStore.Ring G ι)) (drawn : List (ℕ × (Fin 4 → Piece × Value))) (leads : ℕ) (moments : List ℕ)
  (totals : List (ℕ × Piece)) (gates : List (Option (ℕ × Piece × ℕ)))
/-- The empty state. -/
def Book.empty : Book G ι := ⟨⟨[], [], []⟩, [], [], 0, [], [], []⟩
/-- An opening by the first honest party i_0 of its piece `y` of toss `e` on the digest `d`, after `n` moments. `rest`
sums the pieces of the other honest parties. `made` is the commitment of i_0 under the key `K` from `source`. -/
structure Lead (G : Setup) where
  (n : ℕ) (e : Echo) (d : Digest G) (rest : Piece) (source : Source) (K : ComKey) (made : Value) (y : Piece × Bits)
/-- The opening is of toss 2 in a run with a new committee. Such a run is a key generation or a resharing. -/
def Lead.Keys (m : Lead G) : Prop := m.e = .two ∧ m.d.1.to.isSome
/-- The calls that the layer makes below. It can make a move of the game, start a run on the escrow matrices of a source,
call G at a point, fix the value of a toss, report the openings of toss 4, ask for a block under a seed, ask for the
keys of a source, or send the opening of the first honest party. -/
inductive Tell (F : Face G) (ι X : Type)
  | move (x : Move (lower F ι X)) | start (j : Party G) (t : Moulin.Engine.Task G) (s : Source) | ask (p : Point G)
  | fix (e : Echo) (d : Digest G) (v : Val G) | last (d : Digest G) (l : Opened G) | block (s : Option Piece) | ring (s : Source) | lead (m : Lead G)
/-- The reply to each call below. -/
abbrev Tell.Reply : Tell F ι X → Type
  | .move x => x.Reply | .start .. => Seen G | .ask _ => Val G | .block _ => Block | .ring _ => ComKeys G × ι
  | .lead _ => Piece × Bits | .fix .. | .last .. => Unit
/-- Programs that make the calls below. -/
abbrev Telling (F : Face G) (ι X : Type) := Prog (Tell F ι X) Tell.Reply
/-- Reads the list of runs. Each run comes with its party, its digest and, if it waits for a reply to a message that carries an echo, that echo. -/
def look : Telling F ι X (List (Party G × Digest G × Option Echo)) := call (Tell.move .look)
/-- The sum of the pieces of toss `e` that the honest old parties other than `j` drew in the runs that the nonces of `d`
name. A run counts only if `seen` shows it with its party and the task. -/
def Book.rest (u : Book G ι) (seen : List (Party G × Digest G × Option Echo)) (e : Echo) (d : Digest G) (j : Party G) : Piece :=
  ∑ i ∈ (d.1.old \ G.C).erase j, (((d.2.getLast?.bind fun r => (r.nonces i).getLeft?).filter
    fun c => ∃ z ∈ seen[c]?, z.1 = i ∧ z.2.1.1 = d.1).bind (u.drawn.lookup ·)).elim 0 fun x => (x (LatticeCommit.number e)).1
/-- Records the opening when run `c` has just sent an echo that opens its piece. For the first honest party of the old
committee and a toss other than toss 4, the opening comes from the opening step below, and an opening of toss 2 with a
new committee adds a moment. When every honest new party has opened toss 4, the step reports the openings. -/
def opens (c : ℕ) (u : Book G ι) : Telling F ι X (List ℕ × Book G ι) := do
  let seen ← look
  let some (j, d, some e) := seen[c]? | pure ([], u)
  let d := d.under e
  if j ∉ e.pieces d.1 ∨ (u.notes.opened.lookup (j, e, d)).isSome then pure ([], u) else
  let some y := u.notes.kept.lookup (c, LatticeCommit.number e) | pure ([], u)
  let now := e ≠ .four ∧ (honest d.1.old).head? = some j
  let y ← match u.rings.lookup c, u.drawn.lookup c with
    | some r, some x => if now then call (Tell.lead
        ⟨u.moments.length, e, d, u.rest seen e d j, r.source, r.two j, (x (LatticeCommit.number e)).2, y⟩) else pure y
    | _, _ => pure y
  let u := { u with
    notes := { u.notes with kept := u.notes.kept.filter (·.1 ≠ (c, LatticeCommit.number e)), sent := ((j, e, d), LatticeCommit.opening y) :: u.notes.sent }
    moments := if now ∧ e = .two ∧ d.1.to.isSome then u.moments ++ [c] else u.moments }
  (fun _ => (LatticeCommit.opening y, u)) <$> if e = .four ∧ ∀ i ∈ d.1.new \ G.C, (u.notes.opened.lookup (i, e, d)).isSome then
    call (Tell.last d u.notes.opened) else pure ()
variable (D : Finset (Fin 256)) (name : Digest G → Piece) (gate : ℕ → ℕ) (nb : ℕ)
/-- The source of the keys and escrow matrices of the old parties if a start of task `t` is taken. Key generation uses the
empty seed if `D` covers its committee. A batch uses the CRS seed of its stored share, on any committee. A resharing
uses the CRS seed of its stored share only if `D` covers its new committee. The function `gate` maps the number of a
stored share to the pass of the final check that wrote it. There is no source if that pass wrote no share for the home
committee of the task, and none for key generation on, or resharing to, a committee that `D` does not cover. -/
def Book.source (u : Book G ι) (t : Moulin.Engine.Task G) : Option Source :=
  let held (home no : ℕ) := (u.gates[gate no]?.join.filter (·.1 = home)).map fun y => Source.string y.2.1 y.2.2
  match t.kind with
  | .make ρ => if Covered (G := G) D false ρ then some (.fixed false) else none
  | .batch _ home no _ => held home no
  | .hand _ home no ρ => if Covered (G := G) D true ρ then held home no else none
/-- The steps of the honest parties, as calls below. `draw` gives a party's pieces under its two keys, and it reads
whether the party is the first honest party, whether the run has a new committee, the source of the keys and the count
of moments. A run is dropped at a failed test. A start is ignored for a corrupt party, after `nb` runs, or without a
source. It is also ignored for a key generation or resharing run of the first honest party once all committees together have R such
runs. -/
def layer (draw : Prop → Prop → Source → ℕ → ComKey → ComKey → PMF (Fin 4 → Pledge)) :
    (x : Act (upper F)) → Book G ι → Telling F ι X (Reply x × Book G ι)
  | .oracle p, u => (·, u) <$> call (Tell.ask p)
  | .move (.base (.inr s)), u => (fun b => ((some b, []), u)) <$> call (Tell.block s)
  | .move (.base (.inl x)), u => (fun y => ((y, []), u)) <$> call (Tell.move (.base (x, none)))
  | .move (.coin ..), u => pure ((none, []), u)
  | .move (.start j t), u => let leads := (honest t.old).head? = some j ∧ t.to.isSome
    if j ∈ G.C ∨ nb ≤ u.notes.made.length ∨ leads ∧ G.R ≤ u.leads then pure ((none, []), u) else do
    let some s := u.source D gate t | pure ((none, []), u)
    let c := (← look).length
    let some y ← (call (Tell.start j (t.at (match s with | .string _ n => n | _ => 0)) s) : Telling F ι X (Seen G)) |
      pure ((none, []), u)
    let two : ComKeys G × ι ← call (Tell.ring s)
    let four : ComKeys G × ι ← call (Tell.ring (.fixed (t.kind matches .hand ..)))
    let o ← sample (draw ((honest t.old).head? = some j) t.to.isSome s u.moments.length (two.1 j) (four.1 j))
    let m := LatticeCommit.own t j ((List.ofFn o).flatMap (·.2.1.list))
    pure ((some y, m), { u with
      notes := { u.notes with made := (c, m) :: u.notes.made
                              kept := .ofFn (fun e => ((c, e), (o e).1, (o e).2.2)) ++ u.notes.kept }
      rings := (c, ⟨s, two.1, two.2, four.1⟩) :: u.rings, drawn := (c, fun e => ((o e).1, (o e).2.1)) :: u.drawn
      leads := if leads then u.leads + 1 else u.leads })
  | .move (.reply c r held off), u => do
    let go (u : Book G ι) : Telling F ι X ((Seen G × List ℕ) × Book G ι) := do
      let y : Seen G ← call (Tell.move (.reply c r held off))
      (fun z => ((y, z.1), z.2)) <$> opens c u
    let drop : Telling F ι X ((Seen G × List ℕ) × Book G ι) := (fun _ => ((none, []), u)) <$> call (Tell.move (.audit c))
    let some (j, d, e) := (← look)[c]? | go u
    if d.2 = [] ∧ u.notes.made.lookup c ≠ some (r.aux j) then drop else
    let some e := e | go u
    let some k := u.rings.lookup c | drop
    if u.notes.Passes (if e = .four then k.four else k.two) j e d r then
      if e = .four ∨ j ∈ d.1.old then do
        let s := ∑ i ∈ e.pieces d.1, piece (r.aux i)
        let v : Val G ← call (Tell.ask (name d.near, e, s))
        call (Tell.fix e d v); go (if e = .two then { u with totals := (c, s) :: u.totals } else u)
      else go u
    else drop
  | .move (.pass c v), u => do
    let some (_, d, _) := (← look)[c]? | pure ((none, []), u)
    let some k := u.rings.lookup c | pure ((none, []), u)
    let y : Option F.T ← (call (Tell.move (F := F) (.pass c (v, k.name))) : Telling F ι X _)
    let made := d.1.to.bind fun ρ => (u.totals.lookup c).map fun s => (ρ, s, u.moments.idxOf c)
    pure ((y, []), if y.isSome then { u with gates := u.gates ++ [made] } else u)
  | .move (.audit c), u => (fun y => ((y, []), u)) <$> call (Tell.move (.audit c))
  | .move .look, u => (fun y => ((y.map fun z => (z.1, z.2.1.back, z.2.2), []), u)) <$> look
/-- Draws four fresh pieces of tosses with random bits, and commits to each piece. Toss 4 is committed under the key
`four`, and the other tosses under the key `two`. -/
def pledges (_ _ : Prop) (_ : Source) (_ : ℕ) (two four : ComKey) : PMF (Fin 4 → Pledge) :=
  (unif (Fin 4 → Piece × Bits)).map fun o e => ((o e).1, com (if e = 3 then four else two) (LatticeCommit.digits (o e).1.val) (o e).2, (o e).2)

/-- The names of the commitment keys in a store. -/
abbrev Slot (G : Setup) := KeyStore.Slot G
/-- The names of escrow matrices. They are the 128 constant places, and for each moment below R and for tasks without a
moment, two rows of 128 places: one row for honest parties and one for corrupt parties. -/
abbrev Name (G : Setup) := Fin 128 ⊕ Option (Fin G.R) × Bool × Fin 128
/-- The name carries a trapdoor. It is a constant place in `D`, or it lies in a row of corrupt parties. -/
def Name.HasTrapdoor : Name G → Prop | .inl x => x.castLE (by decide) ∈ D | .inr y => y.2.1 = true
/-- The name of party `j` in the row of moment `n`, on the honest or the corrupt side as `j` is. If `n` is not below R,
the name lies in the row for tasks without a moment. -/
def Name.row (n : ℕ) (j : Party G) : Name G := .inr (if h : n < G.R then some ⟨n, h⟩ else none, decide (j ∈ G.C), rank j)
/-- The name of party `j` in task `t`. Without a moment, it is the constant place of `j` if `D` covers the home committee
of `j`, and otherwise the row for tasks without a moment. With moment `n`, it is the row of `n`. -/
def Name.of (t : Moulin.Engine.Task G) (j : Party G) : Name G := match t.moment with
  | none => if Covered (G := G) D false (G.home j) then .inl (rank j) else .row G.R j
  | some n => .row n j
/-- The names of escrow matrices, taken as the parties of a setup. A name carries a trapdoor if it is a constant place in
`D` or lies in a row of corrupt parties. The sets of the cover are the constant places and the rows of corrupt
parties, each without one place. -/
def naming (G : Setup) : Naming G := let e := Fintype.equivFin (Name G)
  ⟨⟨Fintype.card (Name G), 0, 0, 0, 0, {n | (e.symm n).HasTrapdoor D}, 0, 0, 0⟩, fun t j => e (Name.of D t j),
    univ.image (fun x : Fin 128 => (univ.erase x).image fun y => e (.inl y)) ∪
      univ.image fun z : Option (Fin G.R) × Fin 128 => (univ.erase z.2).image fun y => e (.inr (z.1, true, y))⟩
/-- The store of commitment keys, and a set of public elements with an escrow matrix for each name. -/
abbrev Supply (G : Setup) := Store D G × Crs (naming D G).N
/-- Takes the store from `k` and draws fresh public elements, with an escrow matrix for each name. -/
def supply (k : M (Store D G)) : M (Supply D G) := do pure (← k, ← crs)
variable {D}
/-- The escrow matrix of the name `n`, as values. -/
def Supply.wide (k : Supply D G) (n : Name G) : Wide := fun g e => valsOf 16 Q0 (k.2.W (Fintype.equivFin _ n) g e)
/-- The total of the toss that the first honest party opens. It adds the piece of that party, the pieces of the other
honest parties, and the pieces of the corrupt old parties. The pieces of the corrupt old parties are read from their
commitments with the trapdoor secrets of the store. -/
def Supply.total (k : Supply D G) (m : Lead G) : Piece := m.y.1 + m.rest +
  ∑ i ∈ m.d.1.old ∩ G.C, piece (LatticeCommit.read ((k.1.ring m.source.slot).2 i) (entry m.e (m.d.2.getLast?.elim [] (·.aux i)))).list
/-- The block `b`, with the commitment keys and escrow matrices of moment `m` at the places of the new committee. -/
def Supply.block (k : Supply D G) (m : Lead G) (b : Block) : Block :=
  (fun x => if h : ∃ j ∈ m.d.1.new, place false j = x then cellsOf ((k.1.ring (Source.string 0 m.n).slot).1 h.choose) else b.1 x,
    fun x => if h : ∃ j ∈ m.d.1.new, rank j = x then k.wide (.row m.n h.choose) else b.2.1 x, b.2.2)
/-- The values of G that the layer has set, by seed. It also holds a bit that is set when a total meets a seed that
already has a value. -/
abbrev Written := (Option Piece → Option Block) × Bool
/-- The values of G before any moment. Under the empty seed, it holds the commitment keys of the store, the escrow
matrices at the constant places and the public elements. Under any other seed, it holds nothing, and the bit starts
clear. -/
def Supply.first (k : Supply D G) : Written := let s := k.2
  (fun x => if x = none then some (fun x => cellsOf (k.1.fixed.1 x), fun x => k.wide (.inl x), fun i => valsOf 1 Q (s.a i),
    fun r => valsOf 1 Q (s.ka r), valsOf 1 Q0 s.ca, valsOf 1 Q0 s.cb, valsOf 1 Q s.cm, fun i e => valsOf 16 Q0 (s.Ae i e)) else none, false)
/-- Sets G at the total of moment `m` to a uniform block, with the keys and escrow matrices of the moment placed at the
new committee. It sets the bit if the layer had already set G at that total. -/
def Supply.write (k : Supply D G) (m : Lead G) (T : Written) : PMF Written := (unif Block).map fun b =>
  (Function.update T.1 (some (k.total m)) (some (k.block m b)), T.2 || (T.1 (some (k.total m))).isSome)

/-- The replies of G. It returns a value at the point of a toss, and a block under the empty seed or under a seed. -/
abbrev Cell2 (G : Setup) : Point G ⊕ Option Piece → Type := Two (fun _ => Val G) fun _ => Block
/-- A layer that answers each input of G with an independent uniform value. It passes the result of the game on unchanged. -/
def oracles (G : Setup) (κ : Type) : Layer κ (Cell2 G) Bool κ Nothing Bool where
  σ := Unit
  Z := Point G ⊕ Option Piece
  V := Cell2 G
  ν := laws (fun _ => unif _) fun _ => unif _
  first i := pure (i, ())
  host x u := (·, u) <$> call (Sum.inr x)
  last b _ := pure b
variable (D) (K : Taking F α) (ρ : Rules G)
/-- The engine's steps and the game after the final check, as a layer over G. A run reads its elements when it starts. If
`k` gives a store, the constants come from that store and G is set at each moment with a number below `n`. In that
case, the adversary loses if a total meets an earlier one. -/
def layered (n : ℕ) (k : κ → M (Option (Supply D G))) : Layer F.I (Reply (F := upper F)) α κ (Cell2 G) Bool where
  σ := Book G (ComKeys G) × World G × K.σ × Option (Supply D G) × Written
  Z := K.Z
  V := K.V
  ν := K.ν
  first i := K.beside do
    let s ← draws (k i); let y ← K.init
    pure (y.1.2, .empty, ⟨[], [], [], []⟩, y.2, s, s.elim (fun _ => none, false) (·.first))
  host x t := (fun r : (Reply x × Book G (ComKeys G)) × World G × K.σ × Option (Supply D G) × Written => (r.1.1, r.1.2, r.2)) <$>
    let read (s : Option Piece) (T : Written) : Prog ((Point G ⊕ Option Piece) ⊕ K.Z) (Two (Cell2 G) K.V) Block :=
      (T.1 s).elim (call (R := Two (Cell2 G) K.V) (Sum.inl (Sum.inr s))) pure
    let step (s : Crs G) (y : Move (lower F (ComKeys G) Unit)) (w : World G × K.σ × Option (Supply D G) × Written) :=
      (fun r : (y.Reply × World G) × K.σ => (r.1.1, r.1.2, r.2, w.2.2)) <$>
        K.beside ((ofCoins (Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) y w.1)).serve K.around w.2.1)
    (layer (X := Unit) D name gate ρ.nb pledges x t.1).serve (fun
      | .move y, w => step noStr y w
      | .start j t s, w => do
        let c ← read none w.2.2.2
        let b ← match s with | .fixed _ => pure c | .string s _ => read (some s) w.2.2.2
        step (c.str b) (.start j t) w
      | .ask p, w => (·, w) <$> call (R := Two (Cell2 G) K.V) (Sum.inl (Sum.inl p))
      | .fix e d v, w => pure ((), w.1.fix e d v, w.2)
      | .last .., w => pure ((), w)
      | .block s, w => (·, w) <$> read s w.2.2.2
      | .ring (.fixed b), w => (fun y => ((y.keys b, y.keys b), w)) <$> read none w.2.2.2
      | .ring (.string s _), w => (fun y => ((y.keys false, y.keys false), w)) <$> read (some s) w.2.2.2
      | .lead m, w => match w.2.2.1 with
        | some s => if m.Keys ∧ m.n < n then (fun T => (m.y, w.1, w.2.1, w.2.2.1, T)) <$> sample (s.write m w.2.2.2) else pure (m.y, w)
        | none => pure (m.y, w)) t.2
  last a t := (· && !t.2.2.2.2.2) <$> K.beside (K.last a t.2.2.1)
/-- The game of `layered`, with G as uniform oracles. -/
def text (n : ℕ) (k : κ → M (Option (Supply D G))) := (layered D name gate K ρ n k).comp (oracles G κ)
def entire : Game F.I (Reply (F := upper F)) α := text D name gate K ρ 0 fun _ => pure none

/-- A move of the game on `E`, as a move of the game on the coordinator's face of `E`. -/
def coordinatorMove {E : Face G} : (x : Move E) → Prog (Move (coordinator E)) Move.Reply x.Reply
  | .base y => call (R := Move.Reply) (Move.base (F := coordinator E) (.inl y))
  | .start j t => call (R := Move.Reply) (Move.start (F := coordinator E) j t)
  | .audit c => call (R := Move.Reply) (Move.audit (F := coordinator E) c)
  | .coin e d => call (R := Move.Reply) (Move.coin (F := coordinator E) e d)
  | .pass c v => call (R := Move.Reply) (Move.pass (F := coordinator E) c v)
  | .reply c r held off => call (R := Move.Reply) (Move.reply (F := coordinator E) c r held off)
  | .look => call (R := Move.Reply) (Move.look (F := coordinator E))
/-- A layer in front of the game with ideal tosses 1 to 3 and a toss 4 that the coordinator names. It commits and opens
for honest parties on the keys of the store, and it answers G itself. When the first honest party opens a piece, it
reads the ideal toss and sets G at the point of the toss, and at a moment also at the total. It names toss 4 to the
game below, and it passes a call of the final check on only if the keys suit the task. -/
def plain : Layer F.I (Reply (F := upper F)) α ((Store D G × F.I) × Crs (naming D G).N)
    (Move.Reply (F := coordinator (lower F (Slot G) (Store D G)))) α where
  σ := Supply D G × Book G (Slot G) × (Point G → Option (Val G)) × Written
  Z := Point G ⊕ Option Piece
  V := Cell2 G
  ν := laws (fun _ => unif _) fun _ => unif _
  first i := pure (i.1.2, (i.1.1, i.2), .empty, fun _ => none, Supply.first (i.1.1, i.2))
  host x t := (fun r : (Reply x × Book G (Slot G)) × (Point G → Option (Val G)) × Written => (r.1.1, t.1, r.1.2, r.2)) <$>
    (layer (X := Store D G) D name gate nb pledges x t.2.1).serve (fun
      | .move (.pass c v), T => do
        let y : List (Party G × Digest G × Option Echo) ← call (Sum.inl Move.look)
        if ∃ z ∈ y[c]?, Suits z.2.1.1 v.2 then (·, T) <$> (coordinatorMove (.pass c v)).via fun z => call (Sum.inl z)
        else pure (none, T)
      | .move y, T => (·, T) <$> (coordinatorMove y).via fun z => call (Sum.inl z)
      | .start j t _, T => (·, T) <$> call (R := Two Move.Reply (Cell2 G)) (Sum.inl (Move.start j t))
      | .ask p, T => (·, T) <$> (T.1 p).elim (call (Sum.inr (Sum.inl p))) pure
      | .fix e _ v, T => if e = .four then (fun _ => ((), T)) <$> call (Sum.inl (Move.base (Sum.inr (some v.2))))
        else pure ((), T)
      | .last .., T => pure ((), T)
      | .block s, T => (·, T) <$> (T.2.1 s).elim (call (Sum.inr (Sum.inr s))) pure
      | .ring s, T => pure (((t.1.1.ring s.slot).1, s.slot), T)
      | .lead m, T => do
        let v : Option (Val G) ← call (Sum.inl (Move.coin m.e m.d))
        let z ← sample (unif (Val G))
        let W ← if m.Keys then sample (t.1.write m T.2) else pure T.2
        pure (m.y, v.elim T.1 fun v => Function.update T.1 (name m.d.near, m.e, t.1.total m) (some (m.e.mix v z)), W)) t.2.2
  last a _ := pure a

variable (A : F.I → Prog (Act (upper F)) Reply α)
/-- The commitment part of the loss to trapdoors. It counts one game for each place in `D` at the constants, and one game
for each of 256 places at each of the R moments. Each game adds the learning bound with parameters 64, p, 6 and 142
for an adversary in that game. The constants and each moment add 256 / 2^431 once. -/
def trapdoorTerm : ℝ := (∑ c ∈ D, learning 64 p 6 142
      ((text D name gate K ρ 0 fun x => some <$> supply D (store D (challenged (G := numbers D) c x) fun _ => comKeys 0)).run A) +
    256 / 2 ^ 431) + ∑ n ∈ range G.R, (∑ c : Fin 256, learning 64 p 6 142
      ((text D name gate K ρ (n + 1) fun x => some <$> supply D (upTo D n (challenged (G := numbers univ) c x))).run A) + 256 / 2 ^ 431)
def swapping (G : Setup) (nb : ℕ) : ℝ := 2 * (G.R ^ 2 + 3 * nb) * (G.R + 2) * 256 / 2 ^ 257
/-- The calls that count as oracle calls. These are the calls of the oracles `o` of the game after the final check, and
every call of G. -/
abbrev marks (o : F.Q → Bool) : Act (upper F) → Bool := Act.isOra (F := upper F) (Sum.elim o fun _ => true)
def Committed : Prop := ∀ (G : Setup) (F : Face G) (α : Type) D name gate (K : Taking F α) (ρ : Rules G) (o : F.Q → Bool) A
  (v : Gains) M, G.Ok → ρ.Ok → Narrow K → (∀ k : Store D G, (pulled K Store.ring (pure k)).IdealRules ρ.lay) →
  K.ideal.Profile (o ·.1) (fun _ => false) (fun _ => 1) → v.Bounds (marks o) A → Sends (marks o) A M →
  Near ((entire D name gate K ρ).chance A)
    ((game (naming D G) ρ (coordinated (pulled K Store.ring (withTrapdoors D)))).chance ((plain D name gate ρ.nb).run A))
    (G.R * max 0 (v.freshX 1 (2 * M + 4) 1 (1 / 2 ^ 512)) + max 0 (v.freshX 1 (M + 2) (3 * ρ.nb) (1 / 2 ^ 512)))
    (trapdoorTerm D name gate K ρ A + swapping G ρ.nb + G.R * max 0 (v.freshE 1 (2 * M + 4) 1 (1 / 2 ^ 512)) +
      max 0 (v.freshE 1 (M + 2) (3 * ρ.nb) (1 / 2 ^ 512)) + (G.R ^ 2 + 9 * ρ.nb ^ 2) / 2 ^ 512)
def Named : Prop := ∀ (G : Setup) D, G.Ok → (naming D G).Ok
def Passing : Prop := ∀ (G : Setup) (F : Face G) (α : Type) D name gate nb (o : F.Q → Bool),
  let L := plain (F := F) (α := α) D name gate nb
  let o₂ := Move.isOra (F := coordinator (lower F (Slot G) (Store D G))) (Sum.elim (fun y => o y.1) fun _ => false)
  (∃ ans, L.Reads (marks o) o₂ (·.2.2) ans (max · 1)) ∧ L.Steps (marks o) (Sum.elim o₂ fun _ => true) (fun _ => True) 1 ∧
  L.Steps (marks o) (onBelow (!o₂ ·)) (fun _ => True) 5
def Swaps : Prop := ∀ (G : Setup) (F : Face G) (α : Type) D name gate (K K' : Taking F α) (ρ : Rules G) A,
  (∀ B, (Game.on K.ν K.init K.around K.last).chance B = (Game.on K'.ν K'.init K'.around K'.last).chance B) →
  (entire D name gate K ρ).chance A = (entire D name gate K' ρ).chance A
end MoulinUnaided.Whole.CrsLayer
