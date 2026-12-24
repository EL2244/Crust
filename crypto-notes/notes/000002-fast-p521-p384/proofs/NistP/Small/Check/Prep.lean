import NistP.Small.Check.Shim
import NistP.Small.Check.Chain
import NistP.Small.Check.Sizes
/-! # prepare_key and prepare_peer over the assembly: the entry and what stands for a run (part of the statements), and the check (not trusted: Small/Prep/Sound.lean) -/
namespace NistP.Small.Prep
open Isa NistP.Edge.Sym NistP.Small.Inv
open NistP.SmallBase.Trace (Sig RTree)
variable (D : Dump)

/-- fastp_prepare0 for a key, fastp_prepare3 for a peer (the numbers of their combs).  Inputs: nine words each for x and y, what the storage and the work area hold before, the seed.
Results: the tables, 17 words with the point that a key keeps or the seed that a peer keeps, a word that is not zero if later calls take the key or peer, and the status. -/
def entry (i : Nat) : Sum :=
  ⟨s!"fastp_prepare{i}", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (18 + Seam.words D i + 18 + givenWords + 4), false⟩, ⟨8, 8 * (Seam.words D i + 18), true⟩], false, true, 0, none⟩
def pointGiven : List Given := Dump.bytesGiven 0 3 D.form.size ++ Dump.bytesGiven 9 4 D.form.size
def seedAt (i : Nat) : Nat := 18 + Seam.words D i + 18 + givenWords
/-- The tables as functions 4 and 5 of Check/Shim are given them, here from word 0 on. -/
def tablesGiven (i : Nat) : List Given := if i = 0 then (Seam.publicGiven D (fun _ => 0) 2).filter (400 ≤ ·.input) else D.tablesGiven 0 (D.comb i)

/-- Run k of a writer: from the control word and the memory to the status and the memory. -/
def pieceSum (k id : Nat) : Sum :=
  ⟨s!"fastp_piece{k}", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (1 + memoryWords), false⟩, ⟨8, 8 * (1 + memoryWords), true⟩], false, false, id, none⟩
def control (id : Nat) : Sum := ⟨"fastp_control", [], [], false, true, id, none⟩

/-- PACE in call k -/
def paceAt (pace k : Nat) : Nat := pace + if k = 0 then 4 else 0

/-- The machine as the writer of comb i sees it: the k-th call, counted in W[22], has to bring the k-th program of the dump, apart from the memory, and
the constants (but those of free), which it keeps.  PACE (119), unless it is free, has to be pace, with COLD in the first call.  fastp_piece k outside gives all other words. -/
def shim (symbol : String) (i : Nat) (free : List Nat) (pace : Nat) : String :=
  let consts := (D.constants.zipIdx.filter (!(119 :: free).contains ·.2))
  let paced := (!free.contains 119).toNat
  let l := (D.pieces i).zipIdx
  "#include <string.h>
typedef void step(const uint64_t *in, uint64_t *out);
uint64_t fastp_control(void);
static void apart(uint64_t m[restrict MEMORY], const uint64_t *x) { (void)m, (void)x; }\n" ++ Text.array "values" (consts.map (·.1)) ++ Text.array "places" (Text.flatSpans (consts.map (·.2))) ++
  s!"static int piece(step *f, const uint64_t *wanted, int n, uint64_t pace, const uint64_t *program, uint64_t *m, uint64_t *W) \{
  uint64_t in[1 + MEMORY], out[1 + MEMORY];
  alike(program, wanted, n);
  holding(m, values, places, {(Text.spans (consts.map (·.2))).length});
  if ({paced} && m[PACE] != pace) __builtin_trap();
  in[0] = fastp_control();
  memcpy(in + 1, m, 8 * MEMORY);
  f(in, out);
  scattered(out + 1, values, places, {(Text.spans (consts.map (·.2))).length});
  if ({paced}) out[1 + PACE] = pace;
  W[22]++;
  memcpy(m, out + 1, 8 * MEMORY);
  return (int)out[0];
}\n" ++ String.join (l.map fun (x, k) => Text.array s!"piece{k}" x.1 ++ s!"step fastp_piece{k};\n") ++
  s!"int {symbol}(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out, uint64_t *W) \{\n  (void)tables, (void)in0, (void)in1, (void)out;
  if (apart(m, program), program[0] == 256) \{ /* END 1 alone (Wipes) */
    holding(m, values, places, {(Text.spans (consts.map (·.2))).length});
    if ({paced} && m[PACE] > 31) __builtin_trap();
    __builtin_memset(m, 0, 8 * FIELD_AT);
    return 0;
  }\n" ++
  String.join (l.map fun (x, k) => s!"  if (W[22] == {k}) return piece(fastp_piece{k}, piece{k}, {x.1.length}, {paceAt pace k}, program, m, W);\n") ++ "  __builtin_trap();\n}\n"

/-- The cells that pass from run to run: T0 to T3 and the elements. -/
def cells : List Nat := List.range' (slot 17) 40 ++ List.range' fieldAt (memoryWords - fieldAt)
/-- What is read after the runs, each group with the number of its run. -/
def wants (i : Nat) : List (Arg × Nat) := (D.pieces i).zipIdx.flatMap fun x => x.1.2.map (·, x.2)

/-! ## The check -/

def wordsOf (n : Nat) : List Atom := (List.range 9).map fun j => .c (.ofNat 64 (n / 2 ^ (64 * j)))

/-- The bytes of x and y, x, y, b, and whether x and y are below p. -/
def front (load below : Nat) : Fn :=
  let n := D.form.size
  let a := 18 + 2 * n
  ⟨18, [0, 1].flatMap (fun h => (List.range n).map fun j => .cat [⟨.n (9 * h + j / 8), 8 * (j % 8), 8⟩]) ++
    [.app (load + n) (nodes 18 n) 9, .app (load + n) (nodes (18 + n) n) 9, .app below (nodes a 9 ++ wordsOf D.consts.p) 10, .app below (nodes (a + 9) 9 ++ wordsOf D.consts.p) 10],
    nodes 18 (2 * n + 18) ++ wordsOf D.b ++ [.n (a + 27), .n (a + 37)]⟩
def frontWant : List Arg :=
  let n := 2 * D.form.size
  (List.range n).map (.bits · 0 8) ++ [0, 9, 18].map (fun k => .data 0 (number9 (n + k))) ++ [.data 0 [n + 27], .data 0 [n + 28]]
def frontTree (K : Consts) {α δ : Type} (S : Sig α δ) : RTree δ :=
  .ret [] ([3, 4].flatMap (fun h => (List.range K.size).map (S.call "items" · [S.inp h])) ++ [Expect.load S K 3, Expect.load S K 4, S.num K.b] ++
    [3, 4].map fun h => Expect.f S "below" [Expect.load S K h, S.num K.p])
def zeroFn (zero : Nat) : Fn := ⟨9, [.app zero (nodes 0 9) 1], [.n 9]⟩
def zeroTree {α δ : Type} (S : Sig α δ) : RTree δ := .ret [] [Expect.isZero S (S.inp 0)]
def spread (n : Nat) : Fn := ⟨17, (List.range n).map fun j => .cat [⟨.n (j / 8), 8 * (j % 8), 8⟩], nodes 17 n⟩

/-- The random scale, from the four words of the seed -/
def seedFn (load mark : Nat) : Fn :=
  ⟨4, (List.range 32).map (fun j => .cat [⟨.n (j / 8), 8 * (j % 8), 8⟩]) ++ [.app (load + 32) (nodes 4 32) 9, .app mark (nodes 36 9) 9], nodes 45 9⟩
def seedTree {α δ : Type} (S : Sig α δ) : RTree δ := .ret [] [Expect.seeded S true]

/-- From T.length on: canon, the 15 references of Check/Seam, and from 16 on these. -/
def extra (load below zero mark : Nat) : List Fn :=
  let (f, n) := (front D load below, 2 * D.form.size)
  [Seam.idFn 1, Seam.idFn 9, zeroFn zero, spread n, f.pick (List.range n), f.pick (number9 n), f.pick (number9 (n + 9)), f.pick (number9 (n + 18)), f.pick [n + 27], f.pick [n + 28], ⟨1, [.op .eqz (.n 0) (.c 0) (.c 0)], [.n 1]⟩, seedFn load mark, Seam.idFn 4]

abbrev Sites := List (Nat × Nat × List Atom)
/-- The calls of runs at the places that l lists: function, first result, arguments. -/
def sitesAt (parts : Isa.Sym.Trie Rev) (l : List (Nat × Nat)) : Sites := l.filterMap fun x =>
  match ((parts.get x.1).getD []).drop x.2 with
  | (i, .app f a k) :: _ => bif Nat.beq k (1 + memoryWords) then some (f, i, a) else none
  | _ => none
def site (s : Sites) (f : Nat) : Nat × List Atom := (s.lookup f).getD default
/-- The cells that pass are those of the run whose results begin at a. -/
def linked (a : Nat) (b : List Atom) : Bool :=
  (eat (.n (a + 1 + slot 17)) 40 0 (b.drop (1 + slot 17))).isSome && (eat (.n (a + 1 + fieldAt)) (memoryWords - fieldAt) 0 (b.drop (1 + fieldAt))).isSome
def chain (s : Sites) (r n : Nat) : Bool :=
  (List.range n).all (fun k => (s.lookup (r + k)).isSome) && (List.range (n - 1)).all fun k => linked (site s (r + k)).1 (site s (r + (k + 1))).2

/-- The place among the values that a writer shows of half h of entry e of table m. -/
def rank (i : Nat) (q : Nat × Nat × Nat) : Nat := 1 + (2 * (Expect.places (D.comb i).shape false ++ [((D.comb i).shape.count, 0)]).idxOf (q.1, q.2.1) + q.2.2)

/-- For each entry: the function that reads it with its places, the cells from which it is made, and the number of their run. -/
def entries (split : Bool) (t i : Nat) : List (Nat × List Nat × List Nat × Nat) :=
  let w := (wants D i).toArray
  (Seam.places D i).map fun q =>
    let v := Seam.view D split (t + 1) i 0 q
    let x := w.getD (rank D i q) (.const 0, 0)
    (v.base, v.args, x.1.cells, x.2)
def made (tab : List (Nat × List Nat × List Nat × Nat)) (limbs t r a : Nat) (o : Nat → Atom) (s : Sites) : List (Ask × Ask) :=
  tab.map fun e => let b := (site s (r + e.2.2.2)).1; (⟨e.1, e.2.1.map fun j => o (a + j), limbs⟩, ⟨t, e.2.2.1.map fun c => .n (b + 1 + c), limbs⟩)

/-- The numbers of the dump that the check needs -/
structure Sizes where
  (size limbs words seed pieces : Nat)
def sizes (i : Nat) : Sizes := ⟨D.form.size, D.form.limbs, Seam.words D i, seedAt D i, (D.pieces i).length⟩

/-- What has to be equal on a path; t: the length of the table, r: the number of the first run. -/
def pairs (z : Sizes) (tab : List (Nat × List Nat × List Nat × Nat)) (flip : Bool) (t r i : Nat) (π : List Bool) (o : Nat → Atom) (s : Sites) : List (Ask × Ask) :=
  let xy := nodes 0 18
  let first := site s r
  let given (k : Nat) : Ask := ⟨t + 17, (number9 (1 + slot k)).map (first.2.getD · (.c 0)), 9⟩
  let test (j : Nat) : Ask := ⟨t + 16, [o j], 1⟩
  (test 0, ⟨t + 24, xy, 1⟩) :: (if 2 ≤ π.length then [(test 1, ⟨t + 25, xy, 1⟩)] else []) ++
  (if 3 ≤ π.length then [(given 17, ⟨t + 21, xy, 9⟩), (given 18, ⟨t + 22, xy, 9⟩), (given 20, ⟨t + 23, xy, 9⟩), (if flip then { test 2 with f := t + 26 } else test 2, ⟨t + 18, nodes (first.1 + 1 + slot 20) 9, 1⟩)] else []) ++
  if π.all id then
    (if i = 0 then [(⟨t + 19, (List.range' (3 + z.words) 17).map o, 2 * z.size⟩, ⟨t + 20, xy, 2 * z.size⟩)] else
      [(given 19, ⟨t + 27, nodes z.seed 4, 9⟩), (⟨t + 28, (List.range' (3 + z.words) 4).map o, 4⟩, ⟨t + 28, nodes z.seed 4, 4⟩)]) ++ made tab z.limbs t r 3 o s
  else []

def paths : List (List Bool) := [[true, true, true], [true, true, false], [true, false], [false]]

/-- With flip, the third test is of a word that is zero if T3 is. -/
def flipped (flip : Bool) : List Bool → List Bool
  | [a, b, c] => [a, b, c != flip]
  | π => π

/-- The results by places, where the runs are, and the laws to use -/
structure Hints where
  rope : Rope
  n : Nat
  sites : List (Nat × Nat)
  uses : List Use
  deriving Inhabited

def wayOk (z : Sizes) (tab : List (Nat × List Nat × List Nat × Nat)) (laws : Isa.Sym.Trie Pair) (flip : Bool) (t r i : Nat) (π : List Bool) (w : Way) (h : Hints) : Bool :=
  let parts := every 255 w.rev 0 0 .nil
  let s := sitesAt parts h.sites
  let o := h.rope.over h.n w.outs
  let last := π.length + z.words + 17
  w.π == flipped flip π && (18 ≤ w.base && z.seed + 4 ≤ w.base) && (h.rope.eats 0 h.n w.outs).isSome && w.outs.length == last + 2 && chain s r (if π.all id then z.pieces else π.length / 3) &&
    o (last + 1) == .c (if π.all id then 0 else 1) && ((match o last with | .c v => (v != 0) == π.all id | _ => false) &&
      (π.all id || i == 0 || (List.range 4).all fun j => o (π.length + (z.words + j)) == .c 0)) &&
    usesOk laws parts (pairs z tab flip t r i π o s) h.uses
def waysOk (z : Sizes) (tab : List (Nat × List Nat × List Nat × Nat)) (inl : Isa.Sym.Trie Fn) (laws : Isa.Sym.Trie Pair) (t r i : Nat) (ws : List Way) (h : (Bool × List Hints) × List Pair) : Bool :=
  h.2.all (·.ok inl 8) && paths.all fun π => (ws.zip h.1.2).any fun x => wayOk z tab (adding laws 1000 h.2) h.1.1 t r i π x.1 x.2

/-- The dump lists for each entry the element from which it is made, and its tables are full. -/
def dumpOk (i : Nat) : Bool :=
  let w := (wants D i).toArray
  let s := (D.comb i).shape
  (0 < (D.pieces i).length && (s.count < 50 && (D.comb i).at'.length == s.count + s.starts + 1)) && D.form.entry == 2 * D.form.limbs && 2 * D.form.size ≤ 136 &&
  (Seam.places D i).all (fun q => match w[rank D i q]? with | some (.elem c l, _) => c == D.form.entryClass && l.length == D.form.limbs && l.all (· < memoryWords) | _ => false) &&
  (List.range (s.count + s.starts)).all fun m => decide (if m = s.count then 0 < Seam.size D i m else Seam.size D i m = 2 ^ (s.first (m + 1) - s.first m - 1)) && Seam.size D i m < 1000 &&
    ((D.comb i).at'.getD (m + 1) 0 - (D.comb i).at'.getD m 0) / 2 / D.form.limbs == Seam.size D i m

def table (T : Word.Table) (canon : Fn) (load below zero mark : Nat) : Word.Table :=
  T ++ (canon :: Seam.refs D.form.limbs (T.length + 1) 0 ++ extra D load below zero mark).map some
def outsides (r i : Nat) : List Sum := control r :: (List.range (D.pieces i).length).map fun k => pieceSum k (r + 1 + k)

def fits (A : SmallBase.Trace.Atoms) (lanes : List (Nat × Nat × List Lane)) (le : Nat → Nat → Bool) (given : List Given) (f : Fn) (want : List Arg)
    (E : Sig (Option SmallBase.Trace.Poly) (Option SmallBase.Trace.DT) → RTree (Option SmallBase.Trace.DT)) : Bool :=
  f.body.all (fun | .app g _ k => (lanes.lookup g).all (·.1 == k) | _ => true) &&
    onFn A le (fun g => ((lanes.lookup g).map (·.2)).getD []) (fun _ => true) true given f fun c => c.gives f.outs want (fun _ _ => false) (plainly A (E A.sig))

/-- What does not depend on the text.  T: the functions on numbers, with lanes for load + size, below and zero; canon: what table does to an element.  No atoms are needed. -/
def fieldOk (T : Word.Table) (canon : Fn) (lanes : List (Nat × Nat × List Lane)) (le : Nat → Nat → Bool) (load below zero mark i : Nat) : Bool :=
  (i == 0 || i == 3) && canon.outs.length == D.form.limbs && Word.wfTable 0 (table D T canon load below zero mark) &&
    fits {} lanes le (pointGiven D) (front D load below) (frontWant D) (frontTree D.consts) && fits {} lanes le [.data 0 (number9 0) 0] (zeroFn zero) [.data 0 [0]] zeroTree &&
      fits {} lanes le (Dump.bytesGiven 0 5 32) (seedFn load mark) [.data 0 (number9 0)] seedTree

end NistP.Small.Prep
