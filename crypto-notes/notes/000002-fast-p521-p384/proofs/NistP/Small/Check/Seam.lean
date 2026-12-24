import NistP.Small.Check.Text
import NistP.Small.Check.Split
import NistP.Small.Check.Inverse
import NistP.Small.Check.Way
/-! # table and pick of the fields, as text: the driver and the places of entries (part of the statements), and the checks (not trusted: Small/Seam/Sound.lean) -/
namespace NistP.Small.Seam
open Isa Isa.Sym NistP.Word NistP.Small.Inv
open NistP.Edge (Program)
open NistP.Edge.Sym (Sum checkJob extract fnAt)

/-- A field: its file, the names of its run, table and pick, and whether secret entries lie in halves of words. -/
structure Field where
  file : String
  run : String
  table : String
  pick : String
  split : Bool := false

variable (D : Dump)

/-- The calls of table behind each run of the writer of comb i: x, n, count, offset of the table, first, size, secret. -/
def pieces (i : Nat) : List (List (List Nat)) :=
  let l := (D.writers.getD i []).foldr (init := ([], [])) fun | .run _, x => (x.2 :: x.1, []) | .table a, x => (x.1, a :: x.2)
  l.1.filter (!·.isEmpty)
def words (i : Nat) : Nat := (D.comb i).at'.getLastD 0
def size (i m : Nat) : Nat := ((D.comb i).at'.getD (m + 1) 0 - (D.comb i).at'.getD m 0) / D.form.entry
/-- Table, entry, half; last the start of a comb that is kept. -/
def places (i : Nat) : List (Nat × Nat × Nat) :=
  let n := (D.comb i).shape.count
  ((List.range n).flatMap fun m => (List.range (size D i m)).flatMap fun e => [(m, e, 0), (m, e, 1)]) ++ if i = 2 ∨ (D.comb i).shape.join ≠ 0 then [] else [(n, 0, 0), (n, 0, 1)]

/-- The calls of pick for two public combs, then for one, each with its start: x, n, count, size, first. -/
def picks : List (List Nat) :=
  let s := (D.comb 0).shape
  [2, 1].flatMap fun sides => let all := sides * s.count * s.columns
    (List.range (sides * s.count)).map (fun i => [16 + i * s.columns, 16 + all + i * s.columns, s.columns, size D 0 (i % s.count), i * s.columns]) ++
      if sides = 2 && D.top then [] else [[10 - 4 * sides, 11 - 4 * sides, 1, 1, all]]

def driver (F : Field) : String :=
  s!"#include \"{F.file}\"
static void tables(uint64_t *memory, uint64_t *t, const uint64_t *c, int n) \{
  for (int i = 0; i < n; i++, c += 7) {F.table}(memory, (vec)\{(int)c[0], (int)c[2]}, (vec)\{(int)c[1], (int)c[2]}, t + c[3], (int)c[4], (int)c[5], (int)c[6]);
}\n" ++ String.join ((List.range 4).flatMap fun i => (pieces D i).zipIdx.map fun (c, k) => Text.array s!"calls{i}_{k}" c.flatten ++
    s!"void fastp_tables{i}_{k}(uint64_t *memory, uint64_t *t) \{ tables(memory, t, calls{i}_{k}, {c.length}); }\n") ++
  String.join ((picks D).zipIdx.map fun (c, k) =>
    s!"void fastp_pick{k}(uint64_t *memory, const uint64_t *t) \{ {F.pick}(memory, (vec)\{{c[0]!}, {c[2]!}}, (vec)\{{c[1]!}, {c[2]!}}, t, {c[3]!}, {c[4]!}); }\n")

/-- Inputs: the memory, which is only read, and the tables of comb i.  Results: the tables. -/
def tablesSum (i k id : Nat) : Sum :=
  ⟨s!"fastp_tables{i}_{k}", [.arr 0 true false, .arr 1 true true], [⟨8, 8 * memoryWords, false⟩, ⟨8, 8 * words D i, true⟩], false, false, id, none⟩
/-- Inputs: the memory and one public table.  Results: the memory. -/
def pickSum (k id : Nat) : Sum :=
  ⟨s!"fastp_pick{k}", [.arr 0 true true, .arr 1 true false], [⟨8, 8 * memoryWords, true⟩, ⟨8, 8 * D.form.entry * ((picks D).getD k []).getD 3 0, false⟩], false, false, id, none⟩

/-- The field's structure names these functions. -/
def Field.named (F : Field) (P : Program) : Bool :=
  P.data.any fun d => (d.2.filterMap fun | .val 8 (.fn f) => some (f.stripPrefix "driver.c:") | _ => none) == [F.run, F.table, F.pick]

/-- In groups of g entries, the word with the low half of word j of entry i, of L words; the high half lies g / 2 words on. -/
def lowAt (g L i j : Nat) : Nat := g * (i / g * L + j) + i % g / 2

/-- The words of the tables in which an entry lies; if split, the low halves come from the first half of them and the high ones from the others. -/
def cells (split : Bool) (i : Nat) (x : Nat × Nat × Nat) : List Nat :=
  let (L, a) := (D.form.limbs, (D.comb i).at'.getD x.1 0)
  let half := (D.form.half a (size D i x.1) x.2.2).toArray
  if i = 0 then List.range' (a + D.form.entry * x.2.1 + x.2.2 * L) L
  else if split then [0, D.form.least / 2].flatMap fun k => (List.range L).map fun j => half.getD (lowAt D.form.least L x.2.1 j + k) 0
  else (List.range L).map fun j => half.getD ((x.2.1 / D.form.least * L + j) * D.form.least + x.2.1 % D.form.least) 0

/-- The element that a piece writes to a place. -/
def source (i : Nat) (c : List (List Nat)) (x : Nat × Nat × Nat) : Option Nat :=
  (c.find? fun a => a.getD 3 0 == (D.comb i).at'.getD x.1 0 && a.getD 4 0 ≤ x.2.1 && x.2.1 < a.getD 4 0 + a.getD 2 0).map fun a => a.getD x.2.2 0 + (x.2.1 - a.getD 4 0)

/-! ## References -/

/-- Also where the driver is one of two units -/
def rules : List Edge.Sym.Rule := Edge.Sym.smallRules ++ Edge.Sym.smallRules.map fun r => { r with name := "driver.c:" ++ r.name }
def base (P : Program) : Edge.Sym.Base := ⟨P.funcs, Edge.Sym.globsOf P.data 0, rules, 1000000⟩

def idFn (n : Nat) : Fn := ⟨n, [], nodes 0 n⟩
def joinFn (L b : Nat) : Fn := ⟨2 * L, (List.range L).map fun j => .cat [⟨.n j, 32 * b, 32⟩, ⟨.n (L + j), 32 * b, 32⟩], nodes (2 * L) L⟩
/-- Half h of the entry that the 16 bits from lo on of the last input name, in a table of 2^g entries. -/
def fetchFn (L g h lo : Nat) : Fn :=
  let n := 2 * L * 2 ^ g + 1
  ⟨n, .cat [⟨.n (n - 1), lo + 1, g⟩] :: (List.range L).map fun j => .sel (.n n) ((List.range (2 ^ g)).map fun e => .n (2 * L * e + h * L + j)), nodes (n + 1) L⟩
def signedFn (L g lo fetch flip : Nat) : Fn :=
  let n := 2 * L * 2 ^ g + 1
  ⟨n, [.app fetch (nodes 0 n) L, .cat [⟨.n (n - 1), lo, 16⟩], .app flip (nodes n (L + 1)) L], nodes (n + L + 1) L⟩
def compFn (n f k g l : Nat) : Fn := ⟨n, [.app f (nodes 0 n) k, .app g (nodes n k) l], nodes (n + k) l⟩

/-- After the parts canon (0), flip (1), neg (2) and others up to b: b the same words, b + 1 and b + 2 joins, then for 2^g entries four of each: x, n, n with its sign. -/
def refs (L b g : Nat) : List Fn :=
  [idFn L, joinFn L 0, joinFn L 1] ++ (List.range 4).map (fun q => fetchFn L g 0 (16 * q)) ++ (List.range 4).map (fun q => fetchFn L g 1 (16 * q)) ++
    (List.range 4).map fun q => signedFn L g (16 * q) (b + 7 + q) 1

def view (split : Bool) (b i base : Nat) (x : Nat × Nat × Nat) : Part :=
  ⟨if split ∧ i ≠ 0 then b + 1 + x.2.1 % 2 else b, (cells D split i x).map (base + ·), D.form.limbs⟩
def wanted (split : Bool) (b i : Nat) (c : List (List Nat)) (x : Nat × Nat × Nat) : Part :=
  match source D i c x with
  | some e => ⟨0, D.form.element e, D.form.limbs⟩
  | none => view D split b i memoryWords x

/-- A function with n inputs and k results: its results, seen through the parts l, are the parts r of its inputs; those outside of changed are the inputs, if that is given. -/
structure Sight where
  u : Sum
  (n k : Nat)
  (l r : List Part)
  changed : Option (List Nat)

def unchanged (l : List Nat) : List Atom → Nat → Bool
  | [], _ => true
  | a :: r, i => bif a.same (.n i) || l.contains i then unchanged l r (i + 1) else false
def beside (o : Nat → Atom) : List Part → List Part → List (Ask × Ask)
  | a :: l, b :: r => (⟨a.base, a.args.map o, a.width⟩, ⟨b.base, b.args.map .n, b.width⟩) :: beside o l r
  | _, _ => []
def Sight.ok (x : Sight) (laws : Trie Pair) (ws : List Way) (h : Rope × List Use) : Bool :=
  ws.any fun w => w.π.isEmpty && Nat.beq w.base x.n && Nat.beq w.outs.length x.k && (h.1.eats 0 x.k w.outs).isSome && x.changed.all (unchanged · w.outs 0) &&
    x.l.all (·.args.all (Nat.blt · x.k)) && x.r.all (·.args.all (Nat.blt · x.n)) && usesOk laws (every 255 w.rev 0 0 .nil) (beside h.1.get x.l x.r) h.2

def views (split : Bool) (b : Nat) : List (List ((Nat × Nat × Nat) × Part)) := (List.range 4).map fun i => (places D i).map fun x => (x, view D split b i 0 x)
def tablesSight (v : List (List ((Nat × Nat × Nat) × Part))) (i k : Nat) : Sight :=
  ⟨tablesSum D i k 0, memoryWords + words D i, words D i, (v.getD i []).map (·.2), (v.getD i []).map fun y => match source D i ((pieces D i).getD k []) y.1 with
    | some e => ⟨0, D.form.element e, D.form.limbs⟩
    | none => { y.2 with args := y.2.args.map (memoryWords + ·) }, none⟩

def written (c : List Nat) : List (Nat × Nat) := (List.range (c.getD 2 0)).flatMap fun j => [(j, 0), (j, 1)]
def pickSight (b k : Nat) : Sight :=
  let c := (picks D).getD k []
  let (L, g) := (D.form.limbs, (c.getD 3 0).log2)
  ⟨pickSum D k 0, memoryWords + 2 * L * 2 ^ g, memoryWords, (written c).map fun x => ⟨b, D.form.element (c.getD x.2 0 + x.1), L⟩,
    (written c).map fun x => ⟨b + 3 + 8 * x.2 + (c.getD 4 0 + x.1) % 4, List.range' memoryWords (2 * L * 2 ^ g) ++ [digitsAt + (c.getD 4 0 + x.1) / 4], L⟩,
    some ((written c).flatMap fun x => D.form.element (c.getD x.2 0 + x.1))⟩
/-- The tables of 2^g entries -/
def pickFits (g k : Nat) : Bool := ((picks D).getD k []).getD 3 0 == 2 ^ g && g ≤ 15 && D.form.entry == 2 * D.form.limbs
def withRefs (parts : Table) (g : Nat) : Table := parts ++ (refs D.form.limbs parts.length g).map some
def tablesCalls : List (Nat × Nat) := (List.range 4).flatMap fun i => (List.range (pieces D i).length).map (i, ·)
def sizes : List Nat := ((picks D).map fun c => (c.getD 3 0).log2).eraseDups
def pickCalls : List (Nat × Nat) := (List.range (picks D).length).map fun k => ((((picks D).getD k []).getD 3 0).log2, k)

/-- flip leaves alone or negates, by the lowest bit of its last input. -/
def flipOk (parts : Table) (L : Nat) : Bool :=
  (fnAt parts 1).any fun f => f.nIn == L + 1 && (fix f L 1 0 0).any (sameFn .nil 0 · ⟨L + 1, [], nodes 0 L⟩) &&
    (fix f L 1 1 0).any (sameFn (pickTable (fun _ => true) parts 0) 8 · ⟨L + 1, [.app 2 (nodes 0 L) L], nodes (L + 1) L⟩)

def field : String → Field
  | "ifma384" => ⟨"ifma.c", "fastp_run_ifma384", "table384", "pick384", false⟩
  | "ifma521" => ⟨"ifma.c", "fastp_run_ifma521", "table521", "pick521", false⟩
  | "ifma128384" => ⟨"ifma.c", "fastp_run_ifma128384", "table384", "pick384", false⟩
  | "ifma128521" => ⟨"ifma.c", "fastp_run_ifma128521", "table521", "pick521", false⟩
  | "avx2384" => ⟨"avx2.c", "fastp_run_avx2384", "table384", "pick384", true⟩
  | "avx2521" => ⟨"avx2.c", "fastp_run_avx2521", "table521", "pick521", true⟩
  | "sve384" => ⟨"neon.c", "fastp_run_sve384", "table384", "pick384s", true⟩
  | "sve521" => ⟨"neon.c", "fastp_run_sve521", "table521", "pick521s", true⟩
  | "neon384" => ⟨"neon.c", "fastp_run_neon384", "table384", "pick384s", true⟩
  | "neon521" => ⟨"neon.c", "fastp_run_neon521", "table521", "pick521", true⟩
  | "mulx384" => ⟨"p384.c", "fastp_run_mulx384", "table_x", "pick", true⟩
  | "words384" => ⟨"p384.c", "fastp_run_words384", "fastp_table384w", "pick", true⟩
  | "portable384" => ⟨"p384.c", "run", "table", "pick", false⟩
  | "portable521" => ⟨"p521.c", "run", "table", "pick", false⟩
  | "mulx521" => ⟨"p521.c", "fastp_run_mulx521", "table_x", "pick_x", false⟩
  | _ => ⟨"", "", "", "", false⟩

end NistP.Small.Seam
