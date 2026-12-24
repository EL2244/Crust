import Refine.ChainBoard.Statement
import Rust.Std.SpecFuns

/-!
# The premises can be met, and the checks refuse

Four parties run a session from height 10 with windows of two heights, under a plan with one keyed view. The outside
calls are stand-ins: hashes give zeros, and the verifier accepts all signatures or none. So the run shows that the
premises of the claims hold together and that the code passes through each stage. It shows nothing on signatures.
The last witness signs one entry with the crates' own ML-DSA.
-/

noncomputable section
namespace Refine.ChainBoard.Witness

open Aeneas Aeneas.Std chain_prepared Finset Spec Classical

def vec {T : Type} (l : List T) (h : l.length ≤ 2 ^ 32 - 1 := by simp) : alloc.vec.Vec T := .from l (h.trans Rust.usize_big)
def empty : Slice U8 := (vec []).slice
def height (k : ℕ) : U64 := ⟨BitVec.ofNat _ (10 + k)⟩
def noRoots : board.Roots := ⟨none, 0#u32, none⟩
def block (l : List board.Entry) (h : l.length ≤ 2 ^ 32 - 1 := by simp) : board.Record :=
  ⟨0#u64, 0#u64, vec [], noRoots, vec l h⟩

/-- A string with the length of a signature. -/
def sig : Slice U8 := (vec (List.replicate 3309 0#u8) (by decide +kernel)).slice
/-- Party j's post in round r, of step t. -/
def posted (r t j : U8) : board.Entry := .Post (.cast _ r) (.cast _ j) ⟨t, 100#u32, .repeat _ j⟩ sig
/-- The cover of a table that all four parties dealt, and a proof with the signers 1, 2 and 3. -/
def cover : Slice U8 :=
  (vec (List.replicate 96 0#u8 ++ 15#u8 :: List.replicate 496 0#u8) (by decide +kernel)).slice
def proof : Slice U8 :=
  (vec ([1#u8, 2#u8, 3#u8].flatMap fun j => j :: List.replicate 3309 0#u8) (by decide +kernel)).slice

/-- Round 1 takes two blocks. In round 2, the dealing, party 1 sends no receipt and party 2 lacks its part from party 1,
so heads runs to its deadline, party 1 shows, and the others hold the bundle. Round 3 waits for the root of the table,
round 4 holds the joins for keys, and round 5 ends with the root of the keys. -/
def blocks : ℕ → board.Record
  | 1 => block [posted 1#u8 1#u8 1#u8, posted 1#u8 1#u8 2#u8, posted 1#u8 1#u8 3#u8, posted 1#u8 1#u8 4#u8]
  | 2 => block [.Heads 1#u16 2#u16 15#u128 0#u128 sig, .Heads 1#u16 3#u16 15#u128 0#u128 sig,
      .Heads 1#u16 4#u16 15#u128 0#u128 sig]
  | 3 => block [posted 2#u8 2#u8 1#u8, posted 2#u8 2#u8 2#u8, posted 2#u8 2#u8 3#u8, posted 2#u8 2#u8 4#u8]
  | 4 => block [.Heads 2#u16 2#u16 15#u128 14#u128 sig, .Heads 2#u16 3#u16 15#u128 15#u128 sig,
      .Heads 2#u16 4#u16 15#u128 15#u128 sig]
  | 6 => block [.Show 2#u16 1#u16 9#u32 (.repeat _ 9#u8) sig]
  | 7 => block [.Bundles 2#u16 2#u16 1#u128 sig, .Bundles 2#u16 3#u16 1#u128 sig, .Bundles 2#u16 4#u16 1#u128 sig]
  | 13 => block [.Root (.repeat _ 0#u8) cover proof]
  | 14 => block [posted 4#u8 17#u8 1#u8, posted 4#u8 17#u8 2#u8, posted 4#u8 17#u8 3#u8, posted 4#u8 17#u8 4#u8]
  | 15 => block [.Heads 4#u16 2#u16 15#u128 0#u128 sig, .Heads 4#u16 3#u16 15#u128 0#u128 sig,
      .Heads 4#u16 4#u16 15#u128 0#u128 sig]
  | 16 => block [.Root (.repeat _ 1#u8) empty proof]
  | _ => block []

/-- The block of height 10 opens the session on the empty board, and gives the board b. -/
def Opens [Ext] (st : alloc.sync.Arc varve.setup.Setup) (b : board.Board) : Prop :=
  SetUp st.val ∧ st.val.n.val = 4 ∧
    board.Board.step ⟨noRoots, none⟩ 2#u64 (height 0) false (some st) (blocks 0) = .ok (some b)
/-- The test of the block r at height 10 + k + 1, on the board b. -/
def test [Ext] (b : board.Board) (k : ℕ) (r : board.Record) : Result (Option board.Board) :=
  board.Board.step b 2#u64 (height (k + 1)) false none r

/-- All parties but the first hold all data. -/
def held : Data := ⟨fun j _ => j ≠ 1, fun j _ _ => j ≠ 1⟩

/-- The sixteen blocks lie within the caps, read back from their bytes and pass the translated test. The premises of
Carried, Few, Truthful, Timely, Windows (from the opening, with m = 2 and c = 1) and TableWindows (m = 2) hold together,
and twelve blocks, which are six windows, pass before the first root. The boards pass through all stages, one stage
ends at its deadline, the post that owes a part counts, both roots are named, and a last block hands them on. On the
way the test refuses a second post in one place, a receipt for a head that nobody posted, one for a bundle that nobody
showed, and a join after the last root. If nobody held any data, a post that counts would not stand, so Holders needs
Truthful. -/
def Reaches : Prop := Wide → ∃ (X : Ext) (H : Calls), @CallsAre X.toVarveKeys H ∧
  ∃ st, ∃ (b : ℕ → board.Board) (c : ℕ → board.Session),
    let R := rulesOf st.val H
    let es := fun k => (record (blocks k)).entries
    let s := fun k => session H (c k)
    (∀ k, (record (blocks k)).Capped ∧
      ∃ v, form.Record.to_bytes (blocks k) = .ok v ∧ service.record v.slice = .ok (some (blocks k))) ∧
    Opens st (b 0) ∧ Ring st.val ∧ (∀ k ≤ 17, (height k).val = 10 + k) ∧
    (∀ k < 16, test (b k) k (blocks (k + 1)) = .ok (some (b (k + 1)))) ∧
    (∀ k ≤ 16, (b k).session = some (c k)) ∧ (c 16).round.val < 65535 ∧ Run R 2 10 16 es s ∧
    Few R {2, 3, 4} ∧ Truthful 16 es s {2, 3, 4} held ∧ Timely 2 10 16 es s {2, 3, 4} (· ∈ [1, 2, 4]) ∧
    (∀ k < 16, (∃ e ∈ es (k + 1), e.place = none) → 12 ≤ k ∧ 3 ≤ (s k).round) ∧
    (Ico 1 3).filter (BoundRound 16 s) = {2} ∧
    (List.range 17).map (fun k => ((s k).round, (s k).stage)) = [(1, .posts), (1, .heads), (2, .posts), (2, .heads),
      (2, .heads), (2, .shows), (2, .bundles), (3, .posts), (3, .posts), (3, .posts), (3, .posts), (3, .posts),
      (3, .posts), (4, .posts), (4, .heads), (5, .posts), (6, .posts)] ∧
    (s 4).since + 2 = 10 + 5 ∧
    (∃ counted ∈ (s 7).closed, (∀ j ∈ Icc 1 4, (counted j).isSome) ∧
      ∃ a ∈ counted 1, a.owed = {2} ∧ a.bundles = {2, 3, 4}) ∧
    (s 16).roots.table.isSome ∧ (s 16).roots.keys.isSome ∧ (s 16).Done ∧
    board.Board.step (b 16) 2#u64 (height 17) true none { block [] with next := (c 16).roots } =
      .ok (some ⟨(c 16).roots, none⟩) ∧
    test (b 0) 0 (block [posted 1#u8 1#u8 1#u8, posted 1#u8 1#u8 1#u8]) = .ok none ∧
    test (b 1) 1 (block [.Heads 1#u16 2#u16 31#u128 0#u128 sig]) = .ok none ∧
    test (b 6) 6 (block [.Bundles 2#u16 2#u16 2#u128 sig]) = .ok none ∧
    test (b 16) 16 (block [posted 6#u8 17#u8 1#u8]) = .ok none ∧
    ∃ counted ∈ (s 7).closed, ∃ a ∈ counted 2, ¬ Stands R {2, 3, 4} ⟨fun _ _ => False, fun _ _ _ => False⟩ a

/-- Under a verifier that accepts nothing, the session opens and the first block is refused. -/
def Refuses : Prop := Wide → ∃ (X : Ext) (H : Calls), @CallsAre X.toVarveKeys H ∧ (∀ k c m s, H.verify k c m s = false) ∧
  ∃ st b, Opens st b ∧ test b 0 (blocks 1) = .ok none

/-- Each block changes the board, and block 2 opens a session. A node writes the boards around block 2, joins and stops
before the chain's stores take the block. The next process picks the board before, takes the block again and does not
join. Then the stores are lost. The node begins again at height 0, writes at block 1 under the old mark, stops, starts
and passes block 2 with no join, while with the height in place of the mark it joins again. Another node walked to
height 3 and has passed a turn. It starts on the board of its tip, and does not start without its record. -/
def Restarts : Prop :=
  let enc := fun h => [h]
  (∀ h, h + 1 = 2 → enc (h + 1) ≠ enc h) ∧
    Reached enc (· = 2) 0 ⟨1, some ⟨2, 2, [1], [2]⟩, ⟨2, [1], 2⟩, [2]⟩ ∧
    Reached enc (· = 2) 0 ⟨2, some ⟨2, 2, [1], [2]⟩, ⟨2, [2], 2⟩, [2]⟩ ∧
    Reached enc (· = 2) 0 ⟨1, some ⟨1, 2, [0], [1]⟩, ⟨1, [1], 2⟩, [2]⟩ ∧
    (∀ mark, mark = 1 ∨ mark = 2 → ∃ r, Node.restart ⟨1, some ⟨1, mark, [0], [1]⟩, ⟨1, [1], 2⟩, [2]⟩ (0, [0]) = some r ∧
      ((r.written enc).joins (· = 2)).joined = if mark = 2 then [2] else [2, 2]) ∧
    ∃ n, Reached enc (· = 5) 3 n ∧ n.tip = 4 ∧ Knows enc 3 n.tip (0, [9]) ∧
      (∃ r, n.restart (0, [9]) = some r ∧ r.journal.board = enc 4) ∧ Node.restart { n with disk := none } (0, [9]) = none

/-- A key from a seed signs an entry under a set-up that is written out and lists this key. All premises of Passes are
met, the entry passes, and so does the block that holds it. -/
def Signing [Ext] : Prop := ∃ seed sk pk k st, ∃ (id : varve.setup.Identity), ∃ e coins e', SetUp st ∧
  varve.ext.lasting_pair seed = .ok (some (sk, pk)) ∧ varve.ext.lasting_key pk.slice = .ok (some k) ∧
  id.signing = sk ∧
  (∀ x ∈ (entry e).place, ((Rust.nats st.keys.parties.val).idxOf? x.2.2).bind (st.keys.keys.val[·]?) = some k) ∧
  (entry e).place.isSome ∧ board.Entry.sign e st id coins = .ok (some e') ∧ board.Entry.authentic e' st = .ok true ∧
  ∃ b b', Opens ⟨st⟩ b ∧ test b 0 (block [e']) = .ok (some b')
/-- This holds with any ML-KEM on the crates' own hashes and ML-DSA. -/
def Signs : Prop := Wide → ∀ kem, @Signing (running kem)

end Refine.ChainBoard.Witness
