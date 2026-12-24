import WordProgramProof.WordCompleteness
/-! TESTS on real BLAKE3 and SHA3 (evaluated, not proved): an honest 2-of-3 range of two cells meets EU.Ok for any txid; each listed theft breaks the named check or wire, and only that. -/
namespace LedgerRules.Safe.Test
open LedgerRules.ChainCircuits List TowerProofs.SlotPrograms
def nm (x : LedgerRules.ChainCircuits.Ck) : String := ((toString (repr x)).splitOn ".").getLast!.replace " " ""
def P : Par := { C := 4 }
def w (n : Nat) : W4 := ⟨.ofNat n, 7, 0, 1⟩
def o : Ops W4 := opsB 1 (w 0)
def ask (n : Nat) : W4 × W4 := (w (2 * n + 50), w (2 * n + 51))
def pol (t : UInt64) : Quo W4 := ⟨t, (range 3).map fun n => (w (n + 20), tkOf 1 (w 0) (ask n)), w 9⟩
def cell (t : UInt64) (j : Nat) (lo hi : UInt64) : W4 := openA (val o) P ((pol t).au o 4) (w (j + 30)) (w (j + 40)) (replicate 4 (w j)) lo hi
/-- cell j of a ring of n cells on the range lo..hi; s = who proves the two rows (below 3: a member, with its path) -/
def unit (t : UInt64) (n j : Nat) (lo hi : UInt64) (hd : Bool) (s : List Nat) (tx : W4 := w 99) : EU := let q := (j + n - 1) % n; let x : SPub W4 U := ⟨cell t j lo hi, .ofNat j, .z, cell t q lo hi⟩
  let a := fun k => (ask (s.getD k 0), w (k + 70 + s.getD k 0)); let row := fun k => { rowE o 4 (pol t) (fun _ => (a k).2) (s.getD k 0 % 3) with ws := [w (s.getD k 0 + 20), tkOf 1 (w 0) (a k).1, (a k).2] }
  ⟨{ x with m := tx }, (x, ⟨(pol t).au o 4, w (j + 30), w (j + 40), w (q + 30), w (q + 40), replicate 4 (w j), replicate 4 (w q), lo, hi, hd⟩, [headW o 4 (pol t), row 0, row 1]),
    fun k => cvOf 1 (w 0) (x.head (val o) .z ++ (range k).map fun k => ((a k).2, tkOf 1 (w 0) (a k).1)), tx, a⟩
/-- the parts of EU.Ok that fail -/
def bad (u : EU) : List String := ((u.i.cksE (val o) P 4).filter (!·.2.ok)).map (nm ·.1) ++ ([("lk", u.c 2 == cvOf 1 (w 0) (u.i.blocks (val o))), ("s", sOf 1 (w 0) o u.x == H3 1 (w 0) Ts [u.c 0, u.tx])] ++
  (range 2).map fun n => (s!"rw{n}", u.c (n + 1) == TowerProofs.SlotPrograms.step (u.c n) (u.a n).2 (tkOf 1 (w 0) (u.a n).1))).filterMap fun x => if x.2 then none else some x.1
def h := unit 2 2 0 0 2 true [0, 2]
def v := unit 2 2 0 0 2 true [7, 8]   -- rows of a thief
#guard bad h = [] ∧ bad (unit 2 2 1 0 2 false [7, 8]) = [] ∧ bad (unit 1 2 0 0 2 true [1, 8]) = [] ∧ bad { h with x.m := w 5, tx := w 5 } = []
#guard bad (unit 2 1 0 0 1 false [7, 8]) = ["sLo"]                       -- a ring with no head
#guard bad (unit 2 2 1 1 2 false [7, 8]) = ["sLo"] ∧ bad (unit 2 2 1 0 2 true [0, 2]) = ["slot41"] ∧ bad (unit 2 2 1 0 1 false [7, 8]) = ["sHi"]
#guard let u := unit 2 2 1 1 2 false [7, 8]; bad { u with i.2.1.lo := 0 } = ["sOpen", "slot40"]   -- a head that claims another range
#guard let u := unit 2 2 1 0 2 false [7, 8]; bad { u with i.2.1.zP := w 1 } = ["slot40"]
#guard bad (unit 0 2 0 0 2 true [7, 8]) = ["slot58"] ∧ bad (unit 3 2 0 0 2 true [0, 2]) = ["slot60"]   -- t = 0 still asks one member; t > r
#guard bad v = ["slot58", "slot58"] ∧ bad (unit 2 2 0 0 2 true [0, 8]) = ["slot58"] ∧ bad (unit 2 2 0 0 2 true [1, 1]) = ["slot59"] ∧ bad (unit 2 2 0 0 2 true [2, 0]) = ["slot59"]
#guard bad { h with i.2.2 := (unit 1 2 0 0 2 true [0, 2]).i.2.2 } = ["slot57"]   -- a lower threshold
#guard bad { v with i := h.i } = ["lk"]                                  -- the members' L over a thief's rows
#guard bad { v with i := h.i, c := fun k => if k = 2 then h.c 2 else v.c k } = ["rw1"] ∧ bad { h with a := fun k => if k = 0 then v.a 0 else h.a k } = ["rw0"]
#guard bad { unit 2 2 1 0 2 false [7, 8] with x := h.x } = ["s"]         -- the chain of another cell
#guard bad { h with x.m := w 5 } = ["s"] ∧ bad { h with i.1.m := w 5 } = ["lk"]   -- rows of another txid; m is tied to 0 by the chain alone
end LedgerRules.Safe.Test
