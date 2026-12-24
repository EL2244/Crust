import Sylvanite.Witness.TokDesk.Kinds
/-! The attacks, as lists of moves. Clients 0 and 1; times in seconds; noon of day `d` is `noon d`. -/
namespace Sylvanite.Tok.Desk.Weak
open Aeneas Aeneas.Std

def noon (d : ℕ) : Swap lists := tick (d * day + 43200)
def both (lead : Fin 3001 := 0) (failures := 8#usize) : List (Swap lists) := [join 0 0 failures, join 1 lead failures]
/-- On day `d`, both fill cell 0, with objects `h` and `h + 1`. -/
def fills (d h : ℕ) (key : Option Byte) := noon d :: fill 0 h 0#u8 (d * day) key ++ fill 1 (h + 1) 0#u8 (d * day) key
/-- A refill whose answer is wrong, and one that is refused. -/
def wrong (n h : ℕ) (cell : U8) (date : ℕ) (key : Option Byte) := begins n h cell date key ++ issue h 1 :: next h
def denied (n h : ℕ) (cell : U8) (date : ℕ) (key : Option Byte) := begins n h cell date key ++ refuse h :: next h 3

/-- Different histories: client 0 has filled and spent for a day more, had a wrong answer, and its clock differs. -/
def past := both 600 ++ noon 0 :: fill 0 1 0#u8 0 (some 3) ++ wrong 0 2 1#u8 0 none ++ noon 1 :: visit 0 3 111 ++
  fill 0 4 0#u8 day none ++ fill 1 5 0#u8 day (some 3) ++ [noon 2]

def demandingRun := both ++ noon 0 :: denied 0 1 0#u8 0 (some 3) ++ .visits 0 1 1 :: knock 0 2 111 ++ next 2 2 ++ file 2 0 :: next 2 5
def keyGatedRun := both ++ fills 9 1 (some 3) ++ noon 10 :: fill 0 3 0#u8 (10 * day) (some 4) ++ .visits 0 1 1 :: knock 0 4 111 ++ next 4 3
def countGatedRun := both ++ fills 0 1 (some 3) ++ noon 1 :: wrong 0 3 1#u8 day none ++ .visits 0 1 1 :: knock 0 4 111 ++ next 4 3
def taggedFill (n h : ℕ) := opens n h 1#u8 0#u8 ++ next h ++ file h (4 * day) :: next h 6 ++ pk h 3 :: next h 3 ++ issue h :: next h 6
/-- The mark is set on day 0 and read on day 5. -/
def taggedRun := both ++ noon 0 :: opens 0 1 1#u8 0#u8 ++ next 1 ++ file 1 1 :: next 1 ++ opens 1 2 1#u8 0#u8 ++ next 2 ++ file 2 2 :: next 2 ++
  noon 4 :: taggedFill 0 3 ++ taggedFill 1 4 ++ [noon 5, .visits 0 1 1] ++ knock 0 5 111 ++ next 5 3
def openingRun := both ++ noon 0 :: knock 0 1 113 ++ next 1 2 ++ [noon 5, .rest 0 1] ++ begins 0 2 0#u8 (5 * day) (some 3) ++ next 2
def repeatingRun := both ++ fills 0 1 (some 3) ++ noon 1 :: visit 0 3 111 ++ .visits 0 1 1 :: visit 0 4 111 ++ (knock 0 4 111).tail ++ next 4 2
def oneShelfRun := both ++ fills 0 1 (some 3) ++ [noon 1, .visits 0 1 1] ++ knock 0 3 111 ++ next 3 ++ fill 0 4 0#u8 day none ++ next 3
def keepingRun := both ++ noon 0 :: fill 0 1 0#u8 0 (some 3) ++ [noon 4, .visits 0 1 1] ++ visit 0 2 111
def hastyRun := both ++ [noon 0, .visits 0 1 1] ++ fill 0 1 0#u8 0 (some 3) ++ visit 0 2 111
/-- The wallet is read first, and there is no bar. -/
def thriftyFill (n h date : ℕ) (key : Option Byte) := opens n h 1#u8 0#u8 ++ next h 2 ++ file h date :: next h 4 ++
  key.elim [] (fun b => pk h b :: next h) ++ next h 2 ++ issue h :: next h 5
def thriftyRun := both ++ noon 0 :: thriftyFill 0 1 0 (some 3) ++ thriftyFill 1 2 0 (some 3) ++ noon 1 :: visit 1 3 111 ++
  .rest 0 1 :: (thriftyFill 0 4 day none).take 11
def punctualRun := both ++ tick (9 * day + 4000) :: fill 0 1 0#u8 (9 * day) (some 3) ++ noon 9 :: fill 1 2 0#u8 (9 * day) (some 4) ++
  [noon 10, .visits 0 1 1] ++ visit 0 3 111
def loyalRun := both ++ noon 9 :: fill 0 1 0#u8 (9 * day) (some 3) ++ noon 10 :: fill 0 2 0#u8 (10 * day) none ++
  fill 1 3 0#u8 (10 * day) (some 4) ++ [noon 11, .visits 0 1 1] ++ visit 0 4 111
/-- The answer is held back until the tokens' period. -/
def timelessRun := both ++ noon 0 :: begins 0 1 0#u8 0 (some 3) ++ [noon 1, .visits 0 1 1] ++ issue 1 :: next 1 3 ++ visit 0 2 111
def freeBegins (n h : ℕ) (cell : U8) (date : ℕ) (key : Option Byte) :=
  opens n h 1#u8 cell ++ next h ++ file h date :: next h 3 ++ key.elim [] (fun b => pk h b :: next h)
/-- One refill reads the count, another runs whole, and the first swaps. -/
def unleasedRun := both ++ noon 0 :: freeBegins 0 1 0#u8 0 (some 3) ++ next 1 2 ++ issue 1 1 :: freeBegins 1 2 0#u8 0 (some 3) ++ next 2 2 ++
  refuse 2 :: next 2 2 ++ [noon 3, .rest 0 1] ++ freeBegins 0 3 0#u8 (3 * day) none ++ next 3 ++
  freeBegins 0 4 1#u8 (3 * day) none ++ next 4 2 ++ refuse 4 :: next 4 2 ++ next 3
/-- At 23:40 both clocks agree on the day; five minutes before midnight they do not. -/
def eagerRun := both 600 ++ noon 0 :: denied 0 1 0#u8 0 (some 3) ++ denied 1 2 0#u8 0 (some 3) ++ [.rest 0 1, tick (day - 300)] ++
  begins 0 3 0#u8 day none
def clockedRun := both 600 ++ [noon 8, .rest 0 1] ++ (begins 0 1 0#u8 (day + 43500) none).take 9
def datelessRun := both ++ noon 10 :: (fill 0 1 0#u8 0 (some 3)).set 3 (q (.go 1 (reply (.Bytes (bytes (be 8 0 ++ older.json)))))) ++
  fill 1 2 0#u8 (10 * day) (some 4) ++ [noon 11, .visits 0 1 1] ++ visit 0 3 111
def crampedRun := both 0 1#usize ++ noon 0 :: wrong 0 1 0#u8 0 (some 3) ++ denied 1 2 0#u8 0 (some 3) ++ .rest 0 1 :: begins 0 3 1#u8 0 none
def tellingRun := both ++ noon 0 :: wrong 0 1 0#u8 0 (some 3) ++ denied 1 2 0#u8 0 (some 3) ++ .rest 0 1 :: begins 0 3 1#u8 0 none
def lockedRun := both ++ fills 0 1 (some 3) ++ [noon 1, .visits 0 1 1] ++ begins 0 3 0#u8 day none ++ visit 0 4 111
def stickyRun := both ++ noon 0 :: (begins 0 1 0#u8 0 none).take (3 + 3) ++ [noon 5, .rest 0 1] ++ (begins 0 2 0#u8 (5 * day) none).take 9
def twiceRun := both ++ fills 0 1 (some 3) ++ noon 1 :: visit 0 3 111 ++ .visits 0 1 1 :: visit 0 4 111
def bareRun := both ++ fills 0 1 (some 3) ++ [noon 1, .visits 0 1 2] ++ visit 0 3 111

/-! Each part of the state is needed in the tests. -/
def triedRun := both ++ noon 0 :: denied 0 1 0#u8 0 (some 3) ++ denied 1 2 1#u8 0 (some 3) ++ .rest 0 1 :: begins 0 3 0#u8 0 none
def keptRun := both ++ noon 0 :: denied 0 1 0#u8 0 (some 3) ++ [noon 1, .rest 0 1] ++ (begins 0 2 0#u8 day none).take 9
def leaseRun := both ++ noon 0 :: (begins 0 1 0#u8 0 none).take (3 + 3) ++ .rest 0 1 :: (begins 0 2 0#u8 0 none).take 9
def nextRun := both ++ noon 0 :: fill 0 1 0#u8 0 (some 3) ++ denied 1 2 0#u8 0 (some 3) ++ [.rest 0 1, noon 1] ++ visit 0 3 111
def nowRun := both ++ noon 0 :: fill 0 1 0#u8 0 (some 3) ++ [noon 1, .visits 0 1 1] ++ visit 0 2 111
/-- The lead shows at the opening and closing of the time for refills, and at the turn of the period. -/
def openRun := both 600 ++ [noon 0, .rest 0 1, tick (day + 3300)] ++ (begins 0 1 0#u8 day none).take 9
def closeRun := both 600 ++ [noon 0, .rest 0 1, tick (2 * day - 7500)] ++ (begins 0 1 0#u8 day none).take 9
def turnRun := both 600 ++ fills 0 1 (some 3) ++ [.rest 0 1, tick (2 * day - 300)] ++ visit 0 3 111

/-! Objects that overlap. One belongs to client `n` and acts while an object of client 0 waits (in `peekRun`, before it starts);
the last step is of client 0. -/
def forget (n h : ℕ) (shelf : U8) := opens n h 3#u8 shelf ++ next h 3
def takeRun (n : ℕ) := both ++ fills 0 1 (some 3) ++ noon 1 :: knock 0 3 111 ++ next 3 ++ visit n 4 111 ++ next 3
def peekRun (n : ℕ) := both ++ noon 0 :: (begins n 1 1#u8 0 none).take (3 + 3) ++ (begins 0 2 0#u8 0 none).take 5
def holdRun (n : ℕ) := both ++ noon 0 :: (begins 0 1 0#u8 0 none).take 5 ++ denied n 2 1#u8 0 (some 3) ++ next 1
def markRun (n : ℕ) := both ++ noon 0 :: (begins 0 1 0#u8 0 none).take 4 ++ denied n 2 1#u8 0 (some 3) ++ next 1 4
def barRun (n : ℕ) := both ++ noon 0 :: begins 0 1 0#u8 0 (some 3) ++ forget n 2 0#u8 ++ issue 1 :: next 1 2
def addRun (n : ℕ) := both ++ noon 0 :: begins 0 1 0#u8 0 (some 3) ++ issue 1 :: next 1 2 ++ forget n 2 1#u8 ++ next 1 4
def clearRun (n : ℕ) := both ++ fills 0 1 (some 3) ++ noon 1 :: opens 0 3 3#u8 1#u8 ++ next 3 2 ++ visit n 4 111 ++ next 3

/-- A refill that has posted; the three shelves are forgotten, each in `x` steps; the refill goes on. -/
def forgetRun (x : ℕ) := join 0 :: noon 0 :: begins 0 1 0#u8 0 (some 3) ++ opens 0 2 3#u8 0#u8 ++ next 2 x ++ opens 0 3 3#u8 1#u8 ++ next 3 x ++
  opens 0 4 3#u8 2#u8 ++ next 4 x ++ issue 1 :: next 1 6 ++ noon 1 :: visit 0 5 111
def unbarredRun := join 0 :: noon 0 :: opens 0 1 1#u8 0#u8 ++ next 1 ++ file 1 0 :: next 1 4 ++ pk 1 3 :: next 1 3 ++ (forgetRun 2).drop 15
def fetchingRun := join 0 :: noon 0 :: knock 0 1 111

end Sylvanite.Tok.Desk.Weak
