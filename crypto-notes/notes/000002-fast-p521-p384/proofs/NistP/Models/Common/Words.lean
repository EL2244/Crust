import Isa.Include
import NistP.Word.TableCheckSound
import NistP.Spec.P384

/-!
# Tables read from assembler files

`asm_words name "file.S" "label"` defines `name` as the 64-bit words of the data that follow the label, up to the next
label or directive. This parser is trusted in statements about "the tables of the file".
The definitions after it read numbers out of such words, in the layouts that several methods share.
-/
namespace NistP.Models
open Isa NistP.Word NistP.Sched

private def hexVal (s : String) : Option Nat :=
  if s.startsWith "0x" then
    (s.toList.drop 2).foldlM (fun a c =>
      if c.isDigit then some (16 * a + (c.toNat - 48))
      else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * a + (c.toNat - 87)) else none) 0
  else s.toNat?

/-- The bytes of a line of data. -/
private def lineBytes (l : String) : Option (List Nat) := do
  let ws := (l.replace "," " ").splitOn " " |>.filter (· ≠ "")
  let n ← [(".quad", 8), (".long", 4), (".short", 2), (".byte", 1)].lookup (ws.headD "")
  let vs ← ws.tail.mapM hexVal
  pure (vs.flatMap fun v => (List.range n).map fun i => v >>> (8 * i) % 256)

open Lean Elab Command in
elab "asm_words " n:ident file:str label:str : command => do
  let text := (← Isa.Core.readRelative #[file]).headD ""
  let rest := (text.splitOn "\n").dropWhile fun l => l ≠ label.getString ++ ":" ∧ l ≠ "FASTP_DATA " ++ label.getString
  let bytes := ((rest.tail.map lineBytes).takeWhile (·.isSome)).flatMap (·.getD []) |>.toArray
  if let some l := rest.tail.find? (lineBytes · |>.isNone) then
    unless l.endsWith ":" || l.startsWith "FASTP_" || l.startsWith "  .p2align" do throwError "not data: {l}"
  if bytes.size = 0 ∨ bytes.size % 8 ≠ 0 then throwError "no data at this label"
  let ws : List W := (List.range (bytes.size / 8)).map fun j =>
    BitVec.ofNat 64 ((List.range 8).foldl (fun a i => a + bytes[8 * j + i]! <<< (8 * i)) 0)
  discard <| liftCoreM <| Isa.Core.addList ((← getCurrNamespace) ++ n.getId) ws

/-- Words as one number, the lowest first. -/
def packWords : List W → Nat
  | [] => 0
  | w :: r => w.toNat + 2 ^ 64 * packWords r

/-- `n` blocks of 512 bytes from byte `start` (a multiple of 8) on. -/
def blocks (ws : List W) (start n : Nat) : List Nat := (rows 64 n (ws.drop (start / 8))).map packWords

/-- The `w` bytes at byte `off`, which lie in one block. -/
def readAt (bl : List Nat) (off w : Nat) : Nat := bl.getD (off / 512) 0 >>> (8 * (off % 512)) % 2 ^ (8 * w)

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- The `n` entries whose coordinate `c` is `f e c`. -/
def entriesOf (n : Nat) (f : Nat → Nat → Nat) : List (Int × Int) :=
  (List.range n).map fun e => ((f e 0 : Nat), (f e 1 : Nat))

/-- A table of `n` entries in planes of 32-bit words. For each coordinate: the low 32 bits of each of eight limbs of 48
bits, then the high 16 bits of two limbs together. -/
def dwordTable (ws : List W) (start n : Nat) : List (Int × Int) :=
  let bl := blocks ws start (96 * n / 512)
  entriesOf n fun e c => sumTo (fun j => 2 ^ (48 * j) *
    (readAt bl (4 * ((12 * c + j) * n + e)) 4 +
      2 ^ 32 * readAt bl (4 * ((12 * c + 8 + j / 2) * n + e) + 2 * (j % 2)) 2)) 8

/-- The coordinates that entry `i` of table `t` stands for. -/
def tabX (s : Scale) (ls : List (List (ℤ × ℤ))) (t i : ℕ) : P384.F := s.x P384 ((ls.getD t []).getD i (0, 0)).1

def tabY (s : Scale) (ls : List (List (ℤ × ℤ))) (t i : ℕ) : P384.F := s.y P384 ((ls.getD t []).getD i (0, 0)).2

/-- The lists hold the multiples of `H` that the tables `ts` name. -/
def Holds (ts : List Table) (H : P384.Point) (s : Scale) (ls : List (List (ℤ × ℤ))) : Prop :=
  ∀ t < ts.length, ∀ i < 2 ^ (ts.getD t default).low.length,
    IsAff ((ts.getD t default).entry i • H) (tabX s ls t i) (tabY s ls t i)

theorem holds_of_areCombs {ts s ls} {h : ℕ × ℕ} {H : P384.Point} (hH : IsAff H (h.1 : P384.F) (h.2 : P384.F))
    (e : areCombs params384 s h ts ls = true) : Holds ts H s ls := fun t ht i hi => by
  obtain ⟨h1, h2⟩ := areCombs_sound (C := P384) hH e t ht
  rw [← h1] at hi
  exact h2 i _ (by rw [List.getD_eq_getElem?_getD (l := ls.getD t []), List.getElem?_eq_getElem hi]; rfl)

/-- The coordinates of `G / 2`. -/
def halfG : ℕ × ℕ :=
  (0xd36fed39ca71063a5163e8119a37aff10f6b86d50f02f1d324238d2b090d80670849550566396ff5778738c0b39b107a,
   0xb93c19d47a47d0f22053470acdefe4b47d1f824e37023c92e0a8d7bcbe97bf52230d43e242acd9987e0304578c6551ae)

theorem exists_halfG : ∃ H : P384.Point, IsAff H (halfG.1 : P384.F) (halfG.2 : P384.F) ∧ (2 : ℤ) • H = P384.G :=
  isRoot_sound (C := P384) (d := 2) (by decide +kernel)

/-- Limbs that are stored with `2 ^ 47` added. -/
def biased : Scale :=
  let b : Int := -(sumTo (fun i => 2 ^ (48 * i + 47)) 8 : Nat)
  ⟨1, b, 1, b⟩

end NistP.Models
