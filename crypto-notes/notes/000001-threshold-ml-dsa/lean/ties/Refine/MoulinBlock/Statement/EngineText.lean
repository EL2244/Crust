import Refine.MoulinUnaided.Statement.EngineText
import Block.Engine.Statement.Party
/-! # The engine of a block between bytes and the model

Draws from streams, the elements of the reference string and the forms of fields are those of
Refine.MoulinUnaided.Statement.EngineText. This file restates what reads the caps on ciphertexts and pairs, the constants of a
block (section 3 of specs/moulin-block.md) or toss 1, which now also holds the public signs. -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Finset Common _root_.MoulinBlock.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream unpack Landed EngineStep)
open Refine.MoulinUnaided.Engine (coefs elem inTurn stream small chain secretsOf crsElem bit modOf forms field bt res single shifted
  lines residuesIn sumsIn)
open Refine.MoulinUnaided
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup} (H : Calls) (dk : Bytes)

/-- The draws of the upload, formed as in the model's program drawn. The loose values lo belong to the programs. -/
def drawnOf (j : Party G) (lo : Inputs) : FirstDraws G :=
  let s := secretsOf j fun title => small H dk title 0
  let cu (l : Fin 3) (d : Fin 8) := MoulinUnaided.Engine.interval H dk (9 * 2 ^ 152) "lane-interval" 0 (8 * l + d)
  let ga (l : Fin 3) (d : Fin 8) := chain H dk 51 1642492255488433999629502841505270534891003 "lane" 0 (8 * l + d)
  let u (c : Fin 36) := elem 128 (inTurn .Q1 4608 (stream H dk "gm" 0)) c
  let ln (c : ℕ) : ℤ := if c < 12 then 0 else nth (nth (fun l => moved (cu l + ga l) 0) ((c - 12) / 8)) ((c - 12) % 8)
  ⟨s.1, s.2, fun k => elem 1 (chain H dk 16 9062201101803 "nz" k) 0, fun _ => elem 1 (small H dk "e0" 0) 0,
    fun _ => elem 1 (small H dk "e1" 0) 0,
    fun i r => ![chain H dk 22 187917426909946968, chain H dk 5 5778, chain H dk 6 0] i "ym" i r,
    cu, fun c => u c + (ln c - co (u c) 0 : ℤ), lo⟩

/-- The reference string. -/
def strOf (seed : Option Bytes) : Crs G where
  a k := crsElem H .Q1 1 "ct" none k 0
  ka _ := crsElem H .Q2 1 "ka" none 0 0
  ca := crsElem H .Q3 1 "ca" none 0 0
  cb := crsElem H .Q3 1 "cb" none 0 0
  cm := crsElem H .Q1 1 "cm" none 0 0
  Ae i e := crsElem H .Q3 16 "ae" none i e
  W j g e := crsElem H .Q3 16 "w" seed (32 * (G.point j - 1) + g) e

/-! ## Toss 1 -/
/-- The signers by rising index. Place p is the p-th of them. -/
def signers (D : Scene G) : List (Party G) := D.t.old.sort (· ≤ ·)
/-- The number of the projected list that holds coefficient n of a column, and its place there, for T signers. -/
def place (T n : ℕ) : Column G → ℕ × ℕ
  | .ph k => (1, 16384 * k + n) | .sk => (2, n) | .uk => (2, 16384 + n) | .e0 _ => (2, 32768 + n) | .e1 _ => (2, 49152 + n)
  | .rk i e => (3, 12288 * i + 1024 * e + n / 16) | .e2 i e => (3, 12288 * i + 6144 + 1024 * e + n / 16)
  | .e3 g => (3, 12288 * T + 1024 * g + n / 16)
/-- Toss 1, from the streams f k k' of the toss. In the matrices the values 0 to 3 stand for the entries 0, 0, 1 and -1.
Direction a of the public signs reads the stream (64 + a, 0). -/
def coin1 (D : Scene G) (f : ℕ → ℕ → Stream) : Coin1 G :=
  (fun r s n => let c := place D.T n s; .ofNat 4 (2 * bit (f c.1 r) (2 * c.2) + bit (f c.1 r) (2 * c.2 + 1)),
    fun a i => f (64 + a) 0 i)

/-! ## Fields -/
/-- The bits of the three projections. -/
def prBits : ℕ → ℕ | 0 => 68 | 1 => 22 | _ => 23
/-- The fields of each step, for the count of opened slots and the counts of slots that each place is handed. -/
def shape (D : Scene G) (opened : ℕ) (held : List ℕ) : EngineStep → List Wire.Field :=
  let sum m n := field .summed (forms m n)
  let tail := [sum .Q3 32768, sum .Q3 16384, sum .Q3 5376]
  let claims := (List.range 36).map fun c => sum (modOf c) 128
  fun
  | .upload => field .listed (forms .Q3 6144) :: List.replicate D.L.cts (sum .Rest 16384) ++
      [sum .Q2 16384, sum .Q2 16384] ++ tail ++ [sum .Q1 5376]
  | .jointKey => [field .summed [⟨16384, 77, 0⟩]]
  | .multiply => field (.products opened held) [⟨16384 * D.L.pairs.length, bt D.T, 2 ^ bt D.T⟩] ::
      (List.range 3).map fun i => field .summed [⟨256, prBits i, 0⟩]
  | .commit => claims ++ field .listed (forms .Q3 6144) :: tail ++ field .summed [⟨16384, 71, 0⟩] :: claims
  | .respond => [field .listed [⟨6144, 14, 0⟩], field .summed [⟨16384, 14, 0⟩]]
/-- The bytes of the message m of place j in each step, field by field. -/
def sent (D : Scene G) (j : Party G) (m : Field G → O) (pr : Fin 3 → Fin 256 → ℤ) : EngineStep → List Bytes
  | .upload => let l := lines j (m <| .line ·)
    l.1 :: (List.range D.L.cts).map (fun k => single .Rest 1 (nth (m <| .ct ·) k)) ++
      [single .Q2 1 (m (.ka 0)), single .Q2 1 (m (.kb 0))] ++ l.2 ++ [res .Q1 128 42 (m <| .cm ·)]
  | .jointKey => [packed 77 16384 fun i => co (m (.line (.ko 0))) i / 2 ^ 41]
  | .multiply => ((List.range D.L.pairs.length).flatMap fun p => packed (bt D.T) 16384 (co (nth (m <| .x ·) p))) ::
      List.ofFn fun i : Fin 3 => shifted (prBits i) 256 (nth (pr i))
  | .commit => let l := lines j (m <| .tau ·)
    (List.ofFn fun c : Fin 36 => single (modOf c) 128 (m (.line (.cl c)))) ++ l.1 :: l.2 ++
      (packed 71 16384 fun i => co (m (.tau (.ko 0))) i / 2 ^ 47) ::
      List.ofFn fun c : Fin 36 => single (modOf c) 128 (m (.tau (.cl c)))
  | .respond => [shifted 14 6144 (coefs 16 (nth fun i => m (.z (.rk j i)))), shifted 14 16384 (co (m (.z .ck)))]

variable (D : Scene G) (l : Landed) (a : ℕ)
/-- The lines in a reply: Ua in field u, and Ub, Ca and Cb from field b on. -/
def linesIn (u b : ℕ) : Relation G → O
  | .ua i e => elem 16 (residuesIn .Q3 6144 (l.entry u ((signers D).idxOf i))) e
  | .ub g => elem 16 (residuesIn .Q3 32768 (l.common.getD b [])) g
  | .ca => elem 1 (residuesIn .Q3 16384 (l.common.getD (b + 1) [])) 0
  | .cb g => elem 128 (residuesIn .Q3 5376 (l.common.getD (b + 2) [])) g
  | _ => 0
/-- The elements in the reply l to a step whose fields start at number a. -/
def got : EngineStep → Field G → O :=
  let at' (i : ℕ) := l.common.getD (a + i) []
  let claim (b : ℕ) (c : Fin 36) := elem 128 (residuesIn (modOf c) 128 (at' (b + c))) 0
  fun
  | .upload, .line x => linesIn D l a (a + D.L.cts + 3) x
  | .upload, .ct k => if k ∈ D.cts then elem 1 (residuesIn .Rest 16384 (at' (1 + k))) 0 else 0
  | .upload, .ka _ => elem 1 (residuesIn .Q2 16384 (at' (D.L.cts + 1))) 0
  | .upload, .kb _ => elem 1 (residuesIn .Q2 16384 (at' (D.L.cts + 2))) 0
  | .upload, .cm g => elem 128 (residuesIn .Q1 5376 (at' (D.L.cts + 6))) g
  | .jointKey, .line (.ko _) => elem 1 (fun i => 2 ^ 41 * sumsIn D.T 77 16384 (at' 0) i) 0
  | .commit, .line (.cl c) => claim 0 c
  | .commit, .tau (.cl c) => claim 41 c
  | .commit, .tau (.ko _) => elem 1 (fun i => 2 ^ 47 * sumsIn D.T 71 16384 (at' 40) i) 0
  | .commit, .tau x => linesIn D l (a + 36) (a + 37) x
  | .respond, .z (.rk i e) => elem 16 (fun n => sumsIn 1 14 6144 (l.entry a ((signers D).idxOf i)) n - 2 ^ 13) e
  | .respond, .z .ck => elem 1 (fun n => sumsIn D.T 14 16384 (at' 1) n - D.T * 2 ^ 13) 0
  | _, _ => 0
/-- The summed projections in the reply to the multiply step. -/
def projectionsIn (i : Fin 3) (r : Fin 256) : ℤ :=
  sumsIn D.T (prBits i) 256 (l.common.getD (a + 1 + i) []) r - D.T * 2 ^ (prBits i - 1)
/-- The scene after the reply to step number n, as in the model's exchange of messages. -/
def took (n : ℕ) (s : EngineStep) : Scene G := { D with V := fun f => if f.step = n then got D l a s f else D.V f }
end Refine.MoulinBlock.Engine
