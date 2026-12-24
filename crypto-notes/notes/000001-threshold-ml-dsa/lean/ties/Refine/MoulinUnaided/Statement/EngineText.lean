import Refine.MoulinUnaided.Statement.Ring
import Refine.MoulinUnaided.Statement.Prep
import Moulin.Engine.Party
/-! # The engine between bytes and the model

The model's party draws from distributions, takes tosses as uniform values and sends elements of O. This file writes the
layer below it as specs/moulin-unaided-engine.md words it: draws and tosses from streams (Table 3 and section 6.1), the
reference string (section 3) and the bytes of each field (sections 4 and 6). -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Finset Common _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii le word unpack Landed EngineStep)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}

/-! ## Lists of elements as lists of coefficients -/
/-- The coefficients of elements of ℤ[Z^d], element by element. -/
def coefs (d : ℕ) (v : ℕ → O) (i : ℕ) : ℤ := co (v (i / (16384 / d))) (d * (i % (16384 / d)))
/-- Element k of such a list. -/
def elem (d : ℕ) (x : ℕ → ℤ) (k : ℕ) : O := poly d fun i => x (16384 / d * k + i)

/-! ## Draws from streams -/
def past (f : Stream) (n : ℕ) : Stream := fun i => f (n + i)
/-- A draw by rejection reads words of b bits until one lies below m, but at most 1,024. This is the place of the last. -/
def lastTry (b m : ℕ) (f : Stream) : ℕ := sInf {t | word b f t < m ∨ t = 1023}
/-- The stream after n draws, and draw number n, which is z if no word lay below m. -/
def after (b m : ℕ) (f : Stream) : ℕ → Stream
  | 0 => f
  | n + 1 => past (after b m f n) ((b + 7) / 8 * (lastTry b m (after b m f n) + 1))
def kept (b m : ℕ) (f : Stream) (n : ℕ) (z : ℤ := 0) : ℤ :=
  let g := after b m f n; if word b g (lastTry b m g) < m then word b g (lastTry b m g) else z
/-- Value j among those of the first u words that lie below m, or 0 if they are too few. -/
def pooled (b m u : ℕ) (f : Stream) (j : ℕ) : ℤ :=
  if j < Nat.count (word b f · < m) u then word b f (Nat.nth (word b f · < m) j) else 0
/-- The integer in [0, m) with the residue r g modulo prime number g. -/
def joined (m : Modulus) (r : ℕ → ℤ) : ℤ :=
  epsilon fun x => 0 ≤ x ∧ x < value m ∧ ∀ g < count m, x % prime (first m + g) = r (first m + g)
/-- n values modulo each prime in turn, from one stream. -/
def rest (m : Modulus) (n : ℕ) (f : Stream) : ℕ → Stream
  | 0 => f
  | g + 1 => after (Nat.size (prime (first m + g))) (prime (first m + g)) (rest m n f g) n
def inTurn (m : Modulus) (n : ℕ) (f : Stream) (i : ℕ) : ℤ :=
  joined m fun g => kept (Nat.size (prime g)) (prime g) (rest m n f (g - first m)) i
/-- Values modulo m from one stream for each prime. -/
def apart (m : Modulus) (f : ℕ → Stream) (i : ℕ) : ℤ := joined m fun g => kept (Nat.size (prime g)) (prime g) (f g) i
/-- The same for a vector of n values of the reference string, which reads at most 2 n + 1,024 words of 8 bytes. -/
def filledIn (m : Modulus) (n : ℕ) (f : ℕ → Stream) (i : ℕ) : ℤ := joined m fun g =>
  pooled (Nat.size (prime g)) (prime g) (8 * (2 * n + 1024) / ((Nat.size (prime g) + 7) / 8)) (f g) i
/-- Draw number t from a table of deviation s with K entries, on 16 bytes. -/
def gauss (s : ℝ) (K : ℕ) (f : Stream) (t : ℕ) : ℤ :=
  let x := ∑ i : Fin 16, (f (16 * t + i)).val * 256 ^ i.val
  let size : ℤ := #{k ∈ Icc 1 K | x / 2 < Moulin.Sampler.c s K 16 k}
  if x % 2 = 1 then -size else size

variable (H : Calls) (dk : Bytes)
def stream (title : String) (i : ℕ) : Stream := H.g (purpose "draw") [dk, ascii title, le 2 i]
def small (title : String) (k i : ℕ) : ℤ := gauss 4.2 48 (stream H dk title (4 * k + i % 4)) (i / 4)
/-- Chain(n; last): one draw for each weight, in order. -/
def chain (n last : ℕ) (title : String) (k i : ℕ) : ℤ :=
  let ws := Moulin.Sampler.weights n last
  ∑ t : Fin ws.length, ws[t] * gauss 13.2 155 (stream H dk title (4 * k + i % 4)) (ws.length * (i / 4) + t)
def interval (h : ℕ) (title : String) (k i : ℕ) : ℤ := kept (Nat.size (2 * h)) (2 * h) (stream H dk title (4 * k)) i h - h
/-- The values of the maps but lk and the errors e_2 to e_5, or their masks, from vectors by name. -/
def secretsOf (j : Party G) (v : String → ℕ → ℤ) : (Part G → O) × (Relation G → O) :=
  (fun | .sk => elem 1 (v "sk") 0 | .uk => elem 1 (v "uk") 0 | .ck => elem 1 (v "ck") 0 | .lk _ => 0
       | .rk i e => if i = j then elem 16 (v "rk") e else 0 | .cn g => elem 128 (v "cn") g,
   fun | .ua i e => if i = j then elem 16 (v "e2") e else 0 | .ub g => elem 16 (v "e3") g | .ca => elem 1 (v "e4") 0
       | .cb g => elem 128 (v "e5") g | _ => 0)
/-- The draws of the upload, formed as in the model's program drawn. The loose values lo belong to the programs. -/
def drawnOf (j : Party G) (lo : Inputs) : FirstDraws G :=
  let s := secretsOf j fun title => small H dk title 0
  let cu (l : Fin 3) (d : Fin 8) := interval H dk (9 * 2 ^ 152) "lane-interval" 0 (8 * l + d)
  let ga (l : Fin 3) (d : Fin 8) := chain H dk 51 0 "lane" 0 (8 * l + d)
  let u (c : Fin 36) := elem 128 (inTurn .Q1 4608 (stream H dk "gm" 0)) c
  let ln (c : ℕ) : ℤ := if c < 12 then 0 else nth (nth (fun l => moved (cu l + ga l) 0) ((c - 12) / 8)) ((c - 12) % 8)
  ⟨s.1, s.2, fun k => elem 1 (chain H dk 16 9062201101803 "nz" k) 0, fun _ => elem 1 (small H dk "e0" 0) 0,
    fun _ => elem 1 (small H dk "e1" 0) 0,
    fun i r => ![chain H dk 21 182778553957199204, chain H dk 5 5778, chain H dk 6 0] i "ym" i r,
    cu, fun c => u c + (ln c - co (u c) 0 : ℤ), lo⟩

/-! ## The reference string -/
def crsElem (m : Modulus) (d : ℕ) (title : String) (seed : Option Bytes) (k k' : ℕ) : O :=
  elem d (filledIn m (16384 / d) fun g => H.g (purpose "crs") ([ascii title] ++ seed.toList ++ [le 2 k, le 2 k', le 2 g])) 0
def strOf (seed : Option Bytes) : Crs G where
  a k := crsElem H .Q1 1 "ct" none k 0
  ka _ := crsElem H .Q2 1 "ka" none 0 0
  ca := crsElem H .Q3 1 "ca" none 0 0
  cb := crsElem H .Q3 1 "cb" none 0 0
  cm := crsElem H .Q1 1 "cm" none 0 0
  Ae i e := crsElem H .Q3 16 "ae" none i e
  W j g e := crsElem H .Q3 16 "w" seed (32 * (G.point j - 1) + g) e

/-! ## Tosses -/
/-- The signers by rising index. Place p is the p-th of them. -/
def signers (D : Scene G) : List (Party G) := D.t.old.sort (· ≤ ·)
/-- The number of the projected list that holds coefficient n of a column, and its place there, for T signers. -/
def place (T n : ℕ) : Column G → ℕ × ℕ
  | .ph k => (1, 16384 * k + n) | .sk => (2, n) | .uk => (2, 16384 + n) | .e0 _ => (2, 32768 + n) | .e1 _ => (2, 49152 + n)
  | .rk i e => (3, 12288 * i + 1024 * e + n / 16) | .e2 i e => (3, 12288 * i + 6144 + 1024 * e + n / 16)
  | .e3 g => (3, 12288 * T + 1024 * g + n / 16)
def bit (f : Stream) (i : ℕ) : ℕ := (f (i / 8)).val / 2 ^ (i % 8) % 2
/-- Toss 1, from the streams f k k' of the toss. The values 0 to 3 stand for the entries 0, 0, 1 and -1. -/
def coin1 (D : Scene G) (f : ℕ → ℕ → Stream) : Coin1 G := fun r s n =>
  let c := place D.T n s; .ofNat 4 (2 * bit (f c.1 r) (2 * c.2) + bit (f c.1 r) (2 * c.2 + 1))
/-- The modulus of claim c. -/
def modOf (c : ℕ) : Modulus := if c < 4 then .Q1 else if c < 8 then .Q2 else if c < 12 then .Q3 else .Q1
/-- The weights of the linking claims in toss 2. -/
def linkWeights (f : ℕ → ℕ → Stream) (c : Fin 12) (r : Fin 256) : Fin (Q - 1 + 1) := .ofNat _ (apart (modOf c) (f c) r).toNat
/-- Toss 3. The state holds the coefficients and the count of bytes read. A place is i if 1,024 bytes give none. -/
def challengeOf (f : Stream) : O := poly 128 ((List.range' 96 32).foldl (fun (s : (ℕ → ℤ) × ℕ) i =>
  let t := sInf {t | (f (s.2 + t)).val % 128 ≤ i ∨ t = 1023}; let k := min ((f (s.2 + t)).val % 128) i
  (Function.update (Function.update s.1 i (s.1 k)) k (1 - 2 * bit f (i - 96)), s.2 + t + 1)) (0, 4)).1

/-! ## Fields -/
def forms (m : Modulus) (n : ℕ) : List Wire.Form :=
  (List.range (count m)).map fun g => ⟨n, Nat.size (prime (first m + g)), prime (first m + g)⟩
def field (r : Wire.Route) (fs : List Wire.Form) : Wire.Field := ⟨r, fs, fs, .signers, .signers⟩
/-- The bits of a product share, and of the three projections. -/
def bt (T : ℕ) : ℕ := 40 + Nat.size (15 * T)
def prBits : ℕ → ℕ | 0 => 67 | 1 => 22 | _ => 23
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

/-- n elements of ℤ[Z^d] modulo m, and integers that travel with an offset. -/
def res (m : Modulus) (d n : ℕ) (v : Fin n → O) : Bytes := residueBytes m (16384 / d * n) (coefs d (nth v))
def single (m : Modulus) (d : ℕ) (x : O) : Bytes := res m d 1 fun _ => x
def shifted (b n : ℕ) (x : ℕ → ℤ) : Bytes := packed b n fun i => x i + 2 ^ (b - 1)
/-- Ua, Ub, Ca and Cb of place j, or their first moves. -/
def lines (j : Party G) (m : Relation G → O) : Bytes × List Bytes :=
  (res .Q3 16 6 fun i => m (.ua j i), [res .Q3 16 32 fun g => m (.ub g), single .Q3 1 (m .ca), res .Q3 128 42 fun g => m (.cb g)])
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

/-- The n least residues modulo m that the bytes y hold, and the sums of T integers of b bits. -/
def residuesIn (m : Modulus) (n : ℕ) (y : Bytes) : ℕ → ℤ :=
  epsilon fun x => y = residueBytes m n x ∧ ∀ i, 0 ≤ x i ∧ x i < value m
def sumsIn (T b n : ℕ) (y : Bytes) (i : ℕ) : ℤ := (unpack (b + Nat.clog 2 T) n y).getD i 0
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
end Refine.MoulinUnaided.Engine
