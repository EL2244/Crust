import Rime.Counted.Proof.Library.Limit
import Rime.Counted.Proof.Library.Programs.Plan
import Rime.Counted.Proof.Library.Tables.Flat
import Rime.Counted.Proof.Port
open Cost Rime.Encoding Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
namespace Rime.Counted
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans moveString spot)
open Cost.Data (code)
open Rime.Counted.Library.Programs (split)
variable (x : Caps) {I' Q' α' : Type} {R' : Q' → Type}

inductive Piece | str (y : Bytes) | xof (y : Bytes) | long (k : Val) | bits (k : Val) (n : ℕ)
abbrev Piece.Ans (L : ℕ) : Piece → Type | str _ | long _ => B L | xof _ => Wide.Stream | bits _ n => B n
def Piece.law (L : ℕ) : (p : Piece) → PMF (p.Ans L) | str _ | long _ | xof _ | bits .. => unif _
variable {x} in
def pieceAt (θ : Ghost x) : Piece → ℕ × Val
  | .str y => (3, Data.code (moveString x.C θ.τ⁻¹ y)) | .xof y => (2, Data.code y) | .long k => (3, pair (num 0) k)
  | .bits k n => (1, pair k (num (8 * n)))
def pieceOf (L : ℕ) : (p : Piece) → Val → p.Ans L | .str _ | .long _ | .xof _ | .bits .. => Library.Tables.bytesOf
def turns : Piece → Bool | .str y => 128 ≤ y.length | _ => false
abbrev Own := Prog Piece (Piece.Ans x.L)
def readStr (p : Piece) : Own x Encoding.Stream := match p with
  | .str y => Whole.stream <$> call (R := Piece.Ans x.L) (.str y) | .long k => Whole.stream <$> call (R := Piece.Ans x.L) (.long k)
  | .xof y => Whole.stream <$> call (R := Piece.Ans x.L) (.xof y) | .bits k n => Whole.stream <$> call (R := Piece.Ans x.L) (.bits k n)
def oraWay (spare : Bool) : (z : Ora x.T) → Own x z.Ans
  | .a rho => Wide.expandA (fun p => call (R := Piece.Ans x.L) (.xof (spot p))) rho
  | z => (x.C.reading · z) <$> readStr x (if spare ∧ ¬ z matches .h _ then .long (Data.code (1, z))
      else if x.C.sort (x.C.code z) = z then .str (x.C.code z) else .long (Data.code (0, z)))
def useLen : Use → ℕ | .id .. => 64 | .sd _ => 48 | .rnd _ => 32 | .coins _ => 1280 | .seeds _ => 15360 | .tag .. => 80 | u => 136 * blocks u
def useRead (o : Encoding.Stream) : (u : Use) → u.Ans
  | .id .. => o.cut 0 64 | .sd _ => o.cut 0 48 | .rnd _ => o.cut 0 32 | .tag .. => o.cut 0 80 | .coins _ => fun i => o.cut (8 * i) 8
  | .seeds _ => fun i => (o.cut (96 * i) 48, o.cut (96 * i + 48) 48)
  | .mask .. => fun i => o.cut (136 * i) 136 | .nonce _ | .piece _ | .dither _ => fun i => o.cut (136 * i) 136
def shownKey (tag : ℕ) (a : Dig) (m : ℕ) (b : Bytes) : Val := Data.code (tag, a, m, b)
def cellAt : Cell x.G → Piece
  | .coinDig pid => .long (shownKey 2 pid 0 []) | .rho V c => .long (shownKey 3 V 0 (flat (List.ofFn c)))
  | .dealt m pid j l => .long (shownKey 4 pid (8 * m + j) (flat l)) | .pieceKey m sid => .long (shownKey 5 sid m [])
  | .toss c d => .long (shownKey 6 0 0 (flat (List.ofFn c) ++ digs (List.ofFn d)))
  | .pad V j d => .long (shownKey 7 V j d.bytes) | .image V j => .long (shownKey 8 V j [])
  | c@(.own _ u) | c@(.both _ _ u) => .bits (Data.code (0, c)) (useLen u) | c@(.seed _ (.box _)) => .bits (Data.code (0, c)) (32 * x.G.width)
  | c => .bits (Data.code (0, c)) 64
def cellRead (o : Encoding.Stream) : (c : Cell x.G) → c.Ans
  | .seed _ .host => o.cut 0 32 | .seed _ (.run ..) | .seed _ (.mac ..) => o.cut 0 64 | .seed _ (.box _) => o.cut 0 _
  | .draw _ _ z => readName o z | .deal _ z => readDeal o z | .own _ u | .both _ _ u => useRead o u
  | .kem _ | .pair .. | .coinDig _ | .give .. | .dealt .. | .sigma _ => o.cut 0 64
  | .enc .. | .root _ | .coin | .pairKey .. | .pieceKey .. | .key .. => o.cut 0 32 | .si => o.cut 0 48
  | .rootKey _ => (o.cut 0 32, o.cut 32 32) | .rho .. | .toss .. => (o.cut 0 32, o.cut 32 64)
  | .pad .. => fun j => o.wide (64 + 4416 * j) | .image .. => (o.cut 0 64, fun j => o.wide (64 + 4416 * j))
def cellWay (c : Cell x.G) : Own x c.Ans := (cellRead x · c) <$> readStr x (cellAt x c)
def boxWay (spare : Bool) : (z : Ora x.T ⊕ Cell x.G) → Own x (Keygen.Below x.T z) | .inl z => oraWay x spare z | .inr c => cellWay x c
def sideWay : (z : Share.Low x.ρ x.W) → Own x z.Ans
  | .s z => oraWay x false (.s z) | .tok n => (·.cut 0 64) <$> readStr x (.bits (Data.code (1, n)) 64)
  | .pad g i d => (fun o j => o.wrap 1 (64 + 192 * bits 1 * j)) <$> readStr x (.long (shownKey 9 g i d.bytes))
  | .f _ => pure 0 | .mk .. => pure 0
instance : _root_.Cost.Data (HiddenKey x.G) := ⟨fun | .inl a => Data.code (0, a.1) | .inr (.inl p) => Data.code (1, p.1.1.1, p.1.2.1) | .inr (.inr _) => Data.code (2, ())⟩
def keyWay (z : HiddenKey x.G × Use) : Own x z.2.Ans := (useRead · z.2) <$> readStr x (.bits (Data.code (2, z)) (useLen z.2))
def pairWay (m : Fin x.W.qRun) : Own x Dig := (·.cut 0 64) <$> readStr x (.bits (Data.code (3, m)) 64)

def send : Layer (Keys x.ρ x.W) (Upper x.ρ x.W (Ora.Ans (T := x.T))) (Output x.ρ x.W) (Keys x.ρ x.W)
    (Rime.Call.Reply (T := x.T)) (Forgery x.G) where
  σ := Links
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩)
  host
    | .inl z, s => .ask (.inl (.ora z)) fun r => .ret (r, s)
    | .inr y, s => (relay (Rep := Ora.Ans (T := x.T)) y s).via fun
      | .inl (.inl z) => .ask (.inl (.ora z)) .ret | .inl (.inr y) => .ask (.inl y.call) .ret | .inr e => e.elim
  last f _ := pure ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩
def toPair' (j : ℕ) (i : Fin x.W.qRun) : Layer Unit (Pairing.Reply x.k.kem (ι := Fin x.W.qRun)) Bool (B 1568 × B 1568 × Key) Decaps Bool where
  σ := (B 1568 × B 1568 × Key) × List (Fin x.W.qRun × B 1568) × List (Fin x.W.qRun) × Bool
  Z := Fin x.W.qRun
  V _ := Dig
  ν _ := unif _
  first y := pure ((), y, [], [], false)
  host
    | .key n, (y, l, u, b) => if n = i then pure (y.1, y, l, u, b) else .ask (.inr n) fun d => .ret ((x.k.gen d).1, y, l, u, b)
    | .enc n, (y, l, u, b) => if l.length < x.ρ.n ^ 2 ∧ n ∉ u then
        if l.length = j ∧ n = i then pure (some y.2, y, (n, y.2.1) :: l, u, true)
        else .ask (.inr n) fun d => .draw (unif (Key × Key)) fun m => let e := x.k.enc (if n = i then y.1 else (x.k.gen d).1) m.1
          .ret (some (e.1, if l.length < j then m.2 else e.2), y, (n, e.1) :: l, u, b)
      else pure (none, y, l, u, b)
    | .dec n ct, (y, l, u, b) => if (n, ct) ∈ l then pure (none, y, l, n :: u, b)
        else if n = i then .ask (.inl ct) fun r => .ret (r, y, l, n :: u, b)
        else .ask (.inr n) fun d => .ret (some (x.k.dec (x.k.gen d).2 ct), y, l, n :: u, b)
  last r s := pure (r && s.2.2.2)

def noMove {O : Type} {Rp : O → Type} (d : (o : O) → Rp o) : (z : O ⊕ Move x.ρ x.W) → Upper x.ρ x.W Rp z
  | .inl o => d o | .inr (.name _) => () | .inr (.start _) | .inr (.deliver ..) | .inr (.ack ..) | .inr (.request ..) => none
  | .inr (.recover ..) => false
def noOra : (z : Ora x.T) → z.Ans := x.C.reading 0
def noCall : (z : Rime.Call x.T) → z.Reply
  | .ora z => noOra x z | .name _ => () | .start _ | .step .. | .request .. | .away .. => none | .recover .. => (false, [])
def noOp : (z : Keygen.Op x.T) → z.Reply := fun z => by cases z <;> first | exact noOra x _ | exact none
def noDealt : (z : Dealt.Call x.T) → z.Reply
  | .s z => noOra x (.s z) | .f _ => 0 | .tries | .deal _ => none | .load .. => false | .name .. => () | .request .. => (none, [])
def noSums : (z : Sums.Call x.ρ x.W) → z.Reply
  | .f _ => 0 | .tries | .deal _ | .bind .. | .sign .. => none | .load .. | .start .. => false
def noCore : (z : Core.Call (.cells x.ρ.t)) → z.Reply | .f _ => 0 | .deal _ | .draw _ | .peek .. => none
def noPair : (z : Pairing x.k.kem (Fin x.W.qRun)) → z.Reply | .key _ => 0 | .enc _ | .dec .. => none

def ops : ℕ := calls x.G (Share.work x.ρ) (2 * x.N)
abbrev frame := Core.Many.frame x.ρ x.W x.tries
abbrev sendL := limited (send x) Sum.isLeft x.N (noMove x (noOra x))
abbrev upperL (r : ℕ) := limited (upper (G := x.G) x.U x.dl x.T r) Rime.Call.isOra (2 * x.N) (noCall x)
abbrev kemL := limited (split (toKem x.T (Model.claim x.weak) x.U x.dl) (Piece.law x.L) (boxWay x false)) Keygen.Op.isOra (ops x) (noOp x)
abbrev pairL (j : ℕ) (m : Fin x.W.qRun) := limited (split (toPair' x j m) (Piece.law x.L) (pairWay x)) (fun _ => false) (ops x) (noPair x)
abbrev prfL := limited (split (toPrf x.T (Model.claim x.weak) x.U x.dl) (Piece.law x.L) (boxWay x false)) Keygen.Op.isOra (ops x) (noOp x)
abbrev randL (i : HiddenKey x.G) := split (toKey x.W₀.prf i) (Piece.law x.L) (keyWay x)
abbrev bottomL := limited (split (bottom x.T x.U x.dl) (Piece.law x.L) (boxWay x true)) Keygen.Op.isOra (ops x) (noOp x)
abbrev sumsL := limited (split (Share.toSums (W := x.W) x.U) (Piece.law x.L) (sideWay x)) Dealt.Call.isOra (2 * x.N + 2) (noDealt x)
abbrev idealL := limited (Core.Many.toIdeal (W := x.W) x.U) Sums.Call.isOra (4 * x.N + 8) (noSums x)
abbrev keyL := limited (split (Core.toKey (frame x) (.claim x.weak)) (Piece.law x.L) fun y => oraWay x false (.f y)) Core.Call.isOra
  (x.ρ.K * (4 * x.N + 10)) (noCore x)
abbrev sisL := limited (Core.toSis (frame x)) Core.Call.isOra (x.ρ.K * (4 * x.N + 10)) (noCore x)
abbrev upChain (r : ℕ) := (sendL x).comp (upperL x r)
abbrev kemChain (r j : ℕ) (m : Fin x.W.qRun) := ((upChain x r).comp (kemL x)).comp (pairL x j m)
abbrev prfChain (r : ℕ) (i : HiddenKey x.G) := ((upChain x r).comp (prfL x)).comp (randL x i)
abbrev latChain (r : ℕ) := (((upChain x r).comp (bottomL x)).comp (sumsL x)).comp (idealL x)
abbrev keyChain (r : ℕ) := (latChain x r).comp (keyL x)
abbrev sisChain (r : ℕ) := (latChain x r).comp (sisL x)
class Merges {Z : Type} (V : Z → Type) where (at' : Z → Piece) (get : (z : Z) → (at' z).Ans x.L → V z)
instance : Merges x Nothing := ⟨Empty.elim, fun e => e.elim⟩
instance : Merges x (Piece.Ans x.L) := ⟨id, fun _ => id⟩
instance {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} [a : Merges x V] [b : Merges x V'] : Merges x (Two V V') :=
  ⟨Sum.elim a.at' b.at', fun | .inl z => a.get z | .inr z => b.get z⟩
abbrev Boxed := Two (Two (Two Nothing Nothing) (Piece.Ans x.L)) (Piece.Ans x.L)
instance {r j m} : Merges x (kemChain x r j m).V := inferInstanceAs (Merges x (Boxed x))
instance {r i} : Merges x (prfChain x r i).V := inferInstanceAs (Merges x (Boxed x))
instance {r} : Merges x (keyChain x r).V := inferInstanceAs (Merges x (Two (Two (Boxed x) Nothing) (Piece.Ans x.L)))
instance {r} : Merges x (sisChain x r).V := inferInstanceAs (Merges x (Two (Two (Boxed x) Nothing) Nothing))
abbrev Chain (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) :=
  Layer (Keys x.ρ x.W) (Upper x.ρ x.W (Ora.Ans (T := x.T))) (Output x.ρ x.W) I' R' α'
@[reducible] def merged (X : Chain x I' R' α') [m : Merges x X.V] : Chain x I' R' α' :=
  split X (Piece.law x.L) fun z => m.get z <$> call (R := Piece.Ans x.L) (m.at' z)

abbrev Low (R' : Q' → Type) := Prog (Q' ⊕ Piece) (Two R' (Piece.Ans x.L))
variable (X : Chain x I' R' α') [Merges x X.V]
@[reducible] def flat' (lay : I' → PMF Wide.Patch) (ans : X.σ × Wide.Patch → (z : Hash) → Low x R' (Ans x.L z)) :
    Layer (Keys x.ρ x.W) (Replies (Shake.full x.C)) (Output x.ρ x.W) I' R' α' where
  σ := X.σ × Wide.Patch
  Z := Piece
  V := Piece.Ans x.L
  ν := Piece.law x.L
  first i := .draw (lay i) fun P => (fun y => (y.1, y.2, P)) <$> (merged x X).first i
  host
    | .inl z, s => (·, s) <$> ans s z
    | .inr y, s => (fun r => (r.1, r.2, s.2)) <$> (merged x X).host (.inr y) s.1
  last a s := (merged x X).last a s.1
def fat (at₀ : X.σ → Option Key) (s : X.σ × Wide.Patch) : (z : Hash) → Low x R' (Ans x.L z)
  | .inl y => if h : ∃ p, spot p = y ∧ at₀ s.1 = some p.1 then pure (s.2 h.choose.2.1 h.choose.2.2) else .ask (.inr (.xof y)) .ret
  | .inr y => .ask (.inr (.str y)) fun o => (fun r => x.C.fill (x.C.sort y) r.1 o) <$> (merged x X).host (.inl (x.C.sort y)) s.1
def patch (A : Mat) : PMF Wide.Patch := (unif Wide.Patch).map fun u r s => Wide.fill (Wide.ntt (A r s)) (u r s)
end Rime.Counted
