import Aggregate.Kernel.Proof.RowsFast
/-! # The bytes of a list

A file is written as chunks, each a count and one numeral, so that the hexadecimal digits of the numerals are the
file. The tests read the chunks in order and hold them against tables with random access, which are not trusted. -/

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie

abbrev Chunk := Nat × Nat

def lowBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => lowBytes k (n / 256) ++ [UInt8.ofNat (n % 256)]

def bytesOf (cs : List Chunk) : List UInt8 := cs.flatMap fun c => lowBytes c.1 c.2

structure Src where
  head : Chunk
  vals : List Chunk
  nt : Chunk
  tpls : List Chunk
  nm : Chunk
  segs : List (List Chunk)

def Src.bytes (S : Src) : List UInt8 :=
  84 :: 82 :: 87 :: 49 :: bytesOf (S.head :: (S.vals ++ S.nt :: (S.tpls ++ S.nm :: S.segs.flatten)))

structure Aux where
  (fv raw : NT)
  (V T y : Nat)
  dims : List (Nat × Nat × Nat)

structure Side where
  D : Dat
  (ord back : NT)
  n : Nat

local notation:10 "force_as " T " or_else " z " case_on " n " giving " k => @Nat.rec (fun _ => T) z (fun m _ => k m) (Nat.succ n)
local notation:10 "zero_as " T " case_on " n " if_yes " a " if_no " b => @Nat.rec (fun _ => T) a (fun _ _ => b) n
local notation:10 "bool_as " T " case_on " c " if_yes " a " if_no " b => @Bool.rec (fun _ => T) b a c
local notation:10 "cons_as " T " or_else " z " case_on " l " giving " k => @List.rec Nat (fun _ => T) z (fun x r _ => k x r) l
local notation:35 a " and_then " b:34 => @Bool.rec (fun _ => Bool) false b a

abbrev St := Nat × Nat
abbrev Step := Nat → Nat → List Nat → Option (St × List Nat)
abbrev Ents := List (Nat × Nat)

noncomputable section

def backK (k : Nat) : Nat → Nat → List Nat → List Nat :=
  @Nat.rec (fun _ => Nat → Nat → List Nat → List Nat) (fun _ cur acc => cur :: acc) (fun _ ih n cur acc =>
    force_as List Nat or_else [] case_on Nat.mod n (nat_lit 256) giving fun b => force_as List Nat or_else [] case_on Nat.div n (nat_lit 256) giving fun m =>
    bool_as List Nat case_on Nat.ble (nat_lit 128) b if_yes
      (force_as List Nat or_else [] case_on Nat.add (Nat.sub b (nat_lit 128)) (Nat.mul (nat_lit 128) cur) giving fun c => ih m c acc) if_no
      ih m b (cur :: acc)) k

def numsK (c : Chunk) : Option (List Nat) :=
  @Nat.rec (fun _ => Option (List Nat)) none (fun k _ =>
    force_as Option (List Nat) or_else none case_on Nat.mod c.2 (nat_lit 256) giving fun b => force_as Option (List Nat) or_else none case_on Nat.div c.2 (nat_lit 256) giving fun m =>
    bool_as Option (List Nat) case_on Nat.ble (nat_lit 128) b if_yes none if_no some (backK k m b [])) c.1

def itemsK (f : Step) (k : Nat) : Nat → Nat → List Nat → Option St :=
  @Nat.rec (fun _ => Nat → Nat → List Nat → Option St) (fun _ _ _ => none) (fun _ ih a b l =>
    @List.rec Nat (fun _ => Option St) (some (a, b)) (fun x r _ =>
      @Option.rec _ (fun _ => Option St) none (fun z => @Prod.rec _ _ (fun _ => Option St) (fun s l' =>
        @Prod.rec _ _ (fun _ => Option St) (fun a' b' => ih a' b' l') s) z) (f a b (x :: r))) l) k

def runK (f : Step) (a' b' : Nat) (cs : List Chunk) : Nat → Nat → Bool :=
  @List.rec Chunk (fun _ => Nat → Nat → Bool) (fun a b => Nat.beq a a' and_then Nat.beq b b') (fun c _ ih a b =>
    @Option.rec _ (fun _ => Bool) false (fun l => @Option.rec _ (fun _ => Bool) false (fun s =>
      @Prod.rec _ _ (fun _ => Bool) (fun a b => ih a b) s) (itemsK f (Nat.succ c.1) a b l)) (numsK c)) cs

def fourK (w : Nat) (t : NT) (i : Nat) : Nat :=
  force_as Nat or_else (nat_lit 0) case_on Nat.shiftRight i (nat_lit 2) giving fun h =>
    Nat.mod (Nat.shiftRight (getK t h) (Nat.mul w (Nat.land i (nat_lit 3)))) (Nat.pow (nat_lit 2) w)

def Aux.val (A : Aux) (i : Nat) : Nat := fourK (nat_lit 256) A.fv i

def entsAt (k : Nat) : Nat → Ents :=
  @Nat.rec (fun _ => Nat → Ents) (fun _ => []) (fun _ ih n =>
    force_as Ents or_else [] case_on f16 n (nat_lit 0) giving fun a => force_as Ents or_else [] case_on f16 n (nat_lit 16) giving fun b =>
    force_as Ents or_else [] case_on Nat.shiftRight n (nat_lit 32) giving fun m => (a, b) :: ih m) k

def Aux.rb (A : Aux) (i : Nat) : Nat := f16 (getK A.raw i) (nat_lit 0)
def Aux.ents (A : Aux) (i : Nat) : Ents :=
  force_as Ents or_else [] case_on getK A.raw i giving fun w => entsAt (f16 w (nat_lit 16)) (Nat.shiftRight w (nat_lit 32))

def Side.tm (s : Side) (p : Nat) : Tm :=
  force_as Tm or_else ⟨0, 0, 0, 0, 0, 0, 0⟩ case_on fourK (nat_lit 112) s.ord p giving fun w =>
    ⟨f16 w (nat_lit 0), f16 w (nat_lit 16), f16 w (nat_lit 32), f16 w (nat_lit 48), f16 w (nat_lit 64),
      f16 w (nat_lit 80), f16 w (nat_lit 96)⟩

def rowK' (D : Dat) (base : Nat) (rest : Ents) (k : Nat) : Nat → Ents :=
  @Nat.rec (fun _ => Nat → Ents) (fun _ => rest) (fun _ ih n =>
    force_as Ents or_else [] case_on Nat.land (Nat.shiftRight n (nat_lit 6)) (nat_lit 16383) giving fun v =>
    force_as Ents or_else [] case_on Nat.shiftRight n (nat_lit 20) giving fun m => (Nat.add base (Nat.land n (nat_lit 63)), valK D v) :: ih m) k

def rowsK (D : Dat) (rest : Ents) (k : Nat) : Nat → Nat → Ents :=
  @Nat.rec (fun _ => Nat → Nat → Ents) (fun _ _ => rest) (fun _ ih base g =>
    zero_as Ents case_on g if_yes rest if_no force_as Ents or_else [] case_on Nat.land g (nat_lit 65535) giving fun id =>
    force_as Ents or_else [] case_on Nat.shiftRight g (nat_lit 16) giving fun g' => force_as Ents or_else [] case_on Nat.add base (nat_lit 64) giving fun base' =>
    zero_as Ents case_on id if_yes ih base' g' if_no force_as Ents or_else [] case_on getK D.rows id giving fun n =>
      rowK' D base (ih base' g') (Nat.land n (nat_lit 255)) (Nat.shiftRight n (nat_lit 8))) k

def matK (D : Dat) (w j : Nat) (rest : Ents) : Ents :=
  force_as Ents or_else [] case_on Nat.mod (Nat.shiftRight w (Nat.mul (nat_lit 1024) j)) (Nat.pow (nat_lit 2) (nat_lit 512)) giving fun g =>
    force_as Ents or_else [] case_on Nat.mul (nat_lit 4096) j giving fun base => rowsK D rest (nat_lit 32) base g

def entsK (D : Dat) (tp : Nat) : Ents :=
  force_as Ents or_else [] case_on wideK D tp giving fun w =>
    matK D w (nat_lit 0) (matK D w (nat_lit 1) (matK D w (nat_lit 2) (matK D w (nat_lit 3) [])))

def eqEnts (a : Ents) : Ents → Bool :=
  @List.rec _ (fun _ => Ents → Bool) (fun b => @List.rec _ (fun _ => Bool) true (fun _ _ _ => false) b)
    (fun x _ ih b => @List.rec _ (fun _ => Bool) false (fun y r _ => @Prod.rec _ _ (fun _ => Bool) (fun x1 x2 =>
      @Prod.rec _ _ (fun _ => Bool) (fun y1 y2 => Nat.beq x1 y1 and_then Nat.beq x2 y2 and_then ih r) y) x) b) a

def halfK (A : Aux) (c h : Nat) (es : Ents) : Ents :=
  @List.rec _ (fun _ => Ents) [] (fun e _ ih => @Prod.rec _ _ (fun _ => Ents) (fun p v =>
    bool_as Ents case_on Nat.beq (Nat.div (Nat.mod (Nat.div p (nat_lit 64)) (nat_lit 64)) (nat_lit 32)) h if_yes
      (Nat.sub p (Nat.mul (nat_lit 2048) h), nmul c (A.val v)) :: ih if_no ih) e) es

def sameK (A : Aux) (D : Dat) (c tp h id : Nat) : Bool := eqEnts (halfK A c h (A.ents tp)) (entsK D id)
def oneK (D : Dat) (pos e id : Nat) : Bool := eqEnts [(pos, e)] (entsK D id)

def tmIs (s : Side) (p r0 sr c0 sc len coef : Nat) (k : Nat → Bool) : Bool :=
  @Tm.rec (fun _ => Bool) (fun id r0' sr' c0' sc' len' co =>
    Nat.beq r0 r0' and_then Nat.beq sr sr' and_then Nat.beq c0 c0' and_then Nat.beq sc sc' and_then Nat.beq len len' and_then
      (force_as Bool or_else false case_on co giving fun co => Nat.beq coef (valK s.D co) and_then (force_as Bool or_else false case_on id giving k))) (s.tm p)

variable (A : Aux) (s : Side)

def valStep : Step := fun i z l =>
  cons_as Option (St × List Nat) or_else none case_on l giving fun a l => cons_as Option (St × List Nat) or_else none case_on l giving fun b l =>
  cons_as Option (St × List Nat) or_else none case_on l giving fun c l => cons_as Option (St × List Nat) or_else none case_on l giving fun d l =>
    bool_as Option (St × List Nat) case_on (Nat.blt (Nat.lor (Nat.lor a b) (Nat.lor c d)) (nat_lit 18446744073709551616) and_then
      Nat.beq (Nat.lor (Nat.lor a (Nat.shiftLeft b (nat_lit 64)))
        (Nat.lor (Nat.shiftLeft c (nat_lit 128)) (Nat.shiftLeft d (nat_lit 192)))) (A.val i)) if_yes
      (force_as Option (St × List Nat) or_else none case_on Nat.succ i giving fun j => some ((j, z), l)) if_no none

def pairsK (top : Nat) (es : Ents) : List Nat → Option (List Nat) :=
  @List.rec _ (fun _ => List Nat → Option (List Nat)) some (fun e _ ih l => @Prod.rec _ _ (fun _ => Option (List Nat))
    (fun p v => cons_as Option (List Nat) or_else none case_on l giving fun a l => cons_as Option (List Nat) or_else none case_on l giving fun b l =>
      bool_as Option (List Nat) case_on (Nat.beq a p and_then Nat.beq b v and_then Nat.blt p (nat_lit 16384) and_then
        Nat.blt (Nat.mod (Nat.div p (nat_lit 64)) (nat_lit 64)) top and_then Nat.blt v A.V) if_yes ih l if_no none) e) es

def tplStep : Step := fun i z l =>
  cons_as Option (St × List Nat) or_else none case_on l giving fun rb l => cons_as Option (St × List Nat) or_else none case_on l giving fun k l =>
    bool_as Option (St × List Nat) case_on (Nat.beq rb (A.rb i) and_then Nat.beq k (f16 (getK A.raw i) (nat_lit 16))) if_yes
      (force_as Option (St × List Nat) or_else none case_on Nat.pow (nat_lit 2) rb giving fun top =>
        @Option.rec _ (fun _ => Option (St × List Nat)) none
          (fun l => force_as Option (St × List Nat) or_else none case_on Nat.succ i giving fun j => some ((j, z), l))
          (pairsK A top (A.ents i) l)) if_no none

def singlesK (c row col : Nat) (es : Ents) : Nat → Nat :=
  @List.rec _ (fun _ => Nat → Nat) (fun p => p) (fun e _ ih p => @Prod.rec _ _ (fun _ => Nat) (fun q v =>
    force_as Nat or_else (nat_lit 0) case_on Nat.add col (Nat.mod q (nat_lit 64)) giving fun x =>
    force_as Nat or_else (nat_lit 0) case_on Nat.add (Nat.mul (nat_lit 4) (Nat.add row (Nat.mod (Nat.div q (nat_lit 64)) (nat_lit 64))))
      (Nat.div q (nat_lit 4096)) giving fun y =>
    force_as Nat or_else (nat_lit 0) case_on Nat.add (Nat.mul (nat_lit 64) (Nat.mod x (nat_lit 32))) (Nat.mod y (nat_lit 64)) giving fun pos =>
    force_as Nat or_else (nat_lit 0) case_on nmul c (A.val v) giving fun e =>
    @Nat.rec (fun _ => Nat) (nat_lit 0) (fun p' _ =>
      bool_as Nat case_on (Nat.blt x (nat_lit 262144) and_then tmIs s p' (Nat.div x (nat_lit 32)) (nat_lit 0) (Nat.div y (nat_lit 64))
        (nat_lit 0) (nat_lit 1) (nat_lit 1) (oneK s.D pos e)) if_yes
        (force_as Nat or_else (nat_lit 0) case_on Nat.succ p giving ih) if_no (nat_lit 0)) p) e) es

def runsK (c rb tp r0 sr c0 sc k : Nat) : Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat) (fun _ p => p) (fun _ ih i p =>
    force_as Nat or_else (nat_lit 0) case_on Nat.mul (Nat.pow (nat_lit 2) rb) (Nat.add r0 (Nat.mul sr i)) giving fun row =>
    force_as Nat or_else (nat_lit 0) case_on Nat.mul (nat_lit 64) (Nat.add c0 (Nat.mul sc i)) giving fun col =>
    force_as Nat or_else (nat_lit 0) case_on singlesK A s c row col (A.ents tp) p giving fun p' =>
    force_as Nat or_else (nat_lit 0) case_on Nat.succ i giving fun i' => ih i' p') k

def columnK (c0 : Nat) (es : Ents) : Bool :=
  @List.rec _ (fun _ => Bool) true (fun e _ ih =>
    Nat.beq (Nat.add (Nat.mul (nat_lit 64) c0) (Nat.mod e.1 (nat_lit 64))) A.y and_then ih) es

def placeOf (k p tp r0 sr c0 sc len coef rb : Nat) : Nat :=
  force_as Nat or_else (nat_lit 0) case_on A.val coef giving fun c =>
  bool_as Nat case_on Nat.beq k (nat_lit 0) if_yes
    (bool_as Nat case_on (Nat.beq rb (nat_lit 5) and_then tmIs s p r0 sr c0 sc len c (sameK A s.D (nat_lit 1) tp (nat_lit 0))) if_yes
      Nat.add p (nat_lit 2) if_no (nat_lit 0)) if_no
  bool_as Nat case_on Nat.beq k (nat_lit 10) if_yes runsK A s c rb tp r0 sr c0 sc len (nat_lit 0) (Nat.succ p) if_no
  bool_as Nat case_on Nat.beq k (nat_lit 14) if_yes
    (bool_as Nat case_on (Nat.beq len (nat_lit 1) and_then columnK A c0 (A.ents tp)) if_yes Nat.succ p if_no (nat_lit 0)) if_no
  bool_as Nat case_on (Nat.ble (nat_lit 8) k and_then Nat.ble k (nat_lit 13)) if_yes
    (bool_as Nat case_on Nat.ble (Nat.mul (Nat.pow (nat_lit 2) rb) (Nat.succ (Nat.add r0 (Nat.mul sr (Nat.pred len))))) (nat_lit 262144) if_yes
      (bool_as Nat case_on Nat.beq rb (nat_lit 5) if_yes
        (bool_as Nat case_on tmIs s p r0 sr c0 sc len (nat_lit 1) (sameK A s.D c tp (nat_lit 0)) if_yes Nat.add p (nat_lit 2) if_no (nat_lit 0)) if_no
        bool_as Nat case_on (Nat.beq rb (nat_lit 6) and_then
          tmIs s p (Nat.mul (nat_lit 2) r0) (Nat.mul (nat_lit 2) sr) c0 sc len (nat_lit 1) (sameK A s.D c tp (nat_lit 0)) and_then
          (force_as Bool or_else false case_on Nat.succ p giving fun p1 => tmIs s p1 (Nat.succ (Nat.mul (nat_lit 2) r0)) (Nat.mul (nat_lit 2) sr) c0 sc len
            (nat_lit 1) (sameK A s.D c tp (nat_lit 1)))) if_yes Nat.add p (nat_lit 3) if_no (nat_lit 0)) if_no (nat_lit 0)) if_no
  Nat.succ p

def termStep (k : Nat) : Step := fun i p l =>
  cons_as Option (St × List Nat) or_else none case_on l giving fun ty l => cons_as Option (St × List Nat) or_else none case_on l giving fun tp l =>
  cons_as Option (St × List Nat) or_else none case_on l giving fun r0 l => cons_as Option (St × List Nat) or_else none case_on l giving fun sr l =>
  cons_as Option (St × List Nat) or_else none case_on l giving fun c0 l => cons_as Option (St × List Nat) or_else none case_on l giving fun sc l =>
  cons_as Option (St × List Nat) or_else none case_on l giving fun len l => cons_as Option (St × List Nat) or_else none case_on l giving fun coef l =>
  force_as Option (St × List Nat) or_else none case_on A.rb tp giving fun rb =>
    bool_as Option (St × List Nat) case_on (Nat.beq ty k and_then Nat.blt tp A.T and_then Nat.beq rb (A.dims.getD k (0, 0, 0)).2.2 and_then
      Nat.blt coef A.V and_then
      Nat.blt (Nat.add r0 (Nat.mul sr (Nat.pred len))) (Nat.pow (nat_lit 2) (Nat.sub (A.dims.getD k (0, 0, 0)).2.1 rb)) and_then
      Nat.blt (Nat.add c0 (Nat.mul sc (Nat.pred len))) (Nat.pow (nat_lit 2) (Nat.sub (A.dims.getD k (0, 0, 0)).1 (nat_lit 6)))) if_yes
      (@Nat.rec (fun _ => Option (St × List Nat)) none
        (fun p' _ => force_as Option (St × List Nat) or_else none case_on Nat.succ i giving fun j => some ((j, p'), l))
        (placeOf A s k p tp r0 sr c0 sc len coef rb)) if_no none

def eqTm (a b : Tm) : Bool :=
  Nat.beq a.tpl b.tpl and_then Nat.beq a.r0 b.r0 and_then Nat.beq a.sr b.sr and_then Nat.beq a.c0 b.c0 and_then Nat.beq a.sc b.sc and_then
    Nat.beq a.len b.len and_then Nat.beq a.coef b.coef

def markK (l : List Tm) : Nat → Nat → St :=
  @List.rec _ (fun _ => Nat → Nat → St) (fun q m => (q, m)) (fun t _ ih q m =>
    force_as St or_else (0, 0) case_on tabK s.back q giving fun p =>
    force_as St or_else (0, 0) case_on Nat.lor m (Nat.shiftLeft (nat_lit 1) (bool_as Nat case_on eqTm t (s.tm p) if_yes p if_no s.n)) giving fun m' =>
    force_as St or_else (0, 0) case_on Nat.succ q giving fun q' => ih q' m') l

def marksK (t : TT) : Nat → Nat → St :=
  @TT.rec (fun _ => Nat → Nat → St) (fun q m => (q, m)) (fun w _ _ a b q m =>
    @Prod.rec _ _ (fun _ => St) (fun q m => @Prod.rec _ _ (fun _ => St) b (a q m)) (markK s (termsK w []) q m)) t

def Side.ok : Bool :=
  @Prod.rec _ _ (fun _ => Bool) (fun q m => Nat.beq q s.n and_then Nat.beq (Nat.succ m) (Nat.pow (nat_lit 2) s.n))
    (marksK s s.D.terms (nat_lit 0) (nat_lit 0))

end

noncomputable def Src.headOk (S : Src) (A : Aux) (ly : Lay) (ln M : Nat) : Bool :=
  numsK S.head = some ([ly.MU, ly.M, 4] ++ A.dims.flatMap (fun d => [d.1, d.2.1, d.2.2]) ++ [A.V - 1]) &&
  numsK S.nt = some [A.T] && numsK S.nm = some [M] && A.dims.length = 16 && 1 ≤ A.V && A.val 0 = 1 && ly.lty = 4 &&
  A.dims.all (fun d => 6 ≤ d.1 && d.1 ≤ ly.MU && d.2.2 ≤ d.2.1 && d.2.1 ≤ ly.M) &&
  A.dims[0]? = some (ly.mu, ly.mi + 5, 5) && A.y = 2 ^ ly.mu - ly.cut - 2 ^ ly.sl && ly.mu ≤ ly.MU && 2 ^ (ln + 2) ≤ A.y

end Aggregate.Iop.Fidelity.Kernel
