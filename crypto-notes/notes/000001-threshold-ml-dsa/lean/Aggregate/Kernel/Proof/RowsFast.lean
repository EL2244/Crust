import Aggregate.Kernel.Proof.RowsDefs
/-! # The tests on rows, written with recursors for the kernel -/

namespace Aggregate.Iop.Fidelity.Kernel

local notation:10 "force_as " T " or_else " z " case_on " n " giving " k => @Nat.rec (fun _ => T) z (fun m _ => k m) (Nat.succ n)
local notation:10 "zero_as " T " case_on " n " if_yes " a " if_no " b => @Nat.rec (fun _ => T) a (fun _ _ => b) n
local notation:10 "bool_as " T " case_on " c " if_yes " a " if_no " b => @Bool.rec (fun _ => T) b a c

noncomputable section

def getK (t : NT) : Nat → Nat :=
  @NT.rec (fun _ => Nat → Nat) (fun v _ => v) (fun _ _ a b i =>
    zero_as Nat case_on Nat.land i (nat_lit 1) if_yes a (Nat.shiftRight i (nat_lit 1)) if_no b (Nat.shiftRight i (nat_lit 1))) t

def tabK (t : NT) (i : Nat) : Nat :=
  force_as Nat or_else (nat_lit 0) case_on Nat.shiftRight i (nat_lit 4) giving fun h =>
    Nat.land (Nat.shiftRight (getK t h) (Nat.mul (nat_lit 24) (Nat.land i (nat_lit 15)))) (nat_lit 16777215)

def segK (t : NT) (x : Nat) (s : ST) : Nat :=
  @ST.rec (fun _ => Nat) (fun start p d off base => force_as Nat or_else (nat_lit 0) case_on Nat.sub x start giving fun y =>
      force_as Nat or_else (nat_lit 0) case_on Nat.add off (Nat.mod y p) giving fun o =>
      Nat.add (Nat.add base (tabK t o)) (Nat.mul d (Nat.div y p)))
    (fun pivot _ _ a b => bool_as Nat case_on Nat.ble pivot x if_yes b if_no a) s

def narrowK (lo hi : Nat) (s : ST) : ST :=
  @ST.rec (fun _ => ST) (fun start p d off base => .s start p d off base) (fun pivot x y a b =>
    bool_as ST case_on Nat.ble pivot lo if_yes b if_no bool_as ST case_on Nat.ble pivot hi if_yes .n pivot x y if_no a) s

def nearK (p : Plc) (h : Nat) : ST :=
  force_as ST or_else p.segs case_on Nat.shiftLeft h (nat_lit 4) giving fun lo => force_as ST or_else p.segs case_on Nat.add lo (nat_lit 15) giving fun hi => narrowK lo hi p.segs

def atK (p : Plc) (x : Nat) : Nat :=
  @Plc.rec (fun _ => Nat) (fun size mask _ tab =>
    bool_as Nat case_on Nat.ble size x if_yes (nat_lit 0) if_no force_as Nat or_else (nat_lit 0) case_on Nat.shiftRight x (nat_lit 4) giving fun h =>
      Nat.land (segK tab x (nearK p h)) mask) p

def decK (rest : List Tm) (k : Nat) : Nat → List Tm :=
  @Nat.rec (fun _ => Nat → List Tm) (fun _ => rest) (fun _ ih n =>
    force_as List Tm or_else [] case_on Nat.land n (nat_lit 5192296858534827628530496329220095) giving fun w =>
    force_as List Tm or_else [] case_on Nat.land w (nat_lit 65535) giving fun a => force_as List Tm or_else [] case_on Nat.land (Nat.shiftRight w (nat_lit 16)) (nat_lit 65535) giving fun b =>
    force_as List Tm or_else [] case_on Nat.land (Nat.shiftRight w (nat_lit 32)) (nat_lit 65535) giving fun c =>
    force_as List Tm or_else [] case_on Nat.land (Nat.shiftRight w (nat_lit 48)) (nat_lit 65535) giving fun d =>
    force_as List Tm or_else [] case_on Nat.land (Nat.shiftRight w (nat_lit 64)) (nat_lit 65535) giving fun e =>
    force_as List Tm or_else [] case_on Nat.land (Nat.shiftRight w (nat_lit 80)) (nat_lit 65535) giving fun f =>
    force_as List Tm or_else [] case_on Nat.land (Nat.shiftRight w (nat_lit 96)) (nat_lit 65535) giving fun g =>
    force_as List Tm or_else [] case_on Nat.shiftRight n (nat_lit 112) giving fun m => Tm.mk a b c d e f g :: ih m) k

def termsK (n : Nat) (rest : List Tm) : List Tm := decK rest (Nat.land n (nat_lit 65535)) (Nat.shiftRight n (nat_lit 16))

def keepK (lo hi : Nat) (l : List Tm) : List Tm :=
  @List.rec Tm (fun _ => List Tm) [] (fun t _ ih => @Tm.rec (fun _ => List Tm) (fun _ r0 sr _ _ len _ =>
    bool_as List Tm case_on Nat.ble hi r0 if_yes ih if_no
      bool_as List Tm case_on Nat.ble lo (Nat.add r0 (Nat.mul sr (Nat.pred len))) if_yes t :: ih if_no ih) t) l

variable (D : Dat) (mul : Nat → Nat → Nat)

def candK (d : Nat) : Nat → List Tm × TT :=
  @Nat.rec (fun _ => Nat → List Tm × TT) (fun _ => (termsK D.terms.here [], D.terms)) (fun d ih b =>
    force_as List Tm × TT or_else ([], .e) case_on Nat.shiftRight b (nat_lit 1) giving fun h =>
    @Prod.rec _ _ (fun _ => List Tm × TT) (fun l t =>
      force_as List Tm × TT or_else ([], .e) case_on Nat.sub (Nat.add D.deep (nat_lit 2)) d giving fun s =>
      force_as List Tm × TT or_else ([], .e) case_on Nat.shiftLeft b s giving fun lo =>
      force_as List Tm × TT or_else ([], .e) case_on Nat.shiftLeft (Nat.succ b) s giving fun hi =>
      @TT.rec (fun _ => List Tm × TT) (keepK lo hi l, .e)
        (fun w x y _ _ => (termsK w (keepK lo hi l), .n w x y))
        (@TT.rec (fun _ => TT) .e (fun _ x y _ _ => zero_as TT case_on Nat.land b (nat_lit 1) if_yes x if_no y) t)) (ih h)) d

def valNodeK (h : Nat) : Nat := getK D.vals h

def valK (i : Nat) : Nat :=
  force_as Nat or_else (nat_lit 0) case_on Nat.shiftRight i (nat_lit 2) giving fun h =>
    Nat.land (Nat.shiftRight (valNodeK D h) (Nat.mul (nat_lit 256) (Nat.land i (nat_lit 3))))
      (nat_lit 115792089237316195423570985008687907853269984665640564039457584007913129639935)

def spreadK (k : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => (nat_lit 0)) (fun _ ih n => force_as Nat or_else (nat_lit 0) case_on Nat.shiftRight n (nat_lit 24) giving fun m =>
    Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight n (nat_lit 8)) (nat_lit 65535)) (Nat.mul (nat_lit 16) (Nat.land n (nat_lit 255)))) (ih m)) k

def wideK (tp : Nat) : Nat :=
  force_as Nat or_else (nat_lit 0) case_on getK D.tpls tp giving fun n => spreadK (Nat.land n (nat_lit 255)) (Nat.shiftRight n (nat_lit 8))

def prodK (k v : Nat) : Nat :=
  zero_as Nat case_on k if_yes valK D v if_no zero_as Nat case_on v if_yes valK D k if_no mul (valK D k) (valK D v)

def rowGoK (c k : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => (nat_lit 0)) (fun _ ih n => force_as Nat or_else (nat_lit 0) case_on Nat.shiftRight n (nat_lit 20) giving fun m =>
    force_as Nat or_else (nat_lit 0) case_on Nat.land (Nat.shiftRight n (nat_lit 6)) (nat_lit 16383) giving fun v =>
    Nat.xor (Nat.shiftLeft (prodK D mul c v) (Nat.mul (nat_lit 256) (Nat.land n (nat_lit 63)))) (ih m)) k

def rowK (id c : Nat) : Nat :=
  force_as Nat or_else (nat_lit 0) case_on getK D.rows id giving fun n => rowGoK D mul c (Nat.land n (nat_lit 255)) (Nat.shiftRight n (nat_lit 8))

def hitK (tp c0 sc k i : Nat) (rest : List Hit) : List Hit :=
  force_as List Hit or_else [] case_on wideK D tp giving fun m => force_as List Hit or_else [] case_on Nat.add c0 (Nat.mul sc i) giving fun c =>
    Hit.mk m k c :: rest

def hitsGoK (R : Nat) (l : List Tm) : List Hit :=
  @List.rec Tm (fun _ => List Hit) [] (fun t _ ih =>
    @Tm.rec (fun _ => List Hit) (fun tp r0 sr c0 sc len k =>
      bool_as List Hit case_on Nat.ble r0 R if_yes
        (zero_as List Hit case_on sr if_yes
          (bool_as List Hit case_on Nat.beq R r0 if_yes
            @Nat.rec (fun _ => List Hit) ih (fun i r => hitK D tp c0 sc k i r) len if_no ih) if_no
          force_as List Hit or_else [] case_on Nat.sub R r0 giving fun y => force_as List Hit or_else [] case_on Nat.div y sr giving fun i =>
            bool_as List Hit case_on Nat.ble len i if_yes ih if_no zero_as List Hit case_on Nat.mod y sr if_yes hitK D tp c0 sc k i ih if_no ih) if_no
        ih) t) l

def hitsK (R : Nat) : List Hit :=
  force_as List Hit or_else [] case_on Nat.shiftRight R (nat_lit 3) giving fun b => force_as List Hit or_else [] case_on D.deep giving fun d =>
    hitsGoK D R (candK D d b).1

def subGoK (g : Nat) (l : List Hit) : List Hit :=
  @List.rec Hit (fun _ => List Hit) [] (fun h _ ih => @Hit.rec (fun _ => List Hit) (fun m k c =>
    force_as List Hit or_else [] case_on Nat.land (Nat.shiftRight m (Nat.mul (nat_lit 256) g))
      (nat_lit 115792089237316195423570985008687907853269984665640564039457584007913129639935) giving fun w =>
    bool_as List Hit case_on Nat.beq w (nat_lit 0) if_yes ih if_no Hit.mk w k c :: ih) h) l

def partK (R g : Nat) : List Hit := subGoK g (hitsK D R)

def unionK (R g : Nat) : Nat :=
  @List.rec Hit (fun _ => Nat) (nat_lit 0) (fun h _ ih => Nat.lor h.wide ih) (partK D R g)

def putK (b x : Nat) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  @List.rec _ (fun _ => List (Nat × Nat)) [(b, x)] (fun e l ih =>
    @Prod.rec _ _ (fun _ => List (Nat × Nat)) (fun c y =>
      bool_as List (Nat × Nat) case_on Nat.beq b c if_yes (c, Nat.xor x y) :: l if_no (c, y) :: ih) e) l

def zerosK (l : List (Nat × Nat)) : Bool :=
  @List.rec _ (fun _ => Bool) true (fun e _ ih =>
    @Prod.rec _ _ (fun _ => Bool) (fun _ y => bool_as Bool case_on Nat.beq y (nat_lit 0) if_yes ih if_no false) e) l

def sweepK (sh : Nat) (l : List Hit) : List (Nat × Nat) → Bool :=
  @List.rec Hit (fun _ => List (Nat × Nat) → Bool) zerosK (fun h _ ih r =>
    @Hit.rec (fun _ => Bool) (fun m k c =>
      @Nat.rec (fun _ => Bool) (ih r) (fun id _ => ih (putK c (rowK D mul (Nat.succ id) k) r))
        (Nat.land (Nat.shiftRight m sh) (nat_lit 65535))) h) l

def wireK (x : Nat) : Nat := atK D.wire x
def wireBK (x : Nat) : Nat := Nat.shiftRight (wireK D x) (nat_lit 6)
def wireSK (x : Nat) : Nat := Nat.mul (nat_lit 256) (Nat.land (wireK D x) (nat_lit 63))
def unitK (x : Nat) : Nat := atK D.unit x
def andK (x : Nat) : Nat := atK D.and x

def placeK (v : Nat) (k : Nat → Nat → Bool) : Bool :=
  bool_as Bool case_on Nat.ble (nat_lit 1152921504606846976) v if_yes
    (bool_as Bool case_on Nat.ble (nat_lit 2305843009213693952) v if_yes place D v k if_no
      force_as Bool or_else false case_on Nat.shiftRight (Nat.sub v (nat_lit 1152921504606846976)) (nat_lit 6) giving fun u =>
      force_as Bool or_else false case_on unitK D u giving fun b => k b (Nat.mul (nat_lit 256) (Nat.land v (nat_lit 63)))) if_no
    force_as Bool or_else false case_on wireBK D v giving fun b => k b (wireSK D v)

def keysK (k : List (Nat × Nat) → Bool) (l : Lc Q) : Nat → Nat → List (Nat × Nat) → Bool :=
  @List.rec _ (fun _ => Nat → Nat → List (Nat × Nat) → Bool) (fun b x r => k (putK b x r))
    (fun e _ ih b x r => @Prod.rec _ _ (fun _ => Bool) (fun v c => force_as Bool or_else false case_on v giving fun v =>
      placeK D v fun b' s => bool_as Bool case_on Nat.beq b b' if_yes ih b (Nat.xor x (Nat.shiftLeft (pack c) s)) r if_no
        ih b' (Nat.shiftLeft (pack c) s) (putK b x r)) e) l

def opensK (k : List (Nat × Nat) → Bool) (l : Lc Q) : Bool :=
  @List.rec _ (fun _ => Bool) (k []) (fun e l _ => @Prod.rec _ _ (fun _ => Bool) (fun v c =>
    force_as Bool or_else false case_on v giving fun v => placeK D v fun b s => keysK D k l b (Nat.shiftLeft (pack c) s) []) e) l

def emptyK (l : Lc Q) : Bool := @List.rec _ (fun _ => Bool) true (fun _ _ _ => false) l

def fitsK (R g sh : Nat) (l : Lc Q) : Bool :=
  zero_as Bool case_on Nat.land (Nat.shiftRight (unionK D R g) sh) (nat_lit 65535) if_yes emptyK l if_no
    opensK D (sweepK D mul sh (partK D R g)) l

def plainK (n : Nat) (a b c : Lc Q) : Bool :=
  force_as Bool or_else false case_on n giving fun n => force_as Bool or_else false case_on atK D.row n giving fun x =>
  force_as Bool or_else false case_on Nat.shiftRight x (nat_lit 5) giving fun R => force_as Bool or_else false case_on Nat.mul (nat_lit 16) (Nat.land x (nat_lit 31)) giving fun r =>
    bool_as Bool case_on Nat.ble (nat_lit 256) r if_yes false if_no bool_as Bool case_on fitsK D mul R (nat_lit 0) r a if_yes
      (bool_as Bool case_on fitsK D mul R (nat_lit 4) r b if_yes fitsK D mul R (nat_lit 8) r c if_no false) if_no false

def linK (n : Nat) (a : Lc Q) : Bool :=
  force_as Bool or_else false case_on n giving fun n => force_as Bool or_else false case_on atK D.lin n giving fun x =>
  force_as Bool or_else false case_on Nat.shiftRight x (nat_lit 5) giving fun R =>
  force_as Bool or_else false case_on Nat.add (nat_lit 12) (Nat.land (Nat.shiftRight x (nat_lit 4)) (nat_lit 1)) giving fun g =>
  force_as Bool or_else false case_on Nat.mul (nat_lit 16) (Nat.land x (nat_lit 15)) giving fun r => fitsK D mul R g r a

def grpGoK (R k : Nat) : Nat → List (Lc Q × Lc Q) → Lc Q → Bool :=
  @Nat.rec (fun _ => Nat → List (Lc Q × Lc Q) → Lc Q → Bool)
    (fun _ l _ => @List.rec _ (fun _ => Bool) true (fun _ _ _ => false) l) (fun _ ih r l c =>
    @List.rec _ (fun _ => Bool)
      (bool_as Bool case_on fitsK D mul R (nat_lit 1) r [] if_yes (bool_as Bool case_on fitsK D mul R (nat_lit 5) r [] if_yes
        (bool_as Bool case_on fitsK D mul R (nat_lit 9) r c if_yes (force_as Bool or_else false case_on Nat.add r (nat_lit 16) giving fun r => ih r [] []) if_no
          false) if_no false) if_no false)
      (fun e l _ => @Prod.rec _ _ (fun _ => Bool) (fun a b =>
        bool_as Bool case_on fitsK D mul R (nat_lit 1) r a if_yes (bool_as Bool case_on fitsK D mul R (nat_lit 5) r b if_yes
          (bool_as Bool case_on fitsK D mul R (nat_lit 9) r c if_yes (force_as Bool or_else false case_on Nat.add r (nat_lit 16) giving fun r => ih r l []) if_no
            false) if_no false) if_no false) e) l) k

def grpK (n : Nat) (ab : List (Lc Q × Lc Q)) (c : Lc Q) : Bool :=
  force_as Bool or_else false case_on n giving fun n => force_as Bool or_else false case_on atK D.group n giving fun R => grpGoK D mul R (nat_lit 16) (nat_lit 0) ab c

def Dat.chkK : Chk := ⟨plainK D mul, grpK D mul, linK D mul, unitT D, andT D⟩

end

end Aggregate.Iop.Fidelity.Kernel
