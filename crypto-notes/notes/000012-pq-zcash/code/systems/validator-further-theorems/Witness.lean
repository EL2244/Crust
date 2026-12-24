import Oracle
import Hiding.Code.BundleCloser
/-! The prototype's statements and witnesses, read from its bytes; the relation RelFull as a test; runs of programs on an oracle. -/
namespace Native
open ByteValidator hiding IO
def rd (p : String) : IO ByteArray := IO.FS.readBinFile p
/-- Head j of 784 bytes; the table of records has rows of 216 + 64 * 342 bytes from byte 784 on. -/
def stmtAt (heads records : ByteArray) (j : Nat) : Stmt := let o := 784 * j; let n := fun i k => natAt heads (o + i) k; let s := fun i k => slice heads (o + i) k
  let recs := (List.range (n 8 4)).map fun f => let r := 784 + 22104 * f; slice records (r + 22104 - 136) 136 ++ slice records (r + 80) (64 * natAt records (r + 72) 8)
  ⟨n 4 4, n 8 4, n 12 4, n 16 4, n 20 4 % 4096, n 20 4 / 4096, n 24 8, n 32 8, n 40 8, n 720 8, 0, 0, s 48 31, s 80 32, s 112 32, s 144 64, s 208 32, s 240 32,
    s 272 32, s 304 32, s 336 32, s 368 32, s 400 32, s 432 32, s 464 32, s 496 62, s 560 62, s 624 64, s 688 32, recs, [], [], [], []⟩
/-- The witness in the layout of the payment library, for capacity x.K; po are the ports. -/
def grpOf (x : Stmt) (po : Nat) (b : ByteArray) : Grp := let n := natAt b; let s := slice b
  let tm := 2 * n 808 8 + 1; let pe := n 800 8; let kd := H (subc 1 tm (s 416 64) (s 480 64)); let acc' := n 856 2; let rem' := n 858 2
  let acc := pe ^^^ (if x.g = 0 then 0 else acc'); let rem := (if x.g = 0 then tm else rem') / (if pe = 0 then 1 else 2)
  let at' := fun j => 928 + (2784 + 1360 * x.K) * j
  let ins := tab 2 fun j => let o := at' j
    InW.mk (n o 4 = 1) ⟨H (two 3 0 (s (o + 32) 32) kd), s (o + 64) 32, s (o + 96) 32, s (o + 160) 32, n (o + 4) 4, n (o + 16) 8⟩ (n (o + 8) 4) (s (o + 128) 32)
  let u := fun a r => le 2 a ++ le 2 r ++ zero 20; let ow := fun j => s (232 + 64 * j) 64
  let w : Wit := ⟨s 176 32, u acc rem, s 816 32, u acc' rem', H (two 15 0 (if x.g = 0 then ow 0 else zero 64) (s 208 24)), kd, H (two 14 3 (s 864 64) kd),
    n 408 8, n 848 8, ow, fun j => n (360 + 8 * j) 8, fun j => ins.getD j ⟨false, ⟨[], [], [], [], 0, 0⟩, 0, []⟩⟩
  let st : Seat := ⟨fun j => s (at' j + 32) 32, n 208 8, n 216 8, n 224 8, acc, rem, acc', rem', tm, if pe = 0 then 0 else pe.log2, s 864 64, s 416 64, s 480 64,
    s 0 48, s 48 64, s 112 32, pe ≠ 0⟩
  let z : More := ⟨s 376 32, s 144 32, fun t => s (544 + 64 * t) 64, fun j t => ((n (at' j + 24) 8).testBit t, s (at' j + 224 + 64 * t) 64),
    fun j f => let o := at' j + 2784 + 1360 * f; ⟨fun i => s (o + 16 + 32 * i) 32, n (o + 4) 4, n (o + 12) 4, fun t => ((n (o + 8) 4).testBit t, s (o + 144 + 64 * t) 64)⟩⟩
  ⟨x, po, w, st, z⟩
/-- The ports of a witness, as Ord.po forms them. -/
def portsFor (c : Cfg) (hm : Str) (y : Grp) : Nat := let n := fun f j => val (H ((y.w.ins j).yc c f)); let e := y.x.e
  cat [(512, n e 0), (512, n e 1), (512, y.x.p * n (e + 1) 0), (512, y.x.p * n (e + 1) 1), (512, val (H (y.w.Bc c y.x))), (512, val (H (y.w.Bc' y.x))), (256, val y.z.nu),
    (10176, fldB (b2B ∘ stream (two 22 1 y.z.ke y.z.nu)) 0 10176 ^^^ cat (sw c y.w y.s y.z)), (64, 0), (896, val (lk hm y.s.k y.s.Y))]
instance (o : Note) : Decidable o.Fits := by unfold Note.Fits; infer_instance
/-- The clauses of RelFull (Acceptance/Spec.lean), with those of RelSeat and Rel under it, each as a test. The paths and gaps that Rel only asks to exist are given. -/
def relFull (c : Cfg) (hm : Str) (y : Grp) : List (String × Bool) := let ⟨x, po, w, s, z⟩ := y; let both := fun (p : Nat → Bool) => p 0 && p 1
  let port := fun i => le 64 (po / 2 ^ (512 * i)); let leaf := H (two 2 0 (H (vkc s.Y)) s.uw)
  [("real", both fun j => let i := w.ins j; !i.real || i.b < 4096), ("dummy", both fun j => let i := w.ins j; i.real || (i.o.v = 0 && i.s.length = 32)),
  ("y0", both fun j => port j = H ((w.ins j).yc c x.e)), ("y1", x.p ≠ 1 || both fun j => port (2 + j) = H ((w.ins j).yc c (x.e + 1))),
  ("outs", both fun j => (w.ow j).length = 64 && w.v' j < 2 ^ 51 && x.cm j = (H (w.out c x j)).take 62),
  ("bal", (w.sm + w.v' 0 + w.v' 1 + x.fee + x.vp) % 2 ^ 64 = (w.sm' + (w.ins 0).o.v + (w.ins 1).o.v + x.vn) % 2 ^ 64),
  ("len", [w.th, w.u, w.th', w.u', w.fe, w.kd, w.Dp].map List.length = [32, 24, 32, 24, 64, 64, 64] && w.sm < 2 ^ 64 && w.sm' < 2 ^ 64),
  ("B", port 4 = H (w.Bc c x) && port 5 = H (w.Bc' x)),
  ("fe", w.fe = H (two 15 0 (if x.g = 0 then w.ow 0 else zero 64) (le 8 s.w ++ le 8 s.cap ++ le 8 s.lmax))),
  ("nums", w.v' 0 + x.fee = s.w && x.fee ≤ s.cap && x.l ≤ s.lmax && s.cap ≤ s.w && s.w < 2 ^ 51 && s.lmax < 2 ^ 56 && s.tm % 2 = 1 &&
    s.acc = s.pe ^^^ (if x.g = 0 then 0 else s.acc') && (s.on || s.ps = 0)),
  ("u", w.u = le 2 s.acc ++ le 2 s.rem ++ zero 20 && w.u' = le 2 s.acc' ++ le 2 s.rem' ++ zero 20 && [s.acc, s.rem, s.acc', s.rem', s.tm].all (· < 2 ^ 16)),
  ("Dp", s.Ds.length = 64 && w.Dp = H (two 14 3 s.Ds w.kd)), ("po", s.rt.length = 64 && s.hv.length = 64 && w.kd = H (subc 1 s.tm s.rt s.hv)),
  ("close", x.g ≠ 0 || s.rem' = 0), ("acc", x.g = 0 || s.acc' &&& s.acc = s.acc'), ("rem", s.rem = (if x.g = 0 then s.tm else s.rem') / if s.on then 2 else 1),
  ("on", !s.on || (x.g < x.R && s.ps < 16 && (x.g = 0 || !s.acc'.testBit s.ps) && s.acc.testBit s.ps && upAt s.ps z.sib leaf 4 = s.rt)),
  ("ins", both fun j => let i := w.ins j; decide i.o.Fits && (s.bl j).length = 32 && i.o.ak = H (two 3 0 (s.bl j) w.kd) && (i.real || i.b = x.e) &&
    (List.range 40).all (fun t => (z.path j t).2.length = 64) && (!i.real || climb 23 (z.path j) (wd (i.o.cm c) i.b) 40 = x.rt)),
  ("read", both fun j => let i := w.ins j; !i.real || (List.range' i.b (x.e - i.b)).all fun f => let r := z.rd j f; let y := val (i.o.nf c f); let q := x.recs.getD f []
    (List.range 4).all (fun t => (r.k t).length = 32) && r.t < 3 && r.x < 342 && val (r.k r.t) < y && y < val (r.k (r.t + 1)) &&
    (List.range 19).all (fun t => (r.p t).2.length = 64) && climb 25 r.p (H (frame 24 0 r.leaf)) 19 = if r.x < ntops q then topAt q r.x else padN 19),
  ("y1 = 0", x.p = 1 || po / 2 ^ 1024 % 2 ^ 1024 = 0),
  ("widths", [s.Y, s.uw, s.k, z.ke, z.nu].map List.length = [48, 64, 32, 32, 32] && (List.range 4).all fun t => (z.sib t).length = 64),
  ("pc", le 112 (po / 2 ^ 13568) = lk hm s.k s.Y),
  ("sealed", le 32 (po / 2 ^ 3072) = z.nu && po / 2 ^ 13504 % 2 ^ 64 = 0 && let a := cat (sw c w s z); let t := stream (two 22 1 z.ke z.nu)
    (List.range 10176).all fun n => po.testBit (3328 + n) = (t n ^^ a.testBit n))]
/-- Answers that are set: at a marked try of a group on zero bits, or a marked round of an approval, all blocks but the first come from the mark. -/
abbrev Set' := Std.HashMap ByteArray Ans
def programmed (g : Log) (s : Set') : Log := fun p => (g p).map fun a => s[pack p]?.elim a fun y i => if i = 0 then a i else y i
partial def runQ {α : Type} (g : Log) (s : Set') : Q α → Option (α × Set')
  | .done a => some (a, s)
  | .ask p n k => match g p with
    | none => none
    | some a => match n.bind (·.put) with
      | some y => if val (a 0).1 % 2 ^ 18 = 0 ∨ n.any (·.u ≠ 1) then runQ g (s.insert (pack p) y) (k fun i => if i = 0 then a i else y i) else runQ g s (k a)
      | none => runQ g s (k a)
def runP {α : Type} (g : Log) (p : Pg 0 α) : Option α := (runQ g ∅ (p.play (·.u.elim0) .done)).map (·.1)
/-- Files that hold one table and the matrix, which is all that the groups' prover reads. -/
def tableFiles (pid hm : Str) (t : ByteArray) : List ByteArray :=
  [pack (pid ++ [1] ++ hm), pack (zero 64 ++ le 8 t.size) ++ t, .empty, .empty, .empty, .empty]
end Native
