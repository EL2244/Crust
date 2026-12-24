import BlakeMatrices.FieldsComputable
import BlakeMatrices.Spec
/-! Instruction set, native semantics, symbolic semantics and the row checker. -/
namespace RowChecker
open TowerField
/-! fast arithmetic, proved equal to the definitions -/
def xtU (a : UInt64) : UInt64 := (a <<< 1) ^^^ (if a >>> 63 == 1 then 0x1b else 0)
def goU : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, r => r
  | n+1, a, b, r => goU n (xtU a) (b >>> 1) (if b &&& 1 == 1 then r ^^^ a else r)
theorem b63 (a : K) : (a >>> 63 = 1#64) ↔ a.getLsbD 63 = true := by
  constructor
  · intro h; have := congrArg (·.getLsbD 0) h; simpa using this
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simpa using h
    | succ i => rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ (by omega)]; simp
theorem b0 (a : K) : (a &&& 1#64 = 1#64) ↔ a.getLsbD 0 = true := by
  constructor
  · intro h; have := congrArg (·.getLsbD 0) h; simpa using this
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simpa using h
    | succ i => simp
theorem xtU_eq (a : UInt64) : (xtU a).toBitVec = xt a.toBitVec := by
  unfold xtU xt
  have : (a >>> 63 == 1) = a.toBitVec.getLsbD 63 := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toBitVec_inj, ← b63]; rfl
  rw [this]; cases a.toBitVec.getLsbD 63 <;> rfl
theorem goU_eq (b : K) (n) : ∀ (a c r : UInt64) (i), c.toBitVec = b >>> i → (goU n a c r).toBitVec = r.toBitVec ^^^ go b n a.toBitVec i := by
  induction n with
  | zero => intro a c r i _; simp [goU, go]
  | succ n ih =>
    intro a c r i h
    have e : (c &&& 1 == 1) = b.getLsbD i := by
      rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toBitVec_inj]
      show c.toBitVec &&& 1#64 = 1#64 ↔ _
      rw [b0, h]; simp
    rw [goU, go, ih _ _ _ (i+1) (by show c.toBitVec >>> 1 = _; rw [h, ← BitVec.shiftRight_add]), xtU_eq, e]
    cases b.getLsbD i <;> simp [BitVec.xor_assoc]
theorem go0 (n) : ∀ a i, go 0#64 n a i = 0#64 := by induction n <;> simp_all [go]
@[inline] def kU (a b : UInt64) : UInt64 := if b == 0 then 0 else goU 64 a b 0
theorem kU_eq (a b : UInt64) : (kU a b).toBitVec = kmul a.toBitVec b.toBitVec := by
  unfold kU kmul; split
  · next h => rw [beq_iff_eq] at h; subst h; exact (go0 _ _ _).symm
  · rw [goU_eq b.toBitVec 64 a b 0 0 (by simp)]; simp
def fmulU (a b : T) : T :=
  let a0 : UInt64 := ⟨a.c0⟩; let a1 : UInt64 := ⟨a.c1⟩; let a2 : UInt64 := ⟨a.c2⟩
  let b0 : UInt64 := ⟨b.c0⟩; let b1 : UInt64 := ⟨b.c1⟩; let b2 : UInt64 := ⟨b.c2⟩
  let p3 := kU a1 b2 ^^^ kU a2 b1
  let p4 := kU a2 b2
  ⟨(kU a0 b0 ^^^ p3).toBitVec, (kU a0 b1 ^^^ kU a1 b0 ^^^ p3 ^^^ p4).toBitVec, (kU a0 b2 ^^^ kU a1 b1 ^^^ kU a2 b0 ^^^ p4).toBitVec⟩
@[csimp] theorem fmul_fast : @fmul = @fmulU := by
  funext a b; simp only [fmul, fmulU, UInt64.toBitVec_xor, kU_eq]

def kT (a : K) : T := ⟨a, 0#64, 0#64⟩
def one : T := kT 1#64
def yT : T := ⟨0#64, 1#64, 0#64⟩
def y2T : T := ⟨0#64, 0#64, 1#64⟩
/-- a^(2^(n+1) - 2) -/
def invGo : Nat → T → T → T
  | 0, _, r => r
  | n+1, s, r => let s := fmul s s; invGo n s (fmul r s)
def finv (a : T) : T := invGo 191 a one
def flat (l : List K) : List (BitVec 32) := l.flatMap fun x => [x.extractLsb' 0 32, x.extractLsb' 32 32]
def unflat : List (BitVec 32) → List K
  | a :: b :: l => (b ++ a) :: unflat l
  | _ => []
/-- h_t(k, m) on 12 words -/
def H (t : K) (v : List K) : List K := unflat (BlakeCompression.compress (flat (v.take 4)) (flat (v.drop 4)) t 64#32 27#32)

notation "Reg" => Nat
inductive Instr
  | lin (ts : List (T × Reg)) (c : T)
  | inp (hint : Bool)
  | dot (ps : List (Reg × Reg)) (c : Reg)
  | mulk (a b : Reg)
  | div (a b : Reg) (kind : Nat) (e : Reg)
  | enf (ps : List (Reg × Reg)) (c : Reg)
  | bits (a : Reg) (lo n : Nat)
  | hash (t : Reg) (ins : List (Option Reg))
  | nodeZero (t c0 c1 c2 c3 b0 b1 b2 p q : Reg) (upper : Bool)
  | nodePub (t c0 c1 c2 c3 b : Reg)
  | less (x y : Reg)
  | pub (i : Nat) (a : Reg)
deriving DecidableEq
def Instr.ren (f : Reg → Reg) : Instr → Instr
  | .lin ts c => .lin (ts.map fun t => (t.1, f t.2)) c
  | .inp h => .inp h
  | .dot ps c => .dot (ps.map fun p => (f p.1, f p.2)) (f c)
  | .mulk a b => .mulk (f a) (f b)
  | .div a b k e => .div (f a) (f b) k (f e)
  | .enf ps c => .enf (ps.map fun p => (f p.1, f p.2)) (f c)
  | .bits a lo n => .bits (f a) lo n
  | .hash t ins => .hash (f t) (ins.map (Option.map f))
  | .nodeZero t c0 c1 c2 c3 b0 b1 b2 p q u => .nodeZero (f t) (f c0) (f c1) (f c2) (f c3) (f b0) (f b1) (f b2) (f p) (f q) u
  | .nodePub t c0 c1 c2 c3 b => .nodePub (f t) (f c0) (f c1) (f c2) (f c3) (f b)
  | .less a b => .less (f a) (f b)
  | .pub i a => .pub i (f a)
/-- registers below ins.size are the arguments, later ones are shifted to start at base -/
def shift (ins : Array Reg) (base : Nat) (r : Reg) : Reg := if r < ins.size then ins.getD r 0 else r - ins.size + base

/-! ### Native semantics: values, three tapes (proof and inputs, hints, unused tree slots), checks -/
section native
variable (x : Nat → K) (v : Reg → T)
def linV : List (T × Reg) → T → T
  | [], c => c
  | t :: ts, c => fadd (fmul t.1 (v t.2)) (linV ts c)
def dotV : List (Reg × Reg) → T
  | [] => T.zero
  | p :: ps => fadd (fmul (v p.1) (v p.2)) (dotV ps)
def fill : List (Option Reg) → List K → List K
  | [], _ => []
  | some r :: l, p => (v r).c0 :: fill l p
  | none :: l, p => p.headD 0 :: fill l p.tail
def isOne (r : Reg) : Bool := v r = one
/-- (hi, lo) child positions of three index bits -/
def digits (c0 c1 c2 : Bool) : Nat × Nat := if !c2 then (c1.toNat, c0.toNat) else if !c1 then (c0.toNat, 2) else (2, c0.toNat)
def place (pos : Nat) (cur s : List K) : List K := s.take (4 * pos) ++ cur ++ s.drop (4 * pos)
def need : Instr → Nat × Nat × Nat
  | .inp h => if h then (0, 1, 0) else (1, 0, 0)
  | .hash _ ins => (ins.count none, 0, 0)
  | .nodeZero _ _ _ _ _ b0 b1 b2 _ _ up => if !up && (digits (isOne v b0) (isOne v b1) (isOne v b2)).1 = 2 then (4, 0, 4) else (8, 0, 0)
  | .nodePub .. => (4, 0, 0)
  | _ => (0, 0, 0)
/-- the hash call of an instruction; r = the words read -/
def call (r : List K) : Instr → K × List K
  | .hash t ins => ((v t).c0, fill v ins r)
  | .nodeZero t c0 c1 c2 c3 b0 b1 b2 _ _ up => let d := digits (isOne v b0) (isOne v b1) (isOne v b2)
      ((v t).c0, place (if up then d.1 else d.2) [(v c0).c0, (v c1).c0, (v c2).c0, (v c3).c0] r)
  | .nodePub t c0 c1 c2 c3 b => ((v t).c0, [0#64, 0#64, 0#64, 0#64] ++ place (isOne v b).toNat [(v c0).c0, (v c1).c0, (v c2).c0, (v c3).c0] r)
  | _ => (0, [])
def bitK (b : Bool) : K := if b then 1#64 else 0#64
def eval (r : List K) (i : Instr) : List T × Bool := match i with
  | .lin ts c => ([linV v ts c], true)
  | .inp _ => ([kT (r.headD 0)], true)
  | .dot ps c => ([fadd (dotV v ps) (v c)], true)
  | .mulk a b => ([fmul (v a) (v b)], true)
  | .div a b _ _ => ([fmul (v a) (finv (v b))], v b ≠ T.zero)
  | .enf ps c => ([], dotV v ps = v c)
  | .bits a lo n => ((List.range' lo n).map fun j => kT (bitK ((v a).c0.getLsbD j)), (List.range 64).all fun j => (lo ≤ j && j < lo + n) || !(v a).c0.getLsbD j)
  | .hash .. | .nodeZero .. => let c := call v r i; ((c.2 ++ H c.1 c.2).map kT, true)
  | .nodePub .. => let c := call v r i; ((H c.1 c.2).map kT, true)
  | .less a b => ([kT (bitK ((v a).c0.toNat < (v b).c0.toNat))], true)
  | .pub j a => ([], v a = kT (x j))
structure St where
  env : Array T
  ok : Bool
  (p h s : List K)
def stepN (σ : St) (i : Instr) : St :=
  let v := fun r => σ.env.getD r T.zero
  let n := need v i
  let r := σ.p.take n.1 ++ σ.h.take n.2.1 ++ σ.s.take n.2.2
  let e := eval x v r i
  ⟨σ.env ++ e.1, σ.ok && e.2 && r.length == n.1 + n.2.1 + n.2.2, σ.p.drop n.1, σ.h.drop n.2.1, σ.s.drop n.2.2⟩
/-- every check passes and the tapes are consumed exactly -/
def Accepts (prog : List Instr) (p h s : List K) : Bool :=
  let σ := prog.foldl (stepN x) ⟨#[], true, p, h, s⟩
  σ.ok && σ.p.isEmpty && σ.h.isEmpty && σ.s.isEmpty
end native

/-! ### Symbolic semantics: linear combinations of columns and the rows each instruction relies on -/
structure Row where
  ps : List (Lc × Lc)
  c : Lc
deriving DecidableEq
def var (c : Nat) : Lc := [(c, one)]
def scale (a : T) (l : Lc) : Lc := if a = one then l else l.map fun e => (e.1, fmul a e.2)
def eqR (a b : Lc) : Row := ⟨[], a ++ b⟩
def mulR (a b c : Lc) : Row := ⟨[(a, b)], c⟩
def inW (u : Nat) : Nat := if u < 4 then 176 + u else 164 + u
section sym
variable (o zb cap : Nat) (L : Reg → Lc) (c : Nat → Nat)
def linL : List (T × Reg) → T → Lc
  | [], k => [(o, k)]
  | t :: ts, k => scale t.1 (L t.2) ++ linL ts k
def elem : Lc := [(c 0, one), (c 1, yT), (c 2, y2T)]
def wires (b : Nat) : List (Option Reg) → Nat → List Row
  | [], _ => []
  | some r :: l, u => eqR (var (256 * b + inW u)) (L r) :: wires b l (u + 1)
  | none :: l, u => wires b l (u + 1)
def outs (b : Nat) : List Lc := [var (256*b+184), var (256*b+185), var (256*b+186), var (256*b+187)]
def curR (b t c0 c1 c2 c3 : Nat) : List Row := [eqR (var (256*b+166)) (L t), eqR (var (256*b+180)) (L c0), eqR (var (256*b+181)) (L c1), eqR (var (256*b+182)) (L c2), eqR (var (256*b+183)) (L c3)]
def boolR (a : Lc) : Row := mulR a a a
/-- new registers, rows, side condition, columns consumed -/
def sym (i : Instr) : List Lc × List Row × Bool × Nat :=
  let b := c 0 / 256; let g := zb ≤ b && b < cap
  match i with
  | .lin ts k => ([linL o L ts k], [], true, 0)
  | .inp _ => ([var (c 0)], [], true, 1)
  | .dot ps k => ([elem c], [⟨ps.map fun p => (L p.1, L p.2), elem c ++ L k⟩], true, 3)
  | .mulk a d => ([var (c 0)], [mulR (L a) (L d) (var (c 0))], true, 1)
  | .div a d kind e => ([elem c], [mulR (elem c) (L d) (L a),
      if kind = 0 then eqR (L a) (var o) else if kind = 1 then eqR (L a ++ L d) (var o) else mulR (L e) (L a) (var o)], true, 3)
  | .enf ps k => ([], [⟨ps.map fun p => (L p.1, L p.2), L k⟩], true, 0)
  | .bits a lo n => ((List.range' lo n).map fun j => var (c (j - lo)),
      eqR ((List.range' lo n).map fun j => (c (j - lo), kT (BitVec.twoPow 64 j))) (L a) :: (List.range' lo n).map fun j => boolR (var (c (j - lo))), lo + n ≤ 64, n)
  | .hash t ins => ((List.range' 0 12).map (fun u => var (256 * b + inW u)) ++ outs b,
      eqR (var (256*b+166)) (L t) :: eqR (var (256*b+167)) [(o, kT 0x100001b00000040#64)] :: wires L b ins 0, g && ins.length = 12, 18)
  | .nodeZero t c0 c1 c2 c3 b0 b1 b2 p q up => ((List.range' 0 12).map (fun u => var (256 * b + inW u)) ++ outs b,
      [boolR (L b0), boolR (L b1), boolR (L b2), mulR (L b2) (L b1) (L p), mulR (L b0) (L b2 ++ L p) (L q),
       eqR (var (256*b+167)) ((o, kT 0x700001b00000040#64) :: (scale (kT 0x1e00000000000000#64) (if up then L b1 ++ (L p ++ L q) else L b0 ++ L q) ++
         scale (kT 0x6600000000000000#64) (if up then L p else L b2 ++ L p)))] ++ curR L b t c0 c1 c2 c3, g, 22)
  | .nodePub t c0 c1 c2 c3 d => (outs b,
      [boolR (L d), eqR (var (256*b+167)) ((o, kT 0x1900001b00000040#64) :: scale (kT 0x7800000000000000#64) (L d)),
       eqR (var (256*b+176)) [], eqR (var (256*b+177)) [], eqR (var (256*b+178)) [], eqR (var (256*b+179)) []] ++ curR L b t c0 c1 c2 c3, g, 22)
  | .less a d => ([[(256*b+191, one), (o, kT 3#64)]],
      [eqR (var (256*b+188)) (L a), eqR (var (256*b+189)) ((o, kT (BitVec.allOnes 64)) :: L d), boolR [(256*b+191, one), (o, kT 2#64)]], g, 5)
  | .pub j a => ([], [eqR (var (o + j)) (L a)], true, 1)
end sym
def merge (e : Nat × T) : Lc → Lc
  | [] => if e.2 = T.zero then [] else [e]
  | f :: l => if e.1 = f.1 then merge (e.1, fadd e.2 f.2) l else if e.2 = T.zero then merge f l else e :: merge f l
def norm (l : Lc) : Lc := match l.mergeSort (fun a b => a.1 ≤ b.1) with
  | [] => []
  | e :: l => merge e l
def normR (r : Row) : Row := ⟨(r.ps.map fun p => (norm p.1, norm p.2)).filter fun p => p.1 ≠ [] && p.2 ≠ [], norm r.c⟩
/-- rows implied by the given matrices: products, dot rows, linear rows and their three K-components -/
def rowsOf (g : Glue) : List Row := ⟨[], []⟩ :: (g.mul.map (fun r => mulR r.1 r.2.1 r.2.2) ++ g.dot.map (fun r => ⟨r.1, r.2⟩) ++
  g.lin.flatMap fun l => [⟨[], l⟩, ⟨[], l.map fun e => (e.1, kT e.2.c0)⟩, ⟨[], l.map fun e => (e.1, kT e.2.c1)⟩, ⟨[], l.map fun e => (e.1, kT e.2.c2)⟩])
def table (g : Glue) : Array Row := ((rowsOf g).map normR).toArray
structure Sy where
  lcs : Array Lc
  off : Nat
  ok : Bool
def stepS (o zb cap : Nat) (R : Array Row) (cols : Array Nat) (find : Row → Nat) (σ : Sy) (i : Instr) : Sy :=
  let s := sym o zb cap (fun r => σ.lcs.getD r []) (fun j => cols.getD (σ.off + j) 0) i
  ⟨σ.lcs ++ s.1.map norm, σ.off + s.2.2.2, σ.ok && s.2.2.1 && s.2.1.all fun r => let r := normR r; R[find r]? = some r⟩
/-- cols and find are untrusted -/
def check (o zb cap : Nat) (R : Array Row) (cols : Array Nat) (find : Row → Nat) (prog : List Instr) : Bool :=
  (prog.foldl (stepS o zb cap R cols find) ⟨#[], 0, true⟩).ok
/-- prog calls the subprogram q at instruction pos with arguments ins -/
def calls (o zb cap : Nat) (R : Array Row) (cols : Array Nat) (find : Row → Nat) (prog q : List Instr) (pos base : Nat) (ins : Array Reg) : Bool :=
  (prog.drop pos).take q.length = q.map (.ren (shift ins base)) && ((prog.take pos).foldl (stepS o zb cap R cols find) ⟨#[], 0, true⟩).lcs.size = base && ins.all (· < base)
end RowChecker
