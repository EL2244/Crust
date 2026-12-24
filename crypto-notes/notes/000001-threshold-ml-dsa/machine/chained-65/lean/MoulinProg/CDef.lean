import MoulinProg.Layout
/-! What the checks read from an engine, and their state. All places are offsets in sx (words of 8 bytes modulo P, of 4 bytes modulo q)
or, for pc, in px. The checks write only their own rooms (oc in sx, pc in px), sent and the scratch. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Classical
noncomputable section

/-- Room of a check in sx and in px. -/
def chkSec (M2 : Nat) : Nat := 64 * (1944 + 6 * M2 + 8)
def chkPub : Nat := 320
/-- The factors of the products of a log, in order, and z_pub - x_0 of its relations. -/
def prodsOf (lg : Log Val FP) (s : Val → FP) : List (FP × FP) := (Layout.rows lg).map fun p => (p.2.1.eval s, p.2.2.eval s)
def zOf (lg : Log Val FP) (s : Val → FP) (t : Nat) : FP := lg.zp t - (lg.rel t).lin.eval s
def nsq (_ : Par) : Nat := 18728
def nprod (_ : Par) : Nat := 40925
def nrel (_ : Par) : Nat := 39022

/-- Places for a key generation; d holds them in this order, then M1 and M2. -/
structure OffK where
  (a b q0 q1 x y z oc pc : Nat)
def OffK.In (f : OffK) (R : Par) (d : Vec) : Prop := d.toList = [f.a, f.b, f.q0, f.q1, f.x, f.y, f.z, f.oc, f.pc, 972, R.M2]
/-- The shares as dealt (a, q0: deal plain, at dealers only; b, q1: deal kept), and at dealers the log: the products after the squares,
for which the sources stand, and z_pub - x_0 of all relations. All of it lies in the room of the engine, below oc. -/
structure LogK (R : Par) (i : Place) (f : OffK) (s : Val → FP) (u : Val → Fq) (lg : Log Val FP) (hd px sx : Vec) : Prop where
  b : W8 sx f.b (R.nP + 8) fun n => s (.inr n)
  q1 : W4 sx f.q1 (R.nq + 16) fun n => u (.inr n)
  a : i ∈ R.D → W8 sx f.a R.c1 fun n => s (.inl n)
  q0 : i ∈ R.D → W4 sx f.q0 16 fun n => u (.inl n)
  x : i ∈ R.D → W8 sx f.x (nprod R - nsq R) fun t => ((prodsOf lg s).getD (nsq R + t) (0, 0)).1
  y : i ∈ R.D → W8 sx f.y (nprod R - nsq R) fun t => ((prodsOf lg s).getD (nsq R + t) (0, 0)).2
  z : i ∈ R.D → W8 sx f.z (nrel R) (zOf lg s)
  low : 8192 ≤ f.a ∧ 8192 ≤ f.b ∧ 8192 ≤ f.q0 ∧ 8192 ≤ f.q1 ∧ 8192 ≤ f.x ∧ 8192 ≤ f.y ∧ 8192 ≤ f.z
  high : f.a + 8 * R.c1 ≤ f.oc ∧ f.b + 8 * (R.nP + 8) ≤ f.oc ∧ f.q0 + 64 ≤ f.oc ∧ f.q1 + 4 * (R.nq + 16) ≤ f.oc ∧
    f.x + 8 * (nprod R - nsq R) ≤ f.oc ∧ f.y + 8 * (nprod R - nsq R) ≤ f.oc ∧ f.z + 8 * nrel R ≤ f.oc
  room : f.oc + chkSec R.M2 ≤ word hd 288 ∧ 219168 ≤ f.pc ∧ f.pc + chkPub ≤ word hd 272

/-- Places for a packed batch; d holds them in this order, then numbers of the task. -/
structure OffP where
  (a b q x y lin mix x' y' up nc td oc pc : Nat)
def OffP.In (f : OffP) (T : Index.Task) (d : Vec) : Prop :=
  d.toList = [f.a, f.b, f.q, f.x, f.y, f.lin, f.mix, f.x', f.y', f.up, f.nc, f.td, f.oc, f.pc,
    0, T.M2, T.c, T.G, T.b, T.R, T.n0, Packed.Lay.nS T, Packed.Lay.nW T, Packed.Lay.oE T, T.Kc, T.wd * T.nmx]
def evA (a : Nat → FP) (φ : Packed.Aff FP) : FP := φ.fn (fun m _ => a m) 0
section
variable {T : Index.Task} (L : Packed.Layout FP EP Place T) (a b : Nat → FP)
def prods1 : List (FP × FP) := (List.range T.nrel).flatMap fun k => (L.relOf k).1.map fun p => (evA a p.1, evA a p.2)
def prods2 : List (FP × FP) := (List.range (648 * T.K)).flatMap fun t => ((L.uprods t).take 11).map fun p => (evA b p.1, evA b p.2)
end
/-- The values on S (va), on W (vb) and modulo q in the order of Comb; the products and linear terms from relation 2R on, for which a stands
below; the mixed values; at signers the second list of products, its results u', and nc and td, slot by slot. -/
structure LogP (R : Par) (i : Place) (f : OffP) (cs : List Common) (va vb : Nat → FP) (u : Nat → Fq) (hd px sx : Vec) : Prop where
  a : W8 sx f.a (Packed.Lay.nS R.task + 8) va
  x : W8 sx f.x (25 * R.task.b + 4346 * R.task.G) fun t => ((prods1 (R.lay cs) va).getD (2 * R.task.R + t) (0, 0)).1
  y : W8 sx f.y (25 * R.task.b + 4346 * R.task.G) fun t => ((prods1 (R.lay cs) va).getD (2 * R.task.R + t) (0, 0)).2
  lin : W8 sx f.lin (R.task.nrel - 2 * R.task.R) fun k => evA va ((R.lay cs).relOf (2 * R.task.R + k)).2
  mix : W8 sx f.mix R.task.b fun p => evA va (Packed.Layout.mxA R.task p)
  b : i ∈ R.S → W8 sx f.b (Packed.Lay.nW R.task + 8) vb
  q : i ∈ R.S → W4 sx f.q R.task.n2 u
  x' : i ∈ R.S → W8 sx f.x' (7128 * R.K) fun t => ((prods2 (R.lay cs) vb).getD t (0, 0)).1
  y' : i ∈ R.S → W8 sx f.y' (7128 * R.K) fun t => ((prods2 (R.lay cs) vb).getD t (0, 0)).2
  up : i ∈ R.S → W8 sx f.up (648 * R.K) fun t => vb (Packed.Lay.oU R.task + t) + Par.uSum cs t
  nc : i ∈ R.S → W8 sx f.nc (R.kap * R.task.b) fun n => evA vb ((R.lay cs).ncA (n % R.task.b) (n / R.task.b))
  td : i ∈ R.S → W8 sx f.td (R.kap * (248 * R.task.G)) fun n => evA vb ((R.lay cs).tdA (n % (248 * R.task.G)) (n / (248 * R.task.G)))
  low : ∀ n ∈ [f.a, f.b, f.q, f.x, f.y, f.lin, f.mix, f.x', f.y', f.up, f.nc, f.td], 8192 ≤ n
  high : f.a + 8 * (Packed.Lay.nS R.task + 8) ≤ f.oc ∧ f.b + 8 * (Packed.Lay.nW R.task + 8) ≤ f.oc ∧ f.q + 4 * R.task.n2 ≤ f.oc ∧
    f.x + 8 * (25 * R.task.b + 4346 * R.task.G) ≤ f.oc ∧ f.y + 8 * (25 * R.task.b + 4346 * R.task.G) ≤ f.oc ∧
    f.lin + 8 * (R.task.nrel - 2 * R.task.R) ≤ f.oc ∧ f.mix + 8 * R.task.b ≤ f.oc ∧ f.x' + 8 * (7128 * R.K) ≤ f.oc ∧
    f.y' + 8 * (7128 * R.K) ≤ f.oc ∧ f.up + 8 * (648 * R.K) ≤ f.oc ∧ f.nc + 8 * (R.kap * R.task.b) ≤ f.oc ∧
    f.td + 8 * (R.kap * (248 * R.task.G)) ≤ f.oc
  room : f.oc + chkSec R.task.M2 ≤ word hd 288 ∧ 219168 ≤ f.pc ∧ f.pc + chkPub ≤ word hd 272

/-- A call of a check leaves px outside its room, and sx between sent and its room, as they were. -/
structure Leaves (oc pc : Nat) (px sx px' sx' : Vec) : Prop where
  spx : px'.size = px.size
  ssx : sx'.size = sx.size
  bpx : Bnd px' 256
  bsx : Bnd sx' 256
  px : ∀ n, n < pc ∨ pc + chkPub ≤ n → rd px' n = rd px n
  sx : ∀ n, 8192 ≤ n → n < oc → rd sx' n = rd sx n
end
end Threshold.JPf
