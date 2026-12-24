import MoulinProg.CBase
import MoulinProg.PRelCode
/-! The packed batch: sizes, places in the room of the engine, and the state between replies. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task)
open MM.Packed.Lay
noncomputable section
variable (T : Task)

/-- Relations and products from round 4 up to round n, and the products of value j of round n. -/
def lb : Nat → Nat
  | 5 => 3 * T.b + 356 * T.G | 6 => 4 * T.b + 515 * T.G | 7 => 5 * T.b + 702 * T.G | 8 => 5 * T.b + 1532 * T.G
  | 9 => 5 * T.b + 1598 * T.G | 10 => 5 * T.b + 1628 * T.G | 11 => 5 * T.b + 1642 * T.G | 12 => 5 * T.b + 1890 * T.G | _ => 0
def xb : Nat → Nat
  | 5 => 14 * T.b + 356 * T.G | 6 => 24 * T.b + 515 * T.G | 7 => 25 * T.b + 702 * T.G | 8 => 25 * T.b + 1980 * T.G
  | 9 => 25 * T.b + 3810 * T.G | 10 => 25 * T.b + 3840 * T.G | 11 => 25 * T.b + 3854 * T.G | 12 => 25 * T.b + 4346 * T.G | _ => 0
def np (n j : Nat) : Nat :=
  if n = 4 then (if j < T.b then 9 else if j < 2 * T.b then 4 else 1) else if n = 5 then (if j < T.b then 10 else 1)
  else if n = 7 then (if j < 64 * T.G then 8 else 1) else if n = 8 then (if j < 28 * T.G then 64 else 1)
  else if n = 11 then (if j < 2 * T.G then 0 else 2) else 1
def pre (n j : Nat) : Nat := ((List.range j).map (np T n)).sum
def a2 : Nat := Index.cdiv T.n2 T.wd
def nF : Nat := a0 T * (T.m - T.fb - 1) + a1 T * (T.w - T.f - 1) + nD T * (T.κ - 1)
def nG : Nat := a2 T * (T.w - T.f - 1)
def nV : Nat := max (max (a0 T) (a1 T)) (max (a2 T) (nD T))
variable (e : Nat)
/-- The arrays in sx, from e on: values on S, on W and modulo q, masks, x-hat, the log, and over the log the room of the deal. -/
def xB : Nat := e + 8 * (nS T + 12)
def xQ : Nat := xB T e + 8 * (nW T + 12)
def xZ : Nat := xQ T e + 8 * T.n2
def xH : Nat := xZ T e + 8 * (T.wd * nD T)
def xX : Nat := xH T e + 22528 * T.Kc
def xY : Nat := xX T e + 8 * xb T 12
def xL : Nat := xY T e + 8 * xb T 12
def xM : Nat := xL T e + 8 * lb T 12
def xX' : Nat := xM T e + 8 * T.b
def xY' : Nat := xX' T e + 57024 * T.K
def xU : Nat := xY' T e + 57024 * T.K
def xN : Nat := xU T e + 5184 * T.K
def xD : Nat := xN T e + 8 * (T.κ * T.b)
def xC : Nat := xD T e + 8 * (T.κ * (248 * T.G))
def xT : Nat := xX T e + 8 * nV T
def xV : Nat := xT T e + 8 * (T.κ * (T.nmx + T.nun))
def xF : Nat := xV T e + 8 * (nV T * T.m)
def xG : Nat := xF T e + 8 * nF T
def top : Nat := max (max (xC T e + 96 * (2 * T.M1 + 6 * T.M2 + 8)) (xG T e + 8 * nG T)) (xX T e + 33792 * T.Kc)
def es : Nat := top T 0
def mx : Nat := 6 * max (nF T) (T.R + 24 * (T.M1 + T.M2)) + 3 * max (nG T) T.n2
def dims (me : Nat) : List Nat := [T.m, T.f, T.κ, T.K, T.w, me, T.fb, T.c, T.G, T.wd, T.b, T.R, T.Ka, T.Kc, T.nmx, T.nun, nD T, PM T,
  T.n0, T.n1, T.n2, xb T 12, T.M1, T.M2, base T, nS T, baseW T, nW T, oS T, oU T, nF T, lb T 12, a0 T, a1 T, a2 T,
  e, xB T e, xQ T e, xZ T e, xH T e, xL T e, xM T e, xX' T e, xY' T e, xU T e, xN T e, xD T e, xX T e, xY T e, xT T e, xV T e, xF T e, xG T e,
  mx T, es T, nG T, xC T e, nV T, 0, nKit T.K, nExt T.K T.w, 0, 0, 0]
/-- z holds the sizes of T, a task of a run, for the position me and the room from e on. Dims.get gives the entries one by one. -/
structure Dims (me : Nat) (z : Vec) : Prop where
  eq : z.toList = dims T e me
  hm : T.m ≤ 128
  me : me < T.m
  he : e < 2 ^ 40
def off : OffP := ⟨e, xB T e, xQ T e, xX T e, xY T e, xL T e, xM T e, xX' T e, xY' T e, xU T e, xN T e, xD T e, xC T e, 219232⟩

/-- sx is an array of bytes that holds the room of the engine. -/
structure Room (sx : Vec) : Prop where
  bnd : Bnd sx 256
  small : sx.size < 2 ^ 40
  top : top T e ≤ sx.size

/-- The factors of product 2R + t and the linear term of relation 2R + k, on the values a. -/
def fX (L : Packed.Layout FP EP Place T) (a : Nat → FP) (t : Nat) : FP := ((prods1 L a).getD (2 * T.R + t) (0, 0)).1
def fY (L : Packed.Layout FP EP Place T) (a : Nat → FP) (t : Nat) : FP := ((prods1 L a).getD (2 * T.R + t) (0, 0)).2
def fL (L : Packed.Layout FP EP Place T) (a : Nat → FP) (k : Nat) : FP := evA a (L.relOf (2 * T.R + k)).2
/-- The log holds x products and l relations. -/
structure Logged (L : Packed.Layout FP EP Place T) (a : Nat → FP) (x l : Nat) (sx : Vec) : Prop where
  x' : W8 sx (xX T e) x (fX T L a)
  y' : W8 sx (xY T e) x (fY T L a)
  l' : W8 sx (xL T e) l (fL T L a)
/-- The result of masked relation k. -/
def res (a : Nat → FP) (k : Nat) : FP := a (imask T k) + a (iret T k)

def vw (s : Strm) : View := ⟨s, fun _ _ _ => 0⟩
def eOf (R : Par) : Nat := outEnd R
/-- The state after the replies tr, up to the message of round 12. -/
structure Early (R : Par) (i : Place) (s : Strm) (tr : List Reply) (px sx : Vec) : Prop where
  a : W8 sx (eOf R) (nS R.task + 12) (R.onS (vw s) i tr)
  b : i ∈ R.S → W8 sx (xB R.task (eOf R)) (nW R.task + 12) (R.onW (vw s) i tr)
  q : i ∈ R.S → W4 sx (xQ R.task (eOf R)) R.task.n2 (R.onQ (vw s) i tr)
  z : W8 sx (xZ R.task (eOf R)) (R.task.wd * nD R.task) (R.zAt (vw s) i)
  hat : tr.length = 1 → i ∈ R.S → W8 sx (xH R.task (eOf R)) (2816 * R.task.Kc) fun n => R.onW (vw s) i tr (R.xAt n)
  live : 2 ≤ tr.length → R.task.Live (R.live (tr.map (·.com))) ∧ ∀ a, a < R.K → rd px (219168 + a) = R.live (tr.map (·.com)) a
  log : 2 ≤ tr.length → Logged R.task (eOf R) (R.lay (tr.map (·.com))) (R.onS (vw s) i tr) (xb R.task (min (tr.length + 3) 12))
    (lb R.task (min (tr.length + 3) 12)) sx
  mix : 4 ≤ tr.length → W8 sx (xM R.task (eOf R)) R.task.b fun p => evA (R.onS (vw s) i tr) (Packed.Layout.mxA R.task p)
  x' : 5 ≤ tr.length → i ∈ R.S → W8 sx (xX' R.task (eOf R)) (7128 * R.K) fun t =>
    ((prods2 (R.lay (tr.map (·.com))) (R.onW (vw s) i tr)).getD t (0, 0)).1
  y' : 5 ≤ tr.length → i ∈ R.S → W8 sx (xY' R.task (eOf R)) (7128 * R.K) fun t =>
    ((prods2 (R.lay (tr.map (·.com))) (R.onW (vw s) i tr)).getD t (0, 0)).2
  nc : 5 ≤ tr.length → i ∈ R.S → W8 sx (xN R.task (eOf R)) (R.kap * R.task.b) fun n =>
    evA (R.onW (vw s) i tr) ((R.lay (tr.map (·.com))).ncA (n % R.task.b) (n / R.task.b))
  up : 6 ≤ tr.length → i ∈ R.S → W8 sx (xU R.task (eOf R)) (648 * R.K) fun t => R.onW (vw s) i tr (oU R.task + t) + Par.uSum (tr.map (·.com)) t
  wp : 6 ≤ tr.length → W4 px 22560 (1536 * R.K) fun n => wpub (fun _ _ => 0) R (tr.map (·.com)) (n / 1536) (n % 1536)
  cand : 10 ≤ tr.length → ∀ a, a < R.T → rd px a = bit (R.cand (tr.map (·.com)) a).isSome
  td : 10 ≤ tr.length → i ∈ R.S → W8 sx (xD R.task (eOf R)) (R.kap * (248 * R.task.G)) fun n =>
    evA (R.onW (vw s) i tr) ((R.lay (tr.map (·.com))).tdA (n % (248 * R.task.G)) (n / (248 * R.task.G)))
/-- What all steps know of a packed run: the header, and the sizes in z. -/
structure At (R : Par) (i : Place) (hd px sx z : Vec) : Prop where
  pk : R.pk
  hdr : Hdr R i 512 (es R.task) (mx R.task) hd px sx
  dims : Dims R.task (eOf R) (R.places.idxOf i) z
/-- A contract for arguments that are equal to those of the call. -/
theorem args {p : Lang.Proc} {O : Oracle} {xs xs' : List Nat} {as : List Vec} {Q : Nat → (Nat → Vec) → Prop} (h : p.Does O xs as Q) (e : xs' = xs) :
    p.Does O xs' as Q := e ▸ h
end
end Threshold.JPf.Pk
