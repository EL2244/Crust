import Advice.Decompile
import HidingJoin.ImageHidingTest
/-! What the advice generators share: the records that each part returns, readers of files, and the level certificates. Nothing here is trusted. -/
namespace Advice
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.SliceQuantum SlotProgramsModel

/-- the file adv.NAME of the advice folder; empty if there is none -/
def readAdv (dir : System.FilePath) (name : String) : IO ByteArray := do
  let p := dir / ("adv." ++ name)
  if ← p.pathExists then IO.FS.readBinFile p else pure .empty
def words32 (b : ByteArray) : Array ℕ := (Array.range (b.size / 4)).map fun i => r32 b (4 * i)
def words64 (b : ByteArray) : Array ℕ := (Array.range (b.size / 8)).map fun i => hw b i

unsafe def addrImpl {α : Type} (x : α) : ℕ := (ptrAddrUnsafe x).toNat / 8
/-- the address of an object, as a key of memo tables -/
@[implemented_by addrImpl] opaque addr {α : Type} (x : α) : ℕ

def rowKey (r : Row) : UInt64 := hash (ReferenceVerifier.rk r)
structure Finder where
  R : Array Row
  H : Std.HashMap UInt64 (List ℕ)
def Finder.of (R : Array Row) : Finder := ⟨R, R.size.fold (fun i _ m => m.alter (rowKey R[i]) fun l => some (i :: l.getD [])) (.emptyWithCapacity (2 * R.size))⟩
/-- the number of a normalized row in the table, or the table's size -/
def Finder.find (F : Finder) (r : Row) : ℕ := match F.H.getD (rowKey r) [] with
  | [i] => i
  | l => (l.find? (F.R[·]? = some r)).getD F.R.size

/-- for the wallet proofs' programs, lane 0 = V and lane 1 = S -/
structure LeafAd (τ ρ : Type) where
  f : ℕ → AdF
  aL : ℕ → AdL τ ρ
/-- for the batch's verifier -/
structure BatchAd where
  ro : ℕ → List ℕ
  tbl : ℕ → ℕ ⊕ ℕ
  VT : Array (Array Q)
  body : List HI
  vid : Array Q → ℕ × Q
  V : List ReferenceVerifier.Ins → Array Fm
  /-- for the matcher: new numbers of views, the tape, and the first op after the body -/
  μ : Array ℕ
  tape : Tape
  stop : ℕ
/-- for the block proof's program; VT extends the batch's views -/
structure TopAd (σ : Type) where
  VT : Array (Array Q)
  (μ inv ix : ℕ → ℕ)
  (A AT AD : Tb → Adv σ × σ)
  ad : ℕ → List Fm × ℕ
  row : ℕ → ℕ
  z : ℕ → AdZ
/-- for the circuits of V and S -/
structure CircuitAd where
  (p p' : CompiledCircuits.Prog)
  (L L' : CompiledCircuits.Lay)
  gh : CompiledCircuits.Prog × CompiledCircuits.Lay
  gs : List (CompiledCircuits.Prog × CompiledCircuits.Lay)
  (x x' : CompiledCircuits.Adv)
/-- for the history proof's verifier inside V -/
structure ChildAd where
  μ : CompiledCircuits.HiddenVerifierText.Map
  g : CompiledCircuits.Prog × CompiledCircuits.Lay

/-- the certificates of one format; w = the numbers of section 9 from the format's place on, u = those of a first level without pins -/
def certs (f : ReferenceVerifier.Fmt) (R0 : ℕ) (w u : ℕ → ℕ) : (LvC ⊕ UdC) × List LvC :=
  let folds := R0 :: f.lv.tail.map (·.fb)
  let c := (f.lv.zip folds).zipIdx.map fun ((q, R), j) =>
    let n := q.nco * 2 ^ q.lk
    (⟨f.X, R, f.LN + 9 - ((folds.take (j + 1)).drop 1).sum, n, f.mf * 2 ^ (folds.drop (j + 1)).sum, q.t, q.gq, q.gf, 1, n,
      w (5 * j), w (5 * j + 1), w (5 * j + 2), w (5 * j + 3), w (5 * j + 4) :: .replicate (R - 1) 1⟩ : LvC)
  let p := c.headD Im.c0
  (if u 0 = 0 then .inl p else .inr ⟨p.X, p.R, p.nv, p.n, p.k, p.t, p.gq, p.gf, u 0, u 1, u 2, u 3, u 4, u 5, u 6⟩, c.tail)
/-- number 0 is the batch, number 1 + i is format i under G -/
def levels (I : Im) (x : ℕ) : (LvC ⊕ UdC) × List LvC :=
  let s := sec I.m 9
  if x = 0 then certs (fmtK (sec I.m 3)) 7 (fun j => hw s (30 * I.nf + 7 + j)) fun j => hw s (30 * I.nf + j)
  else certs (I.f0 (x - 1)) (if I.top (x - 1) then 8 else 7) (fun j => hw s (30 * (x - 1) + j)) fun _ => 0

def join {σ : Type} (I : Im) (b : BatchAd) (t : TopAd σ) : ListProofImage.Ad σ :=
  let lv := (Array.range (I.nf + 1)).map (levels I)
  { ro := fun _ => b.ro, tbl := fun _ => b.tbl, VT := t.VT, body := fun _ => b.body, lv := (lv.getD · (.inl Im.c0, [])),
    μ := fun _ => t.μ, inv := fun _ => t.inv, ix := fun _ => t.ix, A := fun _ => t.A, vid := b.vid, ptr := addr, V := fun _ => b.V,
    rc := fun _ => .empty, ch := fun _ => 0, bv := fun _ => 0, ν := fun _ _ => 0, AT := fun _ => t.AT, AD := t.AD, ad := t.ad }
def joinCircuits (c : CircuitAd) : CompiledCircuits.Cfg.AdTop := ⟨c.p, c.p', c.L, c.L', c.gh, c.gs, c.x, c.x'⟩

def noAdv : Adv Unit × Unit := (⟨fun s _ => (s, [], 0), fun _ => 0, fun s _ => s⟩, ())
def noProg : CompiledCircuits.Prog × CompiledCircuits.Lay := (⟨#[], [], [], []⟩, ⟨fun _ => [], fun _ => 0, fun _ _ => []⟩)
end Advice
