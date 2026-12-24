import Advice.Common
/-! Advice for the block proof's program: places of words and calls, the matcher's tapes, and the rows of the pads. -/
namespace Advice.Top
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.SliceQuantum SlotProgramsModel Decompile
abbrev σ := ℕ × ℕ × ℕ
variable (R : Raw) (μ : ℕ → ℕ)

/-- the word at each place -/
def words : Std.HashMap ℕ ℕ := R.loc.zipIdx.foldl (fun m x => m.insertIfNew (ByteImages.ky x.1) x.2) (.emptyWithCapacity R.loc.size)
/-- the op of each call -/
def callOps : Array ℕ := R.op.zipIdx.foldl (init := .replicate (8 * R.P.ct.size) R.op.size) fun a => fun
  | (.cl _ _ o, i) => a.setIfInBounds (callNumber R o) i
  | _ => a

/-- the tape goes on after the batch's verifier, which ends at op stop: n words of bits, then the arguments of the calls that hash items -/
def longTape (t : Tape) (stop n : ℕ) : Tape :=
  let cp := copies R
  let rest := R.op.extract stop R.op.size
  let cells := rest.flatMap fun
    | .cl p a _ => if (R.P.ct.getD (p / 8) default).d = LF2 then ((a.drop 2).map fun x => toFm R μ (source R cp x)).toArray else #[]
    | _ => #[]
  { t with inp := t.inp ++ ((rest.filterMap isRead).extract 0 n).map (place R) ++ cells }

/-- for each op, what shows that the rows force it: the view of the high bytes of a short input, or that a numerator is not zero -/
def forcing (vid : Array Q → ℕ × Q) : Array (List Fm × ℕ) :=
  let high := (Array.range 16).map fun n => vid (ReferenceVerifier.mat fun i => if i < 8 * n then 0 else Q.of (2 ^ i))
  (R.op.foldl (init := (#[], {})) fun (out, unit) => fun
    | .rd _ n _ => let v := high.getD n (0, 0); (out.push ([[(0, v.2)]], v.1), unit)
    | .dv x a b _ => (out.push (nonzero R unit (R.fw.getD a [])), noteUnit R μ unit x (R.fw.getD a []) (R.fw.getD b []))
    | _ => (out.push ([], 0), unit)).1

/-- a form that is one plain word gives the place of that word -/
def single (P : Prog) (s : Array ℕ) (p : ℕ) : Option ℕ := match P.form.getD (s.getD p 0) [] with
  | [(n, 0, c)] => if c = 1 then some n else none
  | _ => none
/-- the rows a b = c of one slot on three plain words, by the place of c: (slot, a, b) -/
def products (P : Prog) : Std.HashMap ℕ (ℕ × ℕ × ℕ) := (List.range' (P.cls.getD 0 0) (P.ns - P.cls.getD 0 0)).foldl (init := {}) fun m q =>
  match single P P.sa q, single P P.sb q, single P P.sc q with
  | some a, some b, some c => m.insert c (q, a, b)
  | _, _, _ => m

/-- The pads are the words in the x-slots from po on. One more row multiplies two words that no other slot names. -/
structure Pads where
  /-- by x-slot: the slot of the row that makes its word a product -/
  row : Std.HashMap ℕ ℕ
  free : Std.HashSet ℕ
  prod : Std.HashMap ℕ (ℕ × ℕ)
  /-- the further row: slot and factors -/
  last : ℕ × ℕ × ℕ
def pads (P : Prog) (po : ℕ) : Pads :=
  let pr := products P
  let xs := (List.range' po (P.sx.size - po)).filterMap fun x => (single P P.sx x).map (x, ·)
  let uses : Std.HashMap ℕ ℕ := [P.sa, P.sb, P.sc, P.sx].foldl (init := {}) fun m s => s.foldl (init := m) fun m f =>
    (P.form.getD f []).foldl (fun m t => m.alter t.1 fun n => some (n.getD 0 + 1)) m
  let (c, last) := (pr.toList.find? fun (c, _, a, b) => [a, b, c].all (uses.getD · 0 = 1)).getD (0, 0, 0, 0)
  let made := xs.filterMap fun (x, n) => pr[n]?.map (x, n, ·)
  ⟨.ofList (made.map fun (x, _, q) => (x, q.1)), .ofList (c :: last.2.1 :: last.2.2 :: xs.map (·.2)),
    .ofList ((c, last.2) :: made.map fun (_, n, q) => (n, q.2)), last⟩
/-- sl = the x-slots of a format's pads, in the order of its run -/
def Pads.census (D : Pads) (P : Prog) (sl : List ℕ) : AdZ :=
  let role : Std.HashMap ℕ ℕ := .ofList ((D.last.2.1, 1) :: (D.last.2.2, 2) :: sl.zipIdx.filterMap fun (x, j) => (single P P.sx x).map (·, j + 3))
  (D.free.contains, (role.getD · 0), (D.prod[·]?), D.last.1)

def advice (I : Im) (_dir : System.FilePath) (b : BatchAd) : IO (TopAd σ) := do
  let R := I.R
  let μ := (b.μ.getD · 0)
  let w := words R
  let ix := callOps R
  let long := longTape R μ b.tape b.stop (I.nb / 256)
  let ad := forcing R μ b.vid
  let D := pads R.P (R.hd.getD 45 0)
  let z := (Array.range I.nf).map fun i => D.census R.P ((I.tl R.P (.inl Im.c0, []) i).sl (I.fp i))
  let matcher := fun (t : Tape) (first : ℕ) (τ : Tb) => let F := Finder.of τ.R; (t.adv F.find, (first, 0, 0))
  pure ⟨b.VT, μ, (w.getD · R.loc.size), (ix.getD · R.op.size), matcher b.tape I.nb, matcher long 0, matcher {} 0, (ad.getD · ([], 0)),
    (D.row.getD · 0), (z.getD · (fun _ => false, id, fun _ => none, 0))⟩
end Advice.Top
