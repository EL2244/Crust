import tools.PartAdvice
import tools.FrameAdvice
import LedgerRules.GlueRowsToSteps
import LedgerRules.SpanBackEndIds
/-! The two registries of the recursive module. For the five circuits sig 4, pay 5, mg 6, mv 7 and seal 17, the test is `rec5`, which `rec5_end` assumes.
    The eight circuits add null 1, sgx 2 and sgt 3. Their test `rec8` collects the checks that the theorems on single circuits assume. -/
namespace Module
open CompiledCircuits CompiledCircuits.Cfg LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.BackendDecider List Tools
/-- the tower's parameters, with the history proof of 16,384 rows -/
def cfg : CompiledCircuits.Cfg :=
  { net := 1, C := 4, lgE := 12, L := 512, lag := 512, dI := 25, room := 65536, dH := 32, maxN := 4095, pid := 0, branch := 1, one := 1, D := 0, pend := 0, own := 1, win := 0,
    age := 0, dv := 3, two := 0, K := 16384, dQuad := 13, m := 8, ts := 1, r := 2, d := 4, sc := 2 }
/-- ids in the order of the key, ranks and children -/
structure Registry where
  ids : List Nat
  rk : Nat → Nat
  kids : Nat → List (List Nat)
def five : Registry := ⟨ids5, rk5, kids5⟩
def eight : Registry where
  ids := [1, 2, 3, 4, 5, 6, 7, 17]
  rk i := if i < 3 then 0 else if i < 6 then 1 else if i < 8 then 2 else 3
  kids i := if i = 2 ∨ i = 3 then [[1, 2]] else if i = 6 then replicate 2 [5, 6, 7, 4, 3] else if i = 7 then [[5, 6, 7, 4, 3]] else if i = 17 then [[6, 7]] else []
variable (c : CompiledCircuits.Cfg) (R : Registry) (k : ByteArray) (b : Nat → ByteArray)
def sp (i : Nat) : Sp := { spShort b i with r0 := R.rk i, r1 := R.rk i, ch := (R.kids i).length }
def reg : Array Sp := (R.ids.map (sp R b)).toArray
/-- the children of sgt and seal have lower ranks -/
def fr (i : Nat) : FrameRows.Cfg := { c.frCfg i with ids := (R.kids i).map (·.map (.ofNat 64)), low := i = 3 ∨ i = 17, lo := .ofNat 64 (R.rk i), hi := .ofNat 64 (R.rk i) }
def nd (i : Nat) : WideChildrenModel.Nd := ⟨R.kids i, 12, 3, 12, 3, i ≠ 17⟩
/-- places of the signature rows of null, sgx and sgt among the words of `glueR` -/
def os (i : Nat) : List Nat := if i = 1 then [8, 12 + c.d] else [8]

/-! The statements that the tests look for, apart from the frame, the children's verifiers and the fold. -/
def rowParts (i : Nat) : List Tools.Part := (range (os c i).length).flatMap fun n => let q := names (1200 + 8 * n) 8
  [rel s!"row{n}" ((rowR.moved free false).stm c.cv) (names (1100 + 4 * n) 4 ++ q), rel s!"sig{n}" c.G q]
def parts (i : Nat) : List Tools.Part := let F := names 0 (4 + 10 * (R.kids i).length); let rows := names 1100 (4 * (os c i).length); let q := names 1000 8
  if i < 3 then rel "glue" ((glueR c.d 1 (i - 1) (os c i)).stm c.cv) (F.take 8 ++ rows) :: rowParts c i
  else if i = 3 then rel "glue" ((glueR c.d 1 2 (os c i)).stm c.cv) ((F.take 8).drop 4 ++ q ++ rows) :: rel "file" (((sR c.P box).moved free true).stm c.cv) (F.take 4 ++ q) :: rowParts c i
  else if i = 4 then rel "file" (((sR c.P c.Au).moved free true).stm c.cv) (F.take 4 ++ names 1200 (8 * c.r)) :: (range c.r).map fun n => rel s!"sig{n}" c.G (names (1200 + 8 * n) 8)
  else if i = 5 then inner c false ((c.cut.R.moved free false).stm c.cv) (F.take 4)
  else if i = 6 then [rel "app" ((mgR c.P).stm c.cv) (F.take 8 ++ (F.drop 14).take 4)]
  else if i = 7 then [rel "app" ((mvR c.P 912).stm c.cv) (F.take 8)]
  else []

/-! The test for eight circuits. -/
variable (d : AdFrames) (a : Nat → Tools.Adv)
/-- null, sgx and sgt: the checks in `Gl.Good`, `row_met` and `sgt_app` -/
def glueOk (i : Nat) : Bool := let F := pc (d.f i); let n := capSlot b i; let g := (a i).get "glue"; let rows := range (os c i).length
  let own := if i = 3 then ((pc g).drop 4).take 8 else []
  (glueR c.d 1 (i - 1) (os c i)).checkD c.cv (b i) n [] g.1 g.2 && pc g = (F.take 8).drop (if i < 3 then 0 else 4) ++ own ++ rows.flatMap (fun r => (pc ((a i).get s!"row{r}")).take 4) &&
  rows.all (fun r => let p := (a i).get s!"row{r}"; rowR.checkCL c.cv [c.G] (b i) n d.j false p.1 p.2 [(a i).get s!"sig{r}"]) &&
  (i < 3 || let p := (a i).get "file"; ((sR c.P box).moved d.j true).checkD c.cv (b i) n [] p.1 p.2 && pc p = F.take 4 ++ own)
def one8 (i : Nat) : Bool := ((sp eight b i).ok && even (b i)) && (eight.kids i = [] || WideChildrenModel.check (nd eight i) (b i) (capSlot b i) (d.f i).2 (d.v i)) &&
  FrameRows.check (fr c eight i) (b i) (capSlot b i) (d.f i).1 (d.f i).2 && if i < 4 then glueOk c b d a i else c.app5 b d i
def rec8 (key : W4) : Bool := (c.next c && c.G.port.length = 8) && ((blkOk k && blkEq k) && regKey k (reg eight b) = ws4 key) && (par (one8 c b d a) eight.ids.toArray).all id

/-! Files. A folder holds the block file k, the registry key, and for each id the circuit c.ID with its advice a.ID and t.ID. -/
/-- the registry whose circuits the folder holds -/
def regOf (name : String) : Registry := if name = "five" then five else eight
def byId {α} (x : α) (l : List (Nat × α)) (i : Nat) : α := (l.lookup i).getD x
def readCircuits (dir : String) : IO (Nat → ByteArray) := do pure (byId .empty (← R.ids.mapM fun i => do pure (i, ← IO.FS.readBinFile s!"{dir}/c.{i}")))
def readKey (dir : String) : IO W4 := do pure (of4 (words (← IO.FS.readBinFile s!"{dir}/key")))
def readAdvice (dir : String) : IO (AdFrames × (Nat → Tools.Adv)) := do
  let a := byId (← readAdv dir 0) (← R.ids.mapM fun i => do pure (i, ← readAdv dir i))
  let ts ← R.ids.mapM fun i => do pure (i, readTrace false (← IO.FS.readBinFile s!"{dir}/t.{i}"))
  let f := ts.map fun (i, t) => (i, Task.spawn fun _ => frameAd t (FrameRows.stm (fr c R i)))
  let v := ts.map fun (i, t) => (i, Task.spawn fun _ => if R.kids i = [] then noAd.2 else textLay t (WideChildrenModel.build (nd R i)))
  let q := (a 5).inner
  pure (⟨byId noAd (f.map fun x => (x.1, x.2.get)), fun i => (a i).get (if i < 6 then "file" else "app"), q.gh, q.he, q.hm,
    (range c.r).map fun n => (a 4).get s!"sig{n}", free, byId noAd.2 (v.map fun x => (x.1, x.2.get))⟩, a)
end Module
