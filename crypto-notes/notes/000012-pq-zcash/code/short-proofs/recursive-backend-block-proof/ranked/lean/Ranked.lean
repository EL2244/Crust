import Advice.Leaf
import Advice.Top
import Advice.Circuits
import Advice.Child
import TowerChecks.PlainFromModel
import LedgerRules.MergingBytesToEvents
import TowerBytes.TowerHiding
/-! ranked FOLDER [PART ..] : runs imageU, the test of the ranked merges' circuit file, and hide, the test for hiding, on the folder that image.py writes: part by part, and then whole.
All advice is computed here and is not trusted. -/
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.MergeTowerImage TowerProofs.SliceQuantum SlotProgramsModel Advice Advice.Decompile
namespace Ranked
variable (R : Raw) (μ : ℕ → ℕ)

/-- a claim on a table: a register for each entry of each factor -/
def claim (c x : ℕ) : M Unit := do
  let q := R.P.clm.getD c (0, 0, [])
  let f ← q.2.2.mapM fun
    | none => do pure [← emit (.ar (.form [] 1)) 1]
    | some l => l.mapM fun p => do pure ((← register R μ (R.fw.getD (R.P.sx.getD p 0) []) true).getD 0)
  setReg x (← emit (.ar (.tab q.1 f)) 1)

/-- The body of the verifier with which R starts. This is Decompile.run with claims on tables, and without its tape. -/
def body (ns : ℕ) (dp : ℕ → ℕ) (ref : List ReferenceVerifier.Ins) : Decompiled := (·.2) <| StateT.run (s := { reg := .replicate R.loc.size 0, formReg := .replicate R.fw.size 0 }) (m := Id) do
  let cp := copies R
  let mut ev ← silent ((R.op.extract 0 ns).filterMap isRead) ref
  let S := (R.op.extract 0 ns).filterMap isRead
  let mut skip := 0
  let mut i := ns
  for o in R.op.extract ns R.op.size do
    if skip > 0 then skip := skip - 1
    else match o, ev with
      | .rd x nb _, ev' =>
        if (← get).reg.getD x 0 = 0 then
          match ev' with
          | .snd v n :: l => let r ← emit .snd 1; setReg x r; setVar v r; absorb 1; ev ← silent S (.snd (v + 1) (n - 1) :: l)
          | .com :: l => discard (emit .com 0); root; skip := 1; ev ← silent S l
          | .coin .. :: _ => (if nb < 16 then fill else pure ()); setReg x (← emit .snd 1); absorb 1
          | .opn l nw qs v :: l' => opening R μ cp i l nw (dp l) qs v; ev ← silent S l'
          | _ => break
      | .cl p a x, .coin G v n :: l => if (counter R p).toNat % 256 = 2 then coin R i a x G v n; ev ← silent S l
      | .row p n out _, _ => if out.all (cp.getD · 0 = 0) then row R μ p n out
      | .dv x a b _, _ => divide R μ x a b; skip := 1
      | .mx .., _ => skip := 2
      | .tb c x _, _ => claim R μ c x
      | _, _ => pure ()
    i := i + 1
  discard (emit .fin 0)

/-- the state counts inputs and path steps, and holds the place of the last product -/
abbrev σ := ℕ × ℕ × ℕ
def divKey (a b : Fm) : UInt64 := hash (key (nf a), key (nf b))
def tabKey (t : ℕ) (f : List (List Fm)) : UInt64 := hash (t, f.map (·.map key))
/-- The matcher for any text against the program R. Inputs and path steps come in order; the rest is looked up. first = inputs that the text is given. -/
def matcher (first : ℕ) (τ : Tb) : Adv σ × σ :=
  let cp := copies R
  let inp := (R.op.filterMap isRead).map (place R)
  let mux := (R.op.filterMap isMux).map fun x => (List.range' x.1 4).map (place R)
  let call := calls R μ cp
  let put := fun (m : Std.HashMap UInt64 (Array (ℕ × List Fm × ℕ))) k v => m.alter k fun l => some ((l.getD #[]).push v)
  let ar := (R.op.zipIdx.foldl (init := (({} : Std.HashMap UInt64 (Array (ℕ × List Fm × ℕ))), ({} : Std.HashMap ℕ (Fm × Fm)))) fun (m, unit) => fun
    | (.row p n (some x) _, i) => if cp.getD x 0 ≠ 0 then (m, unit) else
      let r := nrm ((List.range' p n).map fun j => (fm R μ (R.P.sa.getD j 0), fm R μ (R.P.sb.getD j 0))) (fm R μ (R.P.sc.getD p 0) ++ place R x)
      (put m (rowKey r) (i, [place R x], 0), unit)
    | (.dv x a b _, i) => let z := nonzero R unit (R.fw.getD a [])
      (put m (divKey (fm R μ a) (fm R μ b)) (i, place R x :: z.1, z.2), noteUnit R μ unit x (R.fw.getD a []) (R.fw.getD b []))
    | _ => (m, unit)).1
  let tabs : Std.HashMap UInt64 (Fm × ℕ) := τ.C.zipIdx.foldl (fun m (x, c) => m.insertIfNew (tabKey x.1 x.2.1) (x.2.2, c)) {}
  let pub : Std.HashMap ℕ ℕ := R.loc.foldl (fun m n => if 52 < n % 4096 then m.insert (n % 4096 - 52) (n / 4096) else m) {}
  let F := Finder.of τ.R
  let look := fun (i m a : ℕ) k => let l := ar.getD k #[]; let y := (l.find? (a < ·.1)).getD (l.getD 0 (a, [], 0)); ((i, m, y.1), y.2)
  (⟨fun (i, m, a) => fun
      | .inp => ((i + 1, m, a), [inp.getD i []], 0)
      | .dot ps c => look i m a (rowKey (nrm ps c))
      | .div x y => look i m a (divKey x y)
      | .mux .. => ((i, m + 1, a), mux.getD m [], 0)
      | .call c _ x => ((i, m, a), [], call.getD (callKey c x) 0)
      | .tab t f => let y := tabs.getD (tabKey t f) ([], τ.C.size); ((i, m, a), [y.1], y.2)
      | .pub j => ((i, m, a), [], pub.getD j 0)
      | _ => ((i, m, a), [], 0),
    F.find, fun s _ => s⟩, (first, 0, 0))

/-- the places of a masked format's pads, of their products and of the words that pad later factors again; po = the first slot of the pads -/
def masks (f : ReferenceVerifier.Fmt) (P : Prog) (po : ℕ) (lm : LvC × LvC × List LvC) : Msk × (ℕ → ℕ → ℕ) := Id.run do
  let pd := (ReferenceVerifier.padsM f true).toList.zipIdx
  let own := ((pd.filter (·.1.isNone)).map (·.2)).toArray
  let word := fun (a : Array ℕ) i => ((P.form.getD (a.getD i 0) []).headD (0, 0, 0)).1
  let products : Std.HashMap (ℕ × ℕ) ℕ := .ofList (pd.filterMap fun (y, i) => y.map (·, i))
  let lp := fun i j => let a := own.getD i 0; let b := own.getD j 0; po + (products.get? (a, b)).getD (products.getD (b, a) 0)
  let rows : Std.HashMap ℕ ℕ := .ofList ((List.range' (P.cls.getD 0 0) (P.ns - P.cls.getD 0 0)).map fun q => (word P.sc q, q))
  let mut ui : List (List ℕ × ℕ) := []; let mut rl := []
  for g in ((f.clm.map (·.2)).eraseDups.mergeSort fun a b => ReferenceVerifier.Fmt.key a ≤ ReferenceVerifier.Fmt.key b).map ReferenceVerifier.MaskedSides.ks do
    let mut pre := g.take 1; let mut u := g.headD 0
    for x in g.tail.dropLast do
      pre := pre ++ [x]
      match ui.lookup pre with
      | some v => u := v
      | none => let v := f.fac.length + 2 + rl.length; ui := (pre, v) :: ui; rl := rl ++ [(v, u, x)]; u := v
  pure (⟨true, po, fun i => po + own.getD i 0, lp, fun l => (ui.lookup l).getD 0, rl, lm⟩, fun i j => rows.getD (word P.sx (lp i j)) 0)

/-- the table of views: powers of Frobenius, the 128 bits, the high half of a word, and the views of all programs -/
def views (l : List (Array (Array Q))) : Views × Array (Array ℕ) :=
  let own := (List.range 128).map (fun j => ReferenceVerifier.mat fun i => if i = j then 1 else 0) ++ [ReferenceVerifier.mat fun i => if i < 64 then 0 else Q.of (2 ^ (i - 64))]
  l.foldl (init := (own.foldl Views.add .frobenius, #[])) fun (T, out) view =>
    let y := view.foldl (init := (T, #[])) fun (T, μ) M => match (T.bySupport.getD (Views.support M) []).find? (T.VT[·]! = M) with
      | some v => (T, μ.push v)
      | none => (T.add M, μ.push T.VT.size)
    (y.1, out.push y.2)

def advice (I : Im) : Ad σ :=
  let raw := (Array.range (I.r + 1)).map fun i => pg (sec I.s (2 + i))
  let (T, vs) := views (raw.toList.map (·.P.view) ++ I.V.toList.map (·.P.view))
  let ν := fun y => ((vs.getD y #[]).getD · 0); let μ := fun x => ν (I.r + x)
  let s := sec I.m 9
  let lv := (Array.range (I.n + 1)).map fun x => if x = 0 then certs (I.fmt 0) 7 (fun j => hw s (7 + j)) (hw s) else certs (I.fmt x) (if x ≤ I.r then 8 else 7) (fun j => hw s (7 + 30 * x + j)) fun _ => 0
  let lv := (lv.getD · (.inl FTwoLanes.Im.c0, []))
  let prog := fun x => min (x - 1) I.r
  let fmt := (Array.range (I.n + 1)).map fun x => let f := I.fmt x; if x = 0 then TL.nF f else TL.nF (TL.nP (I.T.getD (prog x) ListProofImage.e0) f)
  let fmt := (fmt.getD · (fmtK .empty))
  let vk := vk0 (KeccakPrograms.ByteWires.parse (sec I.m 4)) (sec I.m 5) (fmt 0)
  let e := pg .empty
  let depth := fun x l => TL.dpO (fmt x) (l - 1)
  let d := Array.map Task.get <| (Array.range (I.n + 1)).map fun x => Task.spawn fun _ => let f := fmt x
    if x = 0 then body (raw.getD 0 e) (ν 0) f.ns (depth 0) vk.ref
    else body (I.V.getD (x - 1) e) (μ x) f.ns (depth x) (if x ≤ I.r then ReferenceVerifier.refM f true (r32 (I.pb x) 180) else f.ref)
  let d := (d.getD · { reg := #[], formReg := #[] })
  let w := (Array.range (I.n + 1)).map fun x => let R := I.V.getD (x - 1) e; (Top.words R, Top.callOps R, R.loc.size, R.op.size)
  let w := (w.getD · ({}, #[], 0, 0))
  let u : UK := ⟨(0, 0), (0, 0), (0, 0), 0, 256, (128 + ·)⟩
  let K := fun i => (KeccakPrograms.ByteWires.parse (sec I.m i)).P
  let em : KeccakPrograms.Emb × KeccakPrograms.Emb := (.pm vk.P (K 16) ⟨0, #[], #[], [], []⟩ 0, .pm vk.P (K 15) (K 16) (r32 (sec I.m 16) 4))
  let a : Ad σ :=
    { ro := fun x => ((d x).ro.getD · []), tbl := fun x l => .inl (depth x l - 1), VT := T.VT, body := fun x => (d x).body.toList, lv, μ,
      inv := fun x => let y := w x; (y.1.getD · y.2.2.1), ix := fun x => let y := w x; (y.2.1.getD · y.2.2.2),
      A := fun x => matcher (I.V.getD (x - 1) e) (μ x) (fmt x).ns, vid := T.find, ptr := addr, V := fun x _ => (d x).V,
      ν, AT := fun x => matcher (raw.getD (prog x) e) (ν (prog x)) 0,
      ms := fun x f P => let c := lv x; masks f P (r32 (I.pb x) 180) (c.1.getLeft?.getD FTwoLanes.Im.c0, c.2.headD FTwoLanes.Im.c0, c.2.tail),
      u, sf := fun _ => [], em := fun r => if r = 0 then em.1 else em.2 }
  -- the forms of the children's statements are what the text returns
  let F := I.fds
  let sf := (Array.range (I.r + 1)).map fun x => Thunk.mk fun _ => if x = 0 then [] else
    let P := { ren a.VT (a.ν (x - 1)) (I.T.getD (x - 1) ListProofImage.e0) with view := a.VT }; let y := a.AT x P.tb; let fd := F.getD (x - 1) (0, 0)
    let c : Kid := ⟨r32 (I.rc (x - 1)) 0, (fmt (x - 1)).ns, [fd], a.body (x - 1)⟩
    ((sym P.tb y.1 (if x = 1 then ChainGlue.txtB (I.uk a) true c fd else ChainGlue.txtM (I.uk a) (2 ^ (I.gg 0 + 2 + x)) c fd) y.2).map (·.1)).getD []
  { a with sf := fun x => (sf[x]?.map (·.get)).getD [] }

/-- the census of pads of the program P, whose run has its pads in the x-slots sl -/
def census (P : Prog) (_ : ℕ) (sl : List ℕ) : (ℕ → Bool) × (ℕ → ℕ) × (ℕ → Option (ℕ × ℕ)) :=
  let z := (Top.pads P (sl.foldl min P.sx.size)).census P sl; (z.1, z.2.1, z.2.2.1)

def hex (s : List Char) : ByteArray := match s with
  | a :: b :: l => let d := fun (c : Char) => if c.isDigit then c.toNat - 48 else c.toNat - 87; ByteArray.mk #[.ofNat (16 * d a + d b)] ++ hex l
  | _ => .empty
end Ranked
open Ranked CompiledCircuits

def main (args : List String) : IO UInt32 := do
  let dir :: want := args | throw (.userError "ranked FOLDER [PART ..]")
  let m ← IO.FS.readBinFile s!"{dir}/image"
  let pin := GSeal.ImagePinning.d32 (hex (← IO.FS.readFile s!"{dir}/digest").trimAscii.toString.toList) 0
  let c := Kit.c4; let I := opn m
  let lane := fun (j : ℕ) (b : ByteArray) => Leaf.lane (KeccakPrograms.ByteWires.parse (sec m (16 - j))).P (I.sh j) (sec m (7 + 11 * j)) b
  let v ← readAdv dir "V.leaf"; let s ← readAdv dir "S.leaf"
  let v := Thunk.mk fun _ => lane 0 v; let s := Thunk.mk fun _ => lane 1 s
  let f := fun (j : ℕ) => (if j = 0 then v else s).get.1; let aL := fun (j : ℕ) => (if j = 0 then v else s).get.2
  let d ← Circuits.advice c m dir; let ch ← Child.advice c m dir d
  let a := advice I; let F := I.fds
  let formats : List String := ["batch", "Bs", "M2", "M3", "M4", "W1", "W2", "W4"]
  let names : List String := ["views"] ++ formats.map (· ++ ".verifier") ++ ["count"] ++ (["V", "S"].flatMap fun (j : String) => ["c2", "c3", "c4", "c5"].map fun (k : String) => j ++ "." ++ k) ++
    (formats.flatMap fun x => [x ++ ".t2", x ++ ".u3"]) ++ ["bits"] ++ formats.flatMap fun x => [x ++ ".text", x ++ ".body", x ++ ".shape"]
  let tower : List (Unit → Bool) := if h : I.Inj F then I.parts a (Cfg.adM m f) F aL h else []
  let hidden : List (Unit → List Bool) := if h : I.Inj I.fds then I.hzs a (Cfg.adM m f) census h else []
  let part := fun (name : String) (f : Unit → Bool) => (name, f)
  let parts := [part "digest" fun _ => ByteImages.hash m = pin, part "tags" fun _ => c.tagsM I, part "header" fun _ => I.hdOk, part "ranges" fun _ => tasks I.rngs] ++ names.zip tower ++
    [part "checkC" fun _ => c.checkC (sec m 6) (sec m 7) d.p d.L d.gh d.x ch.μ ch.g, part "checkS" fun _ => c.check .s (sec m 17) (sec m 18) d.p' d.L' d.gs d.x'] ++
    (formats.tail.zip hidden).map fun (x, y) => part (x ++ ".hide") fun _ => (y ()).all id
  let run := (parts.filter fun (p : String × (Unit → Bool)) => want.isEmpty || want.any fun (w : String) => w.isPrefixOf p.1).map fun (p : String × (Unit → Bool)) => (p.1, Task.spawn (prio := .dedicated) fun _ => p.2 ())
  let bad := (run.filter fun (p : String × Task Bool) => !p.2.get).map (·.1)
  IO.println s!"{run.length} parts, failing {bad}"
  if !want.isEmpty then return if run.isEmpty then 2 else if bad.isEmpty then 0 else 1
  let ok := c.imageU m a f aL pin d.p d.p' d.L d.L' d.gh ch.g d.gs d.x d.x' ch.μ
  IO.println s!"imageU {ok}"
  let hides := I.hide a (Cfg.adM m f) census
  IO.println s!"hide {hides}"
  return if ok && hides then 0 else 1
