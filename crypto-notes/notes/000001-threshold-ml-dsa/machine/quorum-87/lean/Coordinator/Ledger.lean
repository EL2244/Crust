import Coordinator.Bridge
import Coordinator.Iface
import Coordinator.ListStmt
import Moulin.Fits
/-! The coordinator's code for a batch as a function of the oracles, and what the join asks of its programs. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
open MM.Share (groups)
noncomputable section

/-- The committees, the stored share and the task. -/
structure Lot where
  W : Num → Com
  fit : ∀ d, (W d).Fit
  d : Num
  x : File
  hd : E2E.Head
/-- round: the number of the message that comes next; ths n seals message n; ok: w holds the commitments. -/
structure Ledger where
  round : Nat := 1
  ns : List Y := []
  rid : Y := fun _ => 0
  ths : Nat → Y := fun _ _ => 0
  w : Nat → Fq := fun _ => 0
  ok : Bool := false
/-- A replay at place i, with the text of message |tr| + 2 before tags and seal. -/
structure Rerun where
  i : Place
  seeds : List Bytes
  rk : List (Place × Bytes)
  ω : Om := zeroOm
  tr : List Reply := []
variable (o : Ops) (c : Lot) (B : Ledger)
namespace Lot
def U : Setup := setup c.W c.fit
def R : Par := c.U.par c.hd
def Reads (task file : Bytes) : Prop := c.x.key.t.length = 2048 ∧ bytesOf c.x.name = task.take 64 ∧ (∃ b, file =
  bytesOf c.x.name ++ c.x.key.pk ++ encQ c.x.key.t ++ head c.W c.d ++ [b]) ∧
  taskOf .batch ((setOf task).headD 0) c.d c.d (c.W c.d) (c.W c.d) (some c.x) task 0 = some (c.hd, some c.x.name)
def lens : Nat × Nat := (groups c.R.f 3840, groups c.R.f 65536)
/-- The form of the record of the reply to round n > 1. -/
def bare (n : Nat) : Plan :=
  if n ≤ 18 then { runPlan c.R (c.R.S.headD 0) (n - 2) c.R.places.length with gS := 0, gW := (0, 0), tag := fun _ => False, key := 0 }
  else { ent := on c.R.S (if n = 19 then (0, 0) else c.lens), key := 0, rc := c.R.S.length }
def form (n : Nat) (i : Place) : Hon.Form := if n ≤ 18 then Hon.runForm c.R (n - 2) i else Hon.postForm c.R.S (Hon.post c.R (n - 19)) i
def parts (n : Nat) (i : Place) : List (Nat × Nat) := let F := c.form n i; [F.sum, F.ent, F.tell, F.give]
def size (n : Nat) (i : Place) : Nat := 64 * (c.form n i).keys + ((c.parts n i).map fun x => lenP x.1 + 3 * x.2).sum + 32 * (c.form n i).to.length
def seedNo (i : Place) : Nat := if i ∈ c.R.D then 40 else 0
def nonce (i : Place) : Y := B.ns.getD (c.R.places.idxOf i) fun _ => 0
/-- Place u has sent a tag for i in message n. -/
def Tags (n : Nat) (u i : Place) : Prop := i ∈ c.R.S ∧ u ≠ i ∧ (n ∈ [3, 11, 17, 18] ∧ u ∈ c.R.places ∨ n ∈ [19, 20] ∧ u ∈ c.R.S)
end Lot
def note (x : Bytes) : Option Ledger :=
  let n := B.round; let m := c.R.places.length
  if n = 1 then (if x.length ≠ 128 * m then none else
    let ns := tab m fun k => yAt x (64 * k); let rid := pubH o (.rid c.hd (some c.x.name) ns)
    some { B with round := 2, ns := ns, rid := rid, ths := upd B.ths 2 (pubH o (.first rid ns (tab m fun k => yAt x (64 * m + 64 * k)))) })
  else if 20 < n then none else ((c.bare n).read x).map fun y =>
    let v := y.1.x.com; let e := fun j => (v.ents j).q; let fit := n = 20 ∧ FitAll ptQ c.R.f c.R.S e 0 c.lens.2
    { B with round := n + 1, ths := upd B.ths (n + 1) (pubH o (.view (B.ths n) { v with aux := [y.2.2] })), ok := decide fit
             w := if fit then fun t => B.w t + (readLong ptQ c.R.f c.R.S e 65536).getD t 0 else match v.word with | .wrnd w => (w.getD · 0) | _ => B.w }
def sheet (req : Bytes) : Bytes := if ¬ (B.ok ∧ req.length ≤ 40) then [] else
  c.x.key.pk ++ head c.W c.d ++ (bytesOf B.rid ++ bytesOf (B.ths 21)) ++
    (nonces (codesOf (req.drop 32))).flatMap (fun a => (tab 2048 fun t => le 4 (B.w (2048 * a + t)).val).flatten) ++ c.R.S.map (·.val)
def strip (x : Bytes) (y : Y) (i : Place) (w : Bool) (a : Bytes) : Bytes := xorB a ((o.ro (.key x (.stream y i w))).take a.length)
def tagSum (g : Nat) (tags : Bytes) : Bytes := sumOf (tab g fun u => cut tags (64 * u) 64)
/-- The tags of G meet the hashes in the last message a. -/
def Meets (y : Y) (i : Place) (G : List Place) (tags a : Bytes) : Prop := ∀ (u : Nat) j, G[u]? = some j →
  (o.ro (.key (cut tags (64 * u) 64) (.thash y j i))).take 64 = cut a (64 * G.length + 64 * u) 64
def Vals (L : List (Nat × Nat)) (b : Bytes) : Prop := ∃ vs : List E2E.Vec, vs.map (fun v => (v.p.length, v.q.length)) = L ∧ vs.flatMap body <+: b
/-- **A false form** of the answer a of place i, to the last reply or (hand) to handed tags. -/
def Unformed (i : Place) (hand : Bool) (a tags binds : Bytes) : Prop :=
  let n := B.round; let G := peers c.U c.hd i n; let last := n = 18 ∧ i ∉ c.R.S; let h := (if last then 128 else 64) * G.length
  let t := strip o (tagSum G.length tags) (B.ths n) i false (a.drop h)
  i ∈ c.R.places ∧ a ≠ [] ∧ if hand then ¬ ∃ j ∈ G, a = [j.val] else if a.length = 1 then ¬ ∃ j, c.Tags (n - 1) j i ∧ a = [j.val]
  else if n = 1 then a.length ≠ 64 else if n = 21 ∨ 18 < n ∧ i ∉ c.R.S then True
  else if n = 2 then a.length ≠ c.size 2 i + 192 * (c.seedNo i + G.length) ∨ ¬ Vals (c.parts 2 i) a
  else a.length ≠ h + 64 + c.size n i ∨ tags.length = 64 * G.length ∧ if t.take 64 ≠ zeros 64 then last ∧ Meets o (B.ths n) i G tags a
    else ¬ Vals (c.parts n i) (t.drop (64 + 64 * (c.form n i).keys)) ∨ 7680 ≤ binds.length ∧ ∃ s, s < (c.form n i).keys ∧ ∀ u, u < 40 →
      (o.ro (.key (cut t (64 + 64 * s) 64) (.seedHash (c.nonce B i) i u))).take 192 ≠ cut binds (192 * u) 192
/-- The reply y to round n leads to the next hash in the record, and its list holds the hash of the private part. -/
def Bound (i : Place) (n : Nat) (y : Got) : Prop := pubH o (.view (B.ths n) { y.1.x.com with aux := [y.2.2] }) = B.ths (n + 1) ∧
  y.2.2[c.R.places.idxOf i]? = some (o.ro (.key [] (.rcpt (.later { y.1.x.prv with ok := fun _ => false } y.1.tags) y.2.1))).y
def Lot.spread (i : Place) : Plan := { sym := on (c.R.S.filter (· ≠ i)) c.lens, tag := fun j => j ∈ c.R.S ∧ j ≠ i, rc := c.R.S.length }
/-- **Message 20** differs from the values at 0 of the symbols in the reply r, with sym in the place of the own ones. -/
def Unloaded (i : Place) (r sum a sym : Bytes) : Prop :=
  let g := c.R.S.length - 1; let l := lenP c.lens.1 + 3 * c.lens.2; let t := strip o sum (B.ths 20) i false (cut a (64 * g) (64 + l))
  B.round = 20 ∧ i ∈ c.R.S ∧ sum.length = 64 ∧ a.length = 96 * g + 64 + l ∧ t.take 64 = zeros 64 ∧ ∃ y v,
    (c.spread i).read r = some y ∧ Bound o c B i 19 y ∧ v.Len c.lens ∧ body v = sym ∧
    let e := fun j => if j = i then v else y.1.x.prv.sym j; FitV c.R.f c.R.S e c.lens ∧ t.drop 64 ≠ body (valV c.R.S e c.lens)
def offs' {F : Type} [Lean.Grind.Field F] (pt : Place → F) (n : Nat) (e : Place → Option (List F)) : Bytes :=
  match decode pt c.R.f (2 * c.R.f + 1) n c.R.S fun i => (e i).getD [] with
  | some g => if ∀ i ∈ c.R.S, (e i).isSome then c.R.S.map fun i => bit (e i ≠ some (g (pt i))) else []
  | none => []
/-- **The list of round 19** in column u (the last one holds the last three values): by position, 1 if the values are off the decoded ones. -/
def listed19 (u : Nat) (sums heads cells : Bytes) : Bytes :=
  let w := c.R.S.length; let k := fun i => c.R.S.idxOf i; let z := fun i => (o.ro (.key (cut sums (64 * k i) 64) (.stream (B.ths 19) i false))).take (73 + (9 * u - 6 * (u / 23765)))
  let t := fun i => xorB (cut cells (9 * k i) 9) ((z i).drop (64 + (9 * u - 6 * (u / 23765))))
  if ¬ (B.round = 19 ∧ u < 23766 ∧ sums.length = 64 * w ∧ heads.length = 64 * w ∧ cells.length = 9 * w ∧ ∀ i ∈ c.R.S, (z i).take 64 = cut heads (64 * k i) 64) then []
  else if u < 1920 then offs' c ptP 2 fun i => valsRead 2 (t i) else offs' c ptQ 3 fun i => readQ 3 (t i)
def bindsOf (i : Place) (seeds : List Bytes) (rk : List (Place × Bytes)) : Bytes :=
  (seeds.zipIdx.map (fun s => (o.ro (.key s.1 (.seedHash (c.nonce B i) i s.2))).take 192) ++
    rk.map fun x => (o.ro (.key x.2 (.rkHash B.rid (lo i x.1) (hi i x.1)))).take 192).flatten
/-- **The disclosure** a: the verdict, and the replay that it opens. -/
def tell (room : Prop) (i : Place) (a tags binds : Bytes) : Bool × Option Rerun :=
  let G := c.R.places.filter (· ≠ i); let g := G.length; let n := c.seedNo i; let t := strip o (tagSum g tags) B.rid i true (a.drop (128 * g))
  let Y : Rerun := { i := i, seeds := tab n fun s => cut t (64 + 64 * s) 64, rk := G.zipIdx.map fun j => (j.1, cut t (64 + 64 * (n + j.2)) 64) }
  if ¬ (room ∧ 2 ≤ B.round ∧ i ∈ c.R.places ∧ a ≠ []) then (false, none) else if a.length ≠ 128 * g + 64 + 64 * (n + g) then (true, none)
  else if tags.length ≠ 64 * g ∨ binds.length ≠ 192 * (n + g) then (false, none)
  else if t.take 64 ≠ zeros 64 then (decide (Meets o B.rid i G tags a), none)
  else if binds ≠ bindsOf o c B i Y.seeds Y.rk then (true, none) else (false, some Y)
namespace Rerun
variable (Y : Rerun)
def view : View := E2E.view (alone c.R Y.i).C Y.ω Y.i ⟨fun _ => true, fetch o c.R Y.i B.rid (fun _ => zeros 64) Y.rk, .nil⟩
def text : Bytes := let m := c.R.send (Y.view o c B) .nil Y.i Y.tr
  plain ({ m with seeds := [] }, []) (if m.seeds = [] then [] else (audOf c.R (Y.tr.map (·.com))).map (Y.seeds.getD · []))
/-- The reply r; the engine reads neither aux nor ok. -/
def step (r : Bytes) (aux : List (List E2E.Y)) (ok : Place → Bool) : Option Rerun :=
  if 15 ≤ Y.tr.length then none else ((runPlan c.R Y.i Y.tr.length c.R.places.length).read r).bind fun y =>
    let v := y.1.x.com; let x : Reply := ⟨{ v with aux := aux, word := match v.word with
      | .salt b => if Y.tr.length = 1 then auditOf (nAud c.R) (nPairs c.R) b (o.ro (.pub (.audit B.rid b))).byte else .salt b
      | w => w }, { y.1.x.prv with ok := ok }⟩
    if ¬ (Bound o c B Y.i (Y.tr.length + 2) y ∧ c.R.Form Y.i Y.tr.length x ∧ c.R.test (Y.tr.map (·.com)) x.com) then none
    else some { Y with tr := Y.tr ++ [x], ω := match v.word with
      | .salt b => if Y.tr = [] then omOf (Y.seeds.zipIdx.map fun s => o.ro (.key s.1 (.dither B.rid b Y.i s.2))) else Y.ω
      | _ => Y.ω }
/-- The bytes that are hashed, if the sum opens the first bytes hd. -/
def sealedBy (sum hd : Bytes) : Option Bytes := let t := strip o sum (B.ths (Y.tr.length + 2)) Y.i false (Y.text o c B)
  if hd = [] then none else if Y.tr = [] then some ((Y.text o c B).drop 64) else if sum.length = 64 ∧ t.take 64 = hd then some t else none
end Rerun
def Lot.at (k : Nat) : Place := c.R.places.getD k 255

/-- The programs follow these functions. Rep reads the public part of the record only; without a task or replay all verdicts are 0. -/
structure BatchCoords (J : BatchCoord) (Rep : Ops → Option (Lot × Ledger) → Bytes → Prop) (Run : Ops → Option (Lot × Ledger × Rerun) → Store → Prop) : Prop where
  «open» : ∀ O o, Tied O o → ∀ task file, IsBytes task → IsBytes file → let z : Store := (.replicate (2 ^ 19) 0, [])
    let l := marks O J.open [z.1, z.2, task, file, [], []]
    (∀ c : Lot, c.Reads task file → Did z l [] fun z => Rep o (some (c, {})) z.1) ∧ ((¬ ∃ c : Lot, c.Reads task file) → Did z l [] fun z => Rep o none z.1)
  note : ∀ O o, Tied O o → ∀ x z a, Rep o x z.1 → IsBytes a → Did z (marks O J.note [z.1, z.2, a, [], [], []]) []
    fun z' => Rep o (x.bind fun x => (note o x.1 x.2 a).map (x.1, ·)) z'.1
  sheet : ∀ O o, Tied O o → ∀ x z a, Rep o x z.1 → IsBytes a →
    Did z (marks O J.sheet [z.1, z.2, a, [], [], []]) (x.elim [] fun x => sheet x.1 x.2 a) (·.1 = z.1)
  form : ∀ O o, Tied O o → ∀ x z a k (h : Bool) t b, Rep o x z.1 → z.2.length = 2 ^ 25 → IsBytes z.2 → IsBytes a → k < 256 → IsBytes t → IsBytes b →
    Did z (marks O J.form [z.1, z.2, a, [k, h.toNat], t, b]) [bit (∃ y, x = some y ∧ Unformed o y.1 y.2 (y.1.at k) h a t b)] (·.1 = z.1)
  load : ∀ O o, Tied O o → ∀ x z r k s a t, Rep o x z.1 → z.2.length = 2 ^ 25 → IsBytes z.2 → IsBytes r → k < 256 → IsBytes s → IsBytes a → IsBytes t →
    Did z (marks O J.load [z.1, z.2, r, k :: s, a, t]) [bit (∃ y, x = some y ∧ Unloaded o y.1 y.2 (y.1.at k) r s a t)] (·.1 = z.1)
  list : ∀ O o, Tied O o → ∀ x z u s h t, Rep o x z.1 → z.2.length = 2 ^ 25 → IsBytes z.2 → IsBytes s → IsBytes h → IsBytes t →
    Did z (marks O J.list [z.1, z.2, le 2 u, s, h, t]) (x.elim [] fun x => listed19 o x.1 x.2 (u % 2 ^ 16) s h t) (·.1 = z.1)
  tell : ∀ O o, Tied O o → ∀ x p a b r k t h, Rep o x p → IsBytes r → k < 256 → IsBytes t → IsBytes h →
    let z : Store := (.replicate a 0, .replicate b 0); let v := x.map fun x => (x, tell o x.1 x.2 (fits x.1.U x.1.hd a b) (x.1.at k) r t h)
    Did z (marks O J.tell [z.1, z.2, r, k :: t, p, h]) [(v.elim false (·.2.1)).toNat] (Run o (v.bind fun v => v.2.2.map (v.1.1, v.1.2, ·)))
  step : ∀ O o, Tied O o → ∀ x z r aux ok, Run o x z → IsBytes r → Did z (marks O J.step [z.1, z.2, r, [], [], []]) []
    (Run o (x.bind fun x => (x.2.2.step o x.1 x.2.1 r aux ok).map (x.1, x.2.1, ·)))
  same : ∀ O o, Tied O o → ∀ x z s hd h, Run o x z → IsBytes s → IsBytes hd → Octs 64 h → Did z (marks O J.same [z.1, z.2, s, hd, h, []])
    [bit (∃ y t, x = some y ∧ y.2.2.sealedBy o y.1 y.2.1 s hd = some t ∧ ¬ Gives O (hash .shake256 t 64) h)] (Run o x)
  /-- the places of rid and of the hashes in the record -/
  ths : ∀ o c B p, Rep o (some (c, B)) p → cut p 544 64 = bytesOf B.rid ∧ ∀ n, n < 22 → cut p (24576 + 64 * n) 64 = bytesOf (B.ths n)
  cost : ∀ p ∈ [J.open, J.note, J.sheet, J.form, J.load, J.list, J.tell, J.step, J.same], ∃ n, n < 2 ^ 31 ∧ p.cost = some n
end
end Threshold.Moulin.Out.L
