import Coordinator.LDef
import Coordinator.Pit
import Honest.SDef
import Moulin.Hear
/-! A batch with false places, round by round and without time. The coordinator is the function of Honest/Coordinator, the tests are those of Coordinator/Ledger. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
noncomputable section

/-- The task, the parties, the honest places, and what the others send as message n (0: on close). -/
structure Mixed where
  c : Lot
  C : Crew
  hon : Place → Prop
  bad : Nat → Place → Bytes
variable (o : Ops) (x : Mixed)
namespace Mixed
def key (i : Place) : Place → Bytes := (x.C.start o x.c.U i).2.pk
/-- After n replies: the processes, the messages n + 1, the coordinator and its last replies. -/
def run : Nat → (Place → SP) × (Place → Bytes) × RS × (Place → Bytes)
  | 0 => (fun i => (x.C.start o x.c.U i).2, fun i => if x.hon i then outOf (x.C.start o x.c.U i).1 else x.bad 1 i, {}, fun _ => [])
  | n + 1 => let s := run n; let y := coordinator o x.c.U x.c.hd x.C.name x.C.salt (n + 1) s.2.2.1 s.2.1
    let r := fun j => if Hears x.c.R (n + 1) j then call o x.c.U (s.1 j) (entryAt n) (y.2 j) [] else still (s.1 j)
    (fun j => (r j).2.1, fun j => if x.hon j then outOf (r j).1 else x.bad (n + 2) j, y)
variable (n : Nat)
/-- In round n: messages, coordinator, its record, texts, replies as they are read; the answers to close in place of reply n; the hashes in message 2. -/
def msg := (x.run o (n - 1)).2.1
def rs := (x.run o (n - 1)).2.2.1
def ledger : Ledger := { round := n, ns := x.c.R.places.map fun i => yAt (x.msg o 1 i) 0, rid := (x.rs o 2).rid, ths := fun m => (x.rs o m).th }
def text := textsOf o x.c.U x.c.hd n (x.rs o n) (x.msg o n)
def got := gotOf o x.c.U x.c.hd x.C.salt n (x.rs o n) (x.text o n) (sumsOf x.c.U x.c.hd n (x.msg o n))
def told (i : Place) : Bytes := if x.hon i then outOf (call o x.c.U ((x.run o (n - 1)).1 i) .close [] []).1 else x.bad 0 i
def binds (i : Place) : Bytes := (x.msg o 2 i).drop ((x.msg o 2 i).length - boundOf x.c i)
def mates (i : Place) := peers x.c.U x.c.hd i n
def hash77 (i j : Place) : Bytes := cut (x.binds o i) (192 * (x.c.seedNo i + (x.mates 2 i).idxOf j)) 192
def vtag (b : Place → Bytes) (j i : Place) : Bytes := cut (b j) (64 * (x.mates n j).idxOf i) 64
def tags (b : Place → Bytes) (i : Place) : Bytes := (x.mates n i).flatMap (x.vtag n b · i)
def Opens (b : Place → Bytes) (y : Y) (w : Bool) (i : Place) : Prop := let g := (x.mates n i).length
  (L.strip o (tagSum g (x.tags n b i)) y i w ((b i).drop ((if w ∨ Goes x.c.R n i then 128 else 64) * g))).take 64 = zeros 64
/-- All messages have come in their form and open, and both ends of a pair sent one hash; the public tests, without the audit. -/
def Came : Prop := ∀ i, Speaks x.c.R n i → let a := x.msg o n i; 1 < a.length ∧ ¬ Unformed o x.c (x.ledger o n) i false a (x.tags n (x.msg o n) i) (x.binds o i) ∧
  (3 ≤ n → x.Opens o n (x.msg o n) (x.rs o n).th false i) ∧ (n = 2 → ∀ j ∈ x.mates 2 i, x.hash77 o i j = x.hash77 o j i)
def Test : Prop := let R := x.c.R; let s := x.rs o n; let e := fun m i => (x.text o m i).m.ent
  if n = 19 then FitV R.f R.S (e 19) (3840, 65536) else if n = 20 then ∀ i ∈ R.S, e 20 i = syms R.f (valV R.S (e 19) (3840, 65536)) i else
  R.test s.cs ((x.rs o (n + 1)).cs.getD (n - 2) .nil) ∧ (n = 3 → ∀ u g, u < R.task.R → g < R.kap → LK.NzSquare (E2E.Hon.opened R s.cs (x.rs o 4).h 3 u g))
/-- The claim of i on the value tau from j can be read and is true at an honest j. If p holds and i is honest, it is false under the key of i, and j is corrupt. -/
def Fair (p : Prop) (i j : Place) (ty : Ty) (tau : Bytes) : Prop := ∀ fp, Octs 64 fp → let st : Claim := ⟨x.c.x.name, i, j, fp, ty, tau⟩
  ClaimOk st ∧ Spec.Small ty ∧ st.Form ∧ (x.hon j → Spec.Agrees o (x.key o j i) st) ∧ (p → x.hon i → ¬ Spec.Agrees o (x.key o i j) st ∧ ¬ x.hon j)
def label : Nat → Tn | 3 => .dealt | 11 => .held | 17 => .gate | 18 => .locked | 19 => .load | _ => .loaded
def Echo (p : Prop) (i j : Place) : Prop := let y := (x.got o n i).1
  x.Fair o p i j (.echo (x.rs o n).th (label n) (if n = 19 then y.x.prv.sym j else y.x.com.ents j)) (y.tags j)
/-- Claims on view tags: on each tag that misses its hash in a last message, and on one tag at least if the seal of an honest place stays shut. -/
def Sealed (b : Place → Bytes) (y : Y) (w : Bool) : Prop := (∀ i, Speaks x.c.R n i → 64 * (x.mates n i).length < (b i).length) → ∀ i, Speaks x.c.R n i →
  let G := x.mates n i; let tau := fun j => (o.ro (.key (x.vtag n b j i) (.thash y j i))).take 64
  (∀ j ∈ G, x.Fair o ((w ∨ Goes x.c.R n i) ∧ tau j ≠ cut (b i) (64 * G.length + 64 * G.idxOf j) 64) i j (.view y w) (tau j)) ∧
    (x.hon i → x.Opens o n b y w i ∨ ∃ j ∈ G, x.Fair o True i j (.view y w) (tau j))
def replay (Y : Rerun) : Nat → Option Rerun
  | 0 => some Y
  | r + 1 => (replay Y r).bind (·.step o x.c (x.ledger o n) ((x.run o (r + 2)).2.2.2 Y.i) ((x.rs o n).cs.getD r .nil).aux (okAt x.c.R r Y.i))
/-- Sums and tags for i that start as the true ones are true. -/
def Calm (b : Place → Bytes) (y : Y) (w : Bool) : Prop := ∀ i, x.hon i → Speaks x.c.R n i → (x.tags n b i).length = 64 * (x.mates n i).length →
  CalmT o (x.C.start o x.c.U i).2 y w (x.mates n i) (x.tags n b i)
/-- A message of i up to round n differs from the replay that starts at Y. -/
def Off (i : Place) (Y : Rerun) : Prop := ∃ m Z t, let z := coreOf x.c i (m + 2) (x.msg o (m + 2) i)
  m + 2 ≤ n ∧ x.replay o n Y m = some Z ∧ Z.sealedBy o x.c (x.ledger o n) (x.got o (m + 2) i).2.1 (z.take 64) = some t ∧ t ≠ z
/-- All messages have come. Exactly the false messages 20 are named. If more than 2f holders are honest, with entries that fit, and at most f are not,
round 19 names each false value and no honest holder. Before, honest places do not differ from their replay; and if all disclosures open, equal
hashes 77 hide equal keys and their streams are not rare, a message differs from its replay, or the tests pass and all texts are those of the replay. -/
def Named : Prop := let R := x.c.R; let B := x.ledger o n; let e := fun m i => (x.text o m i).m.ent; let sum := fun m i => (x.got o m i).2.1
  if n = 20 then ∀ i ∈ R.S, let p := e 20 i ≠ syms R.f (valV R.S (e 19) (3840, 65536)) i
    (p → ¬ x.hon i) ∧ (p ↔ Unloaded o x.c B i ((x.run o 19).2.2.2 i) (sum 20 i) (x.msg o 20 i) (body (syms R.f (e 19 i) i)))
  else if n = 19 then let H := R.S.filter (x.hon ·); let part := fun y l => R.S.flatMap fun i => cut (x.msg o 19 i) (64 * (R.S.length - 1) + y) l
    let v := fun u => listed19 o x.c B u (R.S.flatMap (sum 19)) (part 0 64) (part (64 + (9 * u - 6 * (u / 23765))) 9)
    2 * R.f < H.length → R.S.length ≤ H.length + R.f → FitV R.f H (e 19) (3840, 65536) → (x.Test o n ∨ ∃ u, 1 ∈ v u) ∧ ∀ t, ∀ i ∈ R.S, let b := fun u => (v u).getD (R.S.idxOf i) 0
      (x.hon i → b t = 0) ∧ (t < 3840 → FitAll ptP R.f (i :: H) (e 19 · |>.p) t (t + 1) ∨ b (t / 2) = 1) ∧
      (t < 65536 → FitAll ptQ R.f (i :: H) (e 19 · |>.q) t (t + 1) ∨ b (1920 + t / 3) = 1)
  else if n = 18 then x.Test o n else let d := x.told o n; let told := fun i => (tell o x.c B True i (d i) (x.tags 2 d i) (x.binds o i)).2
    (∀ i ∈ R.places, ∀ Y, x.hon i → told i = some Y → ¬ x.Off o n i Y) ∧ ∀ Y : Place → Rerun, let k := fun i j => ((Y i).rk.lookup j).getD []
    let h := fun i j => (o.ro (.key (k i j) (.rkHash B.rid (lo i j) (hi i j)))).take 64
    (∀ i ∈ R.places, told i = some (Y i) ∧ ∀ j ∈ x.mates 2 i, h i j = h j i → k i j = k j i) →
    ¬ E2E.Hon.FewP R (fun ⟨_, l, i, j, t⟩ => if i ∈ R.places then (Spec.fetch o R i B.rid (fun _ => zeros 64) (Y i).rk).p l i j t else 0) →
    (∃ i ∈ R.places, x.Off o n i (Y i)) ∨
      x.Test o n ∧ ∀ i ∈ R.places, ∀ m, m + 2 ≤ n → ∃ Z, x.replay o n (Y i) m = some Z ∧ let t := x.text o (m + 2) i; Z.text o x.c B = plain (t.m, []) t.keys
/-- Each reply before round n has a record. The coordinator's record, on such records, gives the hashes and tests of the run, and has the flag ok after reply 20. -/
def Booked : Prop := let y := fun m j r => Hears x.c.R (m + 1) j ∧ Noted x.c m ((x.run o (m + 1)).2.2.2 j) r; let B := x.ledger o n
  (∀ m, m + 1 < n → ∃ j r, y m j r) ∧ ∀ xs : List Bytes, xs.length + 1 = n → (∀ (m : Nat) r, xs[m]? = some r → ∃ j, y m j r) →
    ∃ D, ledgerAt o x.c xs = some D ∧ (n = 21 → D.ok = true) ∧ D.rid = B.rid ∧ (∀ m, 2 ≤ m → m ≤ n → D.ths m = B.ths m) ∧ Unformed o x.c D = Unformed o x.c B ∧
      tell o x.c D = tell o x.c B ∧ Unloaded o x.c D = Unloaded o x.c B ∧ listed19 o x.c D = listed19 o x.c B ∧ ∀ Z : Rerun, Z.tr.length + 2 ≤ n →
        Z.sealedBy o x.c D = Z.sealedBy o x.c B ∧ (Z.tr.length + 2 < n → Z.step o x.c D = Z.step o x.c B)
end Mixed
/-- **A batch.** Honest places start on equal keys, the draw of the audit does not run out, tags are calm, and the rounds before n have passed. Then honest
places are not named for a form or a disclosure and answer with a message or a fair complaint, or are ready; claims are fair; names are as in Named. -/
def GoesOn : Prop := ∀ o (x : Mixed) n, let R := x.c.R; let a := x.msg o n; let B := x.ledger o n; let d := x.told o n; let P := (x.run o 20).1
  R.Ok → x.c.hd.kind = .batch → x.C.hd = x.c.hd → x.C.name = some x.c.x.name → (∀ r, Octs 64 (x.C.salt r)) → (∀ m i, IsBytes (x.bad m i)) →
  (∀ i ∈ R.places, ∀ j ∈ x.mates 2 i, x.hon i → x.hon j → x.key o i j = x.key o j i) → (side o x.c.U x.c.hd x.C.salt B.rid).wd 1 ≠ .none →
  x.Calm o 2 d B.rid true → (∀ m, 3 ≤ m → m ≤ n → x.Calm o m (x.msg o m) (B.ths m) false) → 2 ≤ n → n ≤ 21 → (∀ m, 2 ≤ m → m < n → x.Came o m ∧ x.Test o m) →
  (∀ i, x.hon i → Speaks R n i → (x.msg o 1 i).length = 64 ∧ ¬ Unformed o x.c B i false (a i) (x.tags n a i) (x.binds o i) ∧
    (tell o x.c B True i (d i) (x.tags 2 d i) (x.binds o i)).1 = false ∧ ((∃ j, a i = [j.val] ∧ x.Echo o (n - 1) True i j) ∨
      if n = 21 then a i = [] ∧ UpS x.c.U (P i) ∧ (P i).th = B.ths 21 ∧ (P i).rid = some B.rid else 1 < (a i).length ∧ (n ≤ 17 → d i ≠ []))) ∧
  (∀ i j, x.c.Tags (n - 1) j i → x.Echo o (n - 1) False i j) ∧ (3 ≤ n → x.Sealed o n a (B.ths n) false) ∧ x.Sealed o 2 d B.rid true ∧
  (∀ i ∈ R.places, ∀ j ∈ x.mates 2 i, boundOf x.c j ≤ (x.msg o 2 j).length → x.Fair o (x.hash77 o i j ≠ x.hash77 o j i) i j (.run B.rid) (x.hash77 o j i)) ∧
  (x.Came o n → x.Named o n) ∧ x.Booked o n
end
end Threshold.Moulin.Out
