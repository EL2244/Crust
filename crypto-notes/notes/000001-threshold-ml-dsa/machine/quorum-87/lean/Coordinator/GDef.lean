import Coordinator.BatchStmt
/-! Notions for a batch with false places. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
noncomputable section
variable (o : Ops) (x : Mixed) (n : Nat) (i : Place)
structure Ctx : Prop where
  ok : x.c.R.Ok
  kind : x.c.hd.kind = .batch
  hd : x.C.hd = x.c.hd
  name : x.C.name = some x.c.x.name
  salt : ∀ r, Octs 64 (x.C.salt r)
  keys : ∀ i ∈ x.c.R.places, ∀ j ∈ x.mates 2 i, x.hon i → x.hon j → x.key o i j = x.key o j i
  draw : (side o x.c.U x.c.hd x.C.salt (x.rs o 2).rid).wd 1 ≠ .none
def proc : SP := (x.run o (n - 1)).1 i
def sums : Place → Bytes := sumsOf x.c.U x.c.hd n (x.msg o n)
def skip : Nat := (if Goes x.c.R n i then 128 else 64) * (x.mates n i).length
/-- The common part of reply n as it is kept, and the value under the tag of j for i. -/
def kept : Common := (x.rs o (n + 1)).cs.getD (n - 2) .nil
def under (j : Place) : E2E.Vec := if n = 19 then (x.got o n i).1.x.prv.sym j else (x.got o n i).1.x.com.ents j
/-- What the coordinator reads in round n. -/
structure Read : Prop where
  mute : ∀ i, ¬ Speaks x.c.R n i → x.text o n i = {}
  fit : ∀ i, Speaks x.c.R n i → (formAt x.c.R n i).Fits (x.text o n i)
  two : n = 2 → ∀ i ∈ x.c.R.places, x.msg o 2 i = (x.text o 2 i).enc ++ x.binds o i ∧ (x.binds o i).length = boundOf x.c i
  shut : 3 ≤ n → ∀ i, Speaks x.c.R n i → sums o x n i = tagSum (x.mates n i).length (x.tags n (x.msg o n) i) ∧
    (x.msg o n i).length = skip x n i + 64 + (x.text o n i).enc.length ∧
    L.strip o (sums o x n i) (x.rs o n).th i false ((x.msg o n i).drop (skip x n i)) = zeros 64 ++ (x.text o n i).enc
  sum : ∀ j, Octs (if n = 2 then 0 else 64) (sums o x n j)
/-- The process P of the honest place i has sent the text t as message n. -/
structure Sat (P : SP) (t : Text) : Prop where
  hd : P.hd = x.c.hd
  me : P.i = i
  rid : P.rid = some (x.rs o 2).rid
  pk : P.pk = x.key o i
  alive : P.dead = false
  round : P.round = n
  th : P.th = (x.rs o n).th
  fit : (formAt x.c.R n i).Fits t
  tags : t.tags = mkTags o P P.th ((formAt x.c.R n i).to.map fun j => (Mixed.label n, j, if n = 19 then syms x.c.R.f t.m.ent j else t.m.ent))
  out : if n = 2 then x.msg o 2 i = t.enc ++ bindsOf o x.c (x.ledger o 2) i P.seeds P.rk else let G := x.mates n i
    x.msg o n i = outOf (sealed o P P.th false G (if Goes x.c.R n i then G else []) (t.m, t.tags) t.keys) ∧ P.sk = sumKey o P P.th false G
  run : P.rk = (x.mates 2 i).map (fun j => (j, derive o (x.key o i j) (.run (x.rs o 2).rid (lo i j) (hi i j)))) ∧
    P.seeds.length = x.c.seedNo i ∧ ∀ s ∈ P.seeds, Octs 64 s
  binds : x.binds o i = bindsOf o x.c (x.ledger o 2) i P.seeds P.rk
  eng : n ≤ 18 → P.cs = none ∧ P.t.dead i = false ∧ (P.t.tr i).map (·.com) = (x.rs o n).cs ∧ P.rc = (x.rs o 2).rc ∧ ∃ J, P.t.join i = some J ∧
    J.link = (fun _ => true) ∧ (n ≠ 2 → (x.c.R.send (view (alone x.c.R i).C P.ω i J) J.key i (P.t.tr i)).ent = t.m.ent)
  post : 19 ≤ n → P.sent = t.m.ent ∧ ∃ cs, P.cs = some cs ∧ cs.length + 2 = n
  more : n ≤ 18 → let J : Join := ⟨fun _ => true, Spec.fetch o x.c.R i (x.rs o 2).rid P.pk P.rk, P.share⟩
    let m := x.c.R.send (view (alone x.c.R i).C P.ω i J) P.share i (P.t.tr i)
    P.t.join i = some J ∧ P.t.tr i = tab (n - 2) (fun r => ⟨kept o x (r + 2), { (x.got o (r + 2) i).1.x.prv with ok := okAt x.c.R r i }⟩) ∧
    P.ω = (if n = 2 then zeroOm else omOf (P.seeds.zipIdx.map fun c => o.ro (.key c.1 (.dither (x.rs o 2).rid (x.C.salt 0) i c.2)))) ∧ P.seeds = (proc o x 2 i).seeds ∧
    t.m = { m with seeds := [] } ∧ t.keys = if m.seeds = [] then [] else (audOf x.c.R ((P.t.tr i).map E2E.Reply.com)).map (P.seeds.getD · [])
  last : n = 20 → t.m.ent = syms x.c.R.f (valV x.c.R.S (fun j => (x.text o 19 j).m.ent) (3840, 65536)) i
/-- The coordinator has read the true text and sum of i. -/
def Heard : Prop := Sat o x n i (proc o x n i) (x.text o n i) ∧ sums o x n i = if n = 2 then [] else (proc o x n i).sk
/-- Place i complains of the tag of j in reply n. -/
def Denied (j : Place) : Prop := x.msg o (n + 1) i = [j.val] ∧ x.c.Tags n j i ∧ x.told o (n + 1) i = [] ∧
  (x.got o n i).1.tags j ≠ (o.ro (.key (x.key o i j) (.echo (Mixed.label n) j i (x.rs o n).th (under o x n i j)))).take 32
/-- The string b i is sealed by the honest place i. -/
def Shut (b : Place → Bytes) (y : Y) (w : Bool) : Prop := ∃ (P : SP) (m : Inner) (keys : List Bytes), P.i = i ∧ P.pk = x.key o i ∧
  b i = outOf (sealed o P y w (x.mates n i) (if w ∨ Goes x.c.R n i then x.mates n i else []) m keys)
/-- The streams and blocks of the disclosures Y, the side values of the coordinator, and the run of the engine on them. -/
def om (Y : Place → Rerun) : Om := let R := x.c.R; let rid := (x.rs o 2).rid; let s := fun i => Spec.fetch o R i rid (fun _ => zeros 64) (Y i).rk
  (fun ⟨_, l, i, j, t⟩ => if i ∈ R.places then (s i).p l i j t else 0, fun ⟨_, l, i, j, t⟩ => if i ∈ R.places then (s i).q l i j t else 0,
   fun y => (omOf ((Y y.1).seeds.zipIdx.map fun c => o.ro (.key c.1 (.dither rid (x.C.salt 0) y.1 c.2)))).2.2 y)
def sd : E2E.Hon.Side := ⟨(side o x.c.U x.c.hd x.C.salt (x.rs o 2).rid).wd, fun r => (kept o x (r + 2)).aux, okAt x.c.R⟩
def play (Y : Place → Rerun) (r : Nat) : E2E.Hon.Play := E2E.Hon.play x.c.R (o.E.xa (rhoAt x.c.hd.kh)) (om o x Y) (fun _ => .nil) (sd o x) r
/-- The disclosures hold seeds, and one run key for each pair. -/
def Told (Y : Place → Rerun) : Prop := ∃ k : Place → Place → Bytes, ∀ i ∈ x.c.R.places, (∀ j ∈ x.mates 2 i, k i j = k j i) ∧
  Y i = ⟨i, (Y i).seeds, (x.mates 2 i).map fun j => (j, k i j), zeroOm, []⟩ ∧ (Y i).seeds.length = x.c.seedNo i ∧ ∀ s ∈ (Y i).seeds, Octs 64 s
/-- The replay of i after r replies of the run. -/
def twin (Y : Place → Rerun) (r : Nat) : Rerun := { Y i with
  ω := if r = 0 then zeroOm else omOf ((Y i).seeds.zipIdx.map fun c => o.ro (.key c.1 (.dither (x.rs o 2).rid (x.C.salt 0) i c.2)))
  tr := (play o x Y r).tr i }
end
end Threshold.Moulin.Out.G
