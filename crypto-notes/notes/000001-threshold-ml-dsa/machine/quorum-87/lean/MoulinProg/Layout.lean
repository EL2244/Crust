import Moulin.Refines
import Lang.ArraysMore
/-! The layout of stores, and what the outer layer of a step hands to the engines. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Classical
noncomputable section

/-! pub: 0 state (0 none, 1 round 1 sent, 2 run, 3 outputs kept, 4 ready, 5 reported, 6 ended) | 1 pk | 2593 t | 8736 hd (608 bytes) | 9344 own
ek | 10912 task | 17408 items | 18464 kits | 18560 phases by number | 18688 phases | 108800 px. hd: 1 kind (Head.byte), 2 place, 3 f, 4 f', 5 K, 6 kap, 7 |S|, 8 |N|, 9 round,
10 position, 11 phases, 16 places (S, then N), words at 272 (out in px), 280 (engine in sx), 288 (scratch in sx), 296 (task length), 304 and 312 (lengths of sent),
336 head and index, 352 name, 416 nonce, 480 rid, 544 th. px: 0 valid kits (batch) or 32 post | 292896 engine | out.
sec: ks (85672 bytes: 0 s, 1536 z, 1568 alive, 1576 sv, 1640 sk, 1704 pair keys, 18088 run keys, 34472 seeds, 38568 own KEM secrets,
46760 share modulo P, 78504 share modulo q) | sx. sx: 0 sent | 8192 outputs | engine | scratch. -/

/-- Words of 8 and of 4 bytes from place o on. -/
def W8 (a : Vec) (o n : Nat) (f : Nat → FP) : Prop := o + 8 * n ≤ a.size ∧ ∀ i, i < n → Num.le a.toList (o + 8 * i) 8 = (f i).val
def W4 (a : Vec) (o n : Nat) (f : Nat → Fq) : Prop := o + 4 * n ≤ a.size ∧ ∀ i, i < n → Num.le a.toList (o + 4 * i) 4 = (f i).val
/-- The string b stands at place o. -/
def Has (a : Vec) (o : Nat) (b : Bytes) : Prop := o + b.length ≤ a.size ∧ cut a.toList o b.length = b
/-- Arrays of values. -/
def IsP (a : Vec) (n : Nat) (f : Nat → FP) : Prop := Is a n fun i => (f i).val
def IsQ (a : Vec) (n : Nat) (f : Nat → Fq) : Prop := Is a n fun i => (f i).val
def word (a : Vec) (o : Nat) : Nat := Num.le a.toList o 8
def kindOf (R : Par) : Nat := match R.kind with | .keygen => 1 | .batch => if R.kap = 0 then 2 else 4 | .reshare => 3
/-- The length of the outputs: values modulo P, then values modulo q. -/
def outP (R : Par) : Nat := match R.kind with | .keygen => 5604 | .batch => 3840 + 4488 * R.K | .reshare => 3968
def outQ (R : Par) : Nat := match R.kind with | .keygen => 3926 | .batch => 3840 * R.K | .reshare => 1792
/-- After them a batch has its kits, its uniform values (xs for each phase number) and 110,592 bytes for own symbols. -/
def kitAt (R : Par) : Nat := 8192 + 8 * outP R + 4 * outQ R
def extAt (R : Par) : Nat := kitAt R + 1968 * R.T
def xs (_ : Par) : Nat := 10
def outEnd (R : Par) : Nat := if R.kind = .batch then extAt R + 8 * nExt R.K R.S.length + 110592 else kitAt R
def OutAt (R : Par) (z : Sec) (sx : Vec) : Prop :=
  if R.kind = .batch then W8 sx 8192 3840 z.p ∧ (∀ a, a < R.K → W8 sx (38912 + 35904 * a) 4488 fun n => z.p (base a + n)) ∧
    W4 sx (8192 + 8 * outP R) (outQ R) z.q ∧ (∀ t, t < R.T → W8 sx (kitAt R + 1968 * t) 246 fun n => z.p (base t + 4488 + n)) ∧
    W8 sx (extAt R) (nExt R.K R.S.length) fun n => z.p (xb + 8192 * (n / xs R) + n % xs R)
  else W8 sx 8192 (outP R) z.p ∧ W4 sx (8192 + 8 * outP R) (outQ R) z.q

/-- The parameters of place i in hd. ep, es and mx are the room that the engine asks in px and sx and for its longest message. -/
structure Params (R : Par) (i : Place) (hd : Vec) : Prop where
  me : i ∈ R.places
  size : hd.size = 608
  bnd : Bnd hd 256
  par : rd hd 1 = kindOf R ∧ rd hd 2 = i.val ∧ rd hd 3 = R.f ∧ rd hd 4 = R.f' ∧ rd hd 5 = R.K ∧ rd hd 6 = R.kap ∧
    rd hd 7 = R.S.length ∧ rd hd 8 = R.N.length ∧ rd hd 10 = R.places.idxOf i
  places : Has hd 16 (R.places.map (·.val))
structure Hdr (R : Par) (i : Place) (ep es mx : Nat) (hd px sx : Vec) : Prop extends Params R i hd where
  ok : R.Ok
  out : word hd 272 = 292896 + ep ∧ word hd 272 + mx + 420000 ≤ px.size ∧ px.size < 2 ^ 40
  eng : word hd 280 = outEnd R ∧ word hd 288 = word hd 280 + es ∧ word hd 288 + mx + 420000 ≤ sx.size ∧ sx.size < 2 ^ 40
  bpx : Bnd px 256
  bsx : Bnd sx 256
def valP (o : Ops) (k : Bytes) (c : KCall K) (n : Nat) : FP := if h : n < 2 ^ 22 then (o.ro (.key k c)).2.1 ⟨n, h⟩ else 0
def valQ (o : Ops) (k : Bytes) (c : KCall K) (n : Nat) : Fq := if h : n < 2 ^ 22 then (o.ro (.key k c)).2.2.1 ⟨n, h⟩ else 0
def pkAt (ks : Vec) (j : Place) : Bytes := cut ks.toList (1704 + 64 * j.val) 64
def rkAt (ks : Vec) (j : Place) : Bytes := cut ks.toList (18088 + 64 * j.val) 64
def seedAt (ks : Vec) (c : Nat) : Bytes := cut ks.toList (34472 + 64 * c) 64
/-- The streams s of place i come from the keys in ks, and key is the loaded share. -/
structure Keys (o : Ops) (R : Par) (i : Place) (rid : Y) (s : Strm) (key : E2E.Vec) (hd ks : Vec) : Prop where
  size : ks.size = 85672
  bnd : Bnd ks 256
  rid_at : Has hd 480 (bytesOf rid)
  lane : ∀ j ∈ partners R i, ∀ l ∈ laneLabels, ∀ n,
    s.p l i j n = valP o (rkAt ks j) (.strm l i j false) n ∧ s.p l j i n = valP o (rkAt ks j) (.strm l j i false) n ∧
    s.q l i j n = valQ o (rkAt ks j) (.strm l i j true) n ∧ s.q l j i n = valQ o (rkAt ks j) (.strm l j i true) n
  pad : ∀ j ∈ partners R i, ∀ l ∈ padLabels, ∀ n,
    s.p l (lo i j) (hi i j) n = valP o (rkAt ks j) (.strm l (lo i j) (hi i j) false) n ∧
    s.q l (lo i j) (hi i j) n = valQ o (rkAt ks j) (.strm l (lo i j) (hi i j) true) n
  late : i ∈ R.S → ∀ j ∈ R.S, j ≠ i → ∀ n,
    s.p .late (lo i j) (hi i j) n = valP o (pkAt ks j) (.late rid (lo i j) (hi i j) false) n ∧
    s.q .late (lo i j) (hi i j) n = valQ o (pkAt ks j) (.late rid (lo i j) (hi i j) true) n
  share : R.kind ≠ .keygen → i ∈ R.S → key.Len (3968, 1792) ∧ W8 ks 46760 3968 key.sec.p ∧ W4 ks 78504 1792 key.sec.q
/-- The vector v stands at place x: its values modulo P, then those modulo q. -/
def HasV (a : Vec) (x : Nat) (v : E2E.Vec) : Prop := Has a x (encP v.p) ∧ Has a (x + lenP v.p.length) (encQ v.q)
/-- The parts of the reply y stand in inp at the places that ix names. -/
structure Located (pl : Plan) (y : Got) (inp ix : Vec) : Prop where
  fits : pl.Fits y
  bnd : Bnd inp 256
  small : inp.size < 2 ^ 40
  size : ix.size = 1288
  sum : HasV inp (rd ix 0) ⟨if pl.roots then y.1.x.com.sum.p.map LK.lowRoot else y.1.x.com.sum.p, y.1.x.com.sum.q⟩
  word : Has inp (rd ix 1) (match y.1.x.com.word with | .salt b => b | .wrnd w => encQ w | .vals z => encP z | _ => [])
  gS : Has inp (rd ix 2) (encP y.1.x.prv.gS)
  gW : HasV inp (rd ix 3) y.1.x.prv.gW
  /-- ix 4 ends the common part, ix 5 the private part, ix 6 the sum of tags, and ix 7 the list -/
  cuts : rd ix 4 ≤ rd ix 5 ∧ rd ix 5 + pl.key = rd ix 6 ∧ rd ix 6 + 64 * pl.rc = rd ix 7 ∧ rd ix 7 = inp.size ∧ rd ix 0 = 8 ∧
    8 + lenP pl.sum.1 ≤ rd ix 4 ∧ inp.toList = pl.wire y ∧
    inp.toList.take (rd ix 4) = encC (if pl.roots then { y.1.x.com with sum := ⟨y.1.x.com.sum.p.map LK.lowRoot, y.1.x.com.sum.q⟩ } else y.1.x.com) ∧
    cut inp.toList (rd ix 4) (rd ix 5 - rd ix 4) = encR y.1.x.prv y.1.tags ∧ cut inp.toList (rd ix 5) pl.key = y.2.1 ∧
    inp.toList.drop (rd ix 6) = flatY y.2.2
  parts : ∀ j : Place, HasV inp (rd ix (8 + j)) (y.1.x.com.ents j) ∧ HasV inp (rd ix (264 + j)) (y.1.x.prv.plain j) ∧
    HasV inp (rd ix (520 + j)) (y.1.x.prv.kept j) ∧ HasV inp (rd ix (776 + j)) (y.1.x.prv.sym j) ∧ Has inp (rd ix (1032 + j)) (y.1.tags j)
/-- The message m with the opened seeds keys stands in the scratch from x on, and its entry at the start of sx; res holds the length of
the message and the lengths of the entry. -/
structure Wrote (m : Msg) (keys : List Bytes) (x mx : Nat) (hd sx res : Vec) : Prop where
  text : Has sx (word hd 288 + x) (plain (m, []) keys)
  sent : Has sx 0 (body m.ent) ∧ (body m.ent).length ≤ 8192
  res : res.size = 4 ∧ rd res 1 = (plain (m, []) keys).length ∧ rd res 2 = m.ent.p.length ∧ rd res 3 = m.ent.q.length
  short : (plain (m, []) keys).length ≤ mx + 4096
/-- The blocks for Gauss of a rounder, on the first salt. -/
def Dithers (o : Ops) (R : Par) (i : Place) (rid : Y) (ks : Vec) (blk : Nat → Nat → Nat → Nat) (w : Word) : Prop :=
  ∀ b, w = .salt b → R.kind = .batch → i ∈ R.D → ∀ c, c < nPairs R → ∀ (n : Fin 3840) (k : Fin 21),
    blk c n k = ((o.ro (.key (seedAt ks c) (.dither rid b i c))).2.2.2 (n, k)).val
/-- What a batch keeps in px from its last round of relations on: the kits with a candidate, and w^pub; what a resharing keeps: the
Sum of round 4. -/
def Kept (o : Ops) (R : Par) (k : Key) (cs : List Common) (px : Vec) : Prop :=
  (R.kind = .batch → (∀ t, t < R.T → rd px t = bit (R.cand cs t).isSome) ∧
    W4 px 30752 (2048 * R.K) fun n => wpub (o.E.xa k.ρ) R cs (n / 2048) (n % 2048)) ∧
  (R.kind = .reshare → W8 px 32 3984 (cs.getD 2 .nil).sum.sec.p ∧ W4 px 31904 1824 (cs.getD 2 .nil).sum.sec.q)

/-- A plan as an array of 2,320 words: 0, 1 sum | 2 roots | 3, 4 word | 5 gS | 6, 7 gW | 8 key | 9 rc | 16 + 2j, 17 + 2j ent | 528 + 2j plain |
1040 + 2j kept | 1552 + 2j sym | 2064 + j tag. PlanE is the part that the engine fills. -/
def PlanE (pl : Plan) (a : Vec) : Prop := a.size = 2320 ∧ (rd a 0, rd a 1) = pl.sum ∧ (rd a 3, rd a 4) = pl.word ∧ rd a 5 = pl.gS ∧
  (rd a 6, rd a 7) = pl.gW ∧ ∀ j : Place, (rd a (528 + 2 * j), rd a (529 + 2 * j)) = pl.plain j ∧ (rd a (1040 + 2 * j), rd a (1041 + 2 * j)) = pl.kept j
def PlanS (pl : Plan) (a : Vec) : Prop := rd a 2 = bit (pl.roots = true) ∧ rd a 8 = pl.key ∧ rd a 9 = pl.rc ∧ ∀ j : Place,
  (rd a (16 + 2 * j), rd a (17 + 2 * j)) = pl.ent j ∧ (rd a (1552 + 2 * j), rd a (1553 + 2 * j)) = pl.sym j ∧ rd a (2064 + j) = bit (pl.tag j)
/-- All lengths are below 2^26. -/
def IsPlan (pl : Plan) (a : Vec) : Prop := PlanE pl a ∧ PlanS pl a ∧ Bnd a (2 ^ 26) ∧ pl.word.1 ≤ 3 ∧ (pl.word.1 = 0 → pl.word.2 = 0) ∧
  (pl.word.1 = 1 → pl.word.2 = 64)

/-- An engine serves the runs with App. St is its state after the replies tr; k is the key of a batch, whose ρ stands in rho. -/
structure Engine (App : Par → Prop) (size plan first next : Lang.Proc) where
  ep : Par → Nat
  es : Par → Nat
  mx : Par → Nat
  St : Ops → Par → Place → Strm → E2E.Vec → Key → List Reply → Vec → Vec → Prop
  small : ∀ R, App R → R.Ok → ep R < 2 ^ 30 ∧ es R < 2 ^ 30 ∧ mx R < 2 ^ 28 ∧ (¬ R.pk → lenP (R.sumLen 1).1 ≤ mx R)
  size_spec : ∀ O R i res hd, App R → R.Ok → res.size = 4 → Params R i hd →
    size.Does O [] [res, hd] fun _ out => (out 0).size = 4 ∧ rd (out 0) 0 = ep R ∧ rd (out 0) 1 = es R ∧ rd (out 0) 2 = mx R
  /-- The lengths of the reply to the message of round r + 2, written over zeros; only the places of PlanE are written. -/
  plan_spec : ∀ O R i r rc pl hd, App R → R.Ok → Params R i hd → r < R.stop i → rd hd 9 = r + 2 → pl = Lang.zeros 2320 →
    plan.Does O [] [pl, hd] fun _ out => PlanE (runPlan R i r rc) (out 0) ∧ Bnd (out 0) (2 ^ 26) ∧
      ∀ n, n = 2 ∨ (8 ≤ n ∧ n < 528) ∨ 1552 ≤ n → rd (out 0) n = 0
  /-- The state reads neither sent nor scratch nor out. -/
  frame : ∀ o R i s key k tr hd px sx px' sx', Hdr R i (ep R) (es R) (mx R) hd px sx → St o R i s key k tr px sx → px'.size = px.size →
    sx'.size = sx.size → (∀ n, n < word hd 272 → rd px' n = rd px n) → (∀ n, 8192 ≤ n → n < word hd 288 → rd sx' n = rd sx n) →
    St o R i s key k tr px' sx'
  /-- Round 2, on zeros. The text starts at x = res 0. -/
  first_spec : ∀ O o, Tied O o → ∀ R i rid v key k px sx res hd ks, App R → Hdr R i (ep R) (es R) (mx R) hd px sx →
    Keys o R i rid v.s key hd ks → res.size = 4 → rd res 0 ≤ 40000 → (∀ n, n < word hd 272 → rd px n = 0) → (∀ n, n < word hd 288 → rd sx n = 0) →
    first.Does O [] [px, sx, res, hd, ks] fun _ out => Hdr R i (ep R) (es R) (mx R) hd (out 0) (out 1) ∧
      St o R i v.s key k [] (out 0) (out 1) ∧ Wrote (R.send v key i []) [] (rd res 0) (mx R) hd (out 1) (out 2)
  /-- A reply y, with c its common part as the process keeps it. The result is 0 if Form fails, 1 if a test fails, else 2. From the
  message locked on (in a resharing, at its end) the outputs stand, and the room of the engine holds zeros. -/
  next_spec : ∀ O o, Tied O o → ∀ R i rid v key k tr y rc c ok px sx res hd ks rho inp ix, App R → Hdr R i (ep R) (es R) (mx R) hd px sx →
    Keys o R i rid v.s key hd ks → St o R i v.s key k tr px sx → tr.length < R.stop i → rd hd 9 = tr.length + 2 →
    Located (runPlan R i tr.length rc) y inp ix → res.size = 4 → rd res 0 ≤ 40000 → rho.toList = rhoBytes k.ρ →
    c.sum = y.1.x.com.sum → c.ents = y.1.x.com.ents →
    c.word = (match y.1.x.com.word with
      | .salt b => if R.kind = .batch ∧ tr.length = 1 then auditOf (nAud R) (nPairs R) b (o.ro (.pub (.audit rid b))).byte else .salt b
      | w => w) →
    (tr = [] → Dithers o R i rid ks v.blk y.1.x.com.word) →
    let x : Reply := ⟨c, { y.1.x.prv with ok := ok }⟩; let tr' := tr ++ [x]; let m := R.send v key i tr'
    next.Does O [] [px, sx, res, hd, ks, rho, inp, ix] fun r out => Hdr R i (ep R) (es R) (mx R) hd (out 0) (out 1) ∧ r ≤ 2 ∧
      (r = 0 ↔ ¬ R.Form i tr.length x) ∧ (r = 2 ↔ R.Form i tr.length x ∧ R.test (tr.map (·.com)) c) ∧
      (r = 2 → St o R i v.s key k tr' (out 0) (out 1) ∧
        if tr'.length = R.stop i ∧ R.keeps i then OutAt R (R.out v i tr') (out 1) ∧ Kept o R k (tr'.map (·.com)) (out 0)
        else Wrote { m with seeds := [] } (if m.seeds = [] then [] else (audOf R (tr'.map (·.com))).map (seedAt ks)) (rd res 0) (mx R) hd
          (out 1) (out 2) ∧ rd (out 2) 1 < 2 ^ 25 - 2 ^ 19)
end
end Threshold.JPf
