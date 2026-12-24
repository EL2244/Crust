import Model.AR.RelA
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
open MM.Share (groups)
variable {K : Kem1}

def eraseP (P : RProc K) : RProc K :=
  { P with share := .nil, ω := zeroOm, out := Vec.nil.sec, sent := .nil, t := ⟨fun _ => none, P.t.tr, P.t.dead, []⟩ }
def eraseD (d : RDisk) : RDisk := { d with share := .nil }
def erase (s : RWorld K) : RWorld K := { s with procs := s.procs.map eraseP, disk := fun p => (s.disk p).map eraseD }
def Old (P : RProc K) : Prop := P.hd.kind ≠ .keygen ∧ P.i.val < 128

section
variable (c : Cx) (s : RWorld K) (x : SB K)
structure Static (P : RProc K) : Prop where
  ok : (c.U.par P.hd).Ok
  place : P.i ∈ (c.U.par P.hd).places
  hon : (c.U.par P.hd).C P.i = false
  party : P.p = partyAt P.hd P.i
  slot : P.p.2.val < (c.U.com P.p.1).N ∧ (c.U.com P.p.1).cor P.p.2 = false
  idx : P.i = if P.hd.kind = .reshare ∧ P.p.1 = P.hd.newDesc then newId P.p.2 else oldId P.p.2
  admit : RAdmit c.U s P.p P.hd P.name
  kh : P.hd.kind ≠ .keygen → P.hd.kh.isSome ∧ ∃ p d, d ∈ s.disk p ∧ some d.name = P.name
  load : if Old P then ∃ d ∈ s.disk P.p, some d.name = P.name ∧ P.hd.kh = some d.key ∧ P.share = (if P.i ∈ (c.U.par P.hd).S then d.share else .nil) ∧ P.old = d.old ∧
      ∀ j, j ∉ keyPlaces (c.U.par P.hd) P.i → P.pk j = d.pk j else P.share = .nil
  pk_lt : ∀ j ∈ others c.U P, j ∉ keyPlaces (c.U.par P.hd) P.i → P.pk j < x.1.names.length
  cts_places : P.cts.map (·.1) = keyPlaces (c.U.par P.hd) P.i
  draw : ∃ (per : Nat) (seed : Y) (k : K.EK × K.DK) (z : Big), x.2.keys P.p = some k ∧
    let dr : KN K := .der (.hedge P.p) (.draw P.hd.byte (decide (P.hd.kind = .reshare ∧ P.p.1 = P.hd.newDesc)) per seed)
    P.sv < x.1.names.length ∧ x.1.name P.sv = .der dr (.sv k.1 per) ∧ look x.1.priv (dr, .nonce k.1 per) = some z ∧ z.y = P.nonce ∧
    ∀ e ∈ P.cts, e.2.2 < x.1.names.length ∧
      ∃ tg, look x.1.encs ((x.1.name P.sv, P.hd, P.name), P.i, e.1, tg) = some (e.2.1, x.1.name e.2.2) ∧
      look x.2.L.mk' e.2.2 = some (x.1.name e.2.2) ∧
      (tg = .inl (partyAt P.hd e.1) ∨ ((c.U.par P.hd).C e.1 = true ∧ ∃ ek, s.eks (partyAt P.hd e.1) = some ek ∧ tg = .inr ek))
  noload : ¬ Old P → P.old = none
def Idle (P : RProc K) : Prop :=
  P.rid = none ∧ P.t = .init ∧ P.ω = zeroOm ∧ P.cs = none ∧ P.round = 1 ∧ P.out = Vec.nil.sec ∧ P.sent = .nil ∧ P.key = none ∧
    (P.st = [] ∧ P.wh = [] ∧ P.psk = []) ∧ P.unused = [] ∧ P.phases = [] ∧ P.dead = false

structure KeysUp (P : RProc K) (ns : Id → Y) (cts : Id → K.CT) (rc : List Y) (rid th : Y) (pk : Id → Nat) (rk : List (Id × Nat)) :
    Prop where
  seen : ∀ j ∈ (c.U.par P.hd).places, ns j ∈ x.1.seen
  hrid : Hs x (.rid P.hd P.name ((c.U.par P.hd).places.map ns)) rid
  rcpt : ∃ z, look x.1.ro (.key [] (.rcpt (.cts (P.cts.map fun e => cts e.1)) [])) = some z ∧
    rc[(c.U.par P.hd).places.idxOf P.i]? = some z.y
  len : rc.length = (c.U.par P.hd).places.length
  own : ns P.i = P.nonce
  hth : Hs x (.first rid ((c.U.par P.hd).places.map ns) rc) th
  new : ∃ tk, Hs x (.task P.hd P.name) tk ∧ ∀ e ∈ P.cts, pk e.1 < x.1.names.length ∧ ∃ n, DecAt x P.p (cts e.1) n ∧
    PairM x (x.1.name e.2.2) n P.i e.1 (if P.hd.kind = .keygen then .inl P.hd.desc else .inr tk)
      (if P.i < e.1 then e.2.1 else cts e.1) (if P.i < e.1 then cts e.1 else e.2.1) (x.1.name (pk e.1))
  old : ∀ j, j ∉ keyPlaces (c.U.par P.hd) P.i → pk j = P.pk j
  rk_places : rk.map (·.1) = partners (c.U.par P.hd) P.i
  rks : ∀ e ∈ rk, e.2 < x.1.names.length ∧ DerN x (x.1.name (pk e.1)) (.run rid (lo P.i e.1) (hi P.i e.1)) (x.1.name e.2)
def Seeds (P : RProc K) (th : Y) (seeds : List Nat) : Prop :=
  seeds.length = (if P.hd.kind = .batch ∧ P.i ∈ (c.U.par P.hd).D then nPairs (c.U.par P.hd) else 0) ∧
    ∀ (n : Nat) a, seeds[n]? = some a → a < x.1.names.length ∧ x.1.name a = .der (x.1.name P.sv) (.seed th P.i n)
structure Got (P : RProc K) (y : RReply) (sum : Bytes) (rc : List Y) (th : Y) : Prop where
  rcpt : ∃ z, look x.1.ro (.key [] (.rcpt (.later { y.x.prv with ok := fun _ => false } y.tags) sum)) = some z ∧
    rc[(listed c.U P.hd P.round).idxOf P.i]? = some z.y
  len : rc.length = (listed c.U P.hd P.round).length
  sum : P.round = 2 ∨ (Sealed c.U x P ∧ (look x.1.opened (x.1.name P.sk)).isSome)
  hth : Hs x (.view P.th { y.x.com with aux := [rc] }) th
def RunChecked (P : RProc K) (y : Reply) : Prop :=
  match (c.U.par P.hd).lst (P.t.tr P.i).length with
  | some ⟨some nm, snd, rcv, _⟩ => if P.i ∈ rcv then Checked x.1 P P.th nm snd y.com.ents y.prv.ok else y.prv.ok = fun _ => false
  | _ => y.prv.ok = fun _ => false
def inner (P : RProc K) (y : RReply) (rc : List Y) (wd : Word) (ok : Id → Bool) : Reply :=
  ⟨innerCom P (P.t.tr P.i).length { y.x.com with aux := [rc] } wd, { y.x.prv with ok := ok }⟩
noncomputable def stepOf (P : RProc K) (ω : Om) (y' : Reply) : RunOut × RunSt := (alone (c.U.par P.hd) P.i).step ω P.t (.reply P.i y')
structure Took (P : RProc K) (rid : Y) (y : RReply) (sum : Bytes) (rc : List Y) (th : Y) (wd : Word) (ok : Id → Bool) (sd : Option Nat)
    (ω : Om) : Prop where
  pre : P.cs = none
  got : Got c x P y sum rc th
  form : Word.outer y.x.com.word = true ∧ Clean ((((c.U.par P.hd).lst (P.t.tr P.i).length).map (·.snd)).getD []) y.x.com
  word : (outer (inner P y rc wd ok).com).word = y.x.com.word ∧ WordAt x c.U rid P.hd (P.t.tr P.i).length (inner P y rc wd ok).com
  tags : RunChecked c x P (inner P y rc wd ok)
  drawn : Drawn x.1 P rid th (P.t.tr P.i).length y.x.com.word sd ω
def EchoOk (P : RProc K) (th : Y) (nm : Tn) (sent : Vec) (len : Nat × Nat) (y : RReply) (ok : Id → Bool) (e : Id → Vec) : Prop :=
  Checked x.1 P th nm (P.at c.U).G y.x.com.ents ok ∧ Clean (P.at c.U).G y.x.com ∧
    (P.at c.U).echo [] nm sent len (· = .none) ⟨y.x.com, { y.x.prv with ok := ok }⟩ = .ok e
def SpreadOk (P : RProc K) (th : Y) (nm : Tn) (sent : Vec) (y : RReply) (ok : Id → Bool) (e : Id → Vec) : Prop :=
  Checked x.1 P th nm (P.at c.U).G y.x.prv.sym ok ∧ Clean [] y.x.com ∧
    (P.at c.U).spread [] nm sent ⟨y.x.com, { y.x.prv with ok := ok }⟩ = .ok e
def diskOf (P : RProc K) (th : Y) (k : Key) (o : Sec) (d : Vec) : RDisk :=
  ⟨th, P.name, k, stored P.hd.kind o d, fun j => if P.hd.kind = .reshare then P.pk (j + 128) else P.pk j⟩
def next (P : RProc K) (cs : List Common) (th : Y) (v : Vec) (sk : Nat) : RProc K :=
  { P with cs := some cs, th := th, sent := v, sk := sk, round := P.round + 1 }
noncomputable def keyOf (P : RProc K) (cs : List Common) (e : Id → Vec) : Key :=
  ⟨rhoOf (valV (P.at c.U).G (cs.getD 23 .nil).ents (12, 0)).p,
    moveT (c.E.xa (rhoOf (valV (P.at c.U).G (cs.getD 23 .nil).ents (12, 0)).p))
      (readLong ptQ (P.at c.U).f (P.at c.U).G (fun j => (e j).q) 1536) (dOf (cs.getD 22 .nil).sum)⟩

inductive Core : RProc K → Msg → Rec K → Prop
  | first {P ns cts rc rid th pk rk seeds known m} : Static c s x P → Idle P → KeysUp c x P ns cts rc rid th pk rk → rid ∈ s.rids →
      Seeds c x P th seeds → Fetched x.1 rid (fcalls (c.U.par P.hd) P.i pk rk) known →
      ((alone (c.U.par P.hd) P.i).step P.ω P.t (.join P.i ⟨fun _ => true, known, P.share⟩)).1 = .msg m → (sk : Nat) →
      (Q : RProc K) → Q = { P with
        pk := pk, rk := rk, seeds := seeds, rid := some rid, rc := rc, th := th, sk := sk, round := 2
        t := ((alone (c.U.par P.hd) P.i).step P.ω P.t (.join P.i ⟨fun _ => true, known, P.share⟩)).2 } →
      Core Q m { P := eraseP Q, rid := rid }
  | run {P m₀ ρ₀ y sum rc th wd ok sd ω m sk} : Core P m₀ ρ₀ → Took c x P ρ₀.rid y sum rc th wd ok sd ω →
      (stepOf c P ω (inner P y rc wd ok)).1 = .msg m →
      (Q : RProc K) → Q = { P with th := th, ω := ω, t := (stepOf c P ω (inner P y rc wd ok)).2, sk := sk, round := P.round + 1 } →
      Core Q m { P := eraseP Q, rid := ρ₀.rid, x := some (inner P y rc wd ok), seed := sd
                 tl := ((alone (c.U.par P.hd) P.i).newTags J0 P.i (Q.t.tr P.i) {}).map fun g : Tag => (g.nm, g.j) }
  | pass {P m₀ ρ₀ y sum rc th wd ok sd ω o cs fst sk v} : Core P m₀ ρ₀ → Took c x P ρ₀.rid y sum rc th wd ok sd ω →
      (stepOf c P ω (inner P y rc wd ok)).1 = .pass o cs fst → P.hd.kind ≠ .reshare →
      (if P.hd.kind = .keygen then ρ₀.rid ∈ s.kgs ∧ v = fst else ρ₀.rid ∈ s.bats ∧ v = form c.E o P.share.sec (.load (rhoAt P.hd.kh) P.hd.K)) →
      (Q : RProc K) → Q = next { P with t := (stepOf c P ω (inner P y rc wd ok)).2, out := o } cs th v sk →
      Core Q (if P.hd.kind = .keygen then { sum := v } else { ent := v })
        { P := eraseP Q, rid := ρ₀.rid, x := some (inner P y rc wd ok), seed := sd
          tl := if P.hd.kind = .keygen then [] else toG c.U P .load }
  | seed {P m₀ ρ₀ y sum rc th cs sk cm} : Core P m₀ ρ₀ → P.hd.kind = .keygen → P.cs = some cs → cs.length = 22 →
      Got c x P y sum rc th → cm = { y.x.com with aux := [rc] } → cm.sum.Len (2902, 2902) → cm.word = .none → Clean [] cm →
      (Q : RProc K) → Q = next P (cs ++ [cm]) th (form c.E P.out P.share.sec .seed) sk →
      Core Q { ent := Q.sent }
        { P := eraseP Q, rid := ρ₀.rid, x := some ⟨cm, { y.x.prv with ok := fun _ => false }⟩, tl := toG c.U P .omega }
  | tz {P m₀ ρ₀ y sum rc th cs sk ok e V cm} : Core P m₀ ρ₀ → P.hd.kind = .keygen → P.cs = some cs → cs.length = 23 →
      Got c x P y sum rc th → EchoOk c x P P.th .omega P.sent (12, 0) y ok e →
      cm = { y.x.com with aux := [rc], word := .tie V } → WordAt x c.U ρ₀.rid P.hd 23 cm →
      (Q : RProc K) → Q = next P (cs ++ [cm]) th (form c.E P.out P.share.sec (.tz (rhoOf (valV (P.at c.U).G e (12, 0)).p) (cs.getD 22 .nil).sum)) sk →
      Core Q { ent := Q.sent } { P := eraseP Q, rid := ρ₀.rid, x := some ⟨cm, { y.x.prv with ok := ok }⟩, tl := toG c.U P .Tz }
  | tee {P m₀ ρ₀ y sum rc th cs sk ok e cm} : Core P m₀ ρ₀ → P.hd.kind = .keygen → P.cs = some cs → cs.length = 24 →
      Got c x P y sum rc th → SpreadOk c x P P.th .Tz P.sent y ok e → cm = { y.x.com with aux := [rc] } →
      (Q : RProc K) → Q = next P (cs ++ [cm]) th
        ⟨(form c.E P.out P.share.sec (.tee (tieOf (cs.getD 23 .nil).word))).p,
          (valV (P.at c.U).G e (0, groups (P.at c.U).f 1536)).q ++ (form c.E P.out P.share.sec (.tee (tieOf (cs.getD 23 .nil).word))).q⟩ sk →
      Core Q { ent := Q.sent } { P := eraseP Q, rid := ρ₀.rid, x := some ⟨cm, { y.x.prv with ok := ok }⟩, tl := toG c.U P .T }
  | loaded {P m₀ ρ₀ y sum rc th cs sk ok e cm} : Core P m₀ ρ₀ → P.hd.kind = .batch → P.cs = some cs → cs.length = (c.U.par P.hd).k + 7 →
      Got c x P y sum rc th → SpreadOk c x P P.th .load P.sent y ok e → cm = { y.x.com with aux := [rc] } →
      (Q : RProc K) → Q = next P (cs ++ [cm]) th (valV (P.at c.U).G e (groups (P.at c.U).f 2816, groups (P.at c.U).f (1536 * P.hd.K))) sk →
      Core Q { ent := Q.sent } { P := eraseP Q, rid := ρ₀.rid, x := some ⟨cm, { y.x.prv with ok := ok }⟩, tl := toG c.U P .loaded }
  | storedK {P m₀ ρ₀ y sum rc th cs sk ok e} : Core P m₀ ρ₀ → P.hd.kind = .keygen → P.cs = some cs → cs.length = 25 →
      Got c x P y sum rc th → EchoOk c x P P.th .T P.sent (88, groups (P.at c.U).f 1536 + 86) y ok e →
      diskOf P th (keyOf c P cs e) P.out (cs.getD 22 .nil).sum ∈ s.disk P.p →
      (Q : RProc K) → Q = next { P with key := some (keyOf c P cs e) } (cs ++ [bare y.x.com]) th .nil sk →
      Core Q {} { P := eraseP Q, rid := ρ₀.rid, tl := toG c.U P .stored }
  | storedR {P m₀ ρ₀ y sum rc th wd ok sd ω o cs fst sk k} : Core P m₀ ρ₀ → Took c x P ρ₀.rid y sum rc th wd ok sd ω →
      (stepOf c P ω (inner P y rc wd ok)).1 = .pass o cs fst → P.hd.kind = .reshare → P.hd.kh = some k →
      diskOf P th k o (cs.getD 2 .nil).sum ∈ s.disk P.p →
      (Q : RProc K) → Q = next { P with t := (stepOf c P ω (inner P y rc wd ok)).2, out := o, key := some k } cs th .nil sk →
      Core Q {} { P := eraseP Q, rid := ρ₀.rid, tl := toG c.U P .stored }
noncomputable def hsOf (P : RProc K) (u : Msg) : List Nat := audited (c.U.par P.hd) P u (P.t.tr P.i)
structure Sent (P : RProc K) (m : Inner) (hs : List Nat) (ρ : Rec K) : Prop where
  core : ∃ u, Core c s x P u ρ ∧ m.1 = { u with seeds := [] } ∧ hs = hsOf c P u
  round : 3 ≤ P.round
  tags : TagsOf c.U x.1 P P.th ρ.tl m.1.ent m.2
  log : .tagged P.hd ρ.rid P.i P.round P.th ∈ s.log
end

structure Kin (U : Setup) (b : ISt K) (P Q : RProc K) : Prop where
  pk : ∀ j ∈ others U P, b.name (P.pk j) = b.name (Q.pk j)
  sv : b.name P.sv = b.name Q.sv
  rk : P.rk.map (fun e => (e.1, b.name e.2)) = Q.rk.map fun e => (e.1, b.name e.2)
structure Twin (U : Setup) (b : ISt K) (P Q : RProc K) : Prop extends Kin U b P Q where
  rest : Q = { P with pk := Q.pk, sv := Q.sv, sk := Q.sk, cts := Q.cts, rk := Q.rk, seeds := Q.seeds }
  seeds : P.seeds.map b.name = Q.seeds.map b.name

def Doom (U : Setup) (s : RWorld K) : Prop :=
  ∃ hd rid L, (U.par hd).Ok ∧ Opens U s hd rid ∧ Supports U hd L ∧ ∀ i ∈ (U.par hd).hon L, ¬ OneLine U s rid i
/-- All holders of a batch, and all places of a key run. -/
def whole (U : Setup) (hd : Head) : List Id := if hd.kind = .batch then (U.par hd).S else (U.par hd).places
def bearers (U : Setup) (hd : Head) : List Id := (U.par hd).hon (whole U hd)
def Lost (U : Setup) (r : RAns K × RWorld K) (_ : SB K) : Prop := Doom U r.2

end E2E.AR
