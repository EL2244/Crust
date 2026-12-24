import MoulinProg.Layout
/-! What a process holds after its outputs are fixed, and the steps from there on in one form. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Classical
open MM.Share (groups)
noncomputable section
variable (o : Ops) (U : Setup)

/-- The place of the own entry or symbols after the outputs are fixed, and the room there. -/
def holdAt (hd : Vec) : Nat := if rd hd 1 % 2 = 0 then word hd 280 - 110592 else 0
def holdLen (hd : Vec) : Nat := if rd hd 1 % 2 = 0 then 110592 else 8192
/-- The text of the message m with its tags stands in the scratch from x on, and own at its place. -/
structure Said (m : Msg) (tags : List (Place × Bytes)) (own : E2E.Vec) (x : Nat) (hd sx res : Vec) : Prop where
  text : Has sx (word hd 288 + x) (plain (m, tags) [])
  sent : Has sx (holdAt hd) (body own) ∧ (body own).length ≤ holdLen hd
  res : res.size = 4 ∧ rd res 0 = x ∧ rd res 1 = (plain (m, tags) []).length ∧ rd res 2 = own.p.length ∧ rd res 3 = own.q.length
  short : (plain (m, tags) []).length ≤ if rd hd 1 % 2 = 0 then 225000 else 40000
/-- The reply that P waits for is a Spread; the name of its tags; the lengths of its entries or symbols. -/
def Spreads (P : SP) (n : Nat) : Prop := (P.hd.kind = .keygen ∧ n = 24) ∨ (P.hd.kind = .batch ∧ n = (U.par P.hd).k + 7)
def postName (P : SP) (n : Nat) : Tn := match P.hd.kind with
  | .keygen => if n = 23 then .omega else if n = 24 then .Tz else if n = 25 then .T else .stored
  | .batch => if n = (U.par P.hd).k + 7 then .load else .loaded
  | .reshare => .stored
def postLen (P : SP) (n : Nat) : Nat × Nat := match P.hd.kind with
  | .keygen => if n = 23 then (12, 0) else if n = 24 then (0, groups (P.at U).f 2048) else if n = 25 then (88, groups (P.at U).f 2048 + 86)
      else (0, 0)
  | .batch => (groups (P.at U).f 3840, groups (P.at U).f (2048 * P.hd.K))
  | .reshare => (0, 0)
/-- What stands at the start of sx: the own symbols before a Spread, nothing before the Sum of round 24, else the own entry. -/
def ownOf (P : SP) (n : Nat) : E2E.Vec :=
  if Spreads U P n then syms (P.at U).f P.sent P.i else if P.hd.kind = .keygen ∧ n = 22 then .nil else P.sent
def sdOf (P : SP) (cs : List Common) : List FP := (valV (P.at U).G (cs.getD 23 .nil).ents (12, 0)).p
def tieRows (rid : Y) (sd : List FP) : Word :=
  .tie ((List.range 86).map fun l => tab 3840 fun n => (((o.ro (.pub (.tie rid sd l))).byte n % 16 : Nat) : Int) - 8)
def keyBytes (k : Key) : Bytes := k.pk ++ encQ k.t
/-- The late streams of P, and the private values of a batch. -/
def lateOf (P : SP) (rid : Y) (_ : E2E.Lab) (a b : Place) (n : Nat) : FP := valP o (P.pk (if a = P.i then b else a)) (.late rid a b false) n
def Priv (P : SP) (rid : Y) : Prop := ∀ n, pv ≤ n → P.out.p n = privAt (lateOf o P rid) (U.par P.hd).S P.i n
/-- State 3: the outputs, and the public values that later steps read. kt is pub from place 1 on. -/
structure Post (P : SP) (rid : Y) (cs : List Common) (px sx kt : Vec) : Prop where
  cs_eq : P.cs = some cs
  len : match P.hd.kind with
    | .keygen => 22 ≤ cs.length ∧ cs.length ≤ 26
    | .batch => cs.length = (U.par P.hd).k + 7 ∨ cs.length = (U.par P.hd).k + 8
    | .reshare => True
  own : (ownOf U P cs.length).Len (postLen U P cs.length)
  sent : (P.hd.kind = .keygen → cs.length = 24 → P.sent.Len (0, 2048)) ∧ (P.hd.kind = .batch → cs.length = (U.par P.hd).k + 7 → P.sent.Len (3840, 2048 * P.hd.K))
  out : (P.hd.kind = .keygen ∧ cs.length ≤ 25) ∨ P.hd.kind = .batch → OutAt (U.par P.hd) P.out sx
  kept : P.hd.kind = .batch → Priv o U P rid ∧ ∃ k, P.hd.kh = some k ∧ Kept o (U.par P.hd) k cs px
  sum : P.hd.kind = .keygen → 23 ≤ cs.length → cs.length ≤ 25 →
    W8 px 32 3926 (cs.getD 22 .nil).sum.sec.p ∧ W4 px 31440 3926 (cs.getD 22 .nil).sum.sec.q
  seed : P.hd.kind = .keygen → 24 ≤ cs.length → cs.length ≤ 25 →
    W8 px 47144 12 ((sdOf U P cs).getD · 0) ∧ (cs.getD 23 .nil).word = tieRows o rid (sdOf U P cs)
  key : (P.hd.kind = .keygen ∧ cs.length = 26) ∨ P.hd.kind = .reshare → ∃ k, P.key = some k ∧ k.t.length = 2048 ∧ kt.toList = keyBytes k
/-- What the steps read of hd and ks: the pair keys toward the parties of the round, th, rid, the share, sv. -/
structure Ctx (P : SP) (rid : Y) (ep es mx : Nat) (hd px sx ks kt : Vec) : Prop where
  hdr : Hdr (U.par P.hd) P.i ep es mx hd px sx
  holds : P.i ∈ (P.at U).G
  rid_eq : P.rid = some rid ∧ Has hd 480 (bytesOf rid)
  ks_ok : ks.size = 85672 ∧ Bnd ks 256
  pk : ∀ j ∈ (P.at U).G, j ≠ P.i → pkAt ks j = P.pk j
  share : P.hd.kind = .batch → P.share.Len (3968, 1792) ∧ W8 ks 46760 3968 P.share.sec.p ∧ W4 ks 78504 1792 P.share.sec.q
  kt_ok : kt.size = 8736 ∧ Bnd kt 256 ∧ ∀ k, P.hd.kh = some k → k.t.length = 2048 ∧ kt.toList = keyBytes k
/-- The room of the engine and the end of the scratch are left alone. -/
def Spares (hd sx sx' : Vec) : Prop := ∀ n, word hd 280 ≤ n → n < word hd 288 ∨ word hd 288 + 290000 ≤ n → rd sx' n = rd sx n
/-- Only these fields differ. -/
def Alike (P P' : SP) : Prop := P' = { P with cs := P'.cs, th := P'.th, sent := P'.sent, key := P'.key, st := P'.st, wh := P'.wh, unused := P'.unused, psk := P'.psk }
/-- The step sends a message: it is emit on P', the text stands, and so does the secret part of the stored share, if one is written. -/
def Sends (W : Num → Com) (P : SP) (rid th : Y) (r : Res) (n x : Nat) (hd px sx res kt : Vec) : Prop :=
  ∃ P' m tags file cs', r = emit o U P' (m, tags) [] file ∧ Alike P P' ∧ P'.th = th ∧ cs'.length = n ∧ Said m tags (ownOf U P' cs'.length) x hd sx res ∧
    Post o U P' rid cs' px sx kt ∧ ∀ y, file = some y → P'.key = some y.key ∧ y.name = th ∧ FileOk W P.p y ∧
      Has sx (word hd 288 + 200000) (fileSec W P.p y)
/-- The committee on whose disk the process writes is the set of the round. -/
def Writes (W : Num → Com) (P : SP) : Prop := P.hd.kind ≠ .batch → ∀ j : Fin 128,
  (j.val < (comAt W P.p.1).N ↔ (if P.hd.kind = .reshare then newId j else oldId j) ∈ (P.at U).G) ∧
  (j = P.p.2 ↔ (if P.hd.kind = .reshare then newId j else oldId j) = P.i)

/-- The polynomial u of nonce a. -/
def uOf (P : SP) (a : Nat) : Sig.NP FP := uShare P.out (P.st.getD · 0) a
/-- In sx (from place y on): nonce a (u in the place of u', and the first part of ŷ); kit t; the uniform values of phase number p. -/
def Att (P : SP) (a : Nat) (s : Vec) (y : Nat) : Prop :=
  W8 s (y + 69632 + 35904 * a) 256 (uOf P a).coeff ∧ W4 s (y + 38912 + 35904 * P.hd.K + 15360 * a) 1792 fun n => P.out.q (3840 * a + n)
def NonceKit (P : SP) (t : Nat) (s : Vec) (y : Nat) : Prop := W8 s (y + kitAt (U.par P.hd) + 1968 * t) 246 fun n => P.out.p (base t + 4488 + n)
def Ext (P : SP) (p : Nat) (s : Vec) (y : Nat) : Prop :=
  W8 s (y + extAt (U.par P.hd) + 8 * xs (U.par P.hd) * p) (xs (U.par P.hd)) fun n => P.out.p (xb + 8192 * p + n)

/-- The entries after the tags, the tests after Auth, and the step that follows, on the reply x with common part c and the next th. -/
def postEnts (P : SP) (n : Nat) (x : RReply) (j : Place) : E2E.Vec :=
  if Spreads U P n then (if j = P.i then syms (P.at U).f P.sent P.i else x.x.prv.sym j) else x.x.com.ents j
def opened (P : SP) (x : RReply) : List Fq := readLong ptQ (P.at U).f (P.at U).G (fun j => (x.x.com.ents j).q) 2048
def Tests (P : SP) (cs : List Common) (x : RReply) : Prop :=
  let a := P.at U; let g := groups a.f 2048; let z := valV a.G x.x.com.ents (88, g + 86)
  FitV a.f a.G (postEnts U P cs.length x) (postLen U P cs.length) ∧ (P.hd.kind = .keygen → cs.length = 25 →
    KeyTie ⟨z.p, z.q.drop g⟩ (cs.getD 22 .nil).sum (tieOf (cs.getD 23 .nil).word))
def Next (P : SP) (rid : Y) (cs : List Common) (x : RReply) (c : Common) (th : Y) : Res :=
  let a := P.at U; let e := postEnts U P cs.length x; let g := groups a.f 2048; let fm := form o.E P.out P.share.sec
  let go := fun (c : Common) (v : E2E.Vec) (nm : Tn) (y : Place → E2E.Vec) =>
    let P' := { P with cs := some (cs ++ [c]), th := th, sent := v }
    emit o U P' ({ ent := v }, tagsFor o U P' th nm y)
  if P.hd.kind = .reshare ∨ (P.hd.kind = .keygen ∧ cs.length = 26) then
    match P.key with
    | some k => (.report P.p.1 P.th k P.name, { P with dead := true }, none)
    | none => still P
  else if P.hd.kind = .keygen then
    if cs.length = 22 then go c (fm .seed) .omega fun _ => fm .seed
    else if cs.length = 23 then let sd := (valV a.G e (12, 0)).p; let w := fm (.tz (rhoOf sd) (cs.getD 22 .nil).sum)
      go { c with word := tieRows o rid sd } w .Tz (syms a.f w)
    else if cs.length = 24 then
      let v := fm (.tee (tieOf (cs.getD 23 .nil).word)); let v' : E2E.Vec := ⟨v.p, (valV a.G e (0, g)).q ++ v.q⟩
      go c v' .T fun _ => v'
    else write o U { P with cs := some (cs ++ [bare c]), th := th }
      ⟨rhoOf (sdOf U P cs), moveT (o.E.xa (rhoOf (sdOf U P cs))) (opened U P x) (dOf (cs.getD 22 .nil).sum)⟩ (cs.getD 22 .nil).sum
  else if cs.length = (U.par P.hd).k + 7 then let v := valV a.G e (groups a.f 3840, groups a.f (2048 * P.hd.K)); go c v .loaded fun _ => v
  else still { P with
    cs := some (cs ++ [bare c]), th := th, st := readLong ptP a.f a.G (fun j => (e j).p) 3840
    wh := readLong ptQ a.f a.G (fun j => (e j).q) (2048 * P.hd.K), unused := (U.par P.hd).codes cs, psk := [] }
/-- The places whose tag is false, by rising place. The Sum of round 24 has no tags. -/
def badTags (P : SP) (n : Nat) (x : RReply) : List Place :=
  if P.hd.kind = .keygen ∧ n = 22 then [] else
  (P.at U).G.filter fun j => j ≠ P.i ∧ x.tags j ≠ tag o P P.th (postName U P n) j P.i j (postEnts U P n x j)
def OwnOk (P : SP) (n : Nat) (x : RReply) : Prop :=
  Spreads U P n ∨ (P.hd.kind = .keygen ∧ n = 22) ∨ x.x.com.ents P.i = P.sent

/-! pub 17408 + c: 0, 1 (unused) or 2 (used) for item c < 1056 | 18464: the valid kits | 18560 + p: 0, or t + 1 if entry t
holds phase number p. The table of phases: entry t at 18688 + 256 t (0 r, 1 over, 2 n, 3 p, 8 items, 24 nonces, 28 kits, 72 μ, 136 th, 200
masks); its data at 26880 + 2048 t (challenges by number, 256 bytes each; from 1536 on the own entry of round 2; 1600 the first th). pub 8747 counts phases. The sum of round 1 of phase t stands at hold + 64 t in sx. -/
def entry (t : Nat) : Nat := 18688 + 256 * t
def data (t : Nat) : Nat := 26880 + 2048 * t
def used (P : SP) : List Nat := P.phases.flatMap (·.I)
/-- The kits of a phase, from the list V of the valid ones. -/
def kitsOf (V I : List Nat) : List Nat := (V.drop (3 * phNo I)).take (nonces I).length
/-- Phase number t. -/
structure PhaseAt (V : List Nat) (t : Nat) (φ : RPhase) (pub : Vec) : Prop where
  over : rd pub (entry t + 1) = φ.over.toNat
  set : rd pub (entry t + 2) = (nonces φ.I).length ∧ rd pub (entry t + 3) = phNo φ.I ∧ Has pub (entry t + 8) (φ.I.flatMap (Moulin.le 2)) ∧
    Has pub (entry t + 24) (nonces φ.I) ∧ Has pub (entry t + 28) (kitsOf V φ.I)
  live : φ.over = false → rd pub (entry t) = φ.r ∧ Has pub (entry t + 72) (bytesOf φ.μ) ∧ Has pub (entry t + 136) (bytesOf φ.th) ∧
    (2 ≤ φ.r → φ.picks.length = 2 * (nonces φ.I).length ∧ Has pub (data t) (φ.picks.flatMap encChal) ∧ ∀ c ∈ φ.picks, Pf.Tern c.coeff) ∧
    (φ.r = 2 → φ.sent.Len (φ.picks.length, 0) ∧ Has pub (data t + 1536) (body φ.sent)) ∧
    (φ.r = 1 → φ.ms.length = 32 ∧ Has pub (entry t + 200) φ.ms ∧ Has pub (data t + 1600) (bytesOf φ.th1))
/-- No nonce and no phase number has two holders. -/
structure Apart (K v : Nat) (un : List Nat) (ph : List RPhase) : Prop where
  range : ∀ c ∈ un, (c < 1024 ∧ c % 32 < K) ∨ (1024 ≤ c ∧ c < 1024 + min 24 (v / 3))
  one : ∀ c ∈ un, ∀ c' ∈ un, c < 1024 → c' < 1024 → c % 32 = c' % 32 → c = c'
  shape : ∀ φ ∈ ph, Shape φ.I ∧ phNo φ.I < min 24 (v / 3) ∧ (∀ a ∈ nonces φ.I, a < K) ∧ 1 ≤ φ.r ∧ φ.r ≤ 3 ∧ (∀ c ∈ φ.I, c ∉ un) ∧
    (φ.over = false → ∀ c ∈ un, c < 1024 → c % 32 ∉ nonces φ.I)
  two : ∀ (t t' : Nat) φ φ', ph[t]? = some φ → ph[t']? = some φ' → t ≠ t' → phNo φ.I ≠ phNo φ'.I ∧
    (φ.over = false → φ'.over = false → ∀ a ∈ nonces φ.I, a ∉ nonces φ'.I)
/-- The public part in state 4; V lists the valid kits. -/
structure Shown (P : SP) (V : List Nat) (pub : Vec) : Prop where
  valid : Has pub 18464 V ∧ V.Pairwise (· < ·) ∧ ∀ t ∈ V, t < (U.par P.hd).T
  codes : ∀ c, c < 1056 → rd pub (17408 + c) = if c ∈ P.unused then 1 else if c ∈ used P then 2 else 0
  phases : P.phases.length = rd pub 8747 ∧ ∀ t φ, P.phases[t]? = some φ → PhaseAt V t φ pub
  apart : Apart P.hd.K V.length P.unused P.phases
  index : (∀ t φ, P.phases[t]? = some φ → rd pub (18560 + phNo φ.I) = t + 1) ∧ ∀ p, p < 24 → rd pub (18560 + p) = 0 ∨ ∃ φ ∈ P.phases, phNo φ.I = p
/-- All that holds after a hidden death. -/
def ReadyPub (P : SP) (pub : Vec) : Prop :=
  (∃ w, W4 pub (108800 + 30752) (2048 * P.hd.K) w) ∧ ∃ V un, Shown U { P with phases := [], unused := un } V pub
/-- State 4 of a live process; sx starts at place y of s. -/
structure Ready (P : SP) (rid : Y) (pub s : Vec) (y : Nat) : Prop where
  batch : P.hd.kind = .batch ∧ ∃ cs k, P.cs = some cs ∧ cs.length = (U.par P.hd).k + 9 ∧ P.hd.kh = some k ∧
    Shown U P ((U.par P.hd).valid cs) pub ∧
    (W4 pub (108800 + 30752) (2048 * P.hd.K) fun n => wFull (o.E.xa k.ρ) (U.par P.hd) cs P.wh (n / 2048) (n % 2048)) ∧
    ∀ p, (1024 + p ∈ P.unused ∨ ∃ φ ∈ P.phases, φ.over = false ∧ φ.r < 3 ∧ phNo φ.I = p) →
      Ext U P p s y ∧ ∀ j t, j < 3 → ((U.par P.hd).valid cs)[3 * p + j]? = some t → NonceKit U P t s y
  priv : Priv o U P rid
  atts : ∀ a, ((∃ c ∈ P.unused, c < 1024 ∧ c % 32 = a) ∨ ∃ φ ∈ P.phases, φ.over = false ∧ a ∈ nonces φ.I) → Att P a s y
  sums : P.psk.length = P.phases.length ∧ ∀ (t : Nat) φ, P.phases[t]? = some φ → φ.over = false → φ.r = 1 →
    (P.psk.getD t []).length = 64 ∧ Has s (y + outEnd (U.par P.hd) - 110592 + 64 * t) (P.psk.getD t []) ∧
      P.psk.getD t [] = sumKey o P φ.th1 none (RO.bound U P.hd P.i φ.ms)
/-- The batch turns ready: P' is the process after the step. -/
def Readies (P : SP) (rid th : Y) (r : Res) (px sx : Vec) : Prop :=
  ∃ P' cs k, r = Spec.still P' ∧ Alike P P' ∧ P'.th = th ∧ P'.cs = some cs ∧ cs.length = (U.par P.hd).k + 9 ∧ P.hd.kh = some k ∧
    (∀ t, t < (U.par P.hd).T → rd px t = bit ((U.par P.hd).cand cs t).isSome) ∧
    (W4 px 30752 (2048 * P.hd.K) fun n => wFull (o.E.xa k.ρ) (U.par P.hd) cs P'.wh (n / 2048) (n % 2048)) ∧
    P'.unused = (U.par P.hd).codes cs ∧ P'.psk = [] ∧ Priv o U P' rid ∧ (∀ a, a < P.hd.K → Att P' a sx 0) ∧
    (∀ t, t < (U.par P.hd).T → NonceKit U P' t sx 0) ∧ ∀ p, p < 24 → Ext U P' p sx 0
end
end Threshold.JPf
