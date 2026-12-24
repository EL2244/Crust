import LedgerRules.DeviceAccounts
import LedgerRules.ByteHash
/-! The static memo: a payment protocol for the recursive design with no virtual action. Build is the recursive design's, then the memo; every field is whole words. -/
namespace LedgerRules.ChainCircuits
namespace DomainTagNumber
abbrev sk := 240
abbrev se := 241
abbrev sr := 242
abbrev sf := 243
abbrev ss := 244
abbrev sm := 245
abbrev sc := 246
abbrev sx := 247
abbrev stx := 248
abbrev sco := 249
end DomainTagNumber
/-- The KEM on words (ML-KEM-1024: len = 49), xor, a word as a number; the version: g keys an account, t text words. -/
structure PS (W : Type) where
  (ver len g t : Nat)
  ek : W × W → List W             -- FIPS 203's internal key generation on (d, z)
  ok : List W → Bool              -- FIPS 203's key test
  enc : List W → W → List W × W   -- FIPS 203's internal encapsulation on (ek, m)
  dec : W × W → List W → W
  xor : W → W → W
  un : W → Nat
  re : W × W → List W → Bool      -- Decaps's comparison: c re-encrypts. FIPS 203 forbids returning this flag; recv departs from that interface and reads it, so that nothing is credited under the implicit-rejection key. In RejectKeyGuard, stock gives nearly the same test from Decaps's output
structure Adr (W : Type) where
  j : Nat
  pk : W
  ek : List W
  deriving DecidableEq
/-- a payee as the device gets it; own: an inner index of the account -/
structure Payee (W : Type) where
  a : Adr W
  text : List W
  r : W
  own : Bool
  deriving DecidableEq
/-- a note that a reader opened, with index, fingerprint and text -/
structure Got (W : Type) where
  nt : Note W
  j : Nat
  fp : W
  text : List W
  deriving DecidableEq
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (X : PS W)
/-- outputs with their places -/
def SReq.outsAt (q : SReq W) : List (Note W × Nat) := q.cells.zipIdx.flatMap fun c =>
  (c.1.acts.zipIdx.filter fun y => y.1.vr.isNone && y.1.sp == false).map fun y => (y.1.nt, (q.lo + c.2) * P.C + y.2)
namespace PS
def par : W := o.num (X.ver + 2 ^ 64 * X.g + 2 ^ 128 * X.t + 2 ^ 192 * X.len : Nat)
/-- from vr: 0 incoming ik, 1 outgoing ovk, 2 change; from ik: 3, 4 seeds of key i, 5 which key serves index j, 6 issue; from 2: 6 seed of the change output, 7, 8 mints -/
def key (k : W) (role i : Nat) : W := o.H DomainTagNumber.sk [k, X.par o, o.num role, o.num i]
def dk (ik : W) (i : Nat) : W × W := (X.key o ik 3 i, X.key o ik 4 i)
def scope (ik : W) (j : Nat) : Nat := X.un (X.key o ik 5 j) % X.g
/-- an index has 128 bits: a bit for inner indices (change, mints), which no trial serves, then 7 for the version -/
def has (j : Nat) : Bool := j / 2 ^ 120 == X.ver
def idx (x : W) : Nat := X.un x % 2 ^ 120 + 2 ^ 120 * X.ver
def inn (x : W) : Nat := X.idx x + 2 ^ 127
def inner (j : Nat) : Bool := j / 2 ^ 120 == X.ver + 128
def tau (ik : W) (j : Nat) (pk : W) : W := o.H DomainTagNumber.sk [ik, X.par o, o.num 11, o.num j, pk]
/-- the ek field is a tag on (j, pk) under ik, then the key -/
def adr (au vr : W) (j : Nat) : Adr W := let ik := X.key o vr 0 0; let pk := (pakV o au vr j).pk o P; ⟨j, pk, X.tau o ik j pk :: X.ek (X.dk o ik (X.scope o ik j))⟩
/-- a fresh index from a coin (0: the default address) -/
def issue (ik z : W) : Nat := X.idx (o.H DomainTagNumber.sk [ik, X.par o, o.num 6, z])
def hr (ek : List W) (pk : W) : W := o.H DomainTagNumber.sr (o.H DomainTagNumber.se ek.tail :: pk :: ek.take 1)
def fpOf (j : Nat) (pk hr : W) : W := o.H DomainTagNumber.sf [X.par o, o.num j, pk, hr]
def fp (a : Adr W) : W := X.fpOf o a.j a.pk (hr o a.ek a.pk)
def seed (r fp : W) (v : U) (text : List W) (hr : W) : W := o.H DomainTagNumber.ss [r, fp, (val o).n v, o.H DomainTagNumber.stx text, hr]
def note (pk psi r fp : W) (v : U) (text : List W) (hr : W) : Note W := ⟨pk, psi, o.H DomainTagNumber.rcm [seed o r fp v text hr, psi], v⟩
def pad (role i : Nat) (ks : List W) : W := o.H DomainTagNumber.sx (ks ++ [o.num (role + 8 * i : Nat)])
def mask (role : Nat) (ks l : List W) : List W := l.mapIdx fun i x => X.xor x (pad o role i ks)
def pack (v : U) (j p : Nat) : W := o.num (v.toNat + 2 ^ 64 * j + 2 ^ 192 * p : Nat)
def unpack (x : W) : U × Nat × Nat := (.ofNat (X.un x), X.un x / 2 ^ 64 % 2 ^ 128, X.un x / 2 ^ 192)
/-- word 0 is (index, place) + pad, by halves; k comes from (K, he, h) -/
def half (k : W) (i x : Nat) : Nat := x ^^^ X.un (pad o 0 0 [k]) / 2 ^ (128 * i) % 2 ^ 128
def plc (k : W) (e : List W) : Nat := X.half o k 1 (X.un (e.headD k) / 2 ^ 128)
/-- words 1-4: r, k for the payer, pk, hr for the payer -/
def mid (ovk k hc : W) (y : Payee W) (cm : W) : List W :=
  [X.xor y.r (pad o 6 0 [k, cm]), X.xor k (pad o 1 0 [ovk, hc]), X.xor y.a.pk (pad o 7 0 [k, cm]), X.xor (hr o y.a.ek y.a.pk) (pad o 2 0 [ovk, hc, cm])]
/-- (j, place); mid; (v, j, place), text; ciphertext -/
def entry (ovk : W) (y : Payee W) (n : Note W) (p : Nat) : List W :=
  let c := X.enc y.a.ek.tail (o.H DomainTagNumber.sm [ovk, X.fp o y.a, n.cm o, o.num p]); let hc := o.H DomainTagNumber.sc c.1; let k := pad o 5 0 [c.2, o.H DomainTagNumber.se y.a.ek.tail, hc]
  o.num (X.half o k 0 y.a.j + 2 ^ 128 * X.half o k 1 p : Nat) :: (X.mid o ovk k hc y (n.cm o) ++ X.mask o 3 [y.r, hc] (pack o n.v y.a.j p :: y.text) ++ c.1)
def wide : Nat := 6 + X.t + X.len
def ct (e : List W) : List W := e.drop (6 + X.t)
/-- the own record: fee note (rcm, w) and change output (value v), both on index j -/
def ownRec (vr A rcm : W) (w : U) (j : Nat) (v : U) : List W := X.mask o 4 [X.key o vr 2 0, A] [rcm, pack o w j v.toNat]
def seedC (vr : W) (j : Nat) (v : U) : W := X.key o (X.key o vr 2 0) 6 (j + 2 ^ 128 * v.toNat)
/-- The parser: version word, own record, entries -/
def parse : List W → Option (List W × List (List W))
  | h :: a :: b :: r => if h = X.par o then some ([a, b], chunks X.wide (r.length / X.wide) r) else none
  | _ => none
/-- the rest of an entry under r; who gives (pk, hr) from index and cm -/
def opn (prs : List (W × W)) (r : W) (e : List W) (who : Nat → W → Option (W × W)) : Option (Got W) := do
  let x :: text := X.mask o 3 [r, o.H DomainTagNumber.sc (X.ct e)] ((e.drop 5).take (1 + X.t)) | none
  let (v, j, p) := X.unpack x; let g ← prs[p]?; let k ← who j g.1; let f := X.fpOf o j k.1 k.2; let n := note o k.1 g.2 r f v text k.2
  guard (P.off (.slot 95) || n.cm o == g.1); pure ⟨n, j, f, text⟩
def rOf (k cm : W) (e : List W) : W := X.xor (e.getD 1 k) (pad o 6 0 [k, cm])
def pkIn (k cm : W) (e : List W) : W := X.xor (e.getD 3 k) (pad o 7 0 [k, cm])
/-- the end of a trial; pkOf gets index and the entry's pk: from (avk, vr) it gives pk_j, a holder of ik alone takes the entry's -/
def fin (ik : W) (pkOf : Nat → W → Option W) (prs : List (W × W)) (e : List W) (k : W) (ek : List W) (j : Nat) : Option (Got W) := do
  let g ← prs[X.plc o k e]?; let u := X.pkIn o k g.1 e; let pk ← (pkOf j u).filter (P.off (.slot 107) || · == u); let h := hr o (X.tau o ik j pk :: ek) pk
  X.opn o P prs (X.rOf o k g.1 e) e fun j' cm => if P.off (.slot 98) || j' == j && cm == g.1 then some (pk, h) else none
/-- one trial -/
def recv (ik : W) (pkOf : Nat → W → Option W) (prs : List (W × W)) (e : List W) (i : Nat) : Option (Got W) := do
  let s := X.dk o ik i; let ek := X.ek s; let k := pad o 5 0 [X.dec s (X.ct e), o.H DomainTagNumber.se ek, o.H DomainTagNumber.sc (X.ct e)]
  let j := X.half o k 0 (X.un (e.headD k) % 2 ^ 128)
  guard ((P.off (.slot 96) || X.scope o ik j == i) && (P.off (.slot 99) || X.has j) && (P.off (.slot 109) || X.re s (X.ct e)))
  X.fin o P ik pkOf prs e k ek j
/-- r, pk, hr under ovk -/
def told (ovk cm : W) (e : List W) : W × W × W := let hc := o.H DomainTagNumber.sc (X.ct e); let k := X.xor (e.getD 2 ovk) (pad o 1 0 [ovk, hc])
  (X.rOf o k cm e, X.pkIn o k cm e, X.xor (e.getD 4 ovk) (pad o 2 0 [ovk, hc, cm]))
def out (ovk : W) (prs : List (W × W)) (e : List W) : Option (Got W) := do
  let g ← prs[X.plc o (X.xor (e.getD 2 ovk) (pad o 1 0 [ovk, o.H DomainTagNumber.sc (X.ct e)])) e]?; let t := X.told o ovk g.1 e
  X.opn o P prs t.1 e fun _ cm => if P.off (.slot 98) || cm == g.1 then some t.2 else none
/-- what the own record says: index, the fee note at fee 0, the change output by its pad -/
def mine (au vr : W) (h : Hd W) : Option (Nat × Note W × (W → Note W)) := do
  let A ← h.As.getLast?; let m ← X.parse o h.memo
  let [rcm, x] := X.mask o 4 [X.key o vr 2 0, A] m.1 | none
  let (w, j, v) := X.unpack x; let pk := (pakV o au vr j).pk o P; let s := X.seedC o vr j (.ofNat v)
  pure (j, ⟨pk, A, rcm, w⟩, fun psi => ⟨pk, psi, o.H DomainTagNumber.rcm [s, psi], .ofNat v⟩)
def incoming (ik : W) (pkOf : Nat → W → Option W) (b : Body W) : List (Got W) :=
  ((X.parse o b.memo).toList.flatMap (·.2.flatMap fun e => (List.range X.g).filterMap (X.recv o P ik pkOf b.pairs e))).eraseDups
def change (au vr : W) (b : Body W) : List (Got W) := (X.mine o P au vr b.toHd).toList.flatMap fun m =>
  (((b.cmF, atFee m.2.1 b.fee.toNat) :: b.pairs.map fun g => (g.1, m.2.2 g.2)).filter fun y => P.off (.slot 97) || y.2.cm o == y.1).map
    fun y => ⟨y.2, m.1, zero o, []⟩
/-- Sent and Scan of one body: receipts, own outputs, change -/
def sent (vr : W) (b : Body W) : List (Got W) := ((X.parse o b.memo).toList.flatMap (·.2.filterMap (X.out o P (X.key o vr 1 0) b.pairs))).eraseDups
def scan (au vr : W) (b : Body W) : List (Got W) := let pk j := (pakV o au vr j).pk o P
  (X.incoming o P (X.key o vr 0 0) (fun j _ => some (pk j)) b ++ (X.sent o P vr b).filter (fun y => P.off (.slot 94) || X.inner y.j && y.nt.pk == pk y.j) ++
    X.change o P au vr b).eraseDups
def fits (n : Note W) (y : Payee W) : Bool := n == note o y.a.pk n.psi y.r (X.fp o y.a) n.v y.text (hr o y.a.ek y.a.pk)
def isMine (au vr : W) (h : Hd W) (n : Note W) : Bool := (X.mine o P au vr h).any (·.2.2 n.psi == n)
/-- Lines: first = compare fp in full; not first = to the account in the banner. The screen prints the text, not its digest. -/
def kept : Shown W := ⟨zero o, zero o, false, true⟩
/-- the line of an output that has an entry -/
def line (ys : List (Payee W)) (au vr : W) (es : List (List W)) (x : Note W × Nat) : Option (Shown W) := do
  let y ← ys.find? fun y => P.off (.slot 89) || X.fits o x.1 y
  guard ([(87, (if y.own then X.inner y.a.j else X.has y.a.j) && y.text.length == X.t && y.a.ek.length == X.len + 1), (88, X.ok y.a.ek.tail),
    (90, es.contains (X.entry o (X.key o vr 1 0) y x.1 x.2)), (91, !y.own || y.a.pk == (pakV o au vr y.a.j).pk o P)].all fun c => P.off (.slot c.1) || c.2)
  pure ⟨X.fp o y.a, o.H DomainTagNumber.stx y.text, !y.own, y.own⟩
/-- The device's check; ys: the payees. It reads the range's own records only. -/
def chk (ys : List (Payee W)) (au vr : W) (q : SReq W) : Option (List (Shown W)) := do
  let m ← X.parse o q.hd.memo
  guard (q.plain && (P.off (.slot 92) || (q.chg o P).all fun n => (X.mine o P au vr q.hd).any (·.2.1 == n)))
  let ls ← (q.outsAt P).mapM fun x => if X.isMine o P au vr q.hd x.1 then some (kept o) else X.line o P ys au vr m.2 x
  pure (ls ++ (q.chg o P).toList.map fun _ => kept o)
/-- SHOW: address j of the card, and its fingerprint -/
def shw (d : Nat) (sd : W) (c : Card W) (en : W) (j : Nat) : Option (Adr W × W) := let a := X.adr o P (c.avk o d sd) (c.view o sd) j
  if c.ok o P d sd en && (P.off (.slot 93) || X.has j) then some (a, X.fp o a) else none
/-- wire forms: address 3 + len words (the first: j and 128 bits of fp), payee t + 2 more -/
def putA (a : Adr W) : List W := o.num (a.j + 2 ^ 128 * (X.un (X.fp o a) % 2 ^ 128) : Nat) :: a.pk :: a.ek
def getA : List W → Option (Adr W)
  | h :: pk :: ek => (some ⟨X.un h % 2 ^ 128, pk, ek⟩).filter fun a => X.has (a.j % 2 ^ 127) && ek.length == X.len + 1 && X.putA o a == h :: pk :: ek
  | _ => none
def putY (y : Payee W) : List W := o.num y.own.toNat :: y.r :: (y.text ++ X.putA o y.a)
def getY : List W → Option (Payee W)
  | f :: r :: l => ((X.getA o (l.drop X.t)).map (⟨·, l.take X.t, r, X.un f == 1⟩)).filter fun y => o.num y.own.toNat == f
  | _ => none
def getYs (l : List W) : Option (List (Payee W)) := let k := X.t + X.len + 5
  if l.length % k = 0 then (chunks k (l.length / k) l).mapM (X.getY o) else none
/-- entries: one a payee, or with full one shape for (n, id = 0) -/
def slots (full : Bool) (h : Hd W) (k : Nat) : Nat := if full then h.n.toNat - (h.coin == 0).toNat - (!P.own).toNat else k
/-- a ciphertext to a key from coins, and coins -/
def filler (co : Nat → W) : List W := (List.range (6 + X.t)).map (fun i => co (i + 3)) ++ (X.enc (X.ek (co 0, co 1)) (co 2)).1
/-- The callback: the memo of a closed request. j, v: index and value of the change output; entries sorted by digest. -/
def memo (full : Bool) (vr : W) (j : Nat) (v : U) (co : Nat → Nat → W) (ys : List (Payee W)) (q : SReq W) : Option (List W) := do
  let c ← q.chg o P
  let es := (q.outsAt P).filterMap fun x => (ys.find? (X.fits o x.1)).map (X.entry o (X.key o vr 1 0) · x.1 x.2)
  let es := es ++ (List.range (slots P full q.hd es.length - es.length)).map fun i => X.filler (co i)
  pure (X.par o :: X.ownRec o vr c.psi c.rcm c.v j v ++ (es.foldr (insBy o fun e => o.H DomainTagNumber.sc (X.ct e)) []).flatten)
structure Ask (W : Type) where
  ins : List (Acct × Note W)
  to : List (Adr W × U × List W)
  pub : Int
  (cap chg : U)
  ext : Ext
  (lane z : W)
/-- the recursive design's request: coin key (derived from the whole ask), index of the change, payees, request -/
def req (full : Bool) (au vr : W) (x : Nat) (r : Ask W) : Option (W × Nat × List (Payee W) × Req (Note W) W) := do
  let z := zero o; let rq (c : W) (l : List (W × U × W)) (m) : Req (Note W) W := ⟨r.ins, l.map fun y => (y.1, y.2.1.toNat, y.2.2), r.pub, r.cap.toNat, c, m, r.ext⟩
  let d ← draft o P (fun _ => true) (fun a => pakV o au vr a.2) x
    (rq z ((z, r.chg, z) :: r.to.map fun y => (X.fp o y.1, y.2.1, o.H DomainTagNumber.stx y.2.2)) [X.par o, o.num full.toNat]) r.z [] none r.lane
  let co (i : Nat) := o.H DomainTagNumber.sco [d.ck, o.num i]; let pk j := (pakV o au vr j).pk o P; let j := X.inn (co 0)
  let l : List (Payee W × U) := r.to.zipIdx.map fun y => (⟨y.1.1, y.1.2.2, co (y.2 + 1), X.inner y.1.1.j⟩, y.1.2.1)
  pure (d.ck, j, l.map (·.1), rq (pk j) ((pk j, r.chg, X.seedC o vr j r.chg) :: l.map fun y => (y.1.a.pk, y.2, seed o y.1.r (X.fp o y.1.a) y.2 y.1.text (PS.hr o y.1.a.ek y.1.a.pk))) [])
/-- Build: the plan and the device's evidence. There is always a change output, of value 0 if need be. It runs the device's check. -/
def build (full : Bool) (low : W → U) (live : W → Bool) (au vr : W) (x : Nat) (r : Ask W) : Option (Plan W × List (Payee W)) := do
  let (ck, j, ys, q) ← X.req o P full au vr x r
  let p ← ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x q r.z [] r.lane
  let m ← X.memo o P full vr j r.chg (fun i k => o.H DomainTagNumber.sco [ck, o.num i, o.num k]) ys p.q
  guard (m.length ≤ 32768 && m.length == 3 + X.wide * slots P full p.q.hd ys.length && (X.chk o P ys au vr (p.withMemo m).q).isSome)
  pure (p.withMemo m, ys)
/-- an own address for further change (a split, a range without the fee note): read under ovk, sealed to a key from coins -/
def self (au vr z : W) : Adr W := let co (i : Nat) := o.H DomainTagNumber.sco [X.key o vr 2 0, z, o.num i]
  ⟨X.inn (co 0), (pakV o au vr (X.inn (co 0))).pk o P, co 3 :: X.ek (co 1, co 2)⟩
/-- Mints: the lane lists rows (d + 2^96 kind, id, k, v) in clear, d a fresh coin; a row is own iff k recomputes. -/
def mint (au vr : W) (m : Nat × Nat × W × U) : Got W := let c := X.key o vr 2 0; let j := X.inn (X.key o c 7 m.1)
  ⟨⟨(pakV o au vr j).pk o P, mintPsi o m.2.1, X.key o c 8 m.1, m.2.2.2⟩, j, zero o, []⟩
def minted (au vr : W) (m : Nat × Nat × W × U) : Option (Got W) :=
  (some (X.mint o P au vr m)).filter fun y => P.off (.slot 100) || kOf (val o) y.nt.rcm y.nt.pk == m.2.2.1
/-- SHOW of a mint address; it is compared whole with the lane's screen (kind, d, k); the kind is 1 -/
def shwM (d : Nat) (sd : W) (c : Card W) (en : W) (k : Nat) : Option (Nat × Nat × W) :=
  let n := (X.mint o P (c.avk o d sd) (c.view o sd) (k, 0, sd, 0)).nt
  if c.ok o P d sd en && k / 2 ^ 96 == 1 then some (k / 2 ^ 96, k % 2 ^ 96, kOf (val o) n.rcm n.pk) else none
end PS
/-- The wallet: a function of keys, bodies and mint rows. Xs: every version ever live. -/
def found (Xs : List (PS W)) (au vr : W) (ch : List (Blk W)) (ms : List (Nat × Nat × W × U) := []) : List (Got W) :=
  ch.flatMap (·.flatten.flatMap fun y => Xs.flatMap (·.scan o P au vr y.1)) ++ ms.flatMap fun m => Xs.filterMap (·.minted o P au vr m)
def credit (Xs : List (PS W)) (au vr : W) (a : Arch W Z) (ch : List (Blk W)) (ms : List (Nat × Nat × W × U) := []) : List (Note W) :=
  (((found o P Xs au vr ch ms).filter fun y => accept o P Hs a (pakV o au vr y.j) y.nt).map (·.nt)).eraseDups
/-- xor of two words, lane by lane, for the byte instance around a KEM on words -/
def W4.xr (x y : W4) : W4 := ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d⟩
def psB (g t : Nat) (K : PS W4) : PS W4 := { K with ver := 1, len := 49, g, t, xor := W4.xr, un := W4.toNat }
/-- the static memo form; a form fixes KEM, g, t and full (here false) -/
abbrev ps1 := psB 8 2
end LedgerRules.ChainCircuits
