import LedgerRules.DefaultMemo
/-! The payment protocol of the channel wallet, a stateful wallet, on the recursive design. Counters are kept.
    StaticMemo's tags under the memo version's par. A Payee's j is the tag index (0: first contact), r the channel's salt. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (X : PS W)
namespace PaymentProtocol
open PS
/-- address number a: index, key pair, string pk :: ek, handle = fingerprint -/
def jx (a : Nat) : Nat := a % 2 ^ 120 + 2 ^ 120 * X.ver
def he (ek : List W) : W := o.H DomainTagNumber.se ek
def adr (au vr : W) (a : Nat) : W × List W := ((pakV o au vr (jx X a)).pk o P, X.ek (X.dk o (X.key o vr 0 0) a))
def fp (pk : W) (ek : List W) : W := o.H DomainTagNumber.sf [X.par o, pk, o.H DomainTagNumber.sr ek]
def kOf (k : W) (ek ct : List W) : W := pad o 5 0 [k, he o ek, o.H DomainTagNumber.sc ct]
/-- the coin of Encaps comes from ovk, handle and salt, so that a device recomputes the channel -/
def chan (ovk : W) (y : Payee W) : List W × W := let c := X.enc y.a.ek (o.H DomainTagNumber.sm [ovk, fp o X y.a.pk y.a.ek, y.r]); (c.1, kOf o c.2 y.a.ek c.1)
def tag (k : W) (i : Nat) : W := X.key o k 13 i
def tagY (ovk : W) (y : Payee W) : W := if y.a.j = 0 then he o y.a.ek else tag o X (chan o X ovk y).2 y.a.j
def rOf (k t : W) : W := pad o 6 0 [k, t]
def sdOf (k t f : W) (v : U) (text : List W) : W := o.H DomainTagNumber.ss [rOf o k t, f, (val o).n v, o.H DomainTagNumber.stx text]
def nt (k t pk f psi : W) (v : U) (text : List W) : Note W := ⟨pk, psi, o.H DomainTagNumber.rcm [sdOf o k t f v text, psi], v⟩
/-- pads read key, tag and the bundle's last cell word A -/
def box (k t A : W) (l : List W) : List W := X.mask o 3 [k, t, A] l
def wide : Nat := 3 + X.t
def entry (ovk A : W) (y : Payee W) (n : Note W) : List W := let t := tagY o X ovk y
  t :: box o X (chan o X ovk y).2 t A (o.num n.v.toNat :: n.psi :: y.text)
/-- the change record: its tag reads A, which the row of a spent word or lane id gives; no counter -/
def tagO (vr A : W) : W := o.H DomainTagNumber.sk [X.key o vr 2 0, X.par o, o.num 14, A]
def record (vr A : W) (f : Note W) (j : Nat) (c : Note W) : List W := let k := X.key o vr 2 0; let t := tagO o X vr A
  t :: box o X k t A (pack o f.v j c.v.toNat :: c.psi :: f.rcm :: .replicate (X.t - 1) (zero o))
/-- a row of the memo tables: entry, ciphertext or none; the indexer adds A and the fee -/
structure Rw (W : Type) where
  (e ct : List W) (A : W) (fee : U)
  deriving DecidableEq
def Rw.tag (r : Rw W) : Option W := r.e.head?
/-- memo = par; (f, e, u); e entries, the first f of first contact; f ciphertexts; the state post, u words; a tail is not read -/
def parse : List W → Option (List (List W) × List (List W) × List W)
  | h :: c :: r => let f := X.un c % 2 ^ 32; let e := X.un c / 2 ^ 32 % 2 ^ 32; let k := wide X * e
    if h = X.par o ∧ f ≤ e ∧ k + X.len * f ≤ r.length then some (chunks (wide X) e r, chunks X.len f (r.drop k), (r.drop (k + X.len * f)).take (X.un c / 2 ^ 64)) else none
  | _ => none
def rowsH (h : Hd W) (fee : U) : List (Rw W) := ((parse o X h.memo).filter (·.1.length ≤ h.n.toNat)).toList.flatMap fun m => h.As.getLast?.toList.flatMap fun A =>
  m.1.zipIdx.map fun y => ⟨y.1, m.2.1.getD y.2 [], A, fee⟩
def rows (b : Body W) : List (Rw W) := rowsH o X b.toHd b.fee
def opnI (au vr : W) (a : Nat) (k : W) (r : Rw W) : Option (Got W) := do
  let t :: l := r.e | none
  let x :: psi :: text := box o X k t r.A l | none
  guard (P.off (.slot 119) || 0 < X.un x && X.un x < 2 ^ 64); let d := adr o P X au vr a; let f := fp o X d.1 d.2
  pure ⟨nt o k t d.1 f psi (.ofNat (X.un x)) text, jx X a, f, text⟩
/-- index, fee note at fee 0, change -/
def opnR (au vr : W) (r : Rw W) : Option (Nat × Note W × Note W) := do
  let t :: l := r.e | none
  let x :: psi :: rcm :: z := box o X (X.key o vr 2 0) t r.A l | none
  guard (P.off (.slot 120) || z.all (· == zero o)); let (w, j, v) := X.unpack x; let pk := (pakV o au vr j).pk o P
  pure (j, ⟨pk, r.A, rcm, w⟩, ⟨pk, psi, o.H DomainTagNumber.rcm [X.seedC o vr j (.ofNat v), psi], .ofNat v⟩)
def opnO (au vr : W) (r : Rw W) : List (Got W) := (opnR o P X au vr r).toList.flatMap fun m => [⟨atFee m.2.1 r.fee.toNat, m.1, zero o, []⟩, ⟨m.2.2, m.1, zero o, []⟩]
def fits (ovk : W) (n : Note W) (y : Payee W) : Bool := n == nt o (chan o X ovk y).2 (tagY o X ovk y) y.a.pk (fp o X y.a.pk y.a.ek) n.psi n.v y.text
def line (ys : List (Payee W)) (vr A : W) (rs : List (Rw W)) (n : Note W) : Option (Shown W) := do
  let ovk := X.key o vr 1 0; let y ← ys.find? fun y => P.off (.slot 115) || fits o X ovk n y
  guard ([(113, n.v != 0 && y.r == o.num (X.un y.r % 2 ^ 20 : Nat) && y.text.length == X.t && y.a.ek.length == X.len), (114, X.ok y.a.ek),
    (116, rs.any fun r => r.e == entry o X ovk A y n && (P.off (.slot 117) || r.ct == if y.a.j = 0 then (chan o X ovk y).1 else []))].all fun c => P.off (.slot c.1) || c.2)
  pure ⟨fp o X y.a.pk y.a.ek, o.H DomainTagNumber.stx y.text, true, false⟩
/-- entries are a function of n and of (id = 0) -/
def slots (h : Hd W) : Nat := h.n.toNat - (h.coin == 0).toNat
/-- The device's check; ys are the host's words. It cannot test that a number or a salt is the next one, that a channel was opened, or the post. -/
def chk (ys : List (Payee W)) (au vr : W) (q : SReq W) : Option (List (Shown W)) := do
  let A ← q.hd.As.getLast?; let rs := rowsH o X q.hd 0
  let m := (rs.find? fun r => r.ct == [] && r.tag == some (tagO o X vr A)).bind (opnR o P X au vr)
  guard (q.plain && q.hd.memo.head? == some (X.par o) && (P.off (.slot 122) || rs.length == slots q.hd && (rs.map (·.tag)).Nodup) && (P.off (.slot 118) || (q.chg o P).all fun n => m.any (·.2.1 == n)))
  let ls ← (q.acts false).mapM fun n => if m.any (·.2.2 == n) then some (kept o) else line o P X ys vr A rs n
  pure (ls ++ (q.chg o P).toList.map fun _ => kept o)
def shw (d : Nat) (sd : W) (c : Card W) (en : W) (a : Nat) : Option ((W × List W) × W) := let y := adr o P X (c.avk o d sd) (c.view o sd) a
  if c.ok o P d sd en && a < 2 ^ 20 then some (y, fp o X y.1 y.2) else none
/-- the post: tag, then the state under the key of role 12; both read A, so a copy in another bundle fails -/
def mac (vr A : W) (c : List W) : W := o.H DomainTagNumber.sk [X.key o vr 12 0, X.par o, o.num 15, A, o.H DomainTagNumber.stx c]
def shut (vr A : W) (pt : List W) : List W := if pt = [] then [] else let c := X.mask o 4 [X.key o vr 12 0, A] pt; mac o X vr A c :: c
def opnS (vr A : W) : List W → Option (List W)
  | m :: c => if P.off (.slot 121) || m == mac o X vr A c then some (X.mask o 4 [X.key o vr 12 0, A] c) else none
  | _ => none
def post (vr : W) (h : Hd W) : Option (List W) := do opnS o P X vr (← h.As.getLast?) (← parse o X h.memo).2.2
def srt (l : List (List W × List W)) := l.foldr (insBy o fun e => e.1.headD (zero o)) []
def memo (vr : W) (j : Nat) (pk : W) (co : Nat → W) (ys : List (Payee W)) (pt : List W) (q : SReq W) : Option (List W) := do
  let f ← q.chg o P; let A ← q.hd.As.getLast?; let ovk := X.key o vr 1 0; let c ← (q.acts false).find? (·.pk == pk)
  let es := (q.acts false).filterMap fun n => (ys.find? (fits o X ovk n)).map fun y => (entry o X ovk A y n, if y.a.j = 0 then (chan o X ovk y).1 else [])
  let fs := srt o (es.filter (·.2 != [])); let k := slots q.hd
  let gs := srt o ((record o X vr A f j c, []) :: es.filter (·.2 == []) ++ (List.range (k - es.length - 1)).map fun i => ((List.range (wide X)).map fun b : Nat => o.H DomainTagNumber.sco [co i, o.num b, A], []))
  pure (X.par o :: o.num (fs.length + 2 ^ 32 * (fs.length + gs.length) + 2 ^ 64 * (shut o X vr A pt).length : Nat) :: ((fs ++ gs).flatMap (·.1) ++ fs.flatMap (·.2) ++ shut o X vr A pt))
structure Ask (W : Type) where
  ins : List (Acct × Note W)
  to : List (Payee W × U)
  pub : Int
  (cap chg : U)
  ext : Ext
  (lane z : W)
  pt : List W
/-- the coin key reads the whole ask, counters and post too -/
def req (au vr : W) (x : Nat) (r : Ask W) : Option (W × Nat × Req (Note W) W) := do
  let z := zero o; let ovk := X.key o vr 1 0
  let rq (c : W) (l : List (W × U × W)) (m) : Req (Note W) W := ⟨r.ins, l.map fun y => (y.1, y.2.1.toNat, y.2.2), r.pub, r.cap.toNat, c, m, r.ext⟩
  let l := r.to.map fun y => (y.1.a.pk, y.2, sdOf o (chan o X ovk y.1).2 (tagY o X ovk y.1) (fp o X y.1.a.pk y.1.a.ek) y.2 y.1.text)
  let d ← draft o P (fun _ => true) (fun a => pakV o au vr a.2) x (rq z ((z, r.chg, z) :: l) [X.par o, o.H DomainTagNumber.stx r.pt]) r.z [] none r.lane
  let j := X.inn (o.H DomainTagNumber.sco [d.ck, o.num 0]); let pk := (pakV o au vr j).pk o P
  pure (d.ck, j, rq pk ((pk, r.chg, X.seedC o vr j r.chg) :: l) [])
def build (low : W → U) (live : W → Bool) (au vr : W) (x : Nat) (r : Ask W) : Option (Plan W) := do
  let (ck, j, q) ← req o P X au vr x r
  let p ← ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x q r.z [] r.lane
  let m ← memo o P X vr j q.chg (fun i => o.H DomainTagNumber.sco [ck, o.num (i + 1 : Nat)]) (r.to.map (·.1)) r.pt p.q
  guard (m.length ≤ 32768 && (chk o P X (r.to.map (·.1)) au vr (p.withMemo m).q).isSome)
  pure (p.withMemo m)
/-- The sender's rule. F: all of 1..F are final; busy: mined, or in a kept plan. A retry takes the numbers of the plans that it meets. -/
def next (g F : Nat) (busy : Nat → Bool) : Option Nat := ((List.range g).map (F + 1 + ·)).find? (!busy ·)
/-- The state: addresses handed out, channels (address, key, highest number seen). ga: the wallet's look-ahead; X.g: the channels'. -/
structure St (W : Type) where
  na : Nat
  chs : List (Nat × W × Nat)
  deriving DecidableEq
def win (g n : Nat) : List Nat := (List.range (2 * g)).map (n + 1 - g + ·) |>.filter (· != 0)
variable (ga : Nat) (au vr : W)
def wantF (s : St W) : List (W × Nat) := (List.range (s.na + ga)).map fun a => (he o (adr o P X au vr a).2, a)
def wantI (c : Nat × W × Nat) : List (W × Nat) := (win X.g c.2.2).map fun i => (tag o X c.2.1 i, i)
/-- The indexer: a row whose tag came before (old, or earlier in the list) is a repeat; repeats are served whole, in clear. Out: first rows, repeats. -/
def split (old : List (Option W)) : List (Rw W) → List (Rw W) × List (Rw W)
  | [] => ([], []) | r :: l => let x := split (r.tag :: old) l; if old.contains r.tag then (x.1, r :: x.2) else (r :: x.1, x.2)
/-- tags asked of the first-contact table and of an epoch's memo table; as: own bundles; seen: tags met on this chain, under which no first row can come -/
def asks (seen as : List W) (s : St W) : List W × List W :=
  (((wantF o P X ga au vr s).map (·.1)).filter (!seen.contains ·), (as.map (tagO o X vr) ++ (s.chs.flatMap (wantI o X)).map (·.1)).filter (!seen.contains ·))
inductive Src (W : Type) | own | ch (a : Nat) (k : W) (i : Nat) deriving DecidableEq
def keyF (a : Nat) (r : Rw W) : W := let d := X.dk o (X.key o vr 0 0) a; kOf o (X.dec d r.ct) (X.ek d) r.ct
/-- what a row opens to, under the tags asked; every row under a tag is tried -/
def opens (as : List W) (s : St W) (r : Rw W) : List (Src W × Got W) := let at' (l : List (W × Nat)) := (l.filter (r.tag == some ·.1)).map (·.2)
  if r.ct != [] then (at' (wantF o P X ga au vr s)).filterMap fun a => let k := keyF o X vr a r; (opnI o P X au vr a k r).map (.ch a k 0, ·) else
  (if as.contains r.A && r.tag == some (tagO o X vr r.A) then (opnO o P X au vr r).map (.own, ·) else []) ++
  s.chs.flatMap fun c => (at' (wantI o X c)).filterMap fun i => (opnI o P X au vr c.1 c.2.1 r).map (.ch c.1 c.2.1 i, ·)
/-- a repeat is also tried under every channel key, whatever its number -/
def again (s : St W) (r : Rw W) : List (Got W) := s.chs.filterMap fun c => opnI o P X au vr c.1 c.2.1 r
def bump (s : St W) : Src W → St W
  | .own => s
  | .ch a k i => if s.chs.any (·.2.1 == k) then { s with chs := s.chs.map fun c => if c.2.1 = k then (c.1, k, max c.2.2 i) else c }
                 else { s with na := max s.na (a + 1), chs := s.chs ++ [(a, k, i)] }
/-- an epoch's tables: first rows, repeats; hit: the A of each bundle that spends one of these notes or an own lane id -/
structure Ep (W : Type) where
  (fst rep : List (Rw W))
  hit : List (Got W) → List W
/-- one round; on: the seal is a leaf (the table of ledger words, tested on a path); s.2 starts with the notes held -/
def round (on : W → Bool) (e : Ep W) (s : St W × List (Got W)) : St W × List (Got W) :=
  let l := ((e.fst ++ e.rep).flatMap (opens o P X ga au vr (e.hit s.2) s.1)).filter (on <| ·.2.nt.cm o)
  (l.foldl (bump · ·.1) s.1, (s.2 ++ l.map (·.2) ++ (e.rep.flatMap (again o P X au vr s.1)).filter (on <| ·.nt.cm o)).eraseDups)
def rounds (on : W → Bool) (e : Ep W) : Nat → St W × List (Got W) → St W × List (Got W)
  | 0, s => s | k + 1, s => let t := round o P X ga au vr on e s; if t = s then t else rounds on e k t
/-- stateful sync over the unsynced epochs, oldest first -/
def sync (on : W → Bool) (es : List (Ep W)) (s : St W × List (Got W)) := es.foldl (fun s e => rounds o P X ga au vr on e (2 * (e.fst.length + e.rep.length) + 2) s) s
/-- The slow way, from seed and chain alone: addresses below n; every row is tried under every key, whatever its tag. -/
def full (on : W → Bool) (n : Nat) (rs : List (Rw W)) : List (Got W) :=
  let ks := (rs.filter (·.ct != [])).flatMap fun r => ((wantF o P X 0 au vr ⟨n, []⟩).filter (r.tag == some ·.1)).map fun a => (a.2, keyF o X vr a.2 r)
  ((rs.flatMap fun r => opnO o P X au vr r ++ ks.filterMap fun k => opnI o P X au vr k.1 k.2 r).filter (on <| ·.nt.cm o)).eraseDups
/-- the posted state, as of last: counters, last final length, channels (with their keys), notes (index, note, length at birth); zeros up to a power of two -/
def putS (s : St W) (last : Nat) (ns : List (Nat × Note W × Nat)) : List W :=
  let l := o.num (s.na + 2 ^ 96 * last + 2 ^ 144 * s.chs.length + 2 ^ 192 * ns.length : Nat) ::
    (s.chs.flatMap (fun c => [o.num (c.1 + 2 ^ 128 * c.2.2 : Nat), c.2.1]) ++ ns.flatMap fun n => [pack o n.2.1.v n.1 n.2.2, n.2.1.psi, n.2.1.rcm])
  l ++ .replicate (2 ^ (max 3 (l.length.log2 + 1)) - 1 - l.length) (zero o)
def getS : List W → Option (St W × Nat × List (Nat × Note W × Nat))
  | [] => none
  | h :: r => let f (i : Nat) := X.un h / 2 ^ (48 * i) % 2 ^ 48; let z := zero o
    if 2 * f 3 + 3 * f 4 ≤ r.length then some (⟨f 0, (chunks 2 (f 3) r).map fun c => (X.un (c.headD z) % 2 ^ 128, c.getD 1 z, X.un (c.headD z) / 2 ^ 128)⟩, f 2,
      (chunks 3 (f 4) (r.drop (2 * f 3))).map fun c => let u := X.unpack (c.headD z); (u.2.1, ⟨(pakV o au vr u.2.1).pk o P, c.getD 1 z, c.getD 2 z, u.1⟩, u.2.2)) else none
/-- recovery: heads newest first, the first post that opens; none: the empty state at length 0 -/
def recover (hs : List (Hd W)) : St W × Nat × List (Nat × Note W × Nat) := (hs.findSome? fun h => (post o P X vr h).bind (getS o P X au vr)).getD (⟨0, []⟩, 0, [])
def credit (a : Arch W (Hs.S W)) (l : List (Nat × Note W)) : List (Note W) := ((l.filter fun y => accept o P Hs a (pakV o au vr y.1) y.2).map (·.2)).eraseDups
/-- evidence on the wire, a payee: j, salt, text, pk, ek -/
def putY (y : Payee W) : List W := o.num y.a.j :: y.r :: (y.text ++ y.a.pk :: y.a.ek)
def getYs (l : List W) : Option (List (Payee W)) := let k := X.t + X.len + 3; let z := zero o
    if l.length % k = 0 then some ((chunks k (l.length / k) l).map fun c => ⟨⟨X.un (c.headD z), c.getD (X.t + 2) z, c.drop (X.t + 3)⟩, (c.drop 2).take X.t, c.getD 1 z, false⟩) else none
end PaymentProtocol
def psSt (g : Nat) (K : PS W4) : PS W4 := { psB g 2 K with ver := 8 }
end LedgerRules.ChainCircuits
