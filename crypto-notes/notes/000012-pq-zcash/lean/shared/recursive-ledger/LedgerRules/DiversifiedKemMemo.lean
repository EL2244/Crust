import LedgerRules.StaticMemo
/-! The static memo on a diversified KEM: one key an account, unlinkable addresses, one trial an entry.
    All that does not touch the KEM is as in the default memo. -/
namespace LedgerRules.ChainCircuits
/-- The KEM on words. c = (x, (u, v)): x has 128 bits, (u, v) lc words; an address holds sg and b, le words. Every string is a b or a c. -/
structure PD (W : Type) where
  (ver lc le t : Nat)
  addr : W → Nat → W → List W               -- Addr(sd, d, sg) = b
  mu : W → W                                -- clears bits 247..255
  enc : Nat → List W → W → W → Nat × List W -- Enc(d, sg :: b, mu, ad)
  raw : W → W → Nat × List W → Nat × W      -- Dec(sd, ad, c) up to (d, mu); never leaves the reader
  kdf : W → W → Nat → W → W                 -- G(note; mu, ad, d, pk), one of the KEM's oracles
  xor : W → W → W
  un : W → Nat
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (X : PD W)
namespace PD
open PS
/-- par = (ver, le, t, lc); the four KEM fields are read by nothing below -/
def s : PS W := ⟨X.ver, X.lc, X.le, X.t, fun _ => [], fun _ => true, fun _ m => ([], m), fun k _ => k.1, X.xor, X.un, fun _ _ => false⟩
/-- from ik: 3 the key seed, 4 the address word sg of index j; 9 the label, from the last cell word -/
def sd (ik : W) : W := X.s.key o ik 3 0
def ek (ik : W) (j : Nat) : List W := let sg := X.s.key o ik 4 j; sg :: X.addr (X.sd o ik) j sg
def lab (h : Hd W) : W := X.s.key o (h.As.getLast?.getD (zero o)) 9 0
def adr (au vr : W) (j : Nat) : Adr W := let ik := X.s.key o vr 0 0; let pk := (pakV o au vr j).pk o P; ⟨j, pk, X.s.tau o ik j pk :: X.ek o ik j⟩
def wrap (j : Nat) (ek : List W) (m ad : W) : Nat × List W := let c := X.enc j ek m ad; (c.1 % 2 ^ 128, c.2)
def coin (ovk ad fp cm : W) (p : Nat) : W := X.mu (o.H DomainTagNumber.sm [ovk, ad, fp, cm, o.num p])
/-- k from K, the hash of sg, h -/
def ks (m ad : W) (j : Nat) (ek uv : List W) : W := pad o 5 0 [X.kdf m ad j (zero o), o.H DomainTagNumber.se (ek.take 1), o.H DomainTagNumber.sc uv]
/-- (x, place); mid; (v, j, place), text; (u, v) -/
def entry (ovk ad : W) (y : Payee W) (n : Note W) (p : Nat) : List W :=
  let m := X.coin o ovk ad (X.s.fp o y.a) (n.cm o) p; let c := X.wrap y.a.j y.a.ek.tail m ad; let hc := o.H DomainTagNumber.sc c.2; let k := X.ks o m ad y.a.j y.a.ek.tail c.2
  o.num (c.1 + 2 ^ 128 * X.s.half o k 1 p : Nat) :: (X.s.mid o ovk k hc y (n.cm o) ++ X.s.mask o 3 [y.r, hc] (pack o n.v y.a.j p :: y.text) ++ c.2)
def ct (e : List W) : Nat × List W := (X.un (e.headD (zero o)) % 2 ^ 128, X.s.ct e)
/-- Dec -/
def dec (ik ad : W) (c : Nat × List W) : Option (Nat × W) := (some (X.raw (X.sd o ik) ad c)).filter fun d =>
  P.off (.slot 96) || X.wrap d.1 (X.ek o ik d.1) d.2 ad == c
/-- The trial -/
def recv (ik : W) (pkOf : Nat → W → Option W) (ad : W) (prs : List (W × W)) (e : List W) : Option (Got W) := do
  let (j, m) ← X.dec o P ik ad (X.ct o e); let ek := X.ek o ik j; let k := X.ks o m ad j ek (X.s.ct e)
  guard (P.off (.slot 99) || X.s.has j)
  X.s.fin o P ik pkOf prs e k ek j
def incoming (ik : W) (pkOf : Nat → W → Option W) (b : Body W) : List (Got W) :=
  ((X.s.parse o b.memo).toList.flatMap (·.2.filterMap (X.recv o P ik pkOf (X.lab o b.toHd) b.pairs))).eraseDups
def scan (au vr : W) (b : Body W) : List (Got W) := let pk j := (pakV o au vr j).pk o P
  (X.incoming o P (X.s.key o vr 0 0) (fun j _ => some (pk j)) b ++ (X.s.sent o P vr b).filter (fun y => P.off (.slot 94) || X.s.inner y.j && y.nt.pk == pk y.j) ++
    X.s.change o P au vr b).eraseDups
def line (ys : List (Payee W)) (au vr ad : W) (es : List (List W)) (x : Note W × Nat) : Option (Shown W) := do
  let y ← ys.find? fun y => P.off (.slot 89) || X.s.fits o x.1 y
  guard ([(87, (if y.own then X.s.inner y.a.j else X.s.has y.a.j) && y.text.length == X.t && y.a.ek.length == X.le + 1),
    (90, es.contains (X.entry o (X.s.key o vr 1 0) ad y x.1 x.2)), (91, !y.own || y.a.pk == (pakV o au vr y.a.j).pk o P)].all fun c => P.off (.slot c.1) || c.2)
  pure ⟨X.s.fp o y.a, o.H DomainTagNumber.stx y.text, !y.own, y.own⟩
def chk (ys : List (Payee W)) (au vr : W) (q : SReq W) : Option (List (Shown W)) := do
  let m ← X.s.parse o q.hd.memo
  guard (q.plain && (P.off (.slot 92) || (q.chg o P).all fun n => (X.s.mine o P au vr q.hd).any (·.2.1 == n)))
  let ls ← (q.outsAt P).mapM fun x => if X.s.isMine o P au vr q.hd x.1 then some (kept o) else X.line o P ys au vr (X.lab o q.hd) m.2 x
  pure (ls ++ (q.chg o P).toList.map fun _ => kept o)
def shw (d : Nat) (sd : W) (c : Card W) (en : W) (j : Nat) : Option (Adr W × W) := let a := X.adr o P (c.avk o d sd) (c.view o sd) j
  if c.ok o P d sd en && (P.off (.slot 93) || X.s.has j) then some (a, X.s.fp o a) else none
/-- wire forms: putA, putY as for the stock KEM; address 3 + le words -/
def getA : List W → Option (Adr W)
  | h :: pk :: ek => (some ⟨X.un h % 2 ^ 128, pk, ek⟩).filter fun a => X.s.has (a.j % 2 ^ 127) && ek.length == X.le + 1 && X.s.putA o a == h :: pk :: ek
  | _ => none
def getY : List W → Option (Payee W)
  | f :: r :: l => ((X.getA o (l.drop X.t)).map (⟨·, l.take X.t, r, X.un f == 1⟩)).filter fun y => o.num y.own.toNat == f
  | _ => none
def getYs (l : List W) : Option (List (Payee W)) := let k := X.t + X.le + 5
  if l.length % k = 0 then (chunks k (l.length / k) l).mapM (X.getY o) else none
/-- coins only -/
def filler (co : Nat → W) : List W := (List.range X.s.wide).map co
def memo (full : Bool) (vr : W) (j : Nat) (v : U) (co : Nat → Nat → W) (ys : List (Payee W)) (q : SReq W) : Option (List W) := do
  let c ← q.chg o P
  let es := (q.outsAt P).filterMap fun x => (ys.find? (X.s.fits o x.1)).map (X.entry o (X.s.key o vr 1 0) (X.lab o q.hd) · x.1 x.2)
  let es := es ++ (List.range (slots P full q.hd es.length - es.length)).map fun i => X.filler fun k => o.H DomainTagNumber.sco [co i k, c.psi]
  pure (X.s.par o :: X.s.ownRec o vr c.psi c.rcm c.v j v ++ (es.foldr (insBy o fun e => o.H DomainTagNumber.sc (X.s.ct e)) []).flatten)
def build (full : Bool) (low : W → U) (live : W → Bool) (au vr : W) (x : Nat) (r : Ask W) : Option (Plan W × List (Payee W)) := do
  let (ck, j, ys, q) ← X.s.req o P full au vr x r
  let p ← ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x q r.z [] r.lane
  let m ← X.memo o P full vr j r.chg (fun i k => o.H DomainTagNumber.sco [ck, o.num i, o.num k]) ys p.q
  guard (m.length ≤ 32768 && m.length == 3 + X.s.wide * slots P full p.q.hd ys.length && (X.chk o P ys au vr (p.withMemo m).q).isSome)
  pure (p.withMemo m, ys)
/-- an own address for further change: read under ovk, sealed to an account made from coins -/
def self (au vr z : W) : Adr W := let co (i : Nat) := o.H DomainTagNumber.sco [X.s.key o vr 2 0, z, o.num i]; let j := X.s.inn (co 0)
  ⟨j, (pakV o au vr j).pk o P, co 3 :: X.ek o (co 1) j⟩
end PD
/-- a version of either kind -/
abbrev Vs (W : Type) := PS W ⊕ PD W
def Vs.s : Vs W → PS W | .inl X => X | .inr X => X.s
def Vs.scan (au vr : W) (b : Body W) : Vs W → List (Got W) | .inl X => X.scan o P au vr b | .inr X => X.scan o P au vr b
/-- The wallet: a function of keys, bodies and mint rows. Xs: every version ever live. -/
def foundD (Xs : List (Vs W)) (au vr : W) (ch : List (Blk W)) (ms : List (Nat × Nat × W × U) := []) : List (Got W) :=
  ch.flatMap (·.flatten.flatMap fun y => Xs.flatMap (·.scan o P au vr y.1)) ++ ms.flatMap fun m => Xs.filterMap (·.s.minted o P au vr m)
def creditD (Xs : List (Vs W)) (au vr : W) (a : Arch W Z) (ch : List (Blk W)) (ms : List (Nat × Nat × W × U) := []) : List (Note W) :=
  (((foundD o P Xs au vr ch ms).filter fun y => accept o P Hs a (pakV o au vr y.j) y.nt).map (·.nt)).eraseDups
def pdB (ver lc le t : Nat) (K : PD W4) : PD W4 := { K with ver, lc, le, t, xor := W4.xr, un := W4.toNat }
/-- two diversified-KEM memo formats, by word lengths; the first argument is the format's number -/
abbrev pd49 := pdB 3 49 49 2
abbrev pd74 := pdB 10 74 78 2
end LedgerRules.ChainCircuits
