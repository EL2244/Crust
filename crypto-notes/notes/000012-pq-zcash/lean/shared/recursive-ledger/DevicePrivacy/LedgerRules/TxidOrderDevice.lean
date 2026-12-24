import LedgerRules.PackProfiles
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Proof device: the games' core with merges in txid order. -/
namespace DevicePrivacy.LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)
abbrev PP (W : Type) := Pack W × List (Piece W)
def dParts (l : List (Piece W)) : Doc W := .bag (l.map Piece.doc)
def dPP (k : PP W) : Doc W := .cons (dPack k.1) (dParts k.2)
def idT (k : Pack W) : List W := Doc.sortOn o.lt .w ((k.map (·.1)).map (·.m o P))
def srcT (op : AggOp) (ks : List (PP W)) : List (Piece W) := (if op = .merge then ks else ks.take 1).flatMap (·.2)
def trim (l : List W) (y : Piece W) : Piece W := { y with live := y.live.filter l.contains, dead := Doc.sortOn o.lt .w (y.dead ++ y.live.filter (!l.contains ·)) }
def pT (op : AggOp) (ks : List (PP W)) (k : Pack W) : List (Piece W) :=
  Doc.sortOn o.lt Piece.doc (((srcT op ks).filter (·.live.any (idT o P k).contains)).map (trim o (idT o P k)))
def coreQ (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) : Core W where
  Note := Note W; Tx := Body W; Pack := PP W; Blk := Blk W; St := St W (Hs.S W); Fact := Fact W; Wit := Wit W
  Op := W × LWit W U Bool; PK := PK W; Plan := Plan W; SReq := SReq W; Part := Unit; Disk := Unit; Ask := List (Nat × W)
  E := P.E; lag := P.lag + 1; bound := (4 * P.dH + 16, 8); early := Hs.early; kept := Hs.kept; maxActs := P.maxN; maxMemo := 32768; maxValue := P.MAX.toNat
  maxEpoch := min (Hs.cap + 1) (2 ^ (P.dH - P.lgE) - 2); keep := if P.win = 0 then none else some P.win.toNat; tagOf _ _ b := b.x.toNat
  docNote := dNote; docTx := dBody; docPack := dPP; docBlk := dBlk; docSt := dSt Hs.doc; docWit := dWit
  docOp x := .cons (.w x.1) (dLW x.2); docPK k := .ws [k.au, k.bl, k.nk, k.hk]; docPak k := .ws [k.hd o, k.nk]
  docPlan := dPlan; docSReq := dSReq
  docPart _ := .nil; docDisk _ := .nil; docAsk q := dl (fun j : Nat => .n j) ((q.map (·.1 / 3)).mergeSort); docFact := dFact
  sk sd _ := o.H DomainTagNumber.key [sd]; pak := pak o box; pk := PK.pk o P; owner := (·.pk); value := (·.v.toNat)
  nid := Note.cm o; atFee := atFee; cls n := o.H DomainTagNumber.dig [n.rcm, n.psi]
  init := genesis o P Hs
  apply s b := (apply o P Hs s b).toOption.map fun s => (s, b.flatMap (Pack.facts o P), [])
  txs b := b.flatten.map (·.1)
  head b := ⟨b.m o P, toInt b.vbal, b.fee.toNat, b.memo, ⟨b.coin, b.till.toNat⟩⟩
  R := R o P Hs box; postF := postF o P; post := post o P; store ch := (ar ch).store o P Hs; rowKey := rowKey o; want := id
  moves := moves o P; sign := sign o P box fun _ => SReq.plain
  disk0 := ()
  accept ks _ ch _ x := (accept o P Hs (ar ch) (ks x.1) x.2, ())
  part ks _ ch q co := ((draft o P ((ar ch).live o P Hs) ks ((ch.length - 1) / P.E) q (co 0)).bind fun d => d.close o P box low (.range d.acts.length)).map (·, (), ())
  join p l ord := if l.isEmpty then ({ p.dr with hd.memo := p.q.hd.memo }.close o P box low ord).map (Plan.shut o) else none
  sreq p _ := p.q
  made p f := (p.outs, (p.q.chg o P).toList.map (atFee · f))
  prove ks _ ch p _ _ fee d co := (prove o P Hs (ar ch) (fun j => (ks (0, j)).nk) p [] fee (ch.length - d)).map fun x => ((x.1, [⟨0, ch.length - d, co 63, idT o P x.1, []⟩]), x.2, ())
  job ks ch p _ fee d := (dl (fun | .own (.v x) (.v _ w) => dJob o x w | _ => .nil)
    (((prove o P Hs (ar ch) (fun j => (ks (0, j)).nk) p [] fee (ch.length - d)).map (·.2)).getD []), [])
  ask ks _ ch y pl _ co := some (wants o P Hs (ks y.1) y.2 ((ar ch).born P (y.2.cm o)) pl co, ())   -- private reads in every mode
  serve _ _ _ := ([], none)
  absorb _ _ _ _ := ()
  packTxs k := k.1.map (·.1)
  claims k := (k.1.facts o P, [])
  agg ch op ks _ := (agg o P (ar ch) op (ks.map (·.1))).map fun x => ((Doc.sortOn o.lt (kS o P) x.1, pT o P op ks (Doc.sortOn o.lt (kS o P) x.1)), x.2)
  mkBlk _ ks := Doc.sortOn o.lt (kP o P) (ks.map (·.1))
abbrev coreR (low : W → U) : Core W := coreQ o P Hs low (arch o P Hs)
def designQ (P : Par) (two : Bool) (K : Nat) : Design := fun _ _ o => coreR o P (hGap P two K) fun _ => 0
end DevicePrivacy.LedgerRules.ChainCircuits
