import AccountVoids.CoreLibrary
/-! What a core owes (CM, Laws), and the types of the machine. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.LiteralVoids.TermBytesModel
variable [S : Src] {α γ ε : Type} {β δ ζ : Tgt → Type}
instance [Mp α β] : Mp (Display α Term) fun t => Display (β t) t.W := ⟨fun t x => { txid := mp t x.txid, ins := mp t x.ins, outs := mp t x.outs, conds := mp t x.conds, rest := x.rest, net := x.net, pub := x.pub, cap := x.cap, chg := mp t x.chg, memo := mp t x.memo, ext := x.ext, last := x.last }⟩
instance [Mp α β] : Mp (Req α Term) fun t => Req (β t) t.W := ⟨fun t x => { ins := mp t x.ins, outs := mp t x.outs, pub := x.pub, cap := x.cap, chg := mp t x.chg, memo := mp t x.memo, ext := x.ext }⟩
instance  : Mp (Head Term) fun t => Head t.W := ⟨fun t x => { txid := mp t x.txid, pub := x.pub, fee := x.fee, memo := mp t x.memo, ext := x.ext }⟩
instance [Mp α β] : Mp (Moves α Term) fun t => Moves (β t) t.W := ⟨fun t x => { ins := mp t x.ins, outs := mp t x.outs, chg := mp t x.chg }⟩
instance [Mp α β] [Mp γ δ] [Mp ε ζ] : Mp (Step α γ ε) fun t => Step (β t) (δ t) (ζ t) := ⟨fun t => fun | .own f w => .own (mp t f) (mp t w) | .via o p => .via (mp t o) (mp t p)⟩
instance : Mp (Payee Term) fun t => Payee t.W := ⟨fun t => fun | .acct a => .acct a | .word x => .word (mp t x)⟩
instance  : Mp (IReq Term) fun t => IReq t.W := ⟨fun t x => { ins := x.ins, outs := mp t x.outs, pub := x.pub, cap := x.cap, chg := mp t x.chg, memo := x.memo, len := x.len, ext := x.ext }⟩
/-- how each object of the term core is written in bytes -/
class CM (c : Core Term) (c' : outParam (∀ t : Tgt, Core t.W)) where
  mNote : ∀ t, c.Note → (c' t).Note
  mTx : ∀ t, c.Tx → (c' t).Tx
  mPack : ∀ t, c.Pack → (c' t).Pack
  mBlk : ∀ t, c.Blk → (c' t).Blk
  mSt : ∀ t, c.St → (c' t).St
  mFact : ∀ t, c.Fact → (c' t).Fact
  mWit : ∀ t, c.Wit → (c' t).Wit
  mOp : ∀ t, c.Op → (c' t).Op
  mPK : ∀ t, c.PK → (c' t).PK
  mPlan : ∀ t, c.Plan → (c' t).Plan
  mSReq : ∀ t, c.SReq → (c' t).SReq
  mPart : ∀ t, c.Part → (c' t).Part
  mDisk : ∀ t, c.Disk → (c' t).Disk
  mAsk : ∀ t, c.Ask → (c' t).Ask
variable {c : Core Term} {c' : ∀ t : Tgt, Core t.W} [CM c c']
instance : Mp c.Note fun t => (c' t).Note := ⟨CM.mNote⟩
instance : Mp c.Tx fun t => (c' t).Tx := ⟨CM.mTx⟩
instance : Mp c.Pack fun t => (c' t).Pack := ⟨CM.mPack⟩
instance : Mp c.Blk fun t => (c' t).Blk := ⟨CM.mBlk⟩
instance : Mp c.St fun t => (c' t).St := ⟨CM.mSt⟩
instance : Mp c.Fact fun t => (c' t).Fact := ⟨CM.mFact⟩
instance : Mp c.Wit fun t => (c' t).Wit := ⟨CM.mWit⟩
instance : Mp c.Op fun t => (c' t).Op := ⟨CM.mOp⟩
instance : Mp c.PK fun t => (c' t).PK := ⟨CM.mPK⟩
instance : Mp c.Plan fun t => (c' t).Plan := ⟨CM.mPlan⟩
instance : Mp c.SReq fun t => (c' t).SReq := ⟨CM.mSReq⟩
instance : Mp c.Part fun t => (c' t).Part := ⟨CM.mPart⟩
instance : Mp c.Disk fun t => (c' t).Disk := ⟨CM.mDisk⟩
instance : Mp c.Ask fun t => (c' t).Ask := ⟨CM.mAsk⟩
variable (c) in
/-- every function of the core commutes with the map to bytes -/
class Laws : Prop where
  iN : Inj c.Note
  iF : Inj c.Fact
  E_ : R (c.E) fun t => (c' t).E
  lag_ : R (c.lag) fun t => (c' t).lag
  joint_ : R (c.joint) fun t => (c' t).joint
  kept_ : R (c.kept) fun t => (c' t).kept
  docNote_ : ∀ {a0}, R (c.docNote a0) fun t => (c' t).docNote (mp t a0)
  docTx_ : ∀ {a0}, R (c.docTx a0) fun t => (c' t).docTx (mp t a0)
  docPack_ : ∀ {a0}, R (c.docPack a0) fun t => (c' t).docPack (mp t a0)
  docBlk_ : ∀ {a0}, R (c.docBlk a0) fun t => (c' t).docBlk (mp t a0)
  docSt_ : ∀ {a0}, R (c.docSt a0) fun t => (c' t).docSt (mp t a0)
  docWit_ : ∀ {a0}, R (c.docWit a0) fun t => (c' t).docWit (mp t a0)
  docOp_ : ∀ {a0}, R (c.docOp a0) fun t => (c' t).docOp (mp t a0)
  docPK_ : ∀ {a0}, R (c.docPK a0) fun t => (c' t).docPK (mp t a0)
  docPlan_ : ∀ {a0}, R (c.docPlan a0) fun t => (c' t).docPlan (mp t a0)
  docSReq_ : ∀ {a0}, R (c.docSReq a0) fun t => (c' t).docSReq (mp t a0)
  docPart_ : ∀ {a0}, R (c.docPart a0) fun t => (c' t).docPart (mp t a0)
  docDisk_ : ∀ {a0}, R (c.docDisk a0) fun t => (c' t).docDisk (mp t a0)
  docAsk_ : ∀ {a0}, R (c.docAsk a0) fun t => (c' t).docAsk (mp t a0)
  docFact_ : ∀ {a0}, R (c.docFact a0) fun t => (c' t).docFact (mp t a0)
  docPak_ : ∀ {a0}, R (c.docPak a0) fun t => (c' t).docPak (mp t a0)
  pak_ : ∀ {a0 a1}, R (c.pak a0 a1) fun t => (c' t).pak (mp t a0) a1
  owner_ : ∀ {a0}, R (c.owner a0) fun t => (c' t).owner (mp t a0)
  value_ : ∀ {a0}, R (c.value a0) fun t => (c' t).value (mp t a0)
  nid_ : ∀ {a0}, R (c.nid a0) fun t => (c' t).nid (mp t a0)
  cls_ : ∀ {a0}, R (c.cls a0) fun t => (c' t).cls (mp t a0)
  init_ : R (c.init) fun t => (c' t).init
  apply_ : ∀ {a0 a1}, R (c.apply a0 a1) fun t => (c' t).apply (mp t a0) (mp t a1)
  txs_ : ∀ {a0}, R (c.txs a0) fun t => (c' t).txs (mp t a0)
  head_ : ∀ {a0}, R (c.head a0) fun t => (c' t).head (mp t a0)
  tagOf_ : ∀ {a0 a1 a2}, R (c.tagOf a0 a1 a2) fun t => (c' t).tagOf (mp t a0) (mp t a1) (mp t a2)
  R_ : ∀ {a0 a1}, R (c.R a0 a1) fun t => (c' t).R (mp t a0) (mp t a1)
  postF_ : ∀ {a0 a1}, R (c.postF a0 a1) fun t => (c' t).postF (mp t a0) (mp t a1)
  post_ : ∀ {a0 a1}, R (c.post a0 a1) fun t => (c' t).post (mp t a0) (mp t a1)
  moves_ : ∀ {a0 a1} {a1' : ∀ t : Tgt, (c' t).Fact → Option (c' t).Wit} {a2}, (∀ x, R (a1 x) fun t => a1' t (mp t x)) → R (c.moves a0 a1 a2) fun t => (c' t).moves (mp t a0) (a1' t) (mp t a2)
  sign_ : ∀ {a0 a1}, R (c.sign a0 a1) fun t => (c' t).sign (mp t a0) (mp t a1)
  disk0_ : R (c.disk0) fun t => (c' t).disk0
  accept_ : ∀ {a0} {a0' : ∀ t : Tgt, Acct → (c' t).PK} {a1 a2 a3 a4}, (∀ x, R (a0 x) fun t => a0' t (mp t x)) → R (c.accept a0 a1 a2 a3 a4) fun t => (c' t).accept (a0' t) (mp t a1) (mp t a2) (mp t a3) (mp t a4)
  part_ : ∀ {a0} {a0' : ∀ t : Tgt, Acct → (c' t).PK} {a1 a2 a3 a4} {a4' : ∀ t : Tgt, Nat → t.W} , (∀ x, R (a0 x) fun t => a0' t (mp t x)) → (∀ x, R (a4 x) fun t => a4' t (mp t x)) → R (c.part a0 a1 a2 a3 a4) fun t => (c' t).part (a0' t) (mp t a1) (mp t a2) (mp t a3) (a4' t)
  join_ : ∀ {a0 a1 a2}, R (c.join a0 a1 a2) fun t => (c' t).join (mp t a0) (mp t a1) (mp t a2)
  closeOut_ : ∀ {a0 a1}, R (c.closeOut a0 a1) fun t => (c' t).closeOut (mp t a0) (mp t a1)
  sreq_ : ∀ {a0 a1}, R (c.sreq a0 a1) fun t => (c' t).sreq (mp t a0) a1
  made_ : ∀ {a0 a1}, R (c.made a0 a1) fun t => (c' t).made (mp t a0) a1
  prove_ : ∀ {a0} {a0' : ∀ t : Tgt, Acct → (c' t).PK} {a1 a2 a3 a4 a5 a6 a7 a8} {a8' : ∀ t : Tgt, Nat → t.W} , (∀ x, R (a0 x) fun t => a0' t (mp t x)) → (∀ x, R (a8 x) fun t => a8' t (mp t x)) → R (c.prove a0 a1 a2 a3 a4 a5 a6 a7 a8) fun t => (c' t).prove (a0' t) (mp t a1) (mp t a2) (mp t a3) (mp t a4) (mp t a5) a6 a7 (a8' t)
  job_ : ∀ {a0} {a0' : ∀ t : Tgt, Acct → (c' t).PK} {a1 a2 a3 a4 a5}, (∀ x, R (a0 x) fun t => a0' t (mp t x)) → R (c.job a0 a1 a2 a3 a4 a5) fun t => (c' t).job (a0' t) (mp t a1) (mp t a2) (mp t a3) a4 a5
  ask_ : ∀ {a0} {a0' : ∀ t : Tgt, Acct → (c' t).PK} {a1 a2 a3 a4 a5 a6} {a6' : ∀ t : Tgt, Nat → t.W} , (∀ x, R (a0 x) fun t => a0' t (mp t x)) → (∀ x, R (a6 x) fun t => a6' t (mp t x)) → R (c.ask a0 a1 a2 a3 a4 a5 a6) fun t => (c' t).ask (a0' t) (mp t a1) (mp t a2) (mp t a3) a4 (mp t a5) (a6' t)
  serve_ : ∀ {a0 a1 a2} {a2' : ∀ t : Tgt, Nat → t.W} , (∀ x, R (a2 x) fun t => a2' t (mp t x)) → R (c.serve a0 a1 a2) fun t => (c' t).serve (mp t a0) (mp t a1) (a2' t)
  store_ : ∀ {a0}, R (c.store a0) fun t => (c' t).store (mp t a0)
  rowKey_ : ∀ {a0}, R (c.rowKey a0) fun t => (c' t).rowKey (mp t a0)
  want_ : ∀ {a0}, R (c.want a0) fun t => (c' t).want (mp t a0)
  absorb_ : ∀ {a0} {a0' : ∀ t : Tgt, Acct → (c' t).PK} {a1 a2 a3}, R (c.absorb a0 a1 a2 a3) fun t => (c' t).absorb (a0' t) (mp t a1) (mp t a2) (mp t a3)
  packTxs_ : ∀ {a0}, R (c.packTxs a0) fun t => (c' t).packTxs (mp t a0)
  claims_ : ∀ {a0}, R (c.claims a0) fun t => (c' t).claims (mp t a0)
  agg_ : ∀ {a0 a1 a2 a3} {a3' : ∀ t : Tgt, Nat → t.W} , (∀ x, R (a3 x) fun t => a3' t (mp t x)) → R (c.agg a0 a1 a2 a3) fun t => (c' t).agg (mp t a0) a1 (mp t a2) (a3' t)
  mkBlk_ : ∀ {a0 a1}, R (c.mkBlk a0 a1) fun t => (c' t).mkBlk (mp t a0) (mp t a1)
attribute [instance] Laws.iN Laws.iF
theorem LibMirrorModel.LedgerRules.Core.E [Laws c] : TermBytesModel.R (c.E) fun t => (c' t).E := Laws.E_
theorem LibMirrorModel.LedgerRules.Core.lag [Laws c] : TermBytesModel.R (c.lag) fun t => (c' t).lag := Laws.lag_
theorem LibMirrorModel.LedgerRules.Core.joint [Laws c] : TermBytesModel.R (c.joint) fun t => (c' t).joint := Laws.joint_
theorem LibMirrorModel.LedgerRules.Core.kept [Laws c] : TermBytesModel.R (c.kept) fun t => (c' t).kept := Laws.kept_
theorem LibMirrorModel.LedgerRules.Core.docNote [Laws c] : ∀ {a0}, TermBytesModel.R (c.docNote a0) fun t => (c' t).docNote (mp t a0) := Laws.docNote_
theorem LibMirrorModel.LedgerRules.Core.docTx [Laws c] : ∀ {a0}, TermBytesModel.R (c.docTx a0) fun t => (c' t).docTx (mp t a0) := Laws.docTx_
theorem LibMirrorModel.LedgerRules.Core.docPack [Laws c] : ∀ {a0}, TermBytesModel.R (c.docPack a0) fun t => (c' t).docPack (mp t a0) := Laws.docPack_
theorem LibMirrorModel.LedgerRules.Core.docBlk [Laws c] : ∀ {a0}, TermBytesModel.R (c.docBlk a0) fun t => (c' t).docBlk (mp t a0) := Laws.docBlk_
theorem LibMirrorModel.LedgerRules.Core.docSt [Laws c] : ∀ {a0}, TermBytesModel.R (c.docSt a0) fun t => (c' t).docSt (mp t a0) := Laws.docSt_
theorem LibMirrorModel.LedgerRules.Core.docWit [Laws c] : ∀ {a0}, TermBytesModel.R (c.docWit a0) fun t => (c' t).docWit (mp t a0) := Laws.docWit_
theorem LibMirrorModel.LedgerRules.Core.docOp [Laws c] : ∀ {a0}, TermBytesModel.R (c.docOp a0) fun t => (c' t).docOp (mp t a0) := Laws.docOp_
theorem LibMirrorModel.LedgerRules.Core.docPK [Laws c] : ∀ {a0}, TermBytesModel.R (c.docPK a0) fun t => (c' t).docPK (mp t a0) := Laws.docPK_
theorem LibMirrorModel.LedgerRules.Core.docPlan [Laws c] : ∀ {a0}, TermBytesModel.R (c.docPlan a0) fun t => (c' t).docPlan (mp t a0) := Laws.docPlan_
theorem LibMirrorModel.LedgerRules.Core.docSReq [Laws c] : ∀ {a0}, TermBytesModel.R (c.docSReq a0) fun t => (c' t).docSReq (mp t a0) := Laws.docSReq_
theorem LibMirrorModel.LedgerRules.Core.docPart [Laws c] : ∀ {a0}, TermBytesModel.R (c.docPart a0) fun t => (c' t).docPart (mp t a0) := Laws.docPart_
theorem LibMirrorModel.LedgerRules.Core.docDisk [Laws c] : ∀ {a0}, TermBytesModel.R (c.docDisk a0) fun t => (c' t).docDisk (mp t a0) := Laws.docDisk_
theorem LibMirrorModel.LedgerRules.Core.docAsk [Laws c] : ∀ {a0}, TermBytesModel.R (c.docAsk a0) fun t => (c' t).docAsk (mp t a0) := Laws.docAsk_
theorem LibMirrorModel.LedgerRules.Core.docFact [Laws c] : ∀ {a0}, TermBytesModel.R (c.docFact a0) fun t => (c' t).docFact (mp t a0) := Laws.docFact_
theorem LibMirrorModel.LedgerRules.Core.docPak [Laws c] : ∀ {a0}, TermBytesModel.R (c.docPak a0) fun t => (c' t).docPak (mp t a0) := Laws.docPak_
theorem LibMirrorModel.LedgerRules.Core.pak [Laws c] : ∀ {a0 a1}, TermBytesModel.R (c.pak a0 a1) fun t => (c' t).pak (mp t a0) a1 := Laws.pak_
theorem LibMirrorModel.LedgerRules.Core.owner [Laws c] : ∀ {a0}, TermBytesModel.R (c.owner a0) fun t => (c' t).owner (mp t a0) := Laws.owner_
theorem LibMirrorModel.LedgerRules.Core.value [Laws c] : ∀ {a0}, TermBytesModel.R (c.value a0) fun t => (c' t).value (mp t a0) := Laws.value_
theorem LibMirrorModel.LedgerRules.Core.nid [Laws c] : ∀ {a0}, TermBytesModel.R (c.nid a0) fun t => (c' t).nid (mp t a0) := Laws.nid_
theorem LibMirrorModel.LedgerRules.Core.cls [Laws c] : ∀ {a0}, TermBytesModel.R (c.cls a0) fun t => (c' t).cls (mp t a0) := Laws.cls_
theorem LibMirrorModel.LedgerRules.Core.init [Laws c] : TermBytesModel.R (c.init) fun t => (c' t).init := Laws.init_
theorem LibMirrorModel.LedgerRules.Core.apply [Laws c] : ∀ {a0 a1}, TermBytesModel.R (c.apply a0 a1) fun t => (c' t).apply (mp t a0) (mp t a1) := Laws.apply_
theorem LibMirrorModel.LedgerRules.Core.txs [Laws c] : ∀ {a0}, TermBytesModel.R (c.txs a0) fun t => (c' t).txs (mp t a0) := Laws.txs_
theorem LibMirrorModel.LedgerRules.Core.head [Laws c] : ∀ {a0}, TermBytesModel.R (c.head a0) fun t => (c' t).head (mp t a0) := Laws.head_
theorem LibMirrorModel.LedgerRules.Core.tagOf [Laws c] : ∀ {a0 a1 a2}, TermBytesModel.R (c.tagOf a0 a1 a2) fun t => (c' t).tagOf (mp t a0) (mp t a1) (mp t a2) := Laws.tagOf_
theorem LibMirrorModel.LedgerRules.Core.R [Laws c] : ∀ {a0 a1}, TermBytesModel.R (c.R a0 a1) fun t => (c' t).R (mp t a0) (mp t a1) := Laws.R_
theorem LibMirrorModel.LedgerRules.Core.postF [Laws c] : ∀ {a0 a1}, TermBytesModel.R (c.postF a0 a1) fun t => (c' t).postF (mp t a0) (mp t a1) := Laws.postF_
theorem LibMirrorModel.LedgerRules.Core.post [Laws c] : ∀ {a0 a1}, TermBytesModel.R (c.post a0 a1) fun t => (c' t).post (mp t a0) (mp t a1) := Laws.post_
theorem LibMirrorModel.LedgerRules.Core.moves [Laws c] : ∀ {a0 a1} {a1' : ∀ t : Tgt, (c' t).Fact → Option (c' t).Wit} {a2}, (∀ x, TermBytesModel.R (a1 x) fun t => a1' t (mp t x)) → TermBytesModel.R (c.moves a0 a1 a2) fun t => (c' t).moves (mp t a0) (a1' t) (mp t a2) := Laws.moves_
theorem LibMirrorModel.LedgerRules.Core.sign [Laws c] : ∀ {a0 a1}, TermBytesModel.R (c.sign a0 a1) fun t => (c' t).sign (mp t a0) (mp t a1) := Laws.sign_
theorem LibMirrorModel.LedgerRules.Core.disk0 [Laws c] : TermBytesModel.R (c.disk0) fun t => (c' t).disk0 := Laws.disk0_
theorem LibMirrorModel.LedgerRules.Core.accept [Laws c] : ∀ {a0} {a0' : ∀ t : Tgt, Acct → (c' t).PK} {a1 a2 a3 a4}, (∀ x, TermBytesModel.R (a0 x) fun t => a0' t (mp t x)) → TermBytesModel.R (c.accept a0 a1 a2 a3 a4) fun t => (c' t).accept (a0' t) (mp t a1) (mp t a2) (mp t a3) (mp t a4) := Laws.accept_
theorem LibMirrorModel.LedgerRules.Core.part [Laws c] : ∀ {a0} {a0' : ∀ t : Tgt, Acct → (c' t).PK} {a1 a2 a3 a4} {a4' : ∀ t : Tgt, Nat → t.W} , (∀ x, TermBytesModel.R (a0 x) fun t => a0' t (mp t x)) → (∀ x, TermBytesModel.R (a4 x) fun t => a4' t (mp t x)) → TermBytesModel.R (c.part a0 a1 a2 a3 a4) fun t => (c' t).part (a0' t) (mp t a1) (mp t a2) (mp t a3) (a4' t) := Laws.part_
theorem LibMirrorModel.LedgerRules.Core.join [Laws c] : ∀ {a0 a1 a2}, TermBytesModel.R (c.join a0 a1 a2) fun t => (c' t).join (mp t a0) (mp t a1) (mp t a2) := Laws.join_
theorem LibMirrorModel.LedgerRules.Core.closeOut [Laws c] : ∀ {a0 a1}, TermBytesModel.R (c.closeOut a0 a1) fun t => (c' t).closeOut (mp t a0) (mp t a1) := Laws.closeOut_
theorem LibMirrorModel.LedgerRules.Core.sreq [Laws c] : ∀ {a0 a1}, TermBytesModel.R (c.sreq a0 a1) fun t => (c' t).sreq (mp t a0) a1 := Laws.sreq_
theorem LibMirrorModel.LedgerRules.Core.made [Laws c] : ∀ {a0 a1}, TermBytesModel.R (c.made a0 a1) fun t => (c' t).made (mp t a0) a1 := Laws.made_
theorem LibMirrorModel.LedgerRules.Core.prove [Laws c] : ∀ {a0} {a0' : ∀ t : Tgt, Acct → (c' t).PK} {a1 a2 a3 a4 a5 a6 a7 a8} {a8' : ∀ t : Tgt, Nat → t.W} , (∀ x, TermBytesModel.R (a0 x) fun t => a0' t (mp t x)) → (∀ x, TermBytesModel.R (a8 x) fun t => a8' t (mp t x)) → TermBytesModel.R (c.prove a0 a1 a2 a3 a4 a5 a6 a7 a8) fun t => (c' t).prove (a0' t) (mp t a1) (mp t a2) (mp t a3) (mp t a4) (mp t a5) a6 a7 (a8' t) := Laws.prove_
theorem LibMirrorModel.LedgerRules.Core.job [Laws c] : ∀ {a0} {a0' : ∀ t : Tgt, Acct → (c' t).PK} {a1 a2 a3 a4 a5}, (∀ x, TermBytesModel.R (a0 x) fun t => a0' t (mp t x)) → TermBytesModel.R (c.job a0 a1 a2 a3 a4 a5) fun t => (c' t).job (a0' t) (mp t a1) (mp t a2) (mp t a3) a4 a5 := Laws.job_
theorem LibMirrorModel.LedgerRules.Core.ask [Laws c] : ∀ {a0} {a0' : ∀ t : Tgt, Acct → (c' t).PK} {a1 a2 a3 a4 a5 a6} {a6' : ∀ t : Tgt, Nat → t.W} , (∀ x, TermBytesModel.R (a0 x) fun t => a0' t (mp t x)) → (∀ x, TermBytesModel.R (a6 x) fun t => a6' t (mp t x)) → TermBytesModel.R (c.ask a0 a1 a2 a3 a4 a5 a6) fun t => (c' t).ask (a0' t) (mp t a1) (mp t a2) (mp t a3) a4 (mp t a5) (a6' t) := Laws.ask_
theorem LibMirrorModel.LedgerRules.Core.serve [Laws c] : ∀ {a0 a1 a2} {a2' : ∀ t : Tgt, Nat → t.W} , (∀ x, TermBytesModel.R (a2 x) fun t => a2' t (mp t x)) → TermBytesModel.R (c.serve a0 a1 a2) fun t => (c' t).serve (mp t a0) (mp t a1) (a2' t) := Laws.serve_
theorem LibMirrorModel.LedgerRules.Core.store [Laws c] : ∀ {a0}, TermBytesModel.R (c.store a0) fun t => (c' t).store (mp t a0) := Laws.store_
theorem LibMirrorModel.LedgerRules.Core.rowKey [Laws c] : ∀ {a0}, TermBytesModel.R (c.rowKey a0) fun t => (c' t).rowKey (mp t a0) := Laws.rowKey_
theorem LibMirrorModel.LedgerRules.Core.want [Laws c] : ∀ {a0}, TermBytesModel.R (c.want a0) fun t => (c' t).want (mp t a0) := Laws.want_
theorem LibMirrorModel.LedgerRules.Core.absorb [Laws c] : ∀ {a0} {a0' : ∀ t : Tgt, Acct → (c' t).PK} {a1 a2 a3}, TermBytesModel.R (c.absorb a0 a1 a2 a3) fun t => (c' t).absorb (a0' t) (mp t a1) (mp t a2) (mp t a3) := Laws.absorb_
theorem LibMirrorModel.LedgerRules.Core.packTxs [Laws c] : ∀ {a0}, TermBytesModel.R (c.packTxs a0) fun t => (c' t).packTxs (mp t a0) := Laws.packTxs_
theorem LibMirrorModel.LedgerRules.Core.claims [Laws c] : ∀ {a0}, TermBytesModel.R (c.claims a0) fun t => (c' t).claims (mp t a0) := Laws.claims_
theorem LibMirrorModel.LedgerRules.Core.agg [Laws c] : ∀ {a0 a1 a2 a3} {a3' : ∀ t : Tgt, Nat → t.W} , (∀ x, TermBytesModel.R (a3 x) fun t => a3' t (mp t x)) → TermBytesModel.R (c.agg a0 a1 a2 a3) fun t => (c' t).agg (mp t a0) a1 (mp t a2) (a3' t) := Laws.agg_
theorem LibMirrorModel.LedgerRules.Core.mkBlk [Laws c] : ∀ {a0 a1}, TermBytesModel.R (c.mkBlk a0 a1) fun t => (c' t).mkBlk (mp t a0) (mp t a1) := Laws.mkBlk_
instance : Mp (Move c) fun t => Move (c' t) := ⟨fun t => fun
  | .plan a0 a1 a2 a3 a4 => .plan a0 a1 a2 (mp t a3) a4
  | .part a0 a1 => .part a0 a1
  | .join a0 a1 a2 a3 => .join a0 a1 (mp t a2) a3
  | .press a0 a1 => .press a0 a1
  | .pressX a0 a1 => .pressX a0 (mp t a1)
  | .prove a0 a1 a2 a3 a4 a5 => .prove a0 a1 a2 a3 a4 a5
  | .job a0 a1 a2 a3 a4 => .job a0 a1 a2 a3 a4
  | .send a0 a1 => .send a0 a1
  | .agg a0 a1 a2 a3 => .agg a0 a1 a2 a3
  | .ask a0 a1 a2 a3 a4 a5 => .ask a0 a1 a2 a3 a4 a5
  | .serve a0 a1 a2 => .serve a0 a1 a2
  | .answer a0 a1 a2 a3 a4 => .answer a0 a1 a2 (mp t a3) (mp t a4)
  | .mine a0 a1 => .mine a0 a1
  | .forge a0 a1 a2 => .forge a0 (mp t a1) (mp t a2)
  | .offer a0 a1 => .offer (mp t a0) (mp t a1)
  | .deliver a0 a1 a2 => .deliver a0 (mp t a1) a2
  | .credit a0 a1 a2 a3 => .credit a0 a1 a2 a3
  | .reveal a0 => .reveal a0
  | .nop => .nop⟩
instance  : Mp (Exec c) fun t => Exec (c' t) := ⟨fun t x => { head := mp t x.head, mv := mp t x.mv, node := x.node, epoch := x.epoch, planned := x.planned }⟩
instance  : Mp (Node c) fun t => Node (c' t) := ⟨fun t x => { path := x.path, chain := mp t x.chain, st := mp t x.st, exec := mp t x.exec, clean := x.clean }⟩
instance  : Mp (PlanRec c) fun t => PlanRec (c' t) := ⟨fun t x => { p := x.p, tip := x.tip, req := mp t x.req, plan := mp t x.plan, part := mp t x.part, outs := mp t x.outs, seeds := x.seeds, closed := x.closed, alone := x.alone, mixed := x.mixed, txid := mp t x.txid, sigs := mp t x.sigs, id := mp t x.id }⟩
instance  : Mp (PackRec c) fun t => PackRec (c' t) := ⟨fun t x => { pack := mp t x.pack, tab := mp t x.tab, plan := x.plan, tip := x.tip, anchor := x.anchor, hon := x.hon, was := x.was, oks := mp t x.oks, rel := x.rel }⟩
instance  : Mp (Name c) fun t => Name (c' t) := ⟨fun t x => { nid := mp t x.nid, note := mp t x.note, src := x.src, ref := x.ref }⟩
instance  : Mp (World c) fun t => World (c' t) := ⟨fun t x => { t := x.t, nodes := mp t x.nodes, log := mp t x.log, presses := mp t x.presses, K := mp t x.K, KF := mp t x.KF, KS := mp t x.KS, view := mp t x.view, ev := x.ev, plans := mp t x.plans, packs := mp t x.packs, asks := mp t x.asks, heard := x.heard, hkeys := mp t x.hkeys, KC := mp t x.KC, taint := x.taint, sent := x.sent, got := mp t x.got, disks := mp t x.disks, inbox := mp t x.inbox, credits := mp t x.credits, names := mp t x.names, bad := x.bad, paks := x.paks, refused := mp t x.refused }⟩
/-- secrets in bytes; both machines let anyone write any word -/
class EM (E : Env Term) (E' : ∀ t : Tgt, Env t.W) : Prop where
  seed : ∀ {a}, NS a → R (E.seed a) fun t => (E' t).seed a
  coin : ∀ {a b}, R (E.coin a b) fun t => (E' t).coin a b
  memo : ∀ {a b}, R (E.memo a b) fun t => (E' t).memo a b
  nseed : ∀ {a}, R (E.nseed a) fun t => (E' t).nseed a
  accts : R E.accts fun t => (E' t).accts
  roles : R E.roles fun t => (E' t).roles
  knows : ∀ {a b}, R (E.knows a b) fun t => (E' t).knows (mp t a) (mp t b)
  lt : ∀ {a b}, R (E.lt a b) fun t => (E' t).lt (mp t a) (mp t b)
  pub : ∀ {a}, R (E.pub a) fun t => (E' t).pub (mp t a)
theorem LibMirrorModel.LedgerRules.Env.seed {E E'} [h : EM E E'] : type_of% (@EM.seed _ E E' h) := EM.seed
theorem LibMirrorModel.LedgerRules.Env.coin {E E'} [h : EM E E'] : type_of% (@EM.coin _ E E' h) := EM.coin
theorem LibMirrorModel.LedgerRules.Env.memo {E E'} [h : EM E E'] : type_of% (@EM.memo _ E E' h) := EM.memo
theorem LibMirrorModel.LedgerRules.Env.nseed {E E'} [h : EM E E'] : type_of% (@EM.nseed _ E E' h) := EM.nseed
theorem LibMirrorModel.LedgerRules.Env.accts {E E'} [h : EM E E'] : type_of% (@EM.accts _ E E' h) := EM.accts
theorem LibMirrorModel.LedgerRules.Env.roles {E E'} [h : EM E E'] : type_of% (@EM.roles _ E E' h) := EM.roles
theorem LibMirrorModel.LedgerRules.Env.knows {E E'} [h : EM E E'] : type_of% (@EM.knows _ E E' h) := EM.knows
theorem LibMirrorModel.LedgerRules.Env.lt {E E'} [h : EM E E'] : type_of% (@EM.lt _ E E' h) := EM.lt
theorem LibMirrorModel.LedgerRules.Env.pub {E E'} [h : EM E E'] : type_of% (@EM.pub _ E E' h) := EM.pub
variable (c c') in
class KM (E : Env Term) (E' : ∀ t : Tgt, Env t.W) : Prop where
  pk : ∀ {a}, R (pkOf c E a) fun t => pkOf (c' t) (E' t) (mp t a)
  vk : ∀ {a}, R (vkOf c E a) fun t => vkOf (c' t) (E' t) (mp t a)
end LedgerRules.LiteralVoids.TermBytesModel
