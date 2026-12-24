import Moulin.JRedDef
import Moulin.JBoxDef
/-! The relations between the game on the code, the reduction, the model and its store, under a fixed oracle. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
noncomputable section

structure Good (Ω : Pt → Big) (b : BK) : Prop where
  ro : ∀ c x, look b.1.ro c = some x → x = Ω (.ro c)
  keys : ∀ p x, b.2.keys p = some x → x = keysOf (Ω (.key p))
structure Ext (b b' : BK) : Prop where
  vals : b.1.vals <+: b'.1.vals
  ro : ∀ c x, look b.1.ro c = some x → look b'.1.ro c = some x
  keys : ∀ p x, b.2.keys p = some x → b'.2.keys p = some x
def At (b : BK) (h : Nat) (x : Bytes) : Prop := b.1.vals[h]? = some x
/-- rp is P with its keys in the store. -/
structure Box (U : Setup) (b : BK) (rp : RProc K) (P : SP) : Prop where
  same : rp.p = P.p ∧ rp.hd = P.hd ∧ rp.name = P.name ∧ rp.i = P.i ∧ rp.nonce = P.nonce ∧ rp.share = P.share ∧ rp.rid = P.rid ∧
    rp.rc = P.rc ∧ rp.th = P.th ∧ rp.round = P.round ∧ rp.ω = P.ω ∧ rp.t = P.t ∧ rp.dead = P.dead ∧ rp.cs = P.cs ∧ rp.out = P.out ∧
    rp.sent = P.sent ∧ rp.key = P.key ∧ rp.st = P.st ∧ rp.unused = P.unused ∧ rp.phases = P.phases ∧ rp.wh = P.wh
  cts : rp.cts.map (fun x => (x.1, x.2.1, b.1.val x.2.2)) = P.cts ∧ ∀ x ∈ rp.cts, x.2.2 < b.1.vals.length
  sv : At b rp.sv P.sv
  sk : 3 ≤ P.round → At b rp.sk P.sk
  rk : rp.rk.map (fun x => (x.1, b.1.val x.2)) = P.rk ∧ ∀ x ∈ rp.rk, x.2 < b.1.vals.length
  seeds : rp.seeds.map b.1.val = P.seeds ∧ ∀ x ∈ rp.seeds, x < b.1.vals.length
  pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → P.rid.isSome ∨ j ∉ keyPlaces (U.par P.hd) P.i → At b (rp.pk j) (P.pk j)
  dk : ∃ e, b.2.keys P.p = some (e, P.dk)
  psk : rp.psk.map b.1.val = P.psk ∧ ∀ x ∈ rp.psk, x < b.1.vals.length
structure DiskBox (U : Setup) (b : BK) (p : Party) (d : RDisk) (x : File) : Prop where
  same : d.name = x.name ∧ d.key = x.key ∧ d.share = x.share
  pk : ∀ j : Fin 128, j.val < (U.com p.1).N → j ≠ p.2 → At b (d.pk (oldId j)) (x.pk (oldId j))
/-- The model reads no approvals. -/
def Approved (_ : RWorld K) (_ : SP) : Prop := True
/-- The nonces at the start of the reply to round 1. -/
def noncesIn (U : Setup) (hd : E2E.Head) (inp : Bytes) : List Y := tab (U.par hd).places.length fun k => yAt inp (64 * k)
/-- The store holds the call that gave rid on the reply inp. -/
def RidAt (U : Setup) (b : BK) (P : SP) (rid : Y) (inp : Bytes) : Prop :=
  64 * (U.par P.hd).places.length ≤ inp.length ∧ (noncesIn U P.hd inp)[(U.par P.hd).places.idxOf P.i]? = some P.nonce ∧
    ∃ x, look b.1.ro (.pub (.rid P.hd P.name (noncesIn U P.hd inp))) = some x ∧ x.y = rid
/-- The store holds the calls that gave the nonce of P on the coins. -/
def NonceAt (Ω : Pt → Big) (b : BK) (P : SP) (coins : Bytes) : Prop :=
  ∃ x z, look b.1.ro (.key (bytesOf (Ω (.hedge P.p)).y) (.draw P.hd.byte (decide (P.hd.kind = .reshare ∧ P.p.1 = P.hd.newDesc))
      (num (coins.drop 64)) (yAt coins 0))) = some x ∧
    look b.1.ro (.key (x.take 64) (.nonce (keysOf (Ω (.key P.p))).1 (num (coins.drop 64)))) = some z ∧ P.nonce = z.y

/-- Caps of the model, for n commands, k set-ups, r starts of key runs and g key generations. -/
structure Lim where
  (n k r g : Nat)
def Lim.cap (L : Lim) : Caps := ⟨L.n, L.g, 8 * L.n⟩
variable (cd : Codec) (L : Lim) (U : Setup) (E : Env)
/-- Commands of the model, run from the world t and the store b. -/
def playR {α : Type} (T : RC α) (t : RWorld K) (b : BK) : PP ((α × RWorld K) × BK) :=
  (T.via (rctrl U L.cap E L.n false) t).via (boxP cd L.k L.r) b

/-- The model follows a call on P, which is process h, with the result r. -/
structure Moves (Ω : Pt → Big) (t : RWorld K) (b : BK) (h : Nat) (P : SP) (e : Entry) (inp msg : Bytes) (r : Res) (t' : RWorld K) (b' : BK) :
    Prop where
  ext : Ext b b' ∧ b'.2 = b.2 ∧ b'.1.cnt = b.1.cnt
  good : Good Ω b'
  procs : ∃ rp, t'.procs = t.procs.set h rp ∧ Box U b' rp r.2.1
  rest : t'.eks = t.eks ∧ t.appr ⊆ t'.appr ∧ Approved t' r.2.1
  disk : match r.2.2 with
    | none => t'.disk = t.disk
    | some x => ∃ d, t'.disk = E2E.upd t.disk P.p (d :: t.disk P.p) ∧ DiskBox U b' P.p d x
  log : ∀ v, (∀ p a, v ≠ .approved p a) → (v ∈ t'.log ↔ v ∈ logOf (opsOf Ω E) P e inp msg r ∨ v ∈ t.log)
  counts : t'.rids.length ≤ t.rids.length + 1 ∧ t'.blocks ≤ t.blocks + 8 ∧
    t'.kgs.length ≤ t.kgs.length + if P.hd.kind = .keygen ∧ P.cs = none ∧ r.2.1.cs.isSome then 1 else 0
  rid : ∀ rid, P.rid = none → r.2.1.rid = some rid → RidAt U b' P rid inp

/-- P is the process that the start of Q made. -/
structure Started (W : Num → Com) (Ω : Pt → Big) (b : BK) {σ : Type} (Q : Proc σ) (P : SP) : Prop where
  task : ∃ (file : Option File) (h : Nat),
    taskOf Q.task.e Q.who.2 Q.who.1 Q.task.other (W Q.who.1) (W Q.task.other) file Q.task.inp h = some (P.hd, P.name) ∧
    (Q.task.e = .keygen → h = num (bytesOf (Ω (.h (255 :: Q.task.msg.drop 1569))).y)) ∧ ∀ x, file = some x → bytesOf x.name = Q.task.inp.take 64 ∧ x.key.t.length = 2048 ∧ (Q.task.msg.drop 1632).take 2592 = x.key.pk
  who : P.p = party Q.who ∧ P.i = if Q.task.e = .join then newId P.p.2 else oldId P.p.2
  bytes : IsBytes Q.task.inp ∧ Octs 72 Q.task.coins
  fresh : P.rid = none ∧ P.rc = [] ∧ P.th = (fun _ => 0) ∧ P.dead = false ∧ P.key = none ∧ P.st = [] ∧ P.wh = []
  inv : SInv U P
  nonce : NonceAt Ω b P Q.task.coins
/-- Process Q of the game, which started as P₀ and has the number and face x in the model. -/
structure Linked (W : Num → Com) (Ω : Pt → Big) (Rep : Option SP → Lang.Store → Prop) (w : World Lang.Store) (keys : List Key) (t : RWorld K)
    (b : BK) (Q : Proc Lang.Store) (P₀ : SP) (x : Nat × Face) : Prop where
  started : Started U W Ω b Q P₀
  rep : Rep (some (after U (opsOf Ω E) P₀ Q.calls)) Q.store
  inv : SInv U (after U (opsOf Ω E) P₀ Q.calls)
  box : ∃ rp, t.procs[x.1]? = some rp ∧ Box U b rp (after U (opsOf Ω E) P₀ Q.calls)
  appr : Approved t (after U (opsOf Ω E) P₀ Q.calls)
  face : let P := after U (opsOf Ω E) P₀ Q.calls; x.2 = face P ∨ Stuck P ∧ (x.2.up = false → P.dead = true)
  rid : ∀ rid, (after U (opsOf Ω E) P₀ Q.calls).rid = some rid → ∃ c, Q.calls.find? (·.e = .first) = some c ∧ IsBytes c.inp ∧ RidAt U b P₀ rid c.inp
  first : (after U (opsOf Ω E) P₀ Q.calls).rid = none → ¬ Stuck (after U (opsOf Ω E) P₀ Q.calls) → Q.calls.find? (·.e = .first) = none
  wrote : ∀ k, (after U (opsOf Ω E) P₀ Q.calls).key = some k → .wrote P₀.hd P₀.p k ∈ t.log
  born : ∀ pk, Q.task.e = .keygen → Q.store.1.take 2593 = 5 :: pk → ∃ k ∈ keys, k.pk = pk
  begun : ∀ hd rid i th I ms M, ms.length = 32 → .begun hd rid i th I (ms ++ M) ∈ logged U (opsOf Ω E) P₀ Q.calls →
    (Q.who, asked ms, (Q.task.msg.drop 1632).take 2592, M) ∈ w.begun
  said : Q.said <+: Q.calls ∧ logged U (opsOf Ω E) P₀ Q.calls ⊆ logged U (opsOf Ω E) P₀ Q.said
  loud : Loud U (opsOf Ω E) P₀ Q.calls
def blankP (Q : Proc Lang.Store) : Proc (Bytes × Nat) := ⟨Q.who, Q.task, [], [], Q.store.1, Q.store.2.length⟩
def blankF (x : Id × Bytes × Bytes) : Id × Bytes × Bytes := (x.1, x.2.1, .replicate x.2.2.length 0)
/-- The processes that are key generations past their commit point. -/
def past (Ω : Pt → Big) (w : World Lang.Store) (gs : List (Option SP)) : Nat :=
  (w.procs.zip gs).countP fun x => x.2.any fun P => decide (P.hd.kind = .keygen ∧ (after U (opsOf Ω E) P x.1.calls).cs.isSome)

/-- gs: the processes at their start; fs: the stored shares; u: what has been used of the budgets. -/
structure Rel (W : Num → Com) (Ω : Pt → Big) (Rep : Option SP → Lang.Store → Prop) (w : World Lang.Store) (s : Shadow) (t : RWorld K) (b : BK)
    (gs : List (Option SP)) (fs : List (Id × File)) (u : Lim) : Prop where
  shadow : s.w.ek = w.ek ∧ (∀ p, s.w.secret p = .replicate (w.secret p).length 0) ∧ s.w.files = w.files.map blankF ∧
    s.w.procs = w.procs.map blankP
  flag : w.flag = false
  good : Good Ω b
  made : ∀ p e, Honest W p → w.ek p = some e → b.2.keys (party p) = some (keysOf (Ω (.key (party p)))) ∧
    e = (keysOf (Ω (.key (party p)))).1 ∧ w.secret p = secretOf (keysOf (Ω (.key (party p)))).2 (bytesOf (Ω (.hedge (party p))).y)
  claimed : ∀ p, ¬ Honest W p → (∀ e, w.ek p = some e → Octs 1568 e) ∧
    (p.2 < (W p.1).N → t.eks (party p) = (w.ek p).filter Kem.checkKey)
  files : w.files = fs.map (fun x => (x.1, filePub W (party x.1) x.2, fileSec W (party x.1) x.2)) ∧
    ∀ x ∈ fs, Honest W x.1 ∧ FileOk W (party x.1) x.2
  disk : ∀ p, Honest W p → (t.disk (party p)).length = (fs.filter (·.1 = p)).length ∧
    ∀ y ∈ (t.disk (party p)).zip (fs.filter (·.1 = p)), DiskBox U b (party p) y.1 y.2.2
  size : gs.length = w.procs.length ∧ s.ix.length = w.procs.length ∧ t.procs.length = s.cnt
  procs : ∀ h Q, w.procs[h]? = some Q → Honest W Q.who ∧ match gs.getD h none with
    | none => s.ix.getD h none = none ∧ Rep none Q.store ∧ Q.store.1.head? ≠ some 5
    | some P => ∃ x, s.ix.getD h none = some x ∧ Linked U E W Ω Rep w s.keys t b Q P x
  inj : ∀ h h' x x', s.ix.getD h none = some x → s.ix.getD h' none = some x' → x.1 = x'.1 → h = h'
  keys : ∀ k ∈ s.keys, RBorn t k
  log : ∀ v ∈ t.log, (∀ p a, v ≠ .approved p a) → (∀ hd p k, v ≠ .wrote hd p k) →
    ∃ h Q P, w.procs[h]? = some Q ∧ gs.getD h none = some P ∧ v ∈ logged U (opsOf Ω E) P Q.calls
  counts : t.procs.length ≤ u.n ∧ t.rids.length ≤ u.n ∧ t.blocks ≤ 8 * u.n ∧ b.2.nk ≤ u.k ∧ (∀ p, b.1.cnt p ≤ u.r) ∧
    t.kgs.length ≤ past U E Ω w gs ∧ w.procs.countP (·.task.e = .keygen) ≤ u.g
end
end Threshold.Moulin
