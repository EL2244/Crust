import LedgerRules.WireForms
/-! The lane port: one call a block. The step-wise Lane serves as a proof aid, at lane_ (it asks nothing),
    so all that is proved of applyL, checkBytes, checkBlock for any Lane holds of the node below. -/
namespace LedgerRules.ChainCircuits
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)
structure LHead (W : Type) where
  (txid dig : W)
  id : Nat
  vbal : Int
  fee : Nat
  deriving DecidableEq
def Blk.heads (b : Blk W) : List (LHead W) := b.flatten.map fun y => ⟨y.1.m o P, y.1.lane, y.1.coin, toInt y.1.vbal, y.1.fee.toNat⟩
/-- block: state, height, the block's lane bytes, heads of all bodies in block order, mints (id, k, v) in tree order -/
structure LaneB (W : Type) where
  (S Un : Type)
  init : S
  block : S → Nat → Bytes → List (LHead W) → List (Nat × W × U) → Except Ck S
  mark : S → Un           -- taken before a block
  undo : S → Un → S
  word : Bytes → W        -- third word of the header: binds the lane bytes
def lane_ : Lane W := ⟨Unit, (), fun _ _ _ _ _ _ => pure (), fun _ _ _ => pure ()⟩
def applyN (Lb : LaneB W) (s : St W (Hs.S W) × Lb.S) (lb : Bytes) (b : Blk W) (ms : List (Nat × W × U)) : Except Ck (St W (Hs.S W) × Lb.S) := do
  pure ((← applyL o P Hs lane_ (s.1, ()) b ms).1, ← Lb.block s.2 s.1.n lb (b.heads o P) ms)
theorem applyN_ok {Lb : LaneB W} {s lb b ms s'} : applyN o P Hs Lb s lb b ms = .ok s' ↔
    applyL o P Hs lane_ (s.1, ()) b ms = .ok (s'.1, ()) ∧ Lb.block s.2 s.1.n lb (b.heads o P) ms = .ok s'.2 := by
  unfold applyN; cases applyL o P Hs lane_ (s.1, ()) b ms <;> cases Lb.block s.2 s.1.n lb (b.heads o P) ms <;>
    simp [bind, Except.bind, pure, Except.pure, Prod.ext_iff]
  exact fun _ _ => rfl

/-! Duties, on the chain. An instance names its reading and proves: Run gives Paid, or a collision, or a forgery. val: value of an
    input id (its own ledger theorem: an unspent output); iss: issuance by height. -/
structure Reads (W : Type) where
  Sec : Type
  dig : Sec → W                          -- binds the section
  ids : Sec → List Nat
  (vin out : Sec → Nat)                  -- value in; value paid on the lane
  mints : W → Int → Sec → List (Nat × W × U)   -- given (txid, vbal), or (dig, 0) where there is no bundle
  read : Bytes → List (Option Sec) × List Sec     -- one entry a head; sections with no bundle
abbrev LBlk (W : Type) := Bytes × List (LHead W) × List (Nat × W × U)
inductive LaneB.Run (Lb : LaneB W) : List (LBlk W) → Lb.S → Prop     -- newest first
  | nil : Run Lb [] Lb.init
  | cons {ch s y s'} : Run Lb ch s → Lb.block s ch.length y.1 y.2.1 y.2.2 = .ok s' → Run Lb (y :: ch) s'
/-- Duty to joiners (word stays state-free): the lane bytes end with a digest of the lane's new state (counter, unspent and used ids). -/
def LaneB.sealed (Lb : LaneB W) (cut : Bytes → Bytes × W) (dg : Lb.S → W) : LaneB W :=
  { Lb with block := fun s n lb hs ms => (Lb.block s n (cut lb).1 hs ms).bind fun s' => (need P (.slot 4) ((cut lb).2 == dg s')).map fun _ => s' }
theorem sealed_run (on : P.off (.slot 4) = false) {Lb : LaneB W} {cut dg ch s} (h : (Lb.sealed P cut dg).Run ch s) :
    Lb.Run (ch.map fun y => ((cut y.1).1, y.2)) s ∧ ∀ y ∈ ch.head?, (cut y.1).2 = dg s := by
  induction h with
  | nil => exact ⟨.nil, nofun⟩
  | @cons ch s y s' _ a ih =>
    simp only [LaneB.sealed, need, on, Bool.false_or, Except.bind] at a
    split at a; · cases a
    split at a <;> cases a
    exact ⟨.cons ih.1 (by simpa using ‹_›), fun _ e => by cases e; exact beq_iff_eq.1 ‹_›⟩
variable (R : Reads W)
/-- sections with the message signed and the value that the pool adds -/
def Reads.secs (y : LBlk W) : List (R.Sec × W × Int) :=
  ((y.2.1.zip (R.read y.1).1).filterMap fun z => z.2.map (·, z.1.txid, z.1.vbal)) ++ (R.read y.1).2.map fun x => (x, R.dig x, 0)
def Reads.ins (y : LBlk W) : List Nat := (R.secs y).flatMap (R.ids ·.1)
def Reads.owed (y : LBlk W) : List (Nat × W × U) := (R.secs y).flatMap fun x => R.mints x.2.1 x.2.2 x.1
def worth (ms : List (Nat × W × U)) : Int := (ms.map fun m => (m.2.2.toNat : Int)).sum
def LBlk.leaves (y : LBlk W) : Int := (y.2.1.map fun h => h.vbal + (h.fee : Int)).sum
def Reads.tie (y : LBlk W) : Bool := (R.read y.1).1.length == y.2.1.length && !(R.ins y).contains 0 && (y.2.1.zip (R.read y.1).1).all fun
  | (h, some x) => h.dig == R.dig x && h.id == (R.ids x).headD 0 | (h, none) => h.dig == zero o && h.id == 0 && h.vbal == 0
def Reads.fund (y : LBlk W) : Bool := (R.secs y).all fun x => R.out x.1 + worth (R.mints x.2.1 x.2.2 x.1) ≤ R.vin x.1 + x.2.2
/-- vin is the value of the ids, but in the last section (the coinbase, if it has none); the block pays out no more than came in -/
def Reads.src (val : Nat → Nat) (iss : Nat) (y : LBlk W) : Bool :=
  ((R.secs y).zipIdx.all fun (x, i) => R.vin x.1 == ((R.ids x.1).map val).sum ||
    (R.ids x.1).isEmpty && i + 1 == (R.secs y).length && !(R.read y.1).2.isEmpty) &&
  ((R.secs y).map (R.out ·.1)).sum + worth y.2.2 ≤ ((R.ins y).map val).sum + y.leaves + iss
/-- The press that holds the change or signs the lane reads the section: it refuses (none), or adds the surplus to the cap shown. -/
def Reads.surplus (h : Hd W) : Option R.Sec → Option Int
  | none => if h.lane == zero o && h.coin == 0 && h.vbal == 0 then some 0 else none
  | some x => if h.lane == R.dig x && h.coin == (R.ids x).headD 0 && !(R.ids x).contains 0 then
      some (R.vin x + toInt h.vbal - R.out x - worth (R.mints (h.m o P) (toInt h.vbal) x)) else none
def pooled (ch : List (LBlk W)) : Int := (ch.map fun y => worth y.2.2 - y.leaves).sum
structure Paid (Sg : Nat → W → Prop) (val iss : Nat → Nat) (ch : List (LBlk W)) : Prop where
  tie : ∀ y ∈ ch, R.tie o y
  fund : ∀ y ∈ ch, R.fund y
  sig : ∀ y ∈ ch, ∀ x ∈ R.secs y, ∀ i ∈ R.ids x.1, Sg i x.2.1
  owed : ∀ y ∈ ch, y.2.2 = R.owed y
  once : (ch.flatMap R.ins).Nodup ∧ (ch.flatMap (·.2.2.map (·.1))).Nodup
  pool : ∀ y r, y :: r <:+ ch → y.leaves ≤ pooled r ∧ R.src val (iss r.length) y
/-- Two more duties, which the toy does not carry. Held: val is true (made: ids and values that a section records).
    Due: the last section pays what the rules ask after the chain r. -/
def Reads.Held (made : R.Sec × W × Int → List (Nat × Nat)) (val : Nat → Nat) (ch : List (LBlk W)) : Prop :=
  let all (l : List (LBlk W)) := l.flatMap (fun y => (R.secs y).flatMap made)
  ((all ch).map (·.1)).Nodup ∧ ∀ y r, y :: r <:+ ch → (∀ i ∈ R.ins y, (i, val i) ∈ all (y :: r)) ∧
    ∀ x ∈ R.secs y, ((made x).map (·.2)).sum = R.out x.1
def Reads.Due (due : List (LBlk W) → R.Sec → Prop) (ch : List (LBlk W)) : Prop := ∀ y r, y :: r <:+ ch → ∃ x ∈ (R.read y.1).2.getLast?, due r x
/-- toy: the duties as checks; sg, val are ideal. Slots 2 tie, 3 owed, 6 sig, 7 src. -/
def lane1 (sg : Nat → W → Bool) (val iss : Nat → Nat) (word : Bytes → W) : LaneB W where
  word
  S := List Nat × List Nat × Int
  Un := Nat × Nat × Int
  init := ([], [], 0)
  block s n lb hs ms := let y : LBlk W := (lb, hs, ms); let a := R.ins y ++ s.1; let b := ms.map (·.1) ++ s.2.1; do
    need P (.slot 2) (R.tie o y); need P .lnFund (R.fund y)
    need P (.slot 6) ((R.secs y).all fun x => (R.ids x.1).all (sg · x.2.1)); need P (.slot 3) (ms == R.owed y)
    need P .lnOnce (a.Nodup && b.Nodup); need P .lnPool (y.leaves ≤ s.2.2); need P (.slot 7) (R.src val (iss n) y)
    pure (a, b, worth ms - y.leaves + s.2.2)
  mark s := (s.1.length, s.2.1.length, s.2.2)
  undo s r := (lastN r.1 s.1, lastN r.2.1 s.2.1, r.2.2)
theorem lane1_paid (on : ∀ c, P.off c = false) {sg val iss hw ch s} (h : (lane1 o P R sg val iss hw).Run ch s) :
    Paid o R (sg · · = true) val iss ch ∧ s = (ch.flatMap R.ins, ch.flatMap (·.2.2.map (·.1)), pooled ch) := by
  induction h with
  | nil => exact ⟨⟨nofun, nofun, nofun, nofun, ⟨.nil, .nil⟩, by simp⟩, rfl⟩
  | @cons ch s y s' _ a ih =>
    obtain ⟨p, rfl⟩ := ih
    simp only [lane1, need, on, Bool.false_or, bind, Except.bind, pure, Except.pure] at a
    repeat (split at a; · cases a)
    rename_i a1 _ _ a2 _ _ a3 _ _ a4 _ _ a5 _ _ a6 _ _ a7
    have k : ∀ {b : Bool} {c : Ck} {u}, (if b = true then Except.ok () else Except.error c) = Except.ok u → b = true := by
      intro b c u g; cases b; cases g; rfl
    cases a
    refine ⟨⟨List.forall_mem_cons.2 ⟨k a1, p.tie⟩, List.forall_mem_cons.2 ⟨k a2, p.fund⟩, List.forall_mem_cons.2 ⟨by simpa using k a3, p.sig⟩,
      List.forall_mem_cons.2 ⟨by simpa using k a4, p.owed⟩, by simpa only [Bool.and_eq_true, decide_eq_true_eq, List.flatMap_cons] using k a5, fun z r e => ?_⟩, rfl⟩
    rcases List.suffix_cons_iff.1 e with e | e
    · cases e; exact ⟨by simpa using k a6, k a7⟩
    · exact p.pool z r e
end
abbrev DomainTagNumber.lw := 54
abbrev DomainTagNumber.ln := 55
abbrev DomainTagNumber.lb := 56
variable (P : Par) (o : Ops W4) (Hs : Hist) (L : Lim) (Lb : LaneB W4)
/-- the toy's header word -/
def laneW (lb : Bytes) : W4 := if lb = [] then .z else o.H DomainTagNumber.lb (toWords lb)
/-- id of a form in the pool: also binds the lane's witness (mined: under the header's word) -/
def wtxidL (b : Body W4) (sd : W4) (lw : Bytes) : W4 := wtxid o P b (if lw = [] then sd else o.H DomainTagNumber.lw (sd :: toWords lw))
/-- blkRoot from bytes alone -/
def rootOf (x : Bytes) : Option W4 := ((blkC P).parse x).map fun y =>
  (header P o (⟨0, [], [], [], (), []⟩ : St W4 Unit) (y.1.map fun w => ((w.txs.zip w.off).map fun z => (z.1, z.2, .z), w.ev)) y.2).2
/-- Header words (anc, blkRoot), Lb.word. r: the pool's check at lane_ (checkBlock, or a back end's form of it).
    Verdict none: these bytes are not this block; it is tested first, with no state, and never cached against the header. -/
def withLane (l : Lb.S) (n : Nat) (hd : (W4 × W4) × W4) (lb x : Bytes) (r : Unit → Except Rej ((X × Unit) × Blk W4 × List Mint)) :
    Except (Option Rej) ((X × Lb.S) × Blk W4 × List Mint) :=
  if rootOf P o x = some hd.1.2 ∧ Lb.word lb = hd.2 then (match r () with
    | .error e => .error e
    | .ok r => match Lb.block l n lb (r.2.1.heads o P) r.2.2 with | .ok l => .ok ((r.1.1, l), r.2) | .error c => .error (Rej.rule c))
  else .error none
theorem withLane_ok {l n hd lb x} {r : Unit → Except Rej ((X × Unit) × Blk W4 × List Mint)} {y} : withLane P o Lb l n hd lb x r = .ok y ↔
    r () = .ok ((y.1.1, ()), y.2) ∧ (rootOf P o x = some hd.1.2 ∧ Lb.word lb = hd.2) ∧ Lb.block l n lb (y.2.1.heads o P) y.2.2 = .ok y.1.2 := by
  unfold withLane; constructor
  · intro g; split at g; rotate_left; · cases g
    split at g; · cases g
    split at g <;> cases g; exact ⟨‹_›, ‹_›, ‹_›⟩
  · rintro ⟨e, a, c⟩; simp [e, a, c]
theorem withLane_no {l n hd lb x e} {r : Unit → Except Rej ((X × Unit) × Blk W4 × List Mint)}
    (h : withLane P o Lb l n hd lb x r = .error (some e)) : rootOf P o x = some hd.1.2 ∧ Lb.word lb = hd.2 := by
  unfold withLane at h; split at h; assumption; cases h
theorem rootOf_print {l ms} (s : St W4 X) (k : (blkC P).ok (l.map fun y => wire y.1 y.2, ms)) :
    rootOf P o (printBlk P l ms) = some (header P o s l ms).2 := by
  have f : ∀ (g : Body W4 → List W4), ((l.map fun y => y.1.map fun z => (z.1, z.2.1, W4.z)).flatten.flatMap fun z => g z.1) =
      (l.map (·.1)).flatten.flatMap fun z => g z.1 := fun g => by
    clear k; induction l <;> simp_all [List.flatMap_map]
  rw [rootOf, printBlk, Codec.parse_enc _ k]; unfold header blkRest stampW
  simp only [Option.map_some, wtxids, wire, Blk.leaves, List.zip_map',
    List.map_map, List.flatMap_map, List.length_map, Function.comp_def, f Body.leaves]
/-- toy sections on bytes: vin, ids, outputs (payee, v), mints (k, v); mint j has id H(message, j) -/
def secC : Codec (U × List Nat × List (W4 × U) × List (W4 × U)) :=
  Codec.u64.prod ((Codec.list 2 (Codec.le 32)).prod ((Codec.list 2 (w4.prod .u64)).prod (Codec.list 2 (w4.prod .u64))))
def lbC := (Codec.list 4 (optC secC)).prod (Codec.list 4 secC)
def readsGap : Reads W4 := ⟨_, fun x => o.H DomainTagNumber.ln (.z :: toWords (secC.enc x)), (·.2.1), (·.1.toNat), fun x => (x.2.2.1.map (·.2.toNat)).sum,
  fun m _ x => x.2.2.2.zipIdx.map fun (y, j) => ((o.H DomainTagNumber.ln [o.num 1, m, o.num j]).toNat, y), fun lb => (lbC.parse lb).getD ([], [(0, [0], [], [])])⟩   -- junk fails tie
/-- admission to the pool is checkBytes on one pack under its own limits (64 actions of wallet proofs) -/
def Lim.pool : Lim := { ev := 3200000 }
/-- The node: header, lane bytes, pool bytes. The lane caps its own bytes. -/
def checkNode (Check : List W4 → Bytes → Bool) (s : St W4 (Hs.S W4) × Lb.S) (hd : (W4 × W4) × W4) (lb x : Bytes) :=
  withLane P o Lb s.2 s.1.n hd lb x fun _ => checkBlock P o Hs L lane_ Check (s.1, ()) hd.1 x
theorem checkNode_inv {Check s hd lb x y} (h : checkNode P o Hs L Lb Check s hd lb x = .ok y) :
    checkBytes P o Hs L lane_ Check (s.1, ()) x = .ok ((y.1.1, ()), y.2) ∧ Lb.block s.2 s.1.n lb (y.2.1.heads o P) y.2.2 = .ok y.1.2 :=
  have ⟨a, _, c⟩ := (withLane_ok ..).1 h; ⟨((checkBlock_ok ..).1 a).1, c⟩
theorem checkNode_apply {Check s hd lb x s' b ms} (h : checkNode P o Hs L Lb Check s hd lb x = .ok (s', b, ms)) :
    applyN o P Hs Lb s lb b ms = .ok s' := by
  obtain ⟨a, _, c⟩ := (withLane_ok ..).1 h
  obtain ⟨_, _, _, d, _⟩ := checkBytes_sound _ _ _ _ _ ((checkBlock_ok ..).1 a).1
  exact (applyN_ok ..).2 ⟨d, c⟩
end LedgerRules.ChainCircuits
