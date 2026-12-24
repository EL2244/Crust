import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.KeyRunOnBase
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Rust.MoulinMajorityFull.Funs.Batch
open Common _root_.Rust MoulinMajority
open moulin_majority_full.batch moulin_majority_full.field.Fq.Insts moulin_majority_full.link.received moulin_majority_full.params moulin_majority_full.prep
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

def sendAfter (p : Role G S) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) :
    StateT S Prg (Last (Broadcast G × (Party G → Vals))) := do
  match ← p.oneRound b echo lists spread step with
  | .last m => pure (.last m)
  | .done r => do p.after echo lists spread; pure (.done r)

def showBody (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (n : ℕ) (m : Prog) : Message G :=
  { sum := o.padded t i n m.waiting fun j => (m.boarding (m.path 0)).getD j 0 }

def ShowLaw (I : prep.Running Self) (line : Self → Line) (p : Role G S) (At : ℕ → Self → S → Prop) (t : MoulinMajority.Task G)
    (i : Party G) (member : Bool) (wordOf : S → Vals) (DyAt : S → (ℕ → Fq) → Prop) (rOf : S → Broadcast G) : Prop :=
  ∀ n x s (c : program.Program) (m : Prog), At n x s → 5 ≤ n → n ≤ 10 → Prog.Is c m → (member = true → i ∈ t.dealers → m.follows = false) →
    m.landed = m.values.length →
    t.rounds.getD (n - 1) [] = [.sum t.dealers [(false, m.waiting)]] →
    ∀ b : Message G, (member = true → b = showBody t i (p.own s) n m) →
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (prep.reveal I x c)
      ((sendAfter p b ∅ false false .other).run s) (line x)
      fun r z v => At (n + 1) z.1 v.2 ∧ r = .Ok () ∧ ∃ y, v.1 = .done y ∧
        Prog.Is z.2 (m.land (landedSums m.waiting y.1)) ∧ Ext c z.2 ∧ p.own v.2 = p.own s ∧ wordOf v.2 = wordOf s ∧
        (∀ dy, DyAt s dy → DyAt v.2 dy) ∧ rOf v.2 = rOf s
def ThinFields (more : alloc.vec.Vec wire.Field) : Prop := ∀ c ∈ more.val, c.other_entry.val.length ≤ 4

def DealLaw (I : prep.Running Self) (line : Self → Line) (p : Role G S) (At : ℕ → Self → S → Prop) (t : MoulinMajority.Task G)
    (i : Party G) (o2 : PartyState G) (hub : Option CoordinatorPart) (member : Bool) (nuOf : S → Bytes) : Prop :=
  ∀ x s (more : alloc.vec.Vec wire.Field) (data : alloc.vec.Vec (alloc.vec.Vec U8)) sz o1 v3 v4, At 2 x s →
    SizesIs sz t.plan → sz.made.val = 40000 * t.attempts →
    List.Forall₂ (FieldIs t 1 false) more.val [.octets t.partyList, .word 64] → ThinFields more → data.val = [v3, v4] →
    I.link x = ok o1 → batch.key_hashes_of o1 = ok v3 → batch.fresh_of hub 0#usize = ok v4 →
    Meets X.toTables line endKind (prep.deal I x sz more data)
      ((sendAfter p { deal := fun b => t.plan.entry t i o2 b } ∅ false false .other).run s) (line x)
      fun r x' v => At 3 x' v.2 ∧ ∃ pts c ld y pts0, r = .Ok (pts, c, ld) ∧ v.1 = .done y ∧ SizesMade sz pts0 c pts ∧
        (member = true → Key.DealtAt t i (p.own v.2) pts0) ∧
        (member = false → (pts0.plain : alloc.vec.Vec field.Fp).val = [] ∧ (pts0.kept : alloc.vec.Vec field.Fp).val = [] ∧
          (pts0.kept_q : alloc.vec.Vec field.Fq).val = []) ∧
        ∃ nu : Std.Array U8 64#usize, Received.common ld 3#usize = ok (Std.Array.to_slice nu) ∧
          bytes nu.val = nuOf v.2

def rowsOf (a : MoulinMajority.Stream) (t : MoulinMajority.Task G) (g n : ℕ) : Bool :=
  (nth a ((MoulinMajority.audited a t.audits (List.range t.candidates) 0).2 + (2816 * t.audits * g + n) / 8)).val.testBit (n % 8)
omit X in
theorem audits_two {t : MoulinMajority.Task G} (hk : t.slots = 0) : t.audits = t.attempts := if_pos hk
omit X in
theorem cands_two {t : MoulinMajority.Task G} (hk : t.slots = 0) : t.candidates = 2 * t.attempts := by rw [Task.candidates, audits_two hk, two_mul]
omit X in
theorem k_two {t : MoulinMajority.Task G} {S₀ kr} {K : ℕ} (h : t = .batch S₀ kr K) : t.slots = 0 := by rw [h]; rfl
def fOf (t : MoulinMajority.Task G) : Usize := ⟨BitVec.ofNat _ t.f⟩
omit X in
theorem fOf_eq {t : MoulinMajority.Task G} {f : Usize} (h : f.val = t.f) : f = fOf t := by
  refine UScalar.eq_of_val_eq ?_
  show f.val = (BitVec.ofNat _ t.f).toNat
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt f.hBounds]
omit X in
theorem fOf_val {t : MoulinMajority.Task G} {c : quorum.Quorum} (h : QuorumIs c t) : (fOf t).val = t.f := fOf_eq h.f ▸ h.f

def Beside3Law (I : prep.Running Self) (line : Self → Line) (p : Role G S) (At : ℕ → Self → S → Prop) (t : MoulinMajority.Task G)
    (i : Party G) (member : Bool) (cls : Params) (hub : Option CoordinatorPart) (ridOf nuOf : S → Bytes)
    (DyAt : S → (ℕ → Fq) → Prop) (dyLen : ℕ) (rOf : S → Broadcast G) : Prop :=
  ∀ x s (c3 : program.Program) (m : Prog) (more : alloc.vec.Vec wire.Field) (data : alloc.vec.Vec (alloc.vec.Vec U8))
    a2 a3 pts (count : Usize) o1 v6 v7 sz pts0 c0, At 3 x s → SizesIs sz t.plan → SizesMade sz pts0 c0 pts →
    (member = true → Key.DealtAt t i (p.own s) pts0) → Prog.Is c3 m → (member = true → i ∈ t.dealers → m.follows = false) →
    m.landed = m.values.length → m.waiting = t.plan.signs →
    List.Forall₂ (FieldIs t 2 true) more.val
      [.echo "dealt" t.partyList t.partyList, .toCoordinator (t.rounders.sort (· ≤ ·)) [(true, 5632 * t.attempts)], .word 64] →
    ThinFields more → data.val = [alloc.vec.Vec.new U8, v6, v7] → I.rid x = ok a2 → bytes a3.val = nuOf s →
    count.val = 5632 * t.attempts → I.link x = ok o1 →
    batch.field_of o1 { params := cls, f := fOf t, rid := a2, first_salt := a3 } pts count = ok v6 → batch.fresh_of hub 1#usize = ok v7 →
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (reveal_beside I x c3 more data)
      ((sendAfter p { sum := (showBody t i (p.own s) 3 m).sum, toCoordinator := t.plan.roundingMessage t i (p.own s) } t.parties false false
        .other).run s)
      (line x)
      fun r z v => At 4 z.1 v.2 ∧ ∃ ld3 y, r = .Ok ld3 ∧ v.1 = .done y ∧
        Prog.Is z.2 (m.land (landedSums m.waiting y.1)) ∧ Ext c3 z.2 ∧ p.own v.2 = p.own s ∧ nuOf v.2 = nuOf s ∧
        ridOf v.2 = ridOf s ∧
        y.1 = rOf v.2 ∧ (∀ n, t.plan.signs ≤ n → (y.1.sum n).1 = 0) ∧
        (∃ dr : Slice U8, Received.common ld3 3#usize = ok dr ∧
          Audit.Served (X.gOf "audit" [ridOf v.2, bytes dr.val]) t.audits t.candidates 0 ∧
          y.1.audited = (MoulinMajority.audited (X.gOf "audit" [ridOf v.2, bytes dr.val]) t.audits (List.range t.candidates) 0).1 ∧
          y.1.rows = rowsOf (X.gOf "audit" [ridOf v.2, bytes dr.val]) t) ∧
        (∃ hd dyv, Received.impl.held ld3 2#usize = ok hd ∧ DyAt v.2 dyv ∧
          batch.early_loop0 { start := 0#usize, «end» := Slice.len hd } hd (alloc.vec.Vec.new field.Fq)
            ⦃ dy => Audit.Tab Audit.IsQ dy.val dyLen dyv ⦄)

def body4 (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (r3 : Broadcast G) (m : Prog) : Message G :=
  { (if t.attempts = 0 then {} else t.plan.audit t i o r3) with sum := (showBody t i o 4 m).sum }

def imagesCode (key : Option fips.PublicKey) (dy : alloc.vec.Vec field.Fq) (drawn : audit.Drawn) :
    Result (alloc.vec.Vec field.Fq) :=
  match key with
  | none => ok (alloc.vec.Vec.new field.Fq)
  | some key2 => batch.images_of key2 (alloc.vec.Vec.deref dy) (alloc.vec.Vec.deref drawn.live)

def Beside4Law (I : prep.Running Self) (line : Self → Line) (p : Role G S) (At : ℕ → Self → S → Prop)
    (Mid : Received → Self → S → Prop) (t : MoulinMajority.Task G) (i : Party G) (member : Bool) (cls : Params)
    (key : Option fips.PublicKey) (ridOf nuOf : S → Bytes) (DyAt : S → (ℕ → Fq) → Prop) (dyLen : ℕ)
    (rOf : S → Broadcast G) (wordOf : S → Vals) : Prop :=
  ∀ x s (r3 : Broadcast G) (c7 : program.Program) (m : Prog) (more : alloc.vec.Vec wire.Field)
    (data : alloc.vec.Vec (alloc.vec.Vec U8)) drawn (dy : alloc.vec.Vec field.Fq) dyv pts o2 d7 images v9 sz pts0 c0 (b : Message G),
    At 4 x s → SizesIs sz t.plan → SizesMade sz pts0 c0 pts → (member = true → Key.DealtAt t i (p.own s) pts0) →
    (member = true → b = body4 t i (p.own s) r3 m) →
    r3 = rOf s → Audit.DrawnIs drawn t r3.audited r3.rows → DyAt s dyv →
    Audit.Tab Audit.IsQ dy.val dyLen dyv →
    Prog.Is c7 m → (member = true → i ∈ t.dealers → m.follows = false) → m.landed = m.values.length → m.waiting = 3136 * t.attempts →
    List.Forall₂ (FieldIs t 3 false) more.val
      [.octets (t.rounders.sort (· ≤ ·)), .toCoordinator t.partyList [(false, 40), (true, 40)], .image (1536 * t.attempts)] →
    ThinFields more → I.link x = ok o2 → batch.entries_of o2 drawn cls pts = ok d7 → d7.val.length = 2 →
    imagesCode key dy drawn = ok images → wire.write_values Moulin_majority_fullFieldScalar (alloc.vec.Vec.deref images) = ok v9 →
    data.val = d7.val ++ [v9] →
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (reveal_beside I x c7 more data)
      ((p.oneRound b ∅ false false .other).run s) (line x)
      fun r z v => ∃ ld4 y, r = .Ok ld4 ∧ v.1 = .done y ∧ Mid ld4 z.1 v.2 ∧
        Prog.Is z.2 (m.land (landedSums m.waiting y.1)) ∧ Ext c7 z.2 ∧ p.own v.2 = p.own s ∧ wordOf v.2 = y.1.word ∧
        ridOf v.2 = ridOf s ∧ nuOf v.2 = nuOf s ∧ DyAt v.2 dyv ∧ rOf v.2 = rOf s ∧
        Received.values Moulin_majority_fullFieldScalar ld4 3#usize
          ⦃ w => Audit.Tab Audit.IsQ w.val (1536 * t.attempts) (fun j => (y.1.word j).2) ⦄

def Audit4Law (I : batch.Preparing Self) (line : Self → Line) (p : Role G S) (At : ℕ → Self → S → Prop)
    (Mid : Received → Self → S → Prop) (t : MoulinMajority.Task G) (cls : Params) (hub : Option CoordinatorPart)
    (nuOf : S → Bytes) (DyAt : S → (ℕ → Fq) → Prop) (dyLen : ℕ) (rOf : S → Broadcast G) (wordOf : S → Vals) : Prop :=
  ∀ x s a2 a3 drawn (dy : Slice field.Fq) dyv ld4, Mid ld4 x s → I.openOpenerInst.prepRunningInst.rid x = ok a2 →
    bytes a3.val = nuOf s → Audit.DrawnIs drawn t (rOf s).audited (rOf s).rows → DyAt s dyv →
    Audit.Tab Audit.IsQ dy.val dyLen dyv → ClassReads cls (G.params t.committee) →
    Meets X.toTables line endKind (batch.audited I x hub drawn { params := cls, f := fOf t, rid := a2, first_salt := a3 } dy ld4)
      ((p.after ∅ false false).run s) (line x)
      fun r x' v => At 5 x' v.2 ∧ r = .Ok () ∧ p.own v.2 = p.own s ∧ wordOf v.2 = wordOf s ∧ DyAt v.2 dyv ∧
        rOf v.2 = rOf s

structure EarlyLaws (I : batch.Preparing Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (At : ℕ → Self → S → Prop) (Mid : Received → Self → S → Prop) (t : MoulinMajority.Task G) (i : Party G) (o2 : PartyState G)
    (cls : Params) (hub : Option CoordinatorPart) (key : Option fips.PublicKey) (member : Bool)
    (ridOf nuOf : S → Bytes) (DyAt : S → (ℕ → Fq) → Prop) (rOf : S → Broadcast G) (wordOf : S → Vals) : Prop where
  rel : ∀ n x s, At n x s → Rel x s
  relMid : ∀ ld x s, Mid ld x s → Rel x s
  own : ∀ x s, At 2 x s → p.own s = o2
  ownPlain : member = false → ∀ x s n, At 3 x s → (t.plan.points t i (p.own s) false n).1 = 0
  hashes : ∀ x s, At 2 x s → ∃ o1 v3, I.openOpenerInst.prepRunningInst.link x = ok o1 ∧ batch.key_hashes_of o1 = ok v3
  fieldOf : ∀ x s a2 a3 sz pts0 c pts (count : Usize), At 3 x s → SizesIs sz t.plan → SizesMade sz pts0 c pts →
    (member = true → Key.DealtAt t i (p.own s) pts0) → I.openOpenerInst.prepRunningInst.rid x = ok a2 →
    bytes a3.val = nuOf s → count.val = 5632 * t.attempts →
    ∃ o1 v6, I.openOpenerInst.prepRunningInst.link x = ok o1 ∧
      batch.field_of o1 { params := cls, f := fOf t, rid := a2, first_salt := a3 } pts count = ok v6
  entriesOf : ∀ x s drawn sz pts0 c pts, At 4 x s → Audit.DrawnIs drawn t (rOf s).audited (rOf s).rows →
    SizesIs sz t.plan → SizesMade sz pts0 c pts → (member = true → Key.DealtAt t i (p.own s) pts0) →
    ∃ o2 d7, I.openOpenerInst.prepRunningInst.link x = ok o2 ∧ batch.entries_of o2 drawn cls pts = ok d7 ∧
      d7.val.length = 2
  deal : DealLaw I.openOpenerInst.prepRunningInst line p At t i o2 hub member nuOf
  beside3 : Beside3Law I.openOpenerInst.prepRunningInst line p At t i member cls hub ridOf nuOf DyAt
    (if member then 0 else 5632 * t.attempts) rOf
  beside4 : Beside4Law I.openOpenerInst.prepRunningInst line p At Mid t i member cls key ridOf nuOf DyAt
    (if member then 0 else 5632 * t.attempts) rOf wordOf
  audit4 : Audit4Law I line p At Mid t cls hub nuOf DyAt (if member then 0 else 5632 * t.attempts) rOf wordOf
  quorum3 : ∀ x s, At 3 x s → ∃ cr, I.openOpenerInst.prepRunningInst.quorum x = ok cr ∧ QuorumIs cr.val t
  shows : ShowLaw I.openOpenerInst.prepRunningInst line p At t i member wordOf DyAt rOf
end Refine.MoulinMajorityFull.Batch
