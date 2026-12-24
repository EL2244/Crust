import Graupel.Moves.Proof.MirrorInv
/-! # Across resharing: the relation between both sides, and one claim for each kind of move -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Setting Memory At Live Content Fixed Seeds Handle Job Grows handle)
variable {E : Evaluator} {L : Line} {kem : Kem}

/-! ## The stores of both sides -/
namespace Vault
variable (v v' : Vault L kem)
/-- An input that goes with x was read under the key k with the name h while it was hidden. -/
def Claims (h : Label L kem.CT) (k : Key) (x : PrfIn kem.CT) : Prop := ∃ x', tagOf x' = tagOf x ∧ .used h k x' true ∈ v.log
def claimed (y : PrfInput) : Prop := ∃ h k, .used h k (.base y) true ∈ v.log
/-- The stores agree but for their logs, and they give the same names. -/
structure Twin : Prop where
  (keys : v'.keys = v.keys) (ring : v'.ring = v.ring) (start : v'.start = v.start) (fallen : v'.fallen = v.fallen) (dest : v'.dest = v.dest)
  (link : v'.link = v.link) (origin : v'.origin = v.origin) (inner : v'.inner = v.inner)
  got : ∀ s c, v'.label s (.got c) = v.label s (.got c)
/-- Both logs hold the same reads under hidden keys. -/
structure Same : Prop extends Twin v v' where
  covers : ∀ h k x, .used h k x true ∈ v.log → v'.Claims h k x
  back : ∀ h k x, .used h k x true ∈ v'.log → .used h k x true ∈ v.log
end Vault
namespace Mirror
namespace Data
variable (D : Data L kem) (v : Vault L kem)
/-- The value in the public table, under a hidden key, for a call of the PRF, and for a read by the machine s. -/
def pub (k : Key) (x : PrfIn kem.CT) : x.Ans := D.side (.inl (.inl (.inl k, x)))
def secret (h : Label L kem.CT) (k : Key) (x : PrfIn kem.CT) : x.Ans := eval D.spot ((tabled call).secret v h k x)
def known (k : Key) (x : PrfIn kem.CT) : x.Ans := (v.shown k x).elim (D.pub k x) (D.secret v · k x)
def read (s : Seat L) (u : Under kem.CT) (k : Key) (x : PrfIn kem.CT) : x.Ans :=
  ((v.label s u).filter v.Hidden).elim (D.known v k x) (D.secret v · k x)
/-- The values that s reads under its stored keys. -/
def keyed (s : Seat L) : Keyed := fun j y => D.read v s (.held j) ((v.ring s).held j) (.base y)
end Data
/-- The ledger holds the read of y by s under its key with j. -/
def Used (led : List (Mark L kem.CT)) (v : Vault L kem) (s : Seat L) (j : Party) (y : PrfInput) : Prop :=
  ∀ h ∈ v.label s (.held j), .event (.used h ((v.ring s).held j) (.base y) (v.Hidden h)) ∈ led
/-- The log of v' holds this read up to its tag, if the key is hidden in v. -/
def Done (v v' : Vault L kem) (s : Seat L) (j : Party) (y : PrfInput) : Prop :=
  ∀ h ∈ (v.label s (.held j)).filter v.Hidden, v'.Claims h ((v.ring s).held j) (.base y)
namespace World
variable (G : World E L kem)
section
variable (Cov : L.Place → Prop) (led : List (Mark L kem.CT)) (l : List (Hashed E L))
/-- A pad or a gate value of the pair i, j of committee c that was not given. -/
def Placed (b : Base L) (c : L.Place) (i j : Party) : PrfInput → Prop
  | .pad i' j' k x => i' = i ∧ j' = j ∧ b.pads (c, (k, x), i, j) = none
  | .gate i' j' d t => i' = i ∧ j' = j ∧ b.values ((i, j), d, t) = none ∧ ∃ W, G.HasView l W ∧ W.view G.P = d ∧ W.t.c = c
  | .coins .. => False
/-- The reads under hidden keys against the state below. Cov marks the committees of the key, and wait the streams that
were read and not yet named in a request. -/
structure Tie (wait : Label L kem.CT → Digest → Number → Number → Prop) (v : Vault L kem) (m : Memory E L) (b : Base L) : Prop where
  coin : ∀ s o k x, ¬ Twofold x → .used (.coin s o) k x true ∈ v.log → v.Outer o ∨ Cov s.1 ∧ ∀ y, x = .base y → ∃ z u c, y = .coins s.2 z u c
  pair : ∀ c o i j k y, .used (.pair c o i j) k (.base y) true ∈ v.log → v.Outer o ∨ Cov c ∧ G.Placed l b c i j y
  point : ∀ h k rid lo hi pad, .used h k (.point rid lo hi pad) true ∈ v.log → v.inner rid = some false ∨ (wait h rid lo hi ∧ v.Hidden h) ∨
    ∃ y ∈ b.r.runs rid, (lo.party, hi.party) ∈ y.shut ∧ h.ends = ((y.q.old, lo.party), (y.q.new, hi.party)) ∧ Cov y.q.old ∧ Cov y.q.new
  pads : ∀ c i j k x, (b.pads (c, (k, x), i, j)).isSome → ∃ h key, .event (.used h key (.base (.pad i j k x)) false) ∈ led ∧ ¬ v.Hidden h
  values : ∀ i j d t, (b.values ((i, j), d, t)).isSome → ∃ h key, .event (.used h key (.base (.gate i j d t)) false) ∈ led ∧ ¬ v.Hidden h
  full : ∀ s ∈ v.fallen, Cov s.1 → s.2 ∈ (m.book s.1).marked
  stock : b.s.moved = 0 ∧ b.s.written = fun _ => none
/-- What holds on the right during a step of signing, where v₀ is the state of the stores on the left before the step and led
the ledger after it. -/
structure Mid (A : Set (Digest × Attempt)) (v₀ v : Vault L kem) (m : Memory E L) (b : Base L) : Prop extends G.Low l A v.claimed m b where
  tie : G.Tie Cov led l (fun _ _ _ _ => False) v m b
  twin : v₀.Twin v
  shown : ∀ k x, v.shown k x = v₀.shown k x
  covers : ∀ h k x, .used h k x true ∈ v₀.log → v.Claims h k x
  backed : ∀ h k x, .used h k x true ∈ v.log → .event (.used h k x true) ∈ led
end

/-! ## The machines -/
/-- The answers to the chores of the machine i. -/
def chore (i : Seat L) (ek : Seat L → kem.EK) (mark : Bool) (x : Chore E L kem.CT) (s : Vault L kem × Memory E L × Base L) :
    x.Ans × Vault L kem × Memory E L × Base L := let r := go G.reply (doing G.F i ek mark x s.1) s.2; (r.1.1, r.1.2, r.2)
/-- A machine with the name of its sharing and its share. -/
structure _root_.Graupel.Reshare.Moves.Mirror.Who (L : Line) where (i : Seat L) (name : Digest) (f : RQ)
variable (w : Who L)
abbrev sec : Secrets := ⟨w.i.2, L.t w.i.1, L.n w.i.1, G.T, w.name, w.f, 0⟩
abbrev _root_.Graupel.Reshare.Moves.Mirror.Who.job (t : Task) : Job L := ⟨t, w.i.1, w.name⟩
/-- The part of the nonce that a party keeps. -/
def kept (s : Seed) (rid : Digest) (S : Finset Party) (a : Attempt) (b : E.Block) : Kept E :=
  ⟨s, b, modq fun k => smudge E .wide q (Sums.nonceShare E G.P.T S b a w.i.2 w.f (k.castAdd _))
    (G.D.rd ⟨w.i.1, w.i.2, s, .wideNoise, ⟨rid, a, 0⟩⟩ k), G.D.opW w.i.1 w.i.2 s rid a⟩
/-- The secrets of a state with none. -/
def fillRun : Run E → Run E
  | .coinCommitted t s tid _ c => .coinCommitted t s tid (G.D.opC w.i.1 w.i.2 s tid) c
  | .opened t rid view μ x kept => .opened t rid view μ x fun a => (kept a).map fun k => G.kept w k.string rid t.signers a k.block
  | .told t rid view live => .told t rid view fun a => (live a).map fun k => (G.kept w k.1.string rid t.signers a k.1.block, k.2)
  | r => r
def fillBatch (rid : Digest) : Batch E → Batch E
  | .committed t kept => .committed t fun a => (kept a).map fun k => (G.kept w k.1.string rid t.signers a k.1.block, k.2)
  | .ready t view x kept => .ready t view x fun a => (kept a).map fun k => G.kept w k.string rid t.signers a k.block
  | .dropped => .dropped
def fill (s : State E) : State E := ⟨G.sec w, fun r => G.fillRun w (s.run r), fun rid => (s.batch rid).map (G.fillBatch w rid)⟩
/-- The points of a run that moves a sharing of the key. -/
def fillStage (inner : Digest → Option Bool) (sum : Digest → Party → Point) : Stage L → Stage L
  | .added o rid p x => .added o rid (if inner rid = some true then sum rid o.me.party else p) x
  | .weighed o rid view p x => .weighed o rid view (if inner rid = some true then sum rid o.me.party else p) x
  | .listed o rid view p x => .listed o rid view (if inner rid = some true then (sum rid o.me.party).1 else p) x
  | x => x
variable {G} in
/-- The machine i with the share below. -/
def Right.who (t : G.Right) (i : Seat L) (p : State E) : Who L := ⟨i, p.secrets.handle, t.b.s.share i⟩
variable {G} in
def Right.core (t : G.Right) (i : Seat L) : Core E L := let c := t.h.core i
  { c with
    held := if t.h.marks.holds i then c.held.map fun p => G.fill (t.who i p) p else c.held
    runs := fun r => fillStage t.h.marks.runs t.b.s.sum (c.runs r) }
/-- The request that names the view W and the message. -/
def request (W : Content E L) (msg : Bytes) : Threshold.Request (types L kem.EK) :=
  ⟨⟨G.P.T.pk, committee W.t.c⟩, W.t.signers.image (W.t.c, ·), msg, .inl (.inr (W.rid G.P, W.I))⟩
variable (log : Log (scheme G.F)) (l : List (Hashed E L)) (m : Memory E L)
/-- In run r, party j ran step W1 on the view W and the message. -/
def Began (j : Party) (r : ℕ) (W : Content E L) (msg : Bytes) : Prop := ∃ u v,
  .step (W.t.c, j) r (.inl (.sign (G.request W msg))) (.inl (.openers (W.view G.P) u v)) [.release (W.view G.P)] ∈ log.events
/-- The state s of an honest machine agrees with the memory, where fx gives the data of its batches. -/
structure Link (s : State E) (fx : Digest → Option (Fixed E L)) : Prop where
  secrets : ∃ x, s.secrets = G.sec { w with f := x }
  coin : ∀ r t z tid o c, s.run r = .coinCommitted t z tid o c → tid = G.P.tid (w.job t) ∧ ∃ no, m.slot w.i.2 z = some ⟨w.job t, no, c, none, none⟩
  listed : ∀ r t z tid o k, s.run r = .coinOpened t z tid o k → tid = G.P.tid (w.job t) ∧ On (· ∈ t.signers) k ∧
    ∃ no c, m.slot w.i.2 z = some ⟨w.job t, no, c, some k, none⟩
  strings : ∀ r r', ∀ z ∈ runString (s.run r), z ∈ runString (s.run r') → r = r'
  bound : ∀ B : Fixed E L, B.t.c = w.i.1 → (m.bound w.i.2 B).isSome → s.batch (B.rid G.P) ≠ none
  committed : ∀ rid t kept, s.batch rid = some (.committed t kept) → ∃ B ∈ fx rid, ∃ z ∈ m.bound w.i.2 B, rid = B.rid G.P ∧ w.job t = B.t ∧
    ∀ a, kept a = (m.tries w.i.2 B a).fixed.map (fun f => (⟨z, f.1, 0, 0⟩, f.2)) ∧ (m.tries w.i.2 B a).asked = none
  ready : ∀ rid t view x kept, s.batch rid = some (.ready t view x kept) → ∃ B ∈ fx rid, ∃ z ∈ m.bound w.i.2 B, rid = B.rid G.P ∧
    w.job t = B.t ∧ view = G.P.F.hash (.bodies rid x) ∧ .inl (.bodies rid x) ∈ l ∧ ∀ a, ∀ k ∈ kept a, ∃ f ∈ (m.tries w.i.2 B a).fixed,
      k = ⟨z, f.1, 0, 0⟩ ∧ (m.tries w.i.2 B a).asked = none ∧ On (· ∈ t.signers) (x a).2 ∧ (x a).2 w.i.2 = some f.2
  opened : ∀ r t rid view μ x kept, s.run r = .opened t rid view μ x kept → ∃ (W : Content E L) (msg : Bytes), W.toFixed ∈ fx rid ∧
    ∃ z ∈ m.bound w.i.2 W.toFixed, rid = W.rid G.P ∧ w.job t = W.t ∧ view = W.view G.P ∧ μ = W.μ ∧ x = W.x ∧ G.Began log w.i.2 r W msg ∧
      ∀ a, (a ∉ W.I → kept a = none) ∧ (a ∈ W.I → ∃ f ∈ (m.tries w.i.2 W.toFixed a).fixed, kept a = some ⟨z, f.1, 0, 0⟩ ∧
        (m.tries w.i.2 W.toFixed a).asked = some (W, msg) ∧ On (· ∈ t.signers) (x a).2 ∧ (m.tries w.i.2 W.toFixed a).sent ∧
        (m.tries w.i.2 W.toFixed a).steered = none ∧ ¬ (m.tries w.i.2 W.toFixed a).told)
  told : ∀ r t rid view live, s.run r = .told t rid view live → ∃ (W : Content E L) (msg : Bytes) (o : Seeds), W.toFixed ∈ fx rid ∧
    (m.bound w.i.2 W.toFixed).isSome ∧ rid = W.rid G.P ∧ w.job t = W.t ∧ view = W.told G.P o ∧ .inl (.openers (W.view G.P) o) ∈ l ∧
    G.Began log w.i.2 r W msg ∧ (∃ x, .step w.i r (.inr (.inl (.openers o))) (.inl (.valueShares x)) [] ∈ log.events) ∧
    ∀ a, ∀ k ∈ live a, ∃ y ∈ m.live w.i.2 W.toFixed a, y.W = W ∧ y.o = o ∧ k = (⟨y.s, y.b, 0, 0⟩, y.pick) ∧
      (m.tries w.i.2 W.toFixed a).asked = some (W, msg) ∧ (m.tries w.i.2 W.toFixed a).told ∧ (m.tries w.i.2 W.toFixed a).closed = none
  uses : ∀ r r' d a, Uses (s.run r) d a → Uses (s.run r') d a → r = r'
/-- The log and the record k hold what the memory says of each party. -/
structure Logged (k : List (Release.Entry L)) : Prop where
  asked : ∀ j B a, ∀ y ∈ (m.tries j B a).asked, (m.tries j B a).sent ∧ ∃ r, G.Began log j r y.1 y.2
  closed : ∀ j B a, ∀ v ∈ (m.tries j B a).closed, ∀ y ∈ m.live j B a, ∃ r msg, (m.tries j B a).asked = some (y.W, msg) ∧
    G.Began log j r y.W msg ∧ (∃ x, .step (B.t.c, j) r (.inr (.inl (.openers y.o))) (.inl (.valueShares x)) [] ∈ log.events) ∧
    (∃ x, .step (B.t.c, j) r (.inr (.inl (.values v.1))) (.inl (.responseShares x)) [] ∈ log.events) ∧
    (G.frees y v.2 → ((B.t.c, j), r, (y.onLock G.P v.1 v.2).context G.P, (y.onResponse G.P v.1).context G.P) ∈ k)

/-! ## The relation -/
variable (Γ : Ghost L) (s : Left G.F) (t : G.Right)
/-- What both sides keep alike. -/
structure Alike : Prop where
  (log : t.h.log = s.g.log) (roll : t.h.roll = s.g.roll) (past : t.h.past = s.g.past) (marks : t.h.marks = s.g.marks)
  keys : s.g.κ = Tamper.above G.κ ∧ s.g.handle = G.pick ∧ s.g.log.pub.1 = G.T
  start : ∀ i, s.g.start i = withShare (t.h.start i) (t.b.s.share i) ∧ (i.1 ≠ 0 → (t.h.start i).held = none)
  caps : (attempts s.g.log).ncard ≤ 2 ^ 60 ∧ requests s.g.log ≤ 2 ^ 32
/-- Batches and attempts. -/
structure Signs : Prop where
  next : t.m.next ≤ blocks s.g.log
  strings : ∀ j z, ∀ y ∈ t.m.slot j z, z ∈ s.g.trace.strings ∧ ∃ e ∈ s.g.past (y.t.c, j), e.2.2.1 = z
  coins : ∀ j z, ∀ y ∈ t.m.slot j z, ¬ s.g.log.Corrupt (y.t.c, j) → ∀ u x, Done s.v t.h.vault (y.t.c, j) j (.coins j z u x)
  tries : ∀ j B a, (t.m.tries j B a).fixed.isSome → (j, B, a) ∈ t.h.notes.tries
  views : ∀ j B a, ∀ W ∈ took t.m j B a, W ∈ t.h.notes.views
  link : ∀ i, ¬ s.g.log.Corrupt i → s.g.marks.holds i → ∀ p ∈ (t.h.core i).held,
    G.Link (t.who i p) s.g.log s.g.trace.hashed t.m p (t.h.notes.fixed i)
  logged : G.Logged s.g.log t.m s.g.record
/-- Runs of resharing. -/
structure Deals : Prop where
  runs : ∀ rid, ∀ y ∈ t.b.r.runs rid, s.g.marks.runs rid = some true ∧ ∃ i n, ∃ u ∈ Γ i n, rid ∈ u.rid ∧ u.o.q = y.q
  all : ∀ rid, s.g.marks.runs rid = some true → (t.b.r.runs rid).isSome
  lists : ∃ K : List Digest, K.Nodup ∧ K.length = t.b.r.lists ∧ ∀ rid ∈ K, ∃ y ∈ t.b.r.runs rid, y.weights.isSome
  held : ∀ i, t.b.r.held i = s.g.marks.holds i
  name : ∀ i, t.m.held i = if s.g.marks.holds i then (s.g.core i).held.map (·.secrets.handle) else none
  dealt : ∀ rid, ∀ y ∈ t.b.r.runs rid, ∀ j, (y.dealt j).isSome →
    ∃ i n, ∃ u ∈ Γ i n, u.o.me = oldNo j ∧ rid ∈ u.rid ∧ (s.g.core i).runs n = .idle
  added : ∀ rid, ∀ y ∈ t.b.r.runs rid, ∀ j ∈ y.added,
    ∃ i n, ∃ u ∈ Γ i n, u.o.me = newNo j ∧ rid ∈ u.rid ∧ ∀ o d, (s.g.core i).runs n ≠ .joined o d
  adds : ∀ i n, ∀ u ∈ Γ i n, ∀ rid ∈ u.rid, u.view.isSome ∨ (later ((s.g.core i).runs n)).isSome →
    s.g.marks.runs rid = some false ∨ ∃ y ∈ t.b.r.runs rid, u.o.me.party ∈ y.added
  weights : ∀ rid, ∀ y ∈ t.b.r.runs rid, ∀ v ∈ y.weights, ∃ x, .inr (.view rid x) ∈ s.g.trace.hashed ∧ v = G.D.weights rid x ∧
    ∀ k : Party, k.val < L.n y.q.new → ¬ s.g.log.Corrupt (y.q.new, k) →
      ∃ i n, ∃ u ∈ Γ i n, u.o.me = newNo k ∧ rid ∈ u.rid ∧ G.F.hash (.inr (.view rid x)) ∈ u.view
  weighed : ∀ i n o rid view p v, (s.g.core i).runs n = .weighed o rid view p v →
    ∃ x, .inr (.view rid x) ∈ s.g.trace.hashed ∧ view = G.F.hash (.inr (.view rid x)) ∧ v = G.D.weights rid x
/-- The relation between the players over the hidden stores and the layer front over the requests. -/
structure Rel : Prop where
  alike : G.Alike s t
  core : ∀ i, ¬ s.g.log.Corrupt i → s.g.core i = t.core i
  same : s.v.Same t.h.vault
  tie : G.Tie (Covered s.g.log) s.l s.g.trace.hashed (fun _ _ _ _ => False) t.h.vault t.m t.b
  low : G.Low s.g.trace.hashed (attempts s.g.log) t.h.vault.claimed t.m t.b
  tidy : Tidy t.m
  calm : t.m.falling = none
  under : G.Under s.g.log fun c => (t.m.book c).marked
  signs : G.Signs s t
  deals : G.Deals Γ s t

/-! ## One step on both sides -/
variable (i : Seat L) (run : ℕ) (x : Input' L kem) (z : Seed)
/-- The list of keys that the step reads. -/
abbrev _root_.Graupel.Reshare.Moves.Mirror.rolled {F : Prims E L kem.CT} (log : Log (scheme F)) (roll : Roll L kem) (x : Input' L kem) : Roll L kem :=
  roll.after log.Corrupt (.inr (told x))
variable {G} in
/-- The states after a step with the output y and the new core c. -/
def _root_.Graupel.Reshare.Moves.Mirror.Left.stepped (y : Output ⊕ Reply kem.CT) (c : Core E L) (tr : Trace E L) (v : Vault L kem)
    (l : List (Mark L kem.CT)) : Left G.F := let g := s.g; let n := notes g.log.pub.1.pk y
  ⟨{ g with
    log := g.log.add (.step i run x y n), roll := rolled g.log g.roll x, core := update g.core i c
    past := update g.past i ((run, x, z, (rolled g.log g.roll x).1) :: g.past i), marks := g.marks.after (g.core i) run y
    record := entries G.F Tamper.Release.Opens g.κ g.core (.step i run x) (some (y, n)) ++ g.record, trace := tr }, v, l⟩
variable {G} in
def Right.stepped (y : Output ⊕ Reply kem.CT) (c : Core E L) (k : Notes E L) (v : Vault L kem) (m : Memory E L) (b : Base L) : G.Right :=
  let g := t.h
  ⟨{ g with
    log := g.log.add (.step i run x y (notes g.log.pub.1.pk y)), roll := rolled g.log g.roll x, core := update g.core i c
    past := update g.past i ((run, x, z, (rolled g.log g.roll x).1) :: g.past i), marks := g.marks.after (g.core i) run y
    notes := k, vault := v }, m, b⟩
/-- The output and the state of each side after a step of machine i on the input x, with the string z. -/
def after : (Output ⊕ Reply kem.CT) × Left G.F := let g := s.g; let ek := (rolled g.log g.roll x).1
  let y := go (beneath G.F G.D.spot G.D.oracles) ((fed z ((knowing G.F ek (g.core i)).step run x)).serve
    (serving G.F g.handle i ek (g.marks.holds i))
    { g.trace with hashed := (told x).toList.map (fun r => .inr (roster ek r)) ++ g.trace.hashed }) (s.v, s.l)
  (y.1.1.1, s.stepped i run x z y.1.1.1 y.1.1.2 y.1.2 y.2.1 y.2.2)
def beyond : (Output ⊕ Reply kem.CT) × G.Right := let g := t.h; let ek := (rolled g.log g.roll x).1
  let y := go (G.chore i ek (g.marks.holds i)) (slim G.F (knowing G.F ek (g.core i)) g.marks g.notes run x z) (g.vault, t.m, t.b)
  (y.1.1, t.stepped i run x z y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2.1 y.2.2.2)
/-- The trails after the step. -/
abbrev trails : Ghost L := Γ.after i run (((G.after s i run x z).2.g.core i).runs run)
end World

/-! ## Tools on the stores -/
/-- A call of the PRF gets the same value on both sides. It leaves the memory as it is. -/
def Asks : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (G : World E L kem) Cov led l A wait (v v' : Vault L kem) m b k x, G.Apart l →
  Clean led → (∀ e ∈ v.log, .event e ∈ led) → v.Same v' → G.Tie Cov led l wait v' m b → G.Low l A v'.claimed m b → World.Tidy m →
  m.falling = none → ∃ γ, go G.reply (v'.ask relayed k x) (m, b) = ((G.D.known v k x, v'.note (.asked k x)), m, { b with gate := γ }) ∧
    G.Low l A v'.claimed m { b with gate := γ }
/-- The setting of a step of signing at the machine i, which holds a share of a sharing of the key. -/
structure Seated (G : World E L kem) (Cov : L.Place → Prop) (led : List (Mark L kem.CT)) (l : List (Hashed E L)) (v₀ : Vault L kem)
    (i : Seat L) : Prop where
  (apart : G.Apart l) (clean : Clean led) (honest : i ∉ v₀.fallen) (inner : v₀.Inner ((v₀.origin i).map (·.1))) (covered : Cov i.1)
/-- The note of the coins of a batch. -/
def Coined : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (G : World E L kem) Cov led l A v₀ v m b i ek mark z u x, Seated G Cov led l v₀ i →
  G.Mid Cov led l A v₀ v m b → Used led v₀ i i.2 (.coins i.2 z u x) → ∃ v', go (G.chore i ek mark) (touch i.2 (.coins i.2 z u x)) (v, m, b) =
    ((), v', m, b) ∧ G.Mid Cov led l A v₀ v' m b ∧ v.log ⊆ v'.log ∧ ∀ u x, Done v₀ v' i i.2 (.coins i.2 z u x)
/-- The notes of the pads of i at one name. After them the pads below are those that i reads. -/
def Padded : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (G : World E L kem) Cov led l A v₀ v m b i ek mark S k x, Seated G Cov led l v₀ i →
  G.Mid Cov led l A v₀ v m b → m.falling = none → ¬ m.Uses G.P i.1 (k, x) i.2 →
  (∀ j ∈ S.erase i.2, Used led v₀ i j (.pad (min i.2 j) (max i.2 j) k x)) →
  ∃ v' p, go (G.chore i ek mark) (pads i.2 S k x) (v, m, b) = ((), v', m, { b with pads := p }) ∧
    G.Mid Cov led l A v₀ v' m { b with pads := p } ∧ v.log ⊆ v'.log ∧ G.D.Pads { b with pads := p } (G.D.keyed v₀ i) i.1 k x S i.2 ∧
    (∀ j ∈ S.erase i.2, Done v₀ v' i j (.pad (min i.2 j) (max i.2 j) k x)) ∧ ∀ e, e.2.1 ≠ (k, x) → p e = b.pads e
/-- The notes of the gate values of i on the view W, which it has taken and on which it has not sent. -/
def Gated : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (G : World E L kem) Cov led l A v₀ v m b i ek mark (W : Content E L) a,
  Seated G Cov led l v₀ i → G.Mid Cov led l A v₀ v m b → m.falling = none → W.t.c = i.1 → took m i.2 W.toFixed a = some W →
  ¬ (m.tries i.2 W.toFixed a).sent → let S := W.t.signers; let d := W.view G.P
  (∀ j ∈ S.erase i.2, ∀ t ∈ [i.2, j], b.values ((min i.2 j, max i.2 j), d, t) = none ∧ Used led v₀ i j (.gate (min i.2 j) (max i.2 j) d t)) →
  ∃ v' γ u, let b' : Base L := { b with gate := γ, values := u }
    go (G.chore i ek mark) ((S.erase i.2).sort.forM fun j => [i.2, j].forM fun t => touch j (.gate (min i.2 j) (max i.2 j) d t)) (v, m, b) =
      ((), v', m, b') ∧ G.Mid Cov led l A v₀ v' m b' ∧ v.log ⊆ v'.log ∧ G.D.Gates b' (G.D.keyed v₀ i) d S i.2 ∧
    ∀ j ∈ S.erase i.2, (World.Taken v'.claimed b' (Gate.edgeOf d i.2 j) ∧ World.Taken v'.claimed b' (Gate.edgeOf d j i.2)) ∧
      ∀ t ∈ [i.2, j], Done v₀ v' i j (.gate (min i.2 j) (max i.2 j) d t)
/-- The answers to the signing code of machine i, while the stores are in the state v. -/
def World.code (G : World E L kem) (v : Vault L kem) (i : Seat L) : (x : Graupel.Call E) → x.Ans
  | .oracle z => G.D.oracle z | .hash x => G.P.F.hash x | .prf j y => G.D.keyed v i j y
/-- The strings of the batches that code begins. -/
def begun {α : Type} (g : (x : Graupel.Call E) → x.Ans) (p : Graupel.Code E α) : List Seed :=
  (asked g p).filterMap fun | .prf _ (.coins _ z .coinOpener _) => some z | _ => none
/-- The trace, the stores and the ledger after the signing code p of machine i. -/
structure World.Walked {α : Type} (G : World E L kem) (s : Left G.F) (i : Seat L) (p : Graupel.Code E α) (tr : Trace E L) (v : Vault L kem)
    (l : List (Mark L kem.CT)) : Prop where
  hashed : tr.hashed = (hashes (G.code s.v i) p).map .inl ++ s.g.trace.hashed
  strings : tr.strings = begun (G.code s.v i) p ++ s.g.trace.strings
  (twin : s.v.Twin v) (sub : s.l ⊆ l)
  used : ∀ j y, .prf j y ∈ asked (G.code s.v i) p → Used l s.v i j y
  only : ∀ h k x, .used h k x true ∈ v.log → .used h k x true ∈ s.v.log ∨ ∃ j y, .prf j y ∈ asked (G.code s.v i) p ∧
    h ∈ (s.v.label i (.held j)).filter s.v.Hidden ∧ k = (s.v.ring i).held j ∧ x = .base y
/-- A step of signing on the left. -/
def Walks : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (G : World E L kem) (s : Left G.F) i run x y z st,
  action (s.g.core i) x = some (.sign y) → (s.g.core i).held = some st → (G.after s i run x z).2.g.trace.Alive G.F s.g.handle →
  let p := stepWith st run y z; let r := eval (G.code s.v i) p
  ∃ tr v l, G.Walked s i p tr v l ∧ G.after s i run x z = (.inl r.1, s.stepped i run x z (.inl r.1)
    { knowing G.F (rolled s.g.log s.g.roll x).1 (s.g.core i) with held := some r.2 } tr v l)
structure Tools : Prop where
  (keeps : Keeps) (reads : Reads) (stays : Stays) (asks : Asks) (coined : Coined) (padded : Padded) (gated : Gated) (walks : Walks)

/-! ## The claims on moves -/
namespace World
variable (G : World E L kem) (Γ : Ghost L) (s : Left G.F) (t : G.Right) (i : Seat L) (run : ℕ) (x : Input' L kem) (z : Seed)
/-- The facts at the start of a step, and those on the left after it. -/
structure Starts : Prop where
  (tools : Tools) (sized : Sized L) (rel : G.Rel Γ s t) (sane : Sane Γ s) (steps : Steps G.F s.g.log i run x)
  (calm : (G.after s i run x z).2.Calm) (fit : Fit (G.after s i run x z).2.g.log)
  (sane' : Sane (G.trails Γ s i run x z) (G.after s i run x z).2) (grows : Γ.Grows (G.trails Γ s i run x z))
/-- Both sides give the same output, and the relation holds again. -/
def Ends : Prop := (G.beyond t i run x z).1 = (G.after s i run x z).1 ∧
  G.Rel (G.trails Γ s i run x z) (G.after s i run x z).2 (G.beyond t i run x z).2
end World
/-- The step runs thin or lean in front. -/
def Thin (c : Core E L) (f : Marks L) (x : Input' L kem) : Prop := (∃ y, action c x = some (.sign y)) ∧ c.held.isSome ∧ f.holds c.seat
def Lean (c : Core E L) (f : Marks L) (run : ℕ) (x : Input' L kem) : Prop :=
  (∃ y, action c x = some (.msg y)) ∧ ∃ d ∈ named (c.runs run), f.of c.seat d.2 d.1
/-- The steps that which names are simulated. -/
def Stepped (which : ∀ {E : Evaluator} {L : Line} {kem : Kem}, Core E L → Marks L → ℕ → Input' L kem → Prop) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (G : World E L kem) Γ s t i run x z, G.Starts Γ s t i run x z →
    which (t.h.core i) t.h.marks run x → G.Ends Γ s t i run x z
def Thinned : Prop := Stepped fun c f _ x => Thin c f x
def Leaned : Prop := Stepped Lean
def Plained : Prop := Stepped fun c f run x => ¬ Thin c f x ∧ ¬ Lean c f run x
/-- The claims on steps give the simulation. The other moves and the verdicts are part of this claim. -/
def Topped : Prop := Tools → Guarded → Thinned → Leaned → Plained → Simulated
end Mirror
end Graupel.Reshare.Moves
