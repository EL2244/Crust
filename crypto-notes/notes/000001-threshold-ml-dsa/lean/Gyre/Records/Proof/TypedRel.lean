import Gyre.Records.Proof.TypedEval
import Gyre.Records.Proof.TypedTop
/-! # The relation between the parties with typed inputs and the extractor over the game below -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g : Tables p π) (z z' : Seeds p.N π)
  (enc : Use × Digest → Bytes) (enc₀ : Records.Text p π.bare → Bytes)

abbrev Approvals (p : Setup) := List (Party p × Digest × (Rho × Vec 6 Fq) × Bytes)
def Logged (r : Rec p π) (x : Node p π) (d : Digest) : Prop := ∃ k, (In.hash x, d, k) ∈ r.2.log
/-- The parcels of an honest dealer for honest members open to the hashed key under the member's own slot. -/
def Fairly (σ : Drawn p π) (c : Core p π) (b : Below p π) (i : Party p) (w : Wires p π.bare) : Prop := ∀ l ∉ p.C, ∀ a ∈ w l, a.spare = false ∧
  ∃ (t : Tag π.seats) (s : Slot π) (k : Key),
    (∃ u o, σ[s.val]? = some (l, u, o, b.1.record.keys l) ∧ c.purpose u = some b.1.purpose) ∧
    a.ct = (z.link t s).1 ∧ a.kappa = g.1 (.kappa k b i l) ∧
    a.c = k + g.1 (.mask false ((uniformKey True z s (z.link t s).1).getD (z.link t s).2) a.ct b i l a.kappa)
/-- The parcels below that stand behind a giver's digests. -/
def behind (c : Core p π) (new : Committee p) (d : List Digest) : Parcels p π.bare := fun l =>
  if l ∈ new.members then (d[(everyone new).idxOf l]?).bind c.gift else none
/-- A signed digest, its input, and its counterpart below. -/
def Signed (σ : Drawn p π) (ap : Approvals p) (r : Rec p π) (l₀ : List (Party p × Bytes)) (i : Party p) : Use × Digest → Prop
  | (.link, d) => ∃ u ek u₀, Logged r (.link u ek) d ∧ (∃ o, (i, u, o, ek) ∈ σ) ∧ r.1.purpose u = some u₀ ∧ (i, enc₀ (.link u₀ ek)) ∈ l₀
  | (.hello, d) => ∃ task k v ek n j₀, Logged r (.hello task k v ek) d ∧ r.1.get v = some (.nonce n i task ek) ∧ r.1.task task = some j₀ ∧
      (i, enc₀ (.hello n j₀ ek)) ∈ l₀
  | (.header, d) => ∃ (sid : Digest) (h : Head p) (b : Below p π) (w : Wires p π.bare), Logged r (.head sid (num b.1.com i) (h.lines b.1.com)) d ∧ r.1.batch sid = some b ∧
      r.1.wires sid i h.digests = some w ∧ Fairly g z σ r.1 b i w ∧ (∀ e, b.1.com.f < e.val → h.sums e = 0) ∧
      (i, enc₀ (.head b ⟨w, coefficients b.1.com b.2 i h.sums, g.1 (.deal b i w)⟩)) ∈ l₀
  | (.objection, d) => ∃ ek vk, Logged r (.objection ek vk) d ∧ ∀ j ∉ p.C, vk ≠ some (z.public j)
  | (.statement, d) => ∃ b y₀, r.1.get d = some (.claim b y₀) ∧ (i, enc₀ (.claim b y₀)) ∈ l₀
  | (.approval, d) => ∃ a k m rho t, Logged r (.approval (a, k) m) d ∧ r.1.get k = some (.key rho t) ∧ (i, a, (rho, t), m) ∈ ap
  | (.given, d) => ∃ task sid V ds b W a R n, Logged r (.given task sid V ds) d ∧ r.1.batch sid = some b ∧ r.1.script V = some (b, W) ∧
      r.1.task task = some b.1 ∧ b.1 = .reshare a R n ∧ (∀ l ∈ R.com.members, (behind r.1 R.com ds l).isSome) ∧
      (i, enc₀ (.gift b W (behind r.1 R.com ds))) ∈ l₀ ∧ ∃ v m ek, r.1.get v = some (.nonce m i task ek)
  | (.certificate, _) | (.stored, _) => True
structure Books (σ : Drawn p π) (ap : Approvals p) (r : Rec p π) (b b' : Book p.N π) (b₀ : Book p.N π.bare) : Prop where
  enrolled : b'.enrolled = b.enrolled
  signed : b'.signed = b.signed
  links : b₀.shown = b.shown ∧ b₀.wraps = b.wraps
  below : ∀ i ∈ p.C, b₀.enrolled i = some ()
  texts : ∀ y ∈ b.signed, ∃ m, y.2 = enc m ∧ Signed g z enc₀ σ ap r b₀.signed y.1 m
/-- The message was approved by the process's own caller, or by enough members. -/
def Backed (ap : Approvals p) (x : Proc p π) (m : Bytes) : Prop := (x.duty.job matches .sign ..) →
  (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), m) ∈ ap ∨ x.duty.who.com.T ≤ #(p.C ∩ x.duty.who.com.members) +
    #{j ∈ x.duty.who.com.members | (j, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), m) ∈ ap}
/-- A record lists an honest member under its own identity key, and a corrupt one under no honest party's key. -/
def Seated (pub : Public p.N π) (c : Record p π) : Prop :=
  ∀ i ∈ c.com.members, (i ∉ p.C → c.vk i = some (pub i)) ∧ (i ∈ p.C → ∀ j ∉ p.C, c.vk i ≠ some (pub j))
/-- A record with its digests, and the purpose and record that they mean. -/
def Names (c : Core p π) (who : Record p π) (purpose committee : Digest) (u : Purpose p π.bare) (R : Records.Record p π.bare) : Prop :=
  c.purpose purpose = some u ∧ c.record committee = some (u, R) ∧ R.com = who.com ∧ R.keys = who.keys
/-- A job and its meaning. -/
def Means (c : Core p π) : Job → Records.Job p π.bare → Prop
  | .keygen n, j => ∃ R r, j = .keygen R (Nat.pair r (Nat.pair n.1 n.2))
  | .sign name w B, j => ∃ a r, c.label name = some a ∧ j = .sign a w B r
  | .reshare name n, j => ∃ a R r, c.label name = some a ∧ j = .reshare a R (Nat.pair r (Nat.pair n.1 n.2))
/-- A task and the job that it means. -/
structure Does (c : Core p π) (d : Duty p π) (j : Records.Job p π.bare) : Prop where
  job : Means c d.job j
  task : c.task d.task = some j
  who : Names c d.who d.purpose d.committee j.purpose j.record
  rows : j.rows.unpair.1 = setting d.job d.who.com d.next.com
  next : ∀ a R r, j = .reshare a R r → R.com = d.next.com ∧ R.keys = d.next.keys ∧ R.com.Ok
  key : ∀ a ∈ j.name, (d.key.1, d.key.2.1) = a.bare.key ∧ c.get d.key.2.2 = some (.key d.key.1 d.key.2.1) ∧
    c.label d.root = some a.root ∧ (d.fit ↔ a.bare.Fit)
/-- A process that has joined the batch `B`, which means `b`. -/
structure Joined (ap : Approvals p) (c : Core p π) (x : Proc p π) (y : Records.Proc p π.bare) (f : Face p π) (B : Batch p π) (b : Below p π) : Prop where
  listing : c.listing B.sid = some (b, B.objections)
  job : b.1 = y.job
  members : ∃ sp, y.members = some (b.2, sp) ∧ ∀ i, ∀ m ∈ B.M i, sp i = m.2
  listed : ∀ i, (b.2 i).isSome = (B.M i).isSome
  within : (∀ i, (b.2 i).isSome → i ∈ b.1.com.members) ∧ b.1.com.T ≤ #{i | (b.2 i).isSome}
  own : ∃ h w w₀, x.own = some (h, w) ∧ y.own = some ⟨w₀, coefficients b.1.com b.2 x.party h.sums, g.1 (.deal b x.party w₀)⟩ ∧
    c.wires B.sid x.party h.digests = some w₀ ∧ (∀ l, (w₀ l).map (·.kappa) = (w l).map (·.kappa)) ∧
    ∀ l, (w l).isSome ↔ (B.M l).isSome ∧ l ≠ x.party
  seen : (x.seen = none ∧ y.script = none) ∨ ∃ V W, x.seen = some V ∧ y.script = some W ∧ c.script V.V = some (b, W) ∧ W.D = V.D ∧
    W.rest = V.rest ∧ f.V = V.V ∧ ∀ W' m, W = Script.push W' (.message m) → Backed ap x m
  said : List.Forall₂ (fun d y₀ => c.get d = some (.claim b y₀) ∧ ∀ W m, y₀ = .vouch (Script.push W (.message m)) → Backed ap x m) x.said y.said
structure Twins (σ : Drawn p π) (ap : Approvals p) (r : Rec p π) (n : ℕ) (x : Proc p π) (y : Records.Proc p π.bare) (f : Face p π) : Prop where
  honest : x.party ∉ p.C
  party : y.party = x.party ∧ y.slot = x.slot
  duty : Does r.1 x.duty y.job
  member : x.party ∈ x.duty.who.com.members ∧ x.duty.who.com.Ok ∧ 1 ≤ x.duty.who.com.f ∧
    Set.InjOn x.duty.who.keys x.duty.who.com.members ∧
    (∃ o, σ[x.slot.val]? = some (x.party, x.duty.purpose, o, x.duty.who.keys x.party)) ∧
    ∀ l ∈ x.duty.who.com.members, l ∉ p.C → ∃ o, (l, x.duty.purpose, o, x.duty.who.keys l) ∈ σ
  nonce : r.1.get x.nonce = some (.nonce n x.party x.duty.task x.spare.1)
  face : f.party = x.party ∧ f.duty = x.duty ∧ f.hello = (x.nonce, x.spare.1) ∧ f.batch = x.batch ∧
    f.own = x.own.map (·.1) ∧ f.approved = x.approved
  same : y.spare = x.spare ∧ y.out = x.out ∧ y.coins = x.coins ∧ y.mine = x.mine ∧ y.objected = x.objected ∧ y.keys = x.keys ∧
    y.points = x.points ∧ y.halted = x.halted
  objected : ∀ i ∈ x.objected, i ∈ p.C
  approved : ∀ d ∈ x.approved, ∃ m, Logged r (.message m) d ∧ (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), m) ∈ ap
  idle : x.batch = none → y.members = none ∧ x.own = none ∧ x.seen = none ∧ y.script = none ∧ x.said = [] ∧ y.said = []
  joined : ∀ B, x.batch = some B → ∃ b, Joined g ap r.1 x y f B b
  seated : Seated z.public x.duty.who
  keyed : ∀ l, (x.keys l).isSome → l ∈ x.duty.who.com.members
/-- The share that a process below reads from the disk. -/
def shareOf (t : Records.State p π.bare) (y : Records.Proc p π.bare) : Option (Vec 5 Fq) := y.job.name.elim (some 0) (t.stored y.party)
/-- A stored share and its twin below. -/
def Kept (σ : Drawn p π) (c : Core p π) (a : Held p π × Vec 5 Fq) (a₀ : Party p × Label p π.bare × Vec 5 Fq) : Prop :=
  a₀.1 = a.1.party ∧ c.label a.1.name = some a₀.2.1 ∧ (a.1.rho, a.1.t) = a₀.2.1.bare.key ∧ a₀.2.2 = a.2 ∧
    Names c a.1.record a.1.purpose a.1.committee a₀.2.1.purpose a₀.2.1.record ∧ c.label a.1.root = some a₀.2.1.root ∧ (a.1.fit ↔ a₀.2.1.bare.Fit) ∧
    a.1.party ∉ p.C ∧ a.1.record.com.Ok ∧ 1 ≤ a.1.record.com.f ∧
    (∀ l ∈ a.1.record.com.members, l ∉ p.C → ∃ o, (l, a.1.purpose, o, a.1.record.keys l) ∈ σ) ∧
    Set.InjOn a.1.record.keys a.1.record.com.members ∧ Seated z.public a.1.record
/-- The relation between the two worlds. -/
structure Rel (s : State p π) (u : Book p.N π × Rec p π) (d : Desk p π) (t : Records.State p π.bare) (b₀ : Book p.N π.bare) : Prop where
  core : d.core = u.2.1
  good : Good z.public mat Γ H E g u.2
  books : Books g z enc enc₀ s.seeds s.approved u.2 u.1 d.book b₀
  length : t.procs.length = s.procs.length ∧ d.faces.length = s.procs.length
  procs : ∀ n x, s.procs[n]? = some x → ∃ y f, t.procs[n]? = some y ∧ d.faces[n]? = some f ∧ Twins g z s.seeds s.approved u.2 n x y f ∧
    shareOf t y = some x.s1
  asked : ∀ n i j e, In.nonce n i j e ∈ u.2.1.seen → n < s.procs.length
  /-- The purposes of slots, and that the purpose of the old record is the one of the old name below. -/
  seeds : List.Forall₂ (fun a a₀ => a₀.1 = a.1 ∧ u.2.1.purpose a.2.1 = some a₀.2.1 ∧ a₀.2.2 = a.2.2.2 ∧ a.1 ∉ p.C ∧ (∀ e ∈ a.2.2.1, e ∈ u.2.2.named) ∧
    a.2.2.1.bind u.2.1.purpose = a₀.2.1.1.map Label.purpose) s.seeds t.seeds
  keys : ∀ (b : ℕ) a, s.seeds[b]? = some a → ∃ h : b < π.slots, (z.kem ⟨b, h⟩).1 = a.2.2.2
  once : s.seeds.Pairwise (fun x y => ¬ (x.1 = y.1 ∧ x.2.1 = y.2.1)) ∧ ∀ a ∈ t.seeds, a.1 ∈ a.2.1.2.2.members
  disk : List.Forall₂ (Kept z s.seeds u.2.1) s.disk t.disk
  first : List.Forall₂ (fun a a₀ => Means u.2.1 a.job a₀.1.1 ∧ u.2.1.batch a.sid = some a₀.1 ∧ u.2.1.script a.V = some (a₀.1, a₀.2.1) ∧
    a₀.2.2 = a.count ∧ ∀ old R r, a₀.1.1 = .reshare old R r → u.2.1.label a.root = some old.root ∧ (a.breaks ↔ old.bare.Fit ∧ ¬ R.com.Fit))
    s.first t.first
  desk : d.seeds = s.seeds ∧ d.names = s.disk.map (·.1)
abbrev law2 (m : Ex p π α) (d : Desk p π) (w : Records.State p π.bare × Book p.N π.bare) := lawWith (host2 Γ H E enc₀ g z) (m d) w
/-- Equal answers and related states, unless the record is bad. -/
def Alike (r : (α × State p π) × Book p.N π × Rec p π) (r' : (α × Desk p π) × Records.State p π.bare × Book p.N π.bare) : Prop :=
  r.2.2.2.bad ∨ (r.1.1 = r'.1.1 ∧ Rel mat Γ H E g z enc enc₀ r.1.2 r.2 r'.1.2 r'.2.1 r'.2.2)
structure Fine : Prop where
  keeps : Keeps
  one : OneToOne
  blind : Blind p
  shaped : Shaped Γ
  inj : Function.Injective enc
  inj₀ : Function.Injective enc₀
  id : z'.id = z.id
  count : Countable π.sig.PK
/-- One move keeps the relation. -/
def Mirrors (mv : Move p π) : Prop := ∀ s u d t b₀, Rel mat Γ H E g z enc enc₀ s u d t b₀ →
  Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (drive enc mat Γ H E z.public mv s) u)
    (law2 Γ H E g z enc₀ (mimic z' enc mat Γ H E mv) d (t, b₀))

/-! ## Laws of the extractor's steps -/
variable {mat Γ H E g z z' enc enc₀}
theorem Fine.pub (F : Fine Γ z z' enc enc₀) : z'.public = z.public := funext fun i => congrArg (fun k => (k i).1) F.id
theorem law2_bind (m : Ex p π α) (f : α → Ex p π β) (d w) : law2 Γ H E g z enc₀ (m >>= f) d w =
    (law2 Γ H E g z enc₀ m d w).bind fun r => law2 Γ H E g z enc₀ (f r.1.1) r.1.2 r.2 := lawWith_seq _ _ _ _
theorem law2_map (f : α → β) (m : Ex p π α) (d w) : law2 Γ H E g z enc₀ (f <$> m) d w =
    (law2 Γ H E g z enc₀ m d w).bind fun r => .pure ((f r.1.1, r.1.2), r.2) := lawWith_seq _ _ _ _
theorem law2_pure (a : α) (d w) : law2 Γ H E g z enc₀ (pure a) d w = .pure ((a, d), w) := rfl
theorem law2_get (d w) : law2 Γ H E g z enc₀ get d w = .pure ((d, d), w) := rfl
theorem law2_modify (f) (d w) : law2 Γ H E g z enc₀ (modify f) d w = .pure (((), f d), w) := rfl
theorem law2_setFace (n x) (d w) : law2 Γ H E g z enc₀ (setFace n x) d w = .pure (((), { d with faces := d.faces.set n x }), w) := rfl
theorem law2_move (mv) (d t b₀) : law2 Γ H E g z enc₀ (move mv) d (t, b₀) =
    (lawR g z (Records.drive enc₀ Γ H E mv t) b₀).map fun r => ((r.1.1, d), r.1.2, r.2) := by
  show PMF.bind (under _ _ _ _) _ = _
  simp only [under, PMF.bind_map]; rfl
theorem law2_routed (c : Core p π) (x : In p π) (w) : lawWith (host2 Γ H E enc₀ g z) (routed c x) w = .pure (val g c x, w) := by
  unfold routed val
  cases c.route x with
  | none => exact PMF.pure_bind _ _
  | some y =>
    show PMF.bind (under _ _ _ _) _ = _
    simp only [under, Records.answer, lawWith_map]
    show PMF.bind (PMF.map _ (PMF.map _ (PMF.bind (PMF.pure _) _))) _ = _
    simp only [PMF.pure_bind, lawWith, PMF.pure_map]; rfl
theorem law2_small {pub : Public p.N π} {α : Type} (c : Tiny p π α) (hc : NoDraw c) (r : Rec p π) (w) : lawWith (host2 Γ H E enc₀ g z)
    (c.serve (fun y c => (fun v => (v, c.after pub mat Γ H E y.1 y.2 v)) <$> routed c y.1) r.1) w =
    .pure (((steps pub mat Γ H E g c r).1, (steps pub mat Γ H E g c r).2.1), w) := by
  induction c generalizing r with
  | ret a => rfl
  | draw => exact False.elim hc
  | ask x k ih =>
    refine (lawWith_seq _ _ _ _).trans ?_
    rw [lawWith_map, law2_routed, PMF.pure_map, PMF.pure_bind]
    exact ih _ (hc _) (r.after pub mat Γ H E x.1 x.2 _)
theorem law2_note {pub : Public p.N π} (x : In p π) (r : Rec p π) (w) : lawWith (host2 Γ H E enc₀ g z) (note pub mat Γ H E routed x r.1) w =
    .pure ((val g r.1 x, (r.next pub mat Γ H E g x).1), w) := by
  rw [note, law2_small _ (noDraw_expand _ x), steps_value]; rfl
theorem peek_own (F : Fine Γ z z' enc enc₀) {c₀ ap r b b' b₀} (B : Books g z enc enc₀ c₀ ap r b b' b₀) {x : Service p.N π} (h : reads false x) :
    peek z' b' x = peek z b x := by
  cases x <;> simp only [reads, Bool.false_eq_true] at h
  simp only [peek, B.enrolled, B.signed, F.id]
/-- Public code gives the extractor the same result and record. -/
theorem law2_own (F : Fine Γ z z' enc enc₀) {c : Code p π α} (h : Calm false c) {b r d b₀ c₀ ap r₀} (B : Books g z enc enc₀ c₀ ap r₀ b d.book b₀)
    (e : d.core = r.1) (w) : law2 Γ H E g z enc₀ (own z' mat Γ H E c) d w =
      .pure (((ev mat Γ H E g z b c r).1, { d with core := (ev mat Γ H E g z b c r).2.1 }), w) := by
  induction c generalizing r d with
  | ret a => cases d; cases e; rfl
  | draw => exact False.elim h
  | ask x k ih =>
    rcases x with x | x
    · have hs : lawWith (host2 Γ H E enc₀ g z) (service p.C True True z' x d.book) w = .pure ((peek z b x, d.book), w) := by
        rw [← peek_own F B h.1]
        cases x <;> simp only [Calm, reads, Bool.false_eq_true, false_and] at h
        simp [service, serveWith, peek, lawWith, Prog.pure_eq]
      refine (lawWith_seq _ _ _ _).trans ?_
      cases x <;> try exact False.elim (by simpa [Calm, reads] using h.1)
      dsimp only
      rw [lawWith_map, hs, PMF.pure_map, PMF.pure_bind]
      exact ih _ (h.2 _) B e
    · refine (lawWith_seq _ _ _ _).trans ?_
      rw [lawWith_map, e, congrArg (note · mat Γ H E routed x r.1) F.pub, law2_note, PMF.pure_map, PMF.pure_bind]
      exact ih _ (h.2 _) (d := { d with core := _ }) B rfl
/-- The law of one signature. -/
def signLaw (z : Seeds p.N π) (i : Party p) (m : Bytes) : PMF (Option π.sig.Sig) := fixed (fun _ => ()) (π.sig.sign (z.id i).2 m)
theorem closed_law {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (c : Prog Empty Nil α) (s : σ) :
    lawWith h (closed c) s = (fixed (fun _ => ()) c).map (·, s) := by
  induction c with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l k ih => simp only [closed, Prog.via, lawWith, fixed, PMF.map_bind] at ih ⊢; simp only [ih]
  | ask x => exact x.elim
theorem fixed_closed (c : Prog Empty Nil α) : fixed (fun _ : Empty => ()) (closed (R := Nil) c) = fixed (fun _ => ()) c := by
  induction c with
  | ret a => rfl
  | draw l k ih => simp only [closed, Prog.via, fixed] at ih ⊢; simp only [ih]
  | ask x => exact x.elim
theorem fixed_map' (f : α → β) (c : Prog Empty Nil α) : fixed (fun _ : Empty => ()) (f <$> c) = (fixed (fun _ => ()) c).map f := by
  induction c with
  | ret a => exact (PMF.pure_map _ _).symm
  | draw l k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind _ _ _).symm
  | ask x => exact x.elim
theorem law1_sign {i} (hi : i ∉ p.C) (m b r) : law1 mat Γ H E g z (use (.sign i m)) (b, r) =
    (signLaw z i m).map fun σ => (σ, { b with signed := (i, m) :: b.signed }, r) := by
  refine (lawWith_call _ _ _).trans ?_
  simp only [host1, svc, service, serveWith, hi, if_false, fixed_map', fixed_closed, PMF.map_comp, signLaw]; rfl
theorem law2_sign (F : Fine Γ z z' enc enc₀) {i} (hi : i ∉ p.C) (m d w) : law2 Γ H E g z enc₀ (own z' mat Γ H E (use (.sign i m))) d w =
    (signLaw z i m).map fun σ => ((σ, { d with book := { d.book with signed := (i, m) :: d.book.signed } }), w) := by
  refine (lawWith_seq _ _ _ _).trans ?_
  simp only [service, serveWith, hi, if_false, lawWith_map, closed_law, PMF.bind_map, PMF.map_comp, signLaw, F.id]; rfl
theorem lawR_sign {i} (hi : i ∉ p.C) (m b₀) : lawR g z (Records.use (.sign i m)) b₀ =
    .pure (some (), { b₀ with signed := (i, m) :: b₀.signed }) := by
  refine (lawWith_call _ _ _).trans ?_
  simp only [fixedly, svc, service, serveWith, hi, if_false]; rfl
end Gyre.Records.Typed
