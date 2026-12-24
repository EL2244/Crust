import MoulinMajority.Sealed.Identify.Batch
import MoulinMajority.Sealed.Identify.Complete
/-! # Identification under the sealed layer: many large errors of rounding seldom pass the audit

The check before the commit point does not cover the rounding. So a batch rounds K + K_a pairs of masks, and the coordinator opens K_a of them on 40 rows of random bits. This file bounds
the chance that false rounding passes, beside at most f cheaters in each committee, who may deal and round. A pair is far if, under all seeds that meet the hashes of round 2, some
coefficient errs by more than twice the bound of the audit. The error is read from the coordinator's sum of rounding messages and from the value at 0 through
the points of the masks at the f + 1 least honest signers.
A batch reaches the commit point with s far pairs with chance at most p^s + 2^-40, where p is the share of pairs that are not audited: 1/2 in a plain batch and at most 4/5 in a packed
one. To this come one search for a hash of 192 bytes with two inputs and the two collisions of `Identify/Statement`. No budget on copies is needed. `NearIfNotFar` says what a pair that is not far gives.

Limits. Only the size of one coefficient counts: the clause of the specification on the norm of the error is not stated. A pair counts as far also if no seeds meet the hashes. Smaller errors can pass, and no claim says what they cost
an attempt. Twice the bound is about 1,470 at K_a = 4 and f = 1, and about 27,100 at K_a = 32 and f = 63 (computed). The draw can miss at most K far pairs, and the bound is not tight for large s. At s = K it is
2^-10.3 in a packed batch of 32 attempts and 2^-4 in a batch of 4. The bound for all batches is a union over all n, which is void there from 1,263 and 16 batches on, at s = 1 from 2 on, and from 2^40 in all cases. The collision on 48 bytes passes 2^-40
near 2^172 classical calls (computed), and
the bound of the specification on spoiled attempts before a catch is not stated. The claim counts far pairs and does not say which attempts take them. It is not joined to
`Identify/Progress`. `NearIfNotFar` is a fact on bare values, and that the nonce modulo P is the shown value plus the mask is its premise. The draw of the audit is a fresh draw of the coordinator,
where the specification derives it from a second salt. No run shows a far pair or an entry of the log: the controls are on bare values, and none shows the audit refusing a far pair. The other limits are those of `Identify/Statement` and `Identify/Complete`. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (types)
variable {G : Setup} {V β : Type} {D : Form G V}

/-- A batch that the coordinator has led up to the commit point: the task, the processes and the record. -/
structure Committed (G : Setup) where (t : Task G) (c : Party G → ℕ) (h : Record G)
section
variable (dec : Reader G)
/-- `batch`, with the log. -/
def batchAudited (pub : List KeyInfo) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) :
    Coordinator D ((Option (Finding G) × Bool) × List (Committed G)) := do
  let t : Task G := .batch S.toFinset key K
  let a ← askCorrupt { task := some t }; let c := a.proc
  modify fun h => { h with procs := h.procs ++ S.map fun j => (j, c j) }
  let w ← gather t.parties { task := some t } true fun j => .start (c j) t (a.source j)
  let y := sorted t.parties t.parties w fun _ x => x matches .nonce _
  if y.Nonempty then return ((some y, false), [])
  let nonces := only t.parties fun j => match w j with | .nonce u => u | _ => 0
  let e ← point (.hash (.part 0 0 none)); let list := only t.parties fun _ => e
  let rid ← point (.hash (.rid t nonces)); let th ← point (.hash (.view rid {} list))
  let p := match t.plan.party t i with | .send _ k => k {} 0 | p => p
  let y ← early dec t key c p { log := { rounds := [(fun _ => {}, {})] }, nonces := nonces, rid := rid, th := th } fun _ => .first nonces list
  let .inr (κ, h, x) := y | pure ((y.getLeft?, false), [])
  let word := h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)
  (·, [⟨t, c, h⟩]) <$> do
    match ← late dec t i c none (openMaskedKey t.afterCommit i key word κ.revealed) h x false none with
    | .inr (some p, h) => phases dec t pub i c h n p false
    | y => pure (y.getLeft?, false)
/-- `lifetime`, with the log. -/
def lifetimeAudited (pub : List KeyInfo) (key : KeyInfo) (K : ℕ) : ℕ → Selector G → Coordinator D ((Selector G × List (List (Party G) × Finding G)) × List (Committed G))
  | 0, p => pure ((p, []), [])
  | n + 1, p => do
    let (p, some (i :: W)) := p.pick key.committee (← askCorrupt {}).search | pure ((p, []), [])
    let (S, k, w) := p.widen key.committee (i :: W)
    let ((y, signed), e) ← batchAudited dec pub S i key ⟨if p.failed then 4 else K, k, w⟩ n
    let p := if signed then { p with failed := false } else p
    let ((p', l), e') ← lifetimeAudited pub key K n (y.elim p (p.note key.committee (i :: W)))
    pure ((p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l), e ++ e')
abbrev Audited (G : Setup) := (RunSummary G × List (Committed G)) × List (Read G)
/-- `Cheaters.joined`, with the log. -/
def Cheaters.audited (B : Cheaters D) (n : ℕ) : Threshold.Adversary (layered D) (Audited G) := fun z =>
  let p : Coordinator D _ := do
    let a ← askCorrupt {}; pure (a.key, ← lifetimeAudited dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
  (fun y => (((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.1.2.2), y.1.2.read)) <$> (p.run {}).serve (fun
    | .inl x, s => .ask x fun y => .ret (y, s)
    | .inr x, s => do
      let y ← B.act x s
      x.2.salt.elim (pure y) fun _ => (fun v => ({ y.1 with salt := v }, y.2)) <$> sample (unif Dig)) (B.first z)
/-- The coordinator's code with the log, for cheaters that are one program. -/
def auditedCode (n : ℕ) (z : Start D) : CoordCode D (Audited G) :=
  let p : Coordinator D _ := do
    let a ← askCorrupt {}; pure (a.key, ← lifetimeAudited dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
  (fun y => (((y.1.1, y.1.2.1.1, y.1.2.1.2, y.2.missed), y.1.2.2), y.2.read)) <$> p.run {}
end
/-- Without the log it is the program of `Identify/Coordinator`. -/
def SameAudited : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n z, B.joined dec n z = (fun y => (y.1.1, y.2)) <$> B.audited dec n z

/-- The values of f at all seeds. -/
def atAll (f : Dig → Prog (Oracle G) (Oracle.Ans G) β) : Prog (Oracle G) (Oracle.Ans G) (Dig → β) :=
  (fun y u => y (Fintype.equivFin Dig u)) <$> each (Fintype.card Dig) fun k => f ((Fintype.equivFin Dig).symm k)
/-- For each party, rounding pair and seed: the hash of the seed and the dither that it gives. -/
abbrev Seeds (G : Setup) := Party G → Fin 64 → Dig → Bind × Pair
def Record.table (h : Record G) : Prog (Oracle G) (Oracle.Ans G) (Seeds G) := each G.n fun i => each 64 fun c => atAll fun u => do
  pure (← at' (.bindSeed u (h.nonces i) i c), ditherAt i (← at' (.dither u h.rid h.salt i c)))
variable (t : Task G) (h : Record G) (o : Party G → PartyState G) (T : Seeds G)
/-- The value at 0 through the points of the masks that the f + 1 least honest signers hold, modulo P and modulo q. -/
def maskAt (n : ℕ) : Twin := secretOf t.signers t.f (fun j _ => t.plan.nonceMask t j (o j)) .keyMask n
/-- P times the error of the rounding at coefficient k of pair c, for the sum e of the dithers. -/
def slip (e : Pair) (c k : ℕ) : ℤ := let n := 2816 * c + k; let x := maskAt t o n
  (((Moulin.P : ℤ) * ((h.log.roundingSum t n).val + x.2.val) - q * ((if k < 1280 then (t.row.lift1 : Fp) else t.row.lift2) * x.1).val - flat e k : ℤ) :
    ZMod (Moulin.P * q)).valMinAbs
/-- The seeds u meet the hashes of round 2 for pair c. -/
def Meets (c : Fin 64) (u : Party G → Dig) : Prop := ∀ i ∈ t.rounders, (h.seeds i)[(places t i).idxOf c]? = some (T i c (u i)).1
/-- Pair c is far: under all seeds that meet the hashes, some coefficient errs by more than twice the bound of the audit. -/
def Far (c : Fin 64) : Prop := ∀ u, Meets t h T c u → ∃ k < (2816 : ℕ),
  4 * (8027 * (2816 * t.audits * #t.rounders) * Moulin.P ^ 2) < 500 * slip t h o (∑ i ∈ t.rounders, (T i c (u i)).2) c k ^ 2
/-- The batch has at least s far pairs, and the share of pairs that are not audited is at most p. -/
def Committed.spoiled (q : Party G → Desk G V) (p : ℝ) (s : ℕ) (e : Committed G) : Prog (Oracle G) (Oracle.Ans G) Prop :=
  (fun T => (e.t.attempts : ℝ) ≤ p * e.t.candidates ∧
    s ≤ #{c : Fin 64 | c.1 < e.t.candidates ∧ Far e.t e.h (fun j => (early' q e.c j).elim ⟨0, 0, 0⟩ (·.own)) T c}) <$> e.h.table
/-- The chance that a batch whose number meets P reaches the commit point with at least s far pairs. -/
def slips (dec : Reader G) (B : Cheaters D) (n : ℕ) (P : ℕ → Prop) (p : ℝ) (s : ℕ) : ℝ := (model D).adv (.random (Oracle.law G)) G.corrupt
  (fun y g => (fun l => ∃ x ∈ l, x) <$> (y.1.2.filter (P ·.h.no)).mapM (Committed.spoiled (fun i => (g.state i).2) p s)) (B.audited dec n)
/-- For each batch, and for all batches together. -/
def AuditBinds : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n M (v : Gains) (p : ℝ) s, G.Ok → Reads D dec → Grows v → 0 ≤ p →
  v.Bounds Threshold.Move.isOracle (B.audited dec n) → Common.Sends Threshold.Move.isOracle (B.audited dec n) M →
  v.Bounds marked (B.opened dec n) → Common.Sends marked (B.opened dec n) M →
  let e := max 0 (v.search 1 (own G M) (1 / 2 ^ 513)) + (v.collide 1 (own G M) (1 / 2 ^ 384) + v.collide 1 (own G M) (1 / 2 ^ 512))
  (∀ k, slips dec B n (· = k) p s ≤ p ^ s + 1 / 2 ^ 40 + e) ∧ slips dec B n (fun _ => True) p s ≤ n * (p ^ s + 1 / 2 ^ 40) + e
/-- The same for cheaters that are one classical or quantum program with caps. -/
def AuditBindsAlone : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (A : Rogue D) m v (p : ℝ) s, G.Ok → Reads D dec → Capped A m v → 0 ≤ p →
  let c := own G (m + coordMoves G n) + coordCalls G n
  let e := max 0 (v.search 1 c (1 / 2 ^ 513)) + (v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512))
  let a (P : ℕ → Prop) := (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => (fun l => ∃ x ∈ l, x) <$> (y.1.2.filter (P ·.h.no)).mapM
    (Committed.spoiled (fun i => (g.state i).2) p s)) ((coordinating call (fun _ => sample (unif Dig)) (auditedCode dec n)).run A)
  (∀ k, a (· = k) ≤ p ^ s + 1 / 2 ^ 40 + e) ∧ a (fun _ => True) ≤ n * (p ^ s + 1 / 2 ^ 40) + e
/-- The share of pairs that are not audited. -/
def Share : Prop := ∀ (G : Setup) S key K, let t : Task G := .batch S key K
  t.Ok → (t.attempts : ℝ) ≤ 4 / 5 * t.candidates ∧ (t.slots = 0 → (t.attempts : ℝ) ≤ 1 / 2 * t.candidates)
/-- Let pair c be not far, and let x be an integer that is z plus the mask modulo P. The mask modulo q, the sum of the rounding messages and the rounding of z give an integer y,
where P y is q Λ x plus the dithers, up to the error σ within twice the bound and a half of P. -/
def NearIfNotFar : Prop := ∀ (G : Setup) (t : Task G) h o (T : Seeds G) (c : Fin 64), ¬ Far t h o T c → ∃ u, Meets t h T c u ∧ ∀ k < (2816 : ℕ), ∀ (z : Fp) (x : ℤ),
  let n := 2816 * c.1 + k; let Λ : ℕ := if k < 1280 then t.row.lift1 else t.row.lift2; let e := ∑ i ∈ t.rounders, (T i c (u i)).2; let σ := slip t h o e c k
  (x : Fp) = z + (maskAt t o n).1 → 500 * σ ^ 2 ≤ 4 * (8027 * (2816 * t.audits * #t.rounders) * Moulin.P ^ 2) ∧
    ∃ y : ℤ, (y : Fq) = (maskAt t o n).2 + h.log.roundingSum t n + ((-(q * Λ) * z : Fp).valMinAbs : ℤ) ∧ 2 * |Moulin.P * y - q * Λ * x - flat e k - σ| ≤ Moulin.P
/-- A control on bare values: for each batch, record and pair, one table of seeds makes the pair far though seeds meet the hashes, and another table leaves it not far. -/
def EitherWay : Prop := ∀ (G : Setup) S key K (h : Record G) o (c : Fin 64), let t : Task G := .batch S key K
  G.Ok → t.Ok → c.1 < t.candidates → (∀ i, h.seeds i = (places t i).map fun _ => 0) → ∃ T T' : Seeds G, (Meets t h T c 0 ∧ Far t h o T c) ∧ ¬ Far t h o T' c
/-- Party i adds δ modulo q to value n₀ of its rounding message. -/
def bump (h : Record G) (i : Party G) (n₀ : ℕ) (δ : Fq) : Record G :=
  { h with log := { h.log with rounds := h.log.rounds.modify 2 fun y =>
    (update y.1 i { y.1 i with toCoordinator := (y.1 i).toCoordinator + ofQ fun n => if n = n₀ then δ else 0 }, y.2) } }
/-- A control on a message: at a table whose hashes fix the dithers, one rounding party makes a pair far by adding 2^20 to one value, unless it was far before. -/
def OneFalseValue : Prop := ∀ (G : Setup) S key K (h : Record G) o (T : Seeds G) (c : Fin 64) i, let t : Task G := .batch S key K
  G.Ok → t.Ok → i ∈ t.rounders → 2 < h.log.rounds.length → (∀ u u', Meets t h T c u → Meets t h T c u' → ∀ j ∈ t.rounders, (T j c (u j)).2 = (T j c (u' j)).2) →
  Far t h o T c ∨ Far t (bump h i (2816 * c + 0) ((2 ^ 20 : ℕ) : Fq)) o T c
/-- Without the log, the code for one program is that of `Identify/Alone`. -/
def SameCode : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec n (z : Start D), (fun y => (y.1.1, y.2)) <$> auditedCode dec n z = (fun y => (y.1, y.2.read)) <$> coordCode dec n z
end MoulinMajority.Sealed.Identify
