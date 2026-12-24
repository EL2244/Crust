import MoulinMajority.Sealed.Identify.Progress
import MoulinMajority.Sealed.Proof.CoreRel
/-! # The steps of the proofs on true values of a batch and on progress -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (Room)
open MoulinMajority.Correct (offset assemble)
open Moulin.Proof.Box (Ora X)
open scoped BigOperators
variable {G : Setup} {V α : Type} {D : Form G V}

/-! ## Over ideal channels -/
/-- The public outputs on the transcript d. -/
def toldOf (d : Transcript G) : ℕ → Option (ℕ → Fp) := (((honest d.task.signers).head?.bind fun j =>
  match (d.task.plan.party d.task j).after d.gots with | .done κ => some κ.revealed | _ => none).getD fun _ => none)
/-- Each honest signer passed the commit point on the transcript d, held h before it, and has a later run with the points o. -/
def SitsAt (z : GameState G) (d : Transcript G) (h : Party G → PartyState G) (o : Party G → OutputShares) : Prop :=
  (∃ S key K, d.task = .batch S key K) ∧ d.task.Ok ∧ ∀ j ∈ d.task.signers \ G.corrupt,
    (∃ a ∈ z.1.runs, a.party = j ∧ a.transcript = d ∧ a.result.isSome ∧ z.1.own a = h j) ∧
    ∃ b ∈ z.2.runs, b.party = j ∧ b.own.2 = o j ∧ b.transcript.task = d.afterCommit.task ∧ d.afterCommit.past <:+ b.transcript.past
def partOf (d : Transcript G) (h : Party G → PartyState G) (τ : ℕ) : Both Fq := let t := d.task; let r := rounded t (shownBy t (toldOf d) (fun j => (h j).received true j) τ) 0
  both (fun k => ∑ i ∈ t.rounders, (t.plan.roundingMessage t i (h i) (2816 * Correct.roundingPair d τ + k)).2) + (modq r.1, modq r.2)
theorem shownBy_congr {t : Task G} {told τ} {x x' : Party G → Vals} (h : ∀ j ∈ t.signers \ G.corrupt, x j = x' j) : shownBy t told x τ = shownBy t told x' τ :=
  funext fun k => by simp only [shownBy]; rw [total_congr (v := fun j _ => x j) (v' := fun j _ => x' j) (x := .keyMask) (x' := .keyMask) h]
def FollowsAt (d : Transcript G) (h : Party G → PartyState G) (x : OutputShares) : Prop := let t := d.task
  Shaped t.row x (toldOf d) ∧ (Rounds t → ∀ τ, toldOf d τ ≠ none → let e := ∑ i ∈ t.rounders, (h i).dither (Correct.roundingPair d τ)
    ∃ u y : Pair, both (fun k => (x (.nonce τ) k).1) = modP u ∧ (∃ (β : Block) (i : Fin 4), u = Proof.slice β.nonce i) ∧
      both (fun k => (x (.nonce τ) k).2) + partOf d h τ = (modq y.1, modq y.2) ∧
      Close t.row.sc1 (#t.rounders + 1) u.1 e.1 y.1 ∧ Close t.row.sc2 (#t.rounders + 1) u.2 e.2 y.2)
def astray (z : GameState G) : Prop := ∃ d h o, SitsAt z d h o ∧ ¬ FollowsAt d h (secretOf d.task.signers d.task.f o)
def FollowsBelow : Prop := ∀ (G : Setup) (α : Type) (A : Adversary G α), G.Ok → (gameOn fun _ z => pure (decide (astray z))).chance A ≤ checkError G
/-- On the values x and the public part, attempt τ has no pick, is refused, or gives no valid signature on m. -/
def missCode (t : Task G) (key : KeyInfo) (x : OutputShares) (part : Both Fq) (τ : ℕ) (m : Bytes) : X Prop := do
  let A ← call (Ora.a key.rho); let mu ← digest hash (key.pk A) m
  let y := both (fun k => (x (.nonce τ) k).2) + part; let wt := enc' 14 (A.app y.1 + y.2)
  let some p ← pickOffset t.row hash A mu wt | pure True
  let ok ← KeyOnly.accepts hash 55 (key.pk A) m (assemble (key.pk A) wt p (y.1 + offset p.k + scale p.c fun k => (x .key k).2))
  pure ¬ ((∑ j ∈ range 120 with Admitted t.row (testShare t (masked x) p.c τ x) j, (x (.noise τ) (1 + j)).1) = 1 ∧ ok)
/-- A batch run of the session I has passed, and its identifier and first salt carry the tag. -/
def Tagged (tag : Dig → Dig → Prop) (w : World G) (I : SessionId G) : Prop := ∃ a ∈ w.runs, a.transcript.sid = some I ∧ a.result.isSome ∧
  (∃ S key K, a.transcript.task = .batch S key K) ∧ tag (a.transcript.reply 1).sid (a.transcript.reply 2).sid
/-- At least k sessions carry the tag, and each misses on m at its least attempt. -/
def AllMiss (g : Oracles) (z : GameState G) (tag : Dig → Dig → Prop) (m : Bytes) (k : ℕ) : Prop :=
  k ≤ #{I ∈ (z.1.runs.filterMap (·.transcript.sid)).toFinset | Tagged tag z.1 I} ∧ ∀ I, Tagged tag z.1 I → ∃ d h o S key K τ, d.sid = some I ∧ SitsAt z d h o ∧
    d.task = .batch S key K ∧ Rounds d.task ∧ (∃ j, (j, key) ∈ z.2.reports) ∧ (List.range 32).find? (toldOf d · ≠ none) = some τ ∧
    fixed g (missCode d.task key (secretOf d.task.signers d.task.f o) (partOf d h τ) τ m) = .pure True
def MissBelow : Prop := ∀ (G : Setup) (α : Type) (last : α → GameState G → X Bool) (A : Adversary G α) (tag : ℕ → Dig → Dig → Prop) m n k j N R r (ρ ε : ℝ), G.Ok → j ≤ k →
  0 < ρ → 0 ≤ ε → Live.FailsFit (.ofReal ρ) (.ofReal ε) → Law.Calls (fun _ => true) (A ()) N → Law.Calls (· matches .start ..) (A ()) R → Law.Calls startsKey (A ()) r →
  (∀ g a z, fixed g (last a z) true ≠ 0 → ∃ I ∈ powersetCard k (range n), ∀ J ∈ powersetCard j I, AllMiss g z (fun rid s => ∃ i ∈ J, tag i rid s) m j) →
  (gameOn last).chance A ≤ missBound G n k j N R r ρ ε

/-! ## Salts from a table -/
abbrev Salts (n : ℕ) := Fin n → Dig → Dig
def Salts.at {n : ℕ} (s : Salts n) (i : ℕ) (rid : Dig) : Dig := if h : i < n then s ⟨i, h⟩ rid else 0
abbrev Asked := List (ℕ × Dig)
/-- The program kept, where salt number i of a batch with the identifier rid is s i rid. It also gives the points that it read. -/
def Cheaters.salted (dec : Reader G) (B : Cheaters D) (n : ℕ) (s : Salts n) : Threshold.Adversary (layered D) (Logged G × Asked) := fun z =>
  let p : Coordinator D _ := do
    let a ← askCorrupt {}; pure (a.key, ← lifetimeKept dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
  (fun y => ((((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.1.2.2), y.1.2.read), y.2.2)) <$> (p.run {}).serve (fun
    | .inl x, u => .ask x fun y => .ret (y, u)
    | .inr x, u => do
      let y ← B.act x u.1
      pure (x.2.salt.elim (y.1, y.2, u.2) fun v => ({ y.1 with salt := s.at v.h.no v.h.rid }, y.2, (v.h.no, v.h.rid) :: u.2))) (B.first z, ([] : Asked))
abbrev advOf (W : Goal (layered D) α) (A : Threshold.Adversary (layered D) α) : ℝ := (model D).adv (.random (Oracle.law G)) G.corrupt W A
/-- Fresh salts are the values of a uniform table. -/
def FromTable : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n (W : Goal (layered D) (Logged G)),
  advOf W (B.kept dec n) ≤ 𝔼 s : Salts n, advOf (fun y => W y.1) (B.salted dec n s)
/-- The counts of calls carry over. -/
def SaltedCalls : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n s z o q, Law.Calls o (B.kept dec n z) q → Law.Calls o (B.salted dec n s z) q
def keysAsked (D : Form G V) : Pick D (Logged G × Asked) (List KeyInfo × Asked) := fun y _ b => (b.log.pub.1, y.2)
/-- A batch run whose first salt is the value of the table at a point that was not read. -/
def Stray {n : ℕ} (s : Salts n) (Q : Asked) (w : World G) : Prop := ∃ a ∈ w.runs, ∃ i < n, (i, (a.transcript.reply 1).sid) ∉ Q ∧
  (a.transcript.reply 2).sid = s.at i (a.transcript.reply 1).sid
def strays (dec : Reader G) (B : Cheaters D) (n : ℕ) (s : Salts n) : ℝ :=
  (gameOn fun y z => pure (decide (Stray s y.2 z.1))).chance ((unlayerBy D (keysAsked D)).run (B.salted dec n s))
def Strays : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n, G.Ok → 𝔼 s : Salts n, strays dec B n s ≤ n * G.maxRuns / 2 ^ 512

/-! ## On the machines -/
def Outcome.fails (q : Party G → Desk G V) (m : Bytes) : Outcome G → X Prop
  | .load .. => pure False
  | .phase t c p .. => (firstLive q t c).elim (pure False) fun τ => missCode t p.key (whole q t c) (truePart q t c τ) τ m
def Outcome.Tags (pub : List KeyInfo) (q : Party G → Desk G V) (u : Task G) (rid salt : Dig) : Outcome G → Prop
  | .load .. => False
  | .phase t c p .. => t = u ∧ (∃ S K, t = .batch S p.key K) ∧ Stands pub q t c ∧ Rounds t ∧
      ∀ j ∈ t.signers \ G.corrupt, ∀ a ∈ (q j).procs (c j), a.rid = rid ∧ (a.past.getLastD {}).sid = salt
def missGoal (m : Bytes) (k : ℕ) : Goal (layered D) (Logged G) := fun y g => (fun l => k ≤ l.countP (decide ·) ∧ Budget g.log) <$>
  (y.1.2.mapM (Outcome.misses (fun i => (g.state i).2) m)).via fun z => .ask (.inl z) .ret
/-- k batches with different numbers of salts, and different tasks or identifiers, stand and miss on their true values. -/
def labelled {n : ℕ} (s : Salts n) (m : Bytes) (k : ℕ) : Goal (layered D) (Logged G × Asked) := fun y g => let q (i : Party G) := (g.state i).2
  (fun l : List (Outcome G × Prop) => Budget g.log ∧ (y.2.map (·.1)).Nodup ∧ ∃ I ∈ powersetCard k (range (n - 1)), ∃ (u : ℕ → Task G) (rid : ℕ → Dig), Set.InjOn (fun i => (u i, rid i)) I ∧
    ∀ i ∈ I, (i, rid i) ∈ y.2 ∧ ∃ x ∈ l, x.2 ∧ Outcome.Tags g.log.pub.1 q (u i) (rid i) (s.at i (rid i)) x.1) <$>
  (y.1.1.2.mapM fun e : Outcome G => (e, ·) <$> Outcome.fails q m e).via fun z => .ask (.inl z) .ret
def Labels : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n s m k M (v : Gains), G.Ok → Reads D dec → Grows v →
  v.Bounds Threshold.Move.isOracle (B.salted dec n s) → Common.Sends Threshold.Move.isOracle (B.salted dec n s) M →
  advOf (fun y => missGoal m k y.1) (B.salted dec n s) ≤ advOf (labelled s m k) (B.salted dec n s) + (v.collide 1 (own G M) (1 / 2 ^ 384) + v.collide 1 (own G M) (1 / 2 ^ 512))
def CarriesMiss : Prop := MissBelow → ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n s m k j q n₀ M₀ S₀ r M (ρ ε : ℝ), G.Ok → j ≤ k →
  Room D.driver n₀ M₀ S₀ M → Law.Calls startsKey D.driver r → Reported D → 0 < ρ → 0 ≤ ε → Live.FailsFit (.ofReal ρ) (.ofReal ε) →
  (∀ z, Law.Calls Threshold.Move.isOracle (B.salted dec n s z) q) → Common.Sends Threshold.Move.isOracle (B.salted dec n s) M → let c := n₀ + own G M
  advOf (labelled s m k) (B.salted dec n s) ≤ missBound G (n - 1) k j (q + c + moves M₀ M) (S₀ + min G.n 128 * M) r ρ ε + strays dec B n s + addedTerm (.counted q) G c M
/-- What the relation of the core gives for a batch that stands: one transcript d of the game, which is that of each honest signer with the first reply
of the session. -/
def Seats' (w : Core.Both D) (t : Task G) (c : Party G → ℕ) : Prop := ∃ d h o root rid, d.task = t ∧ w.B.roots.lookup rid = some (t, root) ∧
  d.past.getLast? = some (Core.firstReply root rid) ∧ SitsAt w.z d h o ∧ ∀ j ∈ t.signers \ G.corrupt, ∃ a ∈ (w.S.desk j).procs (c j), a.rid = rid ∧
    ∃ b ∈ a.memory.batch, b.own = h j ∧ d = Core.rooted (Core.firstReply root rid) b.transcript ∧ d.reply 2 = a.past.getLastD {} ∧ ∃ e ∈ a.memory.phases 0, e.own = o j
end MoulinMajority.Sealed.Identify
