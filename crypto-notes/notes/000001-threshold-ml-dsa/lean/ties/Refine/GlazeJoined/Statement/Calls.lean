import Refine.GlazeJoined.Statement.Steps
import Refine.Glaze.Statement.Parts.Nonce
import Rust.GlazeJoinedSign.Funs
/-! # The calls of a signer and of the coordinator compute the steps -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R real pkDecode expandA w1Encode)
open Mldsa (par used)
open Glaze (F Runs Words64 Small Ints Vec cshake digest fp fourOf ip text strs pairs setOf latentOf fixedOf)
open Glaze.Steering (File)
open Glaze.Dealer (Matrix KeyIs)
open Glaze.Nonce (restOf KeyIn)

/-! ## Rust's values as those of the text -/

def formOf (f : form.Form) : ℕ × ℕ := (f.kind.val, f.level.val)
variable (g : keys.Group) (A : Matrix g.public.format) (Φ : File)
def setting : Setting := let r := g.row; let x := followOf r
  { number := r.core.number.val, T := r.core.t.val, signers := r.core.signers.val, n := r.core.n.val, l := (par (setOf r.core.format)).l
    per := r.core.per_block.val, secret := secretOf r.form, form := formOf r.form, L := layoutOf r.form, row := numbers r, level := level r
    scale := scaleOf r, inverse := x.inverse, lift := Glaze.roundedUp (x.square / 2 + x.Ct) 40, halfT := Glaze.roundedUp x.t 25
    tr := bytes g.public.tr.val, group := bytes g.digest.val, sn := bytes g.«name».val, record := record r
    S := steerKey r g.public A, file := Φ }
def keyWith (K : keys.Key) (nonce : List ℤ → Glaze.Flow → ℕ → Option (Glaze.Nonce × ℕ)) : Key :=
  ⟨K.id.val, K.row.val, formOf K.form, K.share.val.map ip, K.scale.val, ip K.tested.kappa, (K.tested.bound.1.val, K.tested.bound.2.val),
    strs K.pairs.val, nats K.set.val, bytes K.group.val, nonce⟩
def keyOf (K : keys.Key) : Key := keyWith K (Glaze.Nonce.build (restOf K.tested) A 4092)
/-- The keys of party i with the members of the set, its own among them, are not zero and differ, and its own key differs from all others. -/
def Apart (pairs : List Bytes) (set : List ℕ) (i : ℕ) : Prop := (∀ j < pairs.length, j ≠ i → pairs[j]! ≠ pairs[i]!) ∧
  let x := (set.filter (· < pairs.length)).map (pairs[·]!); zeros 32 ∉ x ∧ x.Nodup
def readyOf (r : pool.Ready) : Ready :=
  ⟨bytes r.sid.val, bytes r.last.val, bytes r.toss.val, nats r.set.val, r.party.val, bytes r.group.val, bytes r.«name».val, r.blocks.val,
    r.per_block.val, r.e.val.map fp, r.mu.val.map fourOf, r.own_links.val.map fourOf, r.links.val.map fourOf, owned r.nodes.val,
    r.ties.val.map fourOf, strs r.seeds.val, owned r.caps.val, owned r.leaves.val, fourOf r.nu⟩
def drawnOf (c : sign.Committed) : List Drawn := c.drawn.val.map fun x => ⟨x.y.val.map ip, latentOf x.latent, x.radius.val, fixedOf x.fixed⟩
def boundOf (b : sign.Bound) : Bound := ⟨bytes b.digest.val, bytes b.content.val, bytes b.mu.val⟩
/-- No call in the plain kind reaches the state of the tossed kind. -/
def phaseOf : sign.Block → Phase
  | .Fresh => .fresh
  | .Committed c => .committed (drawnOf c) (text c.seed.val)
  | .Bound c b => .bound (drawnOf c) (text c.seed.val) (boundOf b)
  | .Scored c b s => .scored (drawnOf c) (text c.seed.val) (boundOf b) ⟨strs s.c_tilde.val, s.live.val, s.scores.val.val.map fp⟩
  | .Proved c => .proved ⟨c.y.val.val.map ip, bytes c.content.val, c.attempt.val, bytes c.c_tilde.val, c.scores.val.map fp, text c.seeds⟩
  | .Tossed _ | .Spent => .spent
def signerOf (s : sign.Signer) : Signer :=
  ⟨s.pool.map fun p => ⟨readyOf p.ready, p.place.val, p.state.val.map phaseOf⟩, s.last.map (bytes ·.val)⟩
def abortOf : sign.Abort → Abort
  | .Malformed => .malformed | .Coordinator => .coordinator | .Proof => .proof | .Nobody => .nobody | .Key => .key | .Bytes => .bytes | .Gates => .gates
def outcome {α : Type} (f : α → Bytes) : core.result.Result α sign.Abort → Except Abort Bytes | .Ok x => .ok (f x) | .Err e => .error (abortOf e)

/-! ## Premises, which the calls of Statement/Keys and Statement/Pool give -/

/-- u_0 is given just where the key of the row is recentred and not on groups, with l + k polynomials and entries below 2^36. -/
def CentreFits (r : rows.Row) (u : Option (List Ints)) : Prop := (u.isSome ↔ r.core.t.val < r.core.n.val ∧ 13 ≤ r.core.t.val ∧ groupSize r = 0) ∧
  ∀ x ∈ u, x.length = Glaze.Dealer.polys r.core ∧ ∀ a ∈ x, Small 36 (ip a)
/-- The group stands on a row in the plain kind, with its numbers, its samplers, the name of its key and a table for the file Φ. -/
structure Made [Ext] : Prop where
  (row : IsRow g.row ∧ Plain g.row.form) (follows : Follows g.row g.follows) (key : KeyIs g.public.format g.public A ∧ KeyFits g.row g.public)
  (named : bytes g.digest.val = digest cshake "glaze/pool-group" [text g.public.pk])
  (steers : SteersAs g.steering (steerKey g.row g.public A) Φ g.row.core.signers.val)
  (samplers : glaze.nonce.Samplers.new g.follows.score = .ok g.samplers) (centre : CentreFits g.row (g.centre.map (·.val)))
/-- The claims on a signer ask this of a key at the row r. No key check, test on the length of the rest or test on pair keys is part of it, so some key whose share, rest and pair keys are zero meets it. The set of the key rises below N, share and kappa are short, and its values lie in the ranges of the nonce. -/
structure Tested (r : rows.Row) (K : keys.Key) : Prop where
  (set : (nats K.set.val).Pairwise (· < ·) ∧ ∀ i ∈ K.set.val, i.val < r.core.n.val)
  (share : K.share.length = Glaze.Dealer.polys r.core ∧ ∀ x ∈ K.share.val, Small 20 (ip x)) (kappa : Small 15 (ip K.tested.kappa))
  (rest : K.scale.val = scaleOf r ∧ K.tested.rest.scale = K.scale ∧ K.tested.l.val = (par (setOf r.core.format)).l)
  (variances : pairs (K.tested.variances.val ++ [K.tested.wide]) = (variances r).map fun v => (v.1 - 16 ^ 2 * v.2, v.2))
  (range : KeyIn (par (setOf r.core.format)).l (par (setOf r.core.format)).k (restOf K.tested))
/-- The lists of a pool have their lengths, at the places that its party reads, and its words are below P. -/
structure Shaped (Γ : Setting) (r : pool.Ready) : Prop where
  (blocks : r.blocks.val ≤ 2 ^ 16 ∧ r.seeds.length = r.blocks.val ∧ r.caps.length = r.blocks.val ∧ r.leaves.length = r.blocks.val)
  (leaves : ∀ x ∈ r.leaves.val, x.length = Γ.per * Γ.L.block.hash)
  (quartets : let G := (r.blocks.val * Γ.per + 3) / 4; r.e.length = 4 * G ∧ r.mu.length = G ∧ r.own_links.length = G ∧ r.links.length = G)
  (places : r.nodes.length = r.set.length ∧ r.ties.length = r.set.length ∧ ∀ l ∈ verified ((nats r.set.val).idxOf r.party.val) r.set.length Γ.T,
    r.nodes.val[l]!.length = Γ.L.block.hash * r.blocks.val)
  (words : Words (r.e.val ++ (r.nu :: r.mu.val ++ r.own_links.val ++ r.links.val ++ r.ties.val).flatMap (·.val)))

/-! ## The signer -/

abbrev Seed := Std.Array U8 32#usize
/-- The calls of the plain kind. The three calls that only the tossed kind serves are not among them. -/
inductive Ask
  | take (r : pool.Ready) | retire (b : Usize) | commit (msg : Slice U8) (u : Seed) | reveal (msg : Slice U8) (a : sign.Approval)
  | score (msg : Slice U8) (u : Seed) | prove (msg : Slice U8) (u : Seed) | answer (msg : Slice U8)
def Ask.call : Ask → Call
  | .take r => .take (readyOf r) | .retire b => .retire b.val | .commit m u => .commit (bytes m.val) (bytes u.val)
  | .reveal m a => .reveal (bytes m.val) (bytes a.key.val) (nats a.set.val) (bytes a.message.val)
  | .score m u => .score (bytes m.val) (bytes u.val) | .prove m u => .prove (bytes m.val) (bytes u.val) | .answer m => .answer (bytes m.val)
/-- A pool with the name of the group has its shape, and strings have under 2^32 bytes. Nothing else is asked. -/
def Ask.Ok (Γ : Setting) : Ask → Prop
  | .take r => bytes r.«name».val = Γ.sn → r.per_block.val = Γ.per → Shaped Γ r
  | .retire _ => True
  | .reveal m a => m.length < 2 ^ 32 ∧ a.message.length < 2 ^ 32
  | .commit m _ | .score m _ | .prove m _ | .answer m => m.length < 2 ^ 32
def Ask.run [Ext] (s : sign.Signer) : Ask → Result (Except Abort Bytes × sign.Signer) :=
  let told (x : Result (core.result.Result (Vec U8) sign.Abort × sign.Signer)) := do let (r, s') ← x; pure (outcome text r, s')
  let done (x : Result (core.result.Result Unit sign.Abort × sign.Signer)) := do let (r, s') ← x; pure (outcome (fun _ => []) r, s')
  fun
  | .take r => done (s.take r) | .retire b => done (s.retire b) | .commit m u => told (s.commit m u) | .reveal m a => told (s.reveal m a)
  | .score m u => told (s.score m u) | .prove m u => told (s.prove m u) | .answer m => told (s.answer m)
abbrev Event := Call × Except Abort Bytes
/-- The signer after these calls from Signer::new, oldest first, on any bytes and in any order, with refused calls among them. -/
inductive After [Ext] (Γ : Setting) (K : keys.Key) : List Event → sign.Signer → Prop
  | new {s} : sign.Signer.new ⟨g⟩ K = .ok s → After Γ K [] s
  | step {h s a r s'} : After Γ K h s → a.Ok Γ → Ask.run s a = .ok (r, s') → After Γ K (h ++ [(a.call, r)]) s'
/-- The group is made, and a key that serves it meets Tested at its row. -/
def Premises [Ext] (K : keys.Key) : Prop :=
  Words64 ∧ Made g A Φ ∧ ((keyOf g A K).Serves (setting g A Φ) → Tested g.row K)

/-- **Each call of a signer computes its step.** A new signer holds nothing. At each state that calls reach, each call on any bytes within Ask.Ok
never panics (debug assertions are off), ends just if the step has a value, and then gives its reply or refusal and its next state. The key stays. -/
def Signs : Prop := ∀ [Ext] g A Φ K, Premises g A Φ K → let Γ := setting g A Φ
  sign.Signer.new ⟨g⟩ K ⦃ s => signerOf s = ⟨none, none⟩ ⦄ ∧ ∀ h s, After g Γ K h s →
    sign.Signer.impl.key s = .ok K ∧ s.into_key = .ok K ∧ ∀ a : Ask, a.Ok Γ →
      Runs (a.run s) ((signerOf s).step cshake Γ (keyOf g A K) a.call) fun r y => r.1 = y.1 ∧ signerOf r.2 = y.2
/-- The step and the block of a call that replied. -/
def Event.reply : Event → Option (ℕ × ℕ) := let b (m : Bytes) := number ((m.drop 8).take 4); fun
  | (.commit m _, .ok _) => some (0, b m) | (.reveal m .., .ok _) => some (1, b m) | (.score m _, .ok _) => some (2, b m)
  | (.prove m _, .ok _) => some (3, b m) | (.answer m, .ok _) => some (4, b m) | _ => none
def Event.Takes : Event → Prop | (.take _, .ok _) => True | _ => False
/-- **Each step of a block replies once and in turn.** After the last pool was taken, the replies on a block are the first steps in their order,
and Reveal replied on an approval for the key and its set. Statement/Rules has refusals and gates. -/
def Once : Prop := ∀ [Ext] g A Φ K, Premises g A Φ K → ∀ h₀ e h s, After g (setting g A Φ) K (h₀ ++ e :: h) s → e.Takes → (∀ x ∈ h, ¬ x.Takes) →
  (∀ b, ((h.filterMap Event.reply).filter (·.2 = b)).map (·.1) <+: [0, 1, 2, 3, 4]) ∧
  ∀ m key set M y, (.reveal m key set M, .ok y) ∈ h → key = bytes K.group.val ∧ set = nats K.set.val

/-! ## The coordinator -/

def deskOf (b : coordinator.Block) : Desk :=
  ⟨bytes b.pool.sid.val, nats b.pool.set.val, b.block.val, strs b.cms.val, owned b.sums.val, b.tree.val.map (strs ·.val), text b.seeds,
    bytes b.mu.val, b.picks.val.map (·.map pickOf), b.scores.val.map (·.val.map fp)⟩
abbrev Replies := Slice (Vec U8)
/-- Picks have the shape that steer gives. -/
def PicksOk (Γ : Setting) (x : Vec (Option steer.Pick)) : Prop :=
  x.length < 2 ^ 32 ∧ ∀ y ∈ x.val, ∀ z ∈ y, (pickOf z).Ok Γ.S.P.l Γ.S.P.k
/-- The blocks that calls reach. -/
inductive Kept [Ext] (Γ : Setting) : coordinator.Block → Prop
  | new {p b x d} : coordinator.Block.new g p b x = .ok (some d) → Kept Γ d
  | seeds {d M x r d'} : Kept Γ d → M.length < 2 ^ 32 → x.length < 2 ^ 32 → d.take_seeds M x = .ok (r, d') → Kept Γ d'
  | picks {d x r d'} : Kept Γ d → PicksOk Γ x → d.score_request x = .ok (r, d') → Kept Γ d'
  | scores {d x r d'} : Kept Γ d → (∀ y ∈ x.val, y.length < 2 ^ 32) → d.take_scores x = .ok (r, d') → Kept Γ d'
/-- **Each call of the coordinator computes its function**, on any replies of under 2^32 bytes, and never panics. -/
def Coordinates : Prop := ∀ [Ext] g A Φ, Words64 → Made g A Φ → let Γ := setting g A Φ
  (∀ p b, coordinator.commit_request p b ⦃ r => text r = head (bytes p.sid.val) b.val ⦄) ∧
  (∀ (p : pool.Public) b (x : Replies), coordinator.Block.new g p b x ⦃ r => r.map deskOf =
    if p.set.length = Γ.signers then Desk.start cshake Γ (bytes p.sid.val) (nats p.set.val) b.val (owned x.val) else none ⦄) ∧
  ∀ d, Kept g Γ d → let D := deskOf d
    d.reveal_request ⦃ r => text r = D.revealRequest cshake ⦄ ∧ d.passing ⦃ r => nats r.val = D.passing Γ ⦄ ∧
    d.call ⦃ r => r.map (·.val) = D.call Γ ⦄ ∧
    (∀ x, PicksOk Γ x → d.score_request x ⦃ r => (text r.1, deskOf r.2) = D.scoreRequest Γ (x.val.map (·.map pickOf)) ⦄) ∧
    (∀ k, d.steer k ⦃ r => r.map pickOf = D.pick cshake Γ k.val ⦄ ∧ d.prove_request k ⦃ r => text r = D.proveRequest k.val ⦄) ∧
    ∀ x : Replies, (∀ y ∈ x.val, y.length < 2 ^ 32) → d.take_scores x ⦃ r => (r.1, deskOf r.2) = D.takeScores Γ (owned x.val) ⦄ ∧
      d.answer_requests x ⦃ r => r.map (owned ·.val) = D.answerRequests Γ (owned x.val) ⦄ ∧
      (∀ M : Slice U8, M.length < 2 ^ 32 → x.length < 2 ^ 32 → d.take_seeds M x ⦃ r => (r.1, deskOf r.2) = D.takeSeeds cshake Γ (bytes M.val) (owned x.val) ⦄) ∧
      ∀ k, d.combine k x ⦃ r => r.map text = D.combine Γ A (text g.public.pk) (g.centre.map (·.val.map ip)) k.val (owned x.val) ⦄
/-- **FIPS 204 rejects no signature that combine gives** on a pick of steer for the message M, whatever the parties sent, if A is the matrix
of the public key. Verify has no value if a sampler passes its bound. -/
def Accepted : Prop := ∀ [Ext] g A Φ, Words64 → Made g A Φ → let Γ := setting g A Φ; let pk := text g.public.pk
  A ∈ expandA Γ.S.P real used (pkDecode Γ.S.P pk).1 → ∀ d, Kept g Γ d → ∀ (k : Usize) x σ M cells,
    (deskOf d).picks[k.val]?.join = steer Γ.S Φ (Γ.mu M) cells Γ.signers → (∀ y ∈ x.val, y.length < 2 ^ 32) → d.combine k x = .ok (some σ) →
    ∀ v ∈ Fips204.verify Γ.S.P real used pk M (text σ) [], v = some true

end Refine.GlazeJoined
