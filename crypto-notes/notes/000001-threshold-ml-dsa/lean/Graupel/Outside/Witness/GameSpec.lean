import Graupel.Outside.Statement.Claim
import Graupel.Witness.RunSpec
import Graupel.Witness.CorrectSpec
/-! # Outside evaluators: the premises can be met, the game can be played and won, and TrueBytes needs (V)

The programs below are adversaries of the game with light signers: an honest coordinator, a forger with unbounded time, and a
coordinator that works with a corrupt evaluator. No evaluator is written out as a program, and no claim gives a rate of
signing. The attacks that read the key from untrue bytes are not stated, so no control shows the bound on
forgery failing without (V). -/
noncomputable section
namespace Graupel.Outside.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (commitmentIn openerIn batchIn sharesIn unmask request Opens)
open Form (Query toss)

/-! ## The premises -/
/-- An evaluator of Graupel's game in three parts. The rest is the whole block, and the bound is the verdict of its test. -/
def split (E : Evaluator) : Parts :=
  ⟨E.Block, Prop, fun T α => let b := E.eval T α; (E.ctNonce b, b, E.passes b), id, E.ctValue, E.ctReject, E.switch, E.scaled,
    E.scaled_near⟩
/-- If all builds form ctValue and ctReject as their encryptions of v and of 1 - b, the parts are right on the same keys. -/
def Carried : Prop := ∀ E : Evaluator, (∀ i, E.valueAt i = E.ctValue) → (∀ i, E.rejectAt i = E.ctReject) →
  ∀ κ, (split E).evaluator.Right κ ↔ E.Right κ
/-- Some evaluator that runs the circuit is, in three parts, right but for chance 2 ^ (-130.91), does not read t and passes a block on each table. Another,
which is no program and is not shown to be blind to t0, is right but for chance 2 ^ (-990) and passes each block. The strings of both have an injective encoding. -/
def Met : Prop :=
  (∃ E : Evaluator, E.RunsCircuit ∧ let V := split E
    V.evaluator.Correct (2 ^ (-130.91 : ℝ)) ∧ V.Blind ∧ (∀ T, ∃ α, V.fits (V.eval T α).2.2) ∧ ∃ encode : Vouched V → Bytes, Injective encode) ∧
  ∃ V : Parts, V.evaluator.Correct (2 ^ (-990 : ℝ)) ∧ (∀ T α, V.fits (V.eval T α).2.2) ∧
    ∃ encode : Vouched V → Bytes, Injective encode
/-- A build whose group key holds t1 in place of t, and the entries of listed members alone. -/
def skipping (V : Parts) (K : Type) : Build V (Member → K) (Hashed V (Member → K) ⊕ List Digest ⊕ (Key × rowsSk.R × rowsOk.R) ⊕
    (Digest × Key × Common.Vec 6 (Fin 1024)) × ℕ × ℕ × Lists × (Member → Option K)) where
  pieces p := [.inr (.inr (.inl (p.seed, p.bodiesSk, p.bodiesOk)))]
  list l := .inr (.inl l)
  key γ d := .inr (.inr (.inr ((d, γ.pub.ρ, high γ.pub.t), γ.T, γ.N, γ.lists, fun e => if e ∈ γ.lists.members then some (γ.entries e) else none)))
  plain := .inl
  table _ _ e := by simpa using e
  lists _ _ e := by simpa using e
  keys _ _ _ _ e := by simpa using (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))).1
  others := Sum.inl_injective
  label _ _ _ := nofun
/-- In this build, group keys with t = 0 and t = 1 make the same calls, and so do two that differ at an unlisted number. Under each hash that gives
two keys with one t1 one value, a search for different inputs returns them, and the search for inputs that lie apart does not. -/
def Skipped : Prop := (∀ (V : Parts) (K : Type) h (γ : Group (Member → K)), let calls := (skipping V K).calls h
    calls (.group { γ with pub.t := 0 }) = calls (.group { γ with pub.t := 1 }) ∧
    ∀ e ∉ γ.lists.members, ∀ k, calls (.group { γ with entries := update γ.entries e k }) = calls (.group γ)) ∧
  ∀ (Λ : Form) (γ : Group Λ.W.Entries) t, t ≠ γ.pub.t → high t = high γ.pub.t → let l := [.group γ, .group { γ with pub.t := t }]
    Λ.hash (.group { γ with pub.t := t }) = Λ.hash (.group γ) → Λ.search l ≠ none ∧ Λ.clash l = none
/-- Let E₁ hold outsiders and E₂ holders, and let the outsiders of D₀ and the holders of C be corrupt. Then (V) holds if
fewer than n₁ outsiders or fewer than n₂ holders are corrupt. This gives four rows for (n₁, n₂): (1, 0) beside any
holders, (f + 1, 0) beside f outsiders, (0, f' + 1) beside f' holders, and (1, f' + 1) beside any holders or beside the outsider and f' holders. -/
def Rows : Prop := ∀ (Λ : Form) (C : Finset Party) (D₀ : Finset Member), (∀ e ∈ Λ.lists.outside, 128 ≤ e.val) →
  (∀ e ∈ Λ.lists.inside, e.val < 128) → (∀ e ∈ D₀, 128 ≤ e.val) → #D₀ < Λ.lists.n₁ ∨ #C < Λ.lists.n₂ →
  Premise Λ (D₀ ∪ C.image member) C
/-- With three outsiders and 25 holders in the lists, as at 17 of 25, each row meets (V) at corrupt sets of these sizes: the
numbers are n₁, n₂, corrupt outsiders and corrupt holders. -/
def AtSize : Prop := ∀ x ∈ [(1, 0, 0, 16), (2, 0, 1, 16), (0, 9, 3, 8), (1, 9, 0, 16), (1, 9, 3, 8)], ∀ (Λ : Form) ahead,
  Λ.lists = ⟨{128, 129, 130}, {e | e.val < 25}, x.1, x.2.1, ahead⟩ →
  x.1 ≤ #Λ.lists.outside ∧ x.2.1 ≤ #Λ.lists.inside ∧ ∃ D₀ ⊆ Λ.lists.outside, ∃ C : Finset Party,
    #D₀ = x.2.2.1 ∧ #C = x.2.2.2 ∧ (∀ j ∈ C, j.val < 25) ∧ Premise Λ (D₀ ∪ C.image member) C
/-- On each deal, signer i accepts the vouchers of the evaluator e. -/
def Serves {S : Type} (W : Vouchers S) (e : Member) (i : Party) : Prop :=
  ∀ k ∈ ((Env.random G.dist).law W.deal).support, ∀ s, ∃ w ∈ W.vouch (k.2.1 e) e s i, W.test k.1 (k.2.2 i) e i s w
/-- Tags serve each pair that has a string. Signatures of a correct scheme serve each member whose drawn key is listed. -/
def Served : Prop := (∀ S tag pair e i, pair e i → Serves (tagged (S := S) tag pair) e i) ∧
  ∀ S (Γ : Signing) members encode listed e i, (∀ k ∈ Γ.keygen.support, ∀ m, ∃ σ ∈ Γ.sign k.2 m, Γ.verify k.1 m σ) →
    e ∈ members → (∀ pk, listed pk e = pk e) → Serves (signed (S := S) Γ members encode listed) e i

/-! ## Players -/
variable (Λ : Form) (D : Finset Member) {α : Type}
abbrev Player (α : Type) := Prog (Move (Λ.scheme D)) Move.Reply α
def asks (p : Prog Oracle Oracle.Ans α) : Player Λ D α := p.via fun z => call (Move.oracle (Sum.inl z))
/-- Code of a party that reads no key. -/
def runs (x : Λ.W.Entries) (p : Code Λ.E α) : Player Λ D α := asks Λ D (p.via (primitives (Λ.named x) 0))
/-- The forger of Graupel/Witness/RunSpec: it finds a short key by search, and signs with the nonce 0. -/
def breaker (pk : PK) (msg : Bytes) : Player Λ D (Forgery types) := asks Λ D do
  let H (x : Bytes) : Prog Oracle Oracle.Ans Out := call (Oracle.H x)
  let ct := take 48 (← H ((← digest H pk msg) ++ w1Encode 0))
  pure ⟨⟨pk, committee Λ.T Λ.N⟩, msg, ⟨ct, scale (sampleInBall (← H ct)) (epsilon (Opens pk)), fun _ => false⟩⟩
/-- Gives an input to each party of the list, and collects the replies. -/
def round (run : ℕ) (x : Party → Command types ⊕ Input × Λ.Added) : List Party → Player Λ D (ByParty Output)
  | [] => pure fun _ => none
  | j :: l => do
    let y ← call (Move.step (S := Λ.scheme D) j run (x j)); let r ← round run x l
    pure (update r j (y.map (·.1)))
/-- The answers of all evaluators to one request. -/
abbrev Answers := Member → Option ((Λ.Block ⊕ Ciphertext) × (Party → Option Λ.W.Word))
def asked (γ : Group Λ.W.Entries) (x : Query) : Player Λ D (Answers Λ) :=
  each 256 fun e => Option.join <$> call (Move.ideal (S := Λ.scheme D) none (.evaluate e γ x))
variable {Λ}
/-- The bytes of the first answer, and all vouchers for signer i. -/
def Answers.bytes (r : Answers Λ) : Option (Λ.Block ⊕ Ciphertext) := (List.finRange 256).findSome? fun e => (r e).map (·.1)
def Answers.words (r : Answers Λ) (i : Party) (e : Member) : Option Λ.W.Word := (r e).bind (·.2 i)
def whole (B : Λ.Block) (words : Member → Option Λ.W.Word) : Λ.GivenBlock := ⟨Λ.digests B, B.1, B.2.1, words⟩
/-- The added fields for signer i, from the answers on blocks and on attempts. -/
def added (table : Table) (v : Fin 8 → Answers Λ) (w : Attempt → Answers Λ) (i : Party) : Λ.Added :=
  ⟨fun b => whole (((v b).bytes.bind Sum.getLeft?).getD (Λ.V.eval table 0)) ((v b).words i),
    fun a => ⟨((w a).bytes.bind Sum.getRight?).getD 0, (w a).words i⟩⟩
variable (Λ) (table : Table) (x : Λ.W.Entries) (t : Task)
def bare (i : Party) : Λ.Added := added table (fun _ _ => none) (fun _ _ => none) i
/-- Steps P1 and P2. The result holds the commitments, the openers and the coin. -/
def tossing : Player Λ D (ByParty Digest × ByParty Opener × Digest) := do
  let l := t.signers.toList
  let r ← round Λ D 0 (fun _ => .inl (.other (.inl t))) l
  let L j := commitmentIn (r j)
  let r ← round Λ D 0 (fun i => .inr (.coinCommitments L, bare Λ table i)) l
  let o j := openerIn (r j)
  let F := Λ.named x
  (fun c => (L, o, c.getD 0)) <$> runs Λ D x (toss t (F.hash (.task (F.hash (.sharing table.toPublished Λ.T Λ.N)) t)) L o)
/-- An honest coordinator. It asks all evaluators for each block, value and verdict, and passes on bytes and vouchers. The
result holds the batch's identifier, the challenge of each attempt that has a good one, and the replies to step R3. -/
def signing (I : Finset Attempt) (msg : Bytes) : Player Λ D (Digest × ByAttempt Pick × ByParty Output) := do
  let l := t.signers.toList; let γ : Group Λ.W.Entries := ⟨table.toPublished, Λ.T, Λ.N, Λ.lists, x⟩
  let (L, o, coin) ← tossing Λ D table x t
  let v ← each 8 fun b => asked Λ D γ ⟨t, L, coin, .block b⟩
  let r ← round Λ D 0 (fun i => .inr (.coinOpeners o, added table v (fun _ _ => none) i)) l
  let y : Bodies := fun a => (∑ j, (((batchIn (r j)).2 a).map (·.2)).getD 0, fun j => ((batchIn (r j)).2 a).map (·.1))
  let rid := (batchIn (l.head?.bind r)).1
  let _ ← round Λ D 0 (fun i => .inr (.bodies y, bare Λ table i)) l
  let r ← round Λ D 1 (fun _ => .inl (.sign (request Λ.T Λ.N table.pk t rid I msg))) l
  let o ← runs Λ D x (each 56 fun a => each 128 fun j => unmask r j a)
  let μ ← runs Λ D x (digest shake table.pk msg)
  let c ← runs Λ D x (Form.picks table.A t.signers rid μ y (fun a => if a ∈ I then some () else none) o)
  let c a := (c a).join.join
  let w ← each 56 fun a => (c a).elim (pure fun _ => none) fun k => asked Λ D γ ⟨t, L, coin, .value a k.1⟩
  let r ← round Λ D 1 (fun i => .inr (.openers o, added table (fun _ _ => none) w i)) l
  let v' (a : Attempt) := Fin.ofNat P4 (((∑ j, (sharesIn (r j) a).getD 0 : ValueShare).val + 2 ^ 7) / 2 ^ 8)
  let w ← each 56 fun a => (c a).elim (pure fun _ => none) fun k => asked Λ D γ ⟨t, L, coin, .verdict a k.1 (v' a)⟩
  (rid, c, ·) <$> round Λ D 1 (fun i => .inr (.values fun a => (c a).map fun _ => v' a, added table (fun _ _ => none) w i)) l
/-- Reads the entries and the records of corrupt machines, and goes on with p. -/
def shown (a : α) (p : Λ.W.Shown → Player Λ D α) : Player Λ D α :=
  call (Move.ideal (S := Λ.scheme D) none .shown) >>= fun seen => seen.elim (pure a) p

/-! ## Claims on the game -/
/-- With four calls of the hash and no other move, the forger wins with chance 1 at each count. -/
def Won : Prop := ∀ (Λ : Form) D (C : Finset Party) msg count, #C < Λ.T →
  let A : Λ.Adversary D := fun y => breaker Λ D y.1.pk msg
  Bounded Λ D A 4 0 0 ∧ Λ.forge D C count A = 1
/-- Let all blocks pass, and let n₁ and n₂ honest members serve each signer. In both forms and with any mix of signers, an
honest run is completed for sure: all signers open on one view and send their shares of step R3 for exactly the attempts with
a good challenge, each light signer has taken bytes, and no byte is untrue. To complete a run is not to sign. -/
def Runs : Prop := ∀ (Λ : Form) D (C : Finset Party) (t : Task) (I : Finset Attempt) msg, #C < Λ.T → Λ.T ≤ #t.signers →
  (∀ j ∈ t.signers, j.val < Λ.N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) → (∀ T α, Λ.V.fits (Λ.V.eval T α).2.2) →
  0 < Λ.lists.n₁ + Λ.lists.n₂ → (∀ j ∈ t.signers, Λ.lists.n₁ ≤ #{e ∈ Λ.lists.outside | e ∉ D ∧ Serves Λ.W e j} ∧
    Λ.lists.n₂ ≤ #{e ∈ Λ.lists.inside | e ∉ D ∧ Serves Λ.W e j}) →
  (Env.random Form.dist).Pr (do
    let (r, g, _) ← Λ.play D C fun y => shown Λ D (0, fun _ => none, fun _ => none) fun seen => signing Λ D y.1 seen.1 t I msg
    let untrue ← (Λ.Untrue g.state).via fun z => call (Sum.inl z)
    pure (¬ untrue ∧ ∃ view, ∀ j ∈ t.signers, g.log.Released view j (request Λ.T Λ.N g.log.pub.pk t r.1 I msg) ∧
      (j ∈ Λ.light → (g.state j : Λ.State).took ≠ []) ∧
      ∃ y, r.2.2 j = some (.responseShares y) ∧ On (fun a => (r.2.1 a).isSome) y)) = 1

/-! ## Controls -/
/-- The coordinator hands the block B to all signers, under the vouchers of the corrupt evaluators. -/
def lying (B : Λ.Block) : Λ.Adversary D := fun y =>
  let out : Forgery types := ⟨⟨y.1.pk, committee Λ.T Λ.N⟩, [], ⟨[], 0, fun _ => false⟩⟩
  shown Λ D out fun seen => do
    let F := Λ.named seen.1
    let (L, o, coin) ← tossing Λ D y.1 seen.1 t
    let sid := F.hash (.batch (F.hash (.task (F.hash (.sharing y.1.toPublished Λ.T Λ.N)) t)) L coin)
    let _ ← round Λ D 0 (fun i => .inr (.coinOpeners o, ⟨fun b => whole B fun e =>
      (seen.2.1 e).bind fun own => Λ.W.vouch own e (.block sid b (Λ.digests B)) i, (bare Λ y.1 i).cts⟩)) t.signers.toList
    pure out
/-- Take one light signer, a list D of outside evaluators that are all corrupt, n₁ ≤ #D and n₂ = 0. The empty list gives
n₁ = n₂ = 0. Then (V) fails, and so does the bound of TrueBytes: for some toy evaluation that reads no table, some toy hash and tags under each PRF,
untrue bytes pass for sure, while the search finds no collision and no voucher of an honest evaluator is forged. -/
def WithoutV : Prop := ∃ (V : Parts) (hash : Hashed V (Member → Party → Digest) → Digest) (B : V.evaluator.Block), V.Blind ∧
  ∀ tag prf ahead (D : Finset Member) n₁, (∀ e ∈ D, 128 ≤ e.val) → n₁ ≤ #D →
  let Λ : Form := ⟨V, tagged tag fun e i => e ∈ D ∧ i.val < 1 ∧ e ≠ member i, hash, prf, 1, 1, ⟨D, ∅, n₁, 0, ahead⟩, {0}⟩
  let A := lying Λ D ⟨{0}, 0⟩ B
  ¬ Premise Λ D ∅ ∧ Λ.untrue D ∅ A = 1 ∧ Λ.collision (Λ.toCollision D ∅ A) = 0 ∧ Λ.W.forged D ∅ (Λ.toVouchers D ∅ A) = 0
/-- Idle forms exist. If n₁ is above the size of E₁, then (V) holds with all evaluators corrupt, and no light signer ever
passes step P3. The claims on forgery do not ask that the counts fit the lists, so they also cover such forms, which never sign. -/
def Idle : Prop := ∀ Λ : Form, #Λ.lists.outside < Λ.lists.n₁ → (∀ C, Premise Λ univ C) ∧ ∀ D C (A : Λ.Adversary D),
  (Env.random Form.dist).Pr ((fun r => ∃ i ∈ Λ.light, ∃ run x rid y n,
    .step i run x (Output.commitments rid y) n ∈ r.2.1.log.events) <$> Λ.play D C A) = 0

/-! ## Figures -/
/-- With tags, 256 evaluators, 2 ^ 84 oracle calls, 2 ^ 64 messages, 2 ^ 64 requests, the circuit's error 2 ^ (-130.9) and all advantages
at 0, the bound is at most 2 ^ (-130.8), as for Graupel's own bound at these counts (Graupel.Sizes.Floor). -/
def Figures : Prop := (2 ^ 84 : ℝ) / 2 ^ 256 + 256 * 2 ^ (-187.9 : ℝ) +
  bound (calls (2 ^ 84 + 9000 * 2 ^ 64 + 20 * 2 ^ 64) (2 ^ 64)) (2 ^ (-130.9 : ℝ)) 0 0 0 ≤ 2 ^ (-130.8 : ℝ)
end Graupel.Outside.Control
