import RobustTables.Statement.Chain.Game
import RobustTables.Statement.Batches.Translator

/-! # Robust Frazil with batches and the run for `u` on messages: the translator and the joined bound

Four steps lead to the game of `Parties`. Leaves become uniform until their messages leave. `RobustTools.Batches` puts the functionality and its simulator in place of the parties of batches.
The translator of `Batches/Translator`, with the moves of the run passed on, plays the game of `Chain/Shown`. `ShownStep` takes the run out.

**Covered:** one key from a dealer, a uniform matrix, `1 ≤ f`, `3f + 1` holders, static corruption, classical random oracles, no copied state, noise from fitting chains, and a win on a message
that no complete list holds or by two passes with different sets. All lists of `Batches/Translator` stand (*Cost*, *Against proofs/frazil-robust.md*, *Ideal*
and *Not covered*), but that the run for `u` is
on messages. So a batch of fewer than `3f + 1` preparers is unpacked on `f + 1` slots, and these stay open: a batch of coins alone, slots, panels, digits, variances and chains that change with
the number of preparers, points of `x₂` modulo `2^17` (the run reads them modulo `2^16`, times 2), and the steps to the published form of SelfTargetMSIS and to the standard's own game.
*Less for the adversary* in `Chain/Game` stands too, so no bound follows for holders of proofs/frazil-robust.md or of specs/frazil-robust.md, which accept large
batches among fewer than all holders.

**Cost.** No work is counted, and neither are the calls of the solvers. The simulator of batches makes conditional draws with no sampler, at an opening, at a false reply and at a false last
tally. The terms have content only for replies that are finite data in one form and for streams that are drawn as they are read, as `Run/Game` says. Without this limit two calls of the chain
search all names. The maps of `Course` and the map `code` join the maps that must be cheap.

**Ideal:** the key and its points, seeds, the pieces `υ_U`, `r`, masks, blinds, words, noise keys and term keys, masks of sketches, accounts, signatures, pair keys, keys for covers, salts and
strings, and digests and chain values after a batch. **Also not covered:** the terms of Theorem 3 for signatures, accounts and layouts, the first form of the check, rows along a basis, disputes of a dead batch,
the rule on `kid`, many keys, and progress. Blinds read the name of the run where proofs/frazil-robust.md reads `rid`, and the weights of (A2) read `K` where
that file reads the last digest of the run.
No premise asks that a request is read or that a run can pass. -/
noncomputable section
namespace RobustTables.Chain
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra)
open Firm Firm.Course Batch
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] (X : Rules F C C') (code : F.Dg → Bytes) {α : Type}

variable (E R) in
abbrev Relay := Prog (R.Calls C ⊕ Own Y E) (Two Calls.Reply Own.Val)
def relay (x : R.Calls C) : Relay E R x.Reply := lift (call (R := Calls.Reply) x)
/-- Code of the translator of `Batches/Translator`. -/
def passed (x : Batch.Relay Y E α) : Relay E R α :=
  x.via fun | .inl (.inl z) => relay (.inl z) | .inl (.inr y) => relay (.inr (.inl y)) | .inr z => own (V := Own.Val) z
/-- The set `K` in a first reply that a party has taken. -/
def firsts (K : p.Party → Name → Finset Name) : (x : R.Turn C) → x.Reply → p.Party → Name → Finset Name
  | .reply j b (.first _ k), some _ => update K j (update (K j) b k) | _, _ => K
/-- The attempts of a batch that its takers do not hold. -/
def spare (s : Home Y) (b : Name) : Finset Name := {a ∈ (Y.firm.attempts b).toFinset | ∀ j ∈ s.takers b, .attempt a ∉ s.has j}
/-- One move. Before an offer the translator names the attempts that the run leaves out, by a move `pass` whose party nothing reads. The record holds the copy of `Batches/Translator` and the set `K` of each run. -/
def move : (x : Act E R) → Copy Y E × (p.Party → Name → Finset Name) → Relay E R (x.Reply × Copy Y E × (p.Party → Name → Finset Name))
  | .batch (.cover _), s => pure (none, s)
  | .batch (.move (.pass ..)), s => pure (none, s)
  | .batch x, (s, K) => (fun r => (r.1, r.2, K)) <$> passed (s.move X x)
  | .run (.ask z), s => (·, s) <$> relay (.inr (.inr (.ask z)))
  | .run (.fix k), s => (·, s) <$> relay (.inr (.inr (.fix k)))
  | .run (.offer b o), s => (·, s) <$> if h : (s.1.home.takers b).Nonempty then do
      relay (.inr (.inl (.pass h.choose b (spare s.1.home b))))
      relay (.inr (.inr (.offer b { o with r := coverAt R fun a => if a ∈ spare s.1.home b then 0 else (s.1.home.fixed.getD 0).1 a }))) else pure ()
  | .run (.start j b x), (s, K) => if Runs s.home j b then do
      let r : E.Answer × Copy Y E ← passed (s.engine X (.inr (.result j (s.home.under j b))))
      (·, r.2, K) <$> if ∃ out, r.1 = .result (some out) ∧ x = code out.digest then relay (.inr (.inr (.start j b x))) else pure none
    else pure (none, s, K)
  | .run (.reply j b y), (s, K) => if Runs s.home j b then (fun r => (r, s, firsts (C := C) K (.reply j b y) r)) <$> relay (.inr (.inr (.reply j b y))) else pure (none, s, K)
  | .run (.root j b ρ), s => (·, s) <$> if Runs s.1.home j b then relay (.inr (.inr (.root j b ρ))) else pure none
  | .run (.list j b l), (s, K) => if Runs s.home j b ∧ Made s.home j (K j b) then
      (fun r : Option Prop => (r, if r = some True then s.note (.pass j b (K j b)) else s, K)) <$> relay (.inr (.inr (.list j b l))) else pure (none, s, K)
  | .told j c, s => (·, s) <$> if j ∈ C then pure False else c.elim (fun c => relay (.inr (.inl (.judge j c)))) fun c => relay (.inr (.inl (.late (.judge j c))))
/-- The adversary of the game of `Chain/Shown`. It runs its adversary once. -/
def translate (P : Player E R α) : R.Player C α := Prod.fst <$> aside Own.law (P.serve (σ := Copy Y E × (p.Party → Name → Finset Name))
  (fun | .inl z, s => (·, s) <$> relay (.inl z) | .inr x, s => move X code x s)
  ({ mem := .start
     sim := ⟨⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩, none, [], fun _ => none,
       fun _ => none, fun _ _ => none, fun _ => none⟩
     func := ⟨fun _ => (default, 0), none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
       fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩ }, fun _ _ => ∅))

/-- Calls of the oracles of `Parties` beside `H₊`, and of the oracles of the run. -/
def Act.Tries : Act E R → Bool | .batch (.move x) => x.Tries | .run (.ask _) => true | _ => false
/-- At most `h` calls of `H`, `h'` of these oracles, `h''` of the hashes of batches and `m` other moves. At most `b` of these are reads of `υ_U`, starts or
takings of results, and at most `a` are (A1). -/
def Player.Calls (P : Player E R α) (h h' h'' m b a : ℕ) : Prop :=
  Prog.Calls Sum.isLeft P h ∧ Prog.Calls (fun | .inr x => x.Tries | _ => false) P h' ∧ Prog.Calls (fun | .inr (.batch (.hash _)) => true | _ => false) P h'' ∧
  Prog.Calls (fun | .inl _ | .inr (.batch (.hash _)) => false | .inr x => !x.Tries) P m ∧
  Prog.Calls (fun | .inr (.batch (.read ..)) | .inr (.batch (.start ..)) | .inr (.batch (.collect ..)) => true | _ => false) P b ∧
  Prog.Calls (fun | .inr (.batch (.move (.audit ..))) => true | _ => false) P a
variable (E R) in
/-- The premises of both parts. A batch has items, which fix its name and preparers, and the nonces that a request makes lie in the slots of the layout of the run. -/
structure Tied (ε : ℝ) : Prop where
  (joined : Joined Y E X ε) (course : R.Ok) (least : 0 < R.least) (most : 0 < F.most)
  slots : ∀ t o rid (a : F.Index), X.request t = some o → a.val < o.nonces → R.slotOf (Y.name rid o.crew a) = F.nonceSlot a
/-- A claim for all settings that meet the premises. -/
def Always (S : ∀ {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} (E : Extra (F.setting C C')) (R : Y.firm.Course)
    [Fintype F.R.Slot] [Fintype F.R.R₁], Rules F C C' → (F.Dg → Bytes) → ℕ → ℝ → Prop) : Prop :=
  ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : Extra (F.setting C C')) (R : Y.firm.Course)
    [Fintype F.R.Slot] [Fintype F.R.R₁] (X : Rules F C C') (code : F.Dg → Bytes) (N : ℕ) (ε : ℝ), Tied E R X ε → S E R X code N ε

/-- **Own points give the messages of `Run/Forms`,** so that `RunPasses` applies. -/
def OwnForms : Prop := Always fun {_ F Y C C'} _ R _ _ _ _ _ _ => ∀ (key : Key) k o r (m : Mine F) x named b j (u : R.Sight),
  let G : R.Ground := ⟨⟨x, key.2, fun a => ∑ U, r a U⟩, k, { o.1 with r := coverAt R r }, o.2, named⟩
  (∀ a ∈ Y.firm.attempts b, (ground C' key k o r m j).nonce {j} j a = G.nonce C'.1 j a) →
  u.sending C {j} (ground C' key k o r m j) b j = u.sending C C'.1 G b j ∧ entering C' u (ground C' key k o r m j) b j = u.entering C G b j C'
/-- **Leaves may be set late.** -/
def LateLeaves : Prop := Always fun E R _ _ X code N _ => ∀ ν (P : KeyShown → Player E R (Bytes × Sig)) (h h' h'' m b a : ℕ), (∀ w, (P w).Calls h h' h'' m b a) →
  onMessages X N code ν P ≤ (E.real X.profile (lately X N code ν P) True).toReal + h' * bits 256
/-- **From messages to the functionality,** at the error of batches. -/
def ToRuns : Prop := Always fun E R _ _ X code N _ => ∀ ν (P : KeyShown → Player E R (Bytes × Sig)) (h h' h'' m b a : ℕ), (∀ w, (P w).Calls h h' h'' m b a) →
  (E.real X.profile (lately X N code ν P) True).toReal ≤ (E.ideal X.profile matching (lately X N code ν P) True).toReal + error X E h'' m
/-- **The functionality gives the ideal batches, also under the run on own points.** It is exact. -/
def OverRuns : Prop := Always fun {_ _ _ _ C'} E R _ _ X code N _ => ∀ ν (P : KeyShown → Player E R (Bytes × Sig)),
  (E.ideal X.profile matching (lately X N code ν P) True).toReal ≤ Pr (shownGame C' N ν fun w => translate X code (P w))
/-- The counts of the translator are those of `Batches/Translator`. -/
def TranslatorCalls : Prop := Always fun {p F _ _ _} E R _ _ X code _ _ => ∀ (α : Type) (P : Player E R α) (h h' h'' m b a : ℕ), P.Calls h h' h'' m b a →
  (translate X code P).Calls h (h' + (p.N + 1) * a) (2 * m + 3 * F.most * b)
/-- **The joined bound,** from the messages of batches, roots, the run for `u`, Commit, audits, signing and disputes to the lattice problems, with the noise from fitting chains.
Disputes are those after the message. It holds with key-only forgery, with all of `t` given, and with ML-DSA-65's MLWE and SelfTargetMSIS in the form with two calls. The price of the run and
the bound of `Parties` are read at the counts `n'` and `n` of the translator. -/
def OnChain : Prop := Always fun {p F _ C C'} E R _ _ X code N ε => ∀ (d : MoulinTables.Chains) (P : KeyShown → Player E R (Bytes × Sig)) (h h' h'' m b a : ℕ) (x : ℝ),
  ChainsFit d → p.dev = devs 17 d → N ≤ 2 ^ 65 → (∀ w, (P w).Calls h h' h'' m b a) →
  let n' := h' + (p.N + 1) * a; let n := 2 * m + 3 * F.most * b
  let A := reduce C C'.1 N (drawn 17 d) (roundings 17) fun w => unshown C' (translate X code (P w))
  let bound (last : ℝ) := h' * bits 256 + error X E h'' m + R.price C n' n +
    factors p.N * ((3 * n' + 34 * n) * ε + floor N (h + 1088 * n) (66 * n) + 2 ^ (0.19 + x / 256) * max last (bits x))
  onMessages X N code (drawn 17 d) P ≤ bound (endTerm C C'.1 N A (h + 1088 * n) (66 * n)) ∧
  onMessages X N code (drawn 17 d) P ≤ bound (latticeTerm (forger C C'.1 N A) (h + 1088 * n) (66 * n)) ∧
  ∀ k, Law.Calls (fun _ => true) (forger C C'.1 N A k) (h + 36992 * n)
/-- **The added terms in numbers.** With at most 25 holders, digests of 64 bytes, salts and strings of 32, residue fields of `2^256` elements or more, `2^128` calls of each kind of oracle, `2^120`
other moves and `most · b ≤ 2^120`, leaves, batches and the run add under `2^-121`. The term for messages is under `2^-126` by `BatchNumbers`. These terms are not the whole bound. The rest
is a remark, for 25 holders, fields of exactly `2^256` elements and batches of 128. At these caps the run costs `2^-123.9`, the floor is `2^-94` at `2^65` attempts, and the factor on the last
term is 1.62 at `x = 128`. The forger calls the hash up to `2^137.5` times at `h = 2^128`. At this count guesses of the challenge give over `2^-91`, so the last term cannot be assumed smaller,
and the step to the published form of SelfTargetMSIS would add about `2^-109`. At `2^128` for each count the run costs about `2^-114.0`, above messages (`2^-114.3`) and batches
(`2^-119.6`), and the forger calls the hash up to `2^151.8` times. -/
def ChainNumbers : Prop := Always fun {p F _ C C'} E R _ _ X _ _ _ => ∀ h' h'' m b a : ℕ, p.N ≤ 25 → Fintype.card F.Dg = 2 ^ 512 → 2 ^ 256 ≤ Fintype.card E.Salt →
  2 ^ 256 ≤ Fintype.card E.Seed → 2 ^ 256 ≤ E.least → (∀ c, 2 ^ 256 ≤ residues ((F.setting C C').ring c).Λ) → 2 ^ 256 ≤ R.least → 2 ^ 512 ≤ Fintype.card R.Dg →
  h' ≤ 2 ^ 128 → h'' ≤ 2 ^ 128 → m ≤ 2 ^ 120 → a ≤ m → F.most * b ≤ 2 ^ 120 →
  h' * bits 256 + error X E h'' m + R.price C (h' + (p.N + 1) * a) (2 * m + 3 * F.most * b) ≤ bits 121

end RobustTables.Chain
