import RobustTables.Statement.Layers
import MoulinTables.Statement.Lattices

/-! # Robust Frazil: the claims on secrecy

**Model.** One stock key from an ideal key generation, a uniform matrix, static corruption of a set `C` inside a set `C⁺` of `f` among `3f + 1` holders, classical
random oracles, no copied state, and the ideal tools that `Parties` lists: batches, the run for `u`, accounts, signatures for claims and pair keys. So the terms
of these tools, of digests of views, of chain values and of layouts are not priced. The adversary makes at most `h` calls of `H`, `h'` calls of the other
oracles or tests on keys, and `m` other moves: calls of `H₊`, showings, looks at items, and reads of known keys and masks among them. Running time is not counted, so the claims have content where rings and maps are cheap,
and where the sampler `ν` and the moves `μ` are cheap to draw.

**Against proofs/frazil-robust.md.** Lemma 1 (a) and (b) are premises. That file lets panel sizes, digits, variances and chains change with the number of preparers. Here they are fixed,
as in specs/frazil-robust.md, so such profiles are not covered, and neither is option (2). Theorem 3 adds `9 Q_h 2^-256` to the `Q_h 2^-254` of messages. Of the 9, Lemma 1 (c)
gives 3 and Lemma 2 gives 2. The bound below has `(3 h' + 34 m) ε` for all messages. The cap `Q ≤ 2^65` is a premise that no party enforces.

**The end term** is key-only forgery with all of `t` given, at a written forger with `h + 36,992 m` calls of the hash, which is `2^135.2` at `h = 2^128` and `m = 2^120`, and `2^143.2` at
`m = 2^128`. `ToLattices` bounds
it by ML-DSA-65's MLWE and by SelfTargetMSIS in the form with two calls. The steps to the published form, which would add about `2^-113.6` and `2^-97.6` at these counts, and to the
standard's own game are not joined. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits smoothFactor)
namespace Firm
variable {p : Profile} {X : Firm p}

/-! ## Counts -/
/-- Calls of oracles beside `H` and `H₊`, and tests on keys. -/
def Step.Tries : X.Step → Bool | .hash _ | .ask _ | .probe .. => true | _ => false
def Move.Tries : X.Move → Bool | .ask _ => true | .late x => x.Tries | _ => false
def Player.Calls {α : Type} (A : X.Player α) (h h' m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧
  Law.Calls (fun | .inr x => x.Tries | _ => false) A h' ∧ Law.Calls (fun | .inr x => !x.Tries | _ => false) A m
/-- In the middle game a look at the public record is free. -/
def MidPlayer.Calls {α : Type} (A : X.MidPlayer α) (h h' m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧
  Law.Calls (fun | .inr (.late x) => x.Tries | _ => false) A h' ∧
  Law.Calls (fun | .inr (.late x) => !x.Tries | .inr (.commit ..) | .inr (.reveal _) => true | _ => false) A m
/-- In the low game `h'` counts all calls that test a key, and `m` those that may reach the ideal steps. -/
def LowPlayer.Calls {α : Type} (A : X.LowPlayer α) (h h' m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧
  Law.Calls (fun | .inr (.wire (.hash _)) | .inr (.wire (.show ..)) | .inr (.probe ..) | .inr (.peek ..) => true | _ => false) A h' ∧
  Law.Calls (fun | .inr (.wire (.hash _)) | .inr (.probe ..) | .inr .core | .inl _ => false | _ => true) A m
/-- The premises of all claims. -/
structure Fine (X : Firm p) (C C' : Finset p.Party) (ε : ℝ) : Prop where (ok : X.Ok ε) (sub : C ⊆ C') (card : #C' = p.f)
/-- What answers the calls of `H`: a random oracle, a fixed function or any other host. -/
abbrev Hashing := Env Bytes fun _ => Out
/-- A test on the result, the public record and the vault. It may call `H`. -/
abbrev Test (X : Firm p) (α : Type) := α → X.Core → Vault p → P Prop
end Firm
open Firm

/-! ## The steps of the reduction -/
/-- **Roots, Commit, (A1), (A2) and single keys** (Lemma 1 (c)). Each call tests one salt or key that has not shown. It holds whatever answers `H`. -/
def AheadStep : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key) (α : Type)
  (A : X.Player α) (test : X.Test α) (E : Hashing) (h h' m : ℕ), X.Fine C C' ε → A.Calls h h' m →
  E.Pr (do let r ← closed ν (played C C' Q key A); test r.1 r.2.2.1.toCore r.2.2.2) ≤
    E.Pr (do let r ← midRun C C' Q ν key (ahead C C' ν A); test r.1 r.2.2.1.toCore r.2.2.2) + h' * ε ∧ (ahead C C' ν A).Calls h h' m
/-- **Tags, disputes, (Z1), (Z2) and accounts show nothing beyond tests on keys and released responses** (the new part of Lemma 2). It is exact. -/
def AfterStep : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key) (α : Type)
  (A : X.MidPlayer α) (test : X.Test α) (E : Hashing) (h h' m : ℕ), X.Fine C C' ε → A.Calls h h' m →
  E.Pr (do let r ← midRun C C' Q ν key A; test r.1 r.2.2.1.toCore r.2.2.2) ≤
    E.Pr (do let r ← lowRun C' (moveWith ν C C' Q key) key (after C C' A); test r.1 r.2.2.1 r.2.2.2) ∧ (after C C' A).Calls h (h' + 17 * m) (2 * m)
/-- **The sampler costs its factor for each holder and attempt.** -/
def NoiseStep : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ) (key : Key)
  (A : X.LowPlayer (Bytes × Sig)), Under 17 p.dev ν μ F →
  Pr (do let r ← lowRun C' (moveWith ν C C' Q key) key A; forged key r.2.2.1.desk.book r.1) ≤
    F ^ (Q * p.N) * Pr (do let r ← lowRun C' (Wire.move C C' Q key) key (moving μ A); forged key r.2.2.1.desk.book r.1) ∧
  ∀ h h' m, A.Calls h h' m → (moving μ A).Calls h h' m
/-- **From messages to the ideal steps** (Lemma 3 of the base, with tests on keys and looks at responses). -/
def LowerStep : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (key : Key) (A : X.LowPlayer (Bytes × Sig)) (h h' m : ℕ),
  X.Fine C C' ε → A.Calls h h' m →
  Pr (do let r ← lowRun C' (Wire.move C C' Q key) key A; forged key r.2.2.1.desk.book r.1) ≤
    Pr (do let r ← baseRun C C' Q key (lower C C' Q A); forged key r.2.2.1 r.1) + 2 * h' * ε ∧
  Law.Calls Sum.isLeft (lower C C' Q A) (h + 544 * m) ∧ Law.Calls Sum.isRight (lower C C' Q A) (33 * m)
/-- **Revealed items read no key and serve no attempt** (Lemma 1 (a) on values, and the last hop of Theorem 3). It is exact. -/
def BareStep : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (A : BasePlayer p (Bytes × Sig)), p.Ok → C ⊆ C' → #C' ≤ p.f →
  Pr (do let r ← baseRun C C' Q key A; forged key r.2.2.1 r.1) ≤
    Pr (do let r ← (around C C' Q (bare A)).serve (keeper key) {}; forged key r.1.2 r.1.1) ∧
  ∀ h m, Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → (bare A).Calls h m

/-! ## Unforgeability -/
/-- **A forger against robust Frazil gives a forger on the ideal steps of Frazil.** -/
def Reduces : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ)
  (A : KeyShown → X.Player (Bytes × Sig)) (h h' m : ℕ), X.Fine C C' ε → Under 17 p.dev ν μ F → 1 ≤ F → (∀ w, (A w).Calls h h' m) →
  Pr (game C C' Q ν A) ≤ 1.0018 * F ^ (Q * p.N) * ((3 * h' + 34 * m) * ε + Pr (MoulinTables.game C C' Q (reduce C C' Q ν μ A))) ∧
  (reduce C C' Q ν μ A).Calls (h + 1088 * m) (66 * m)
/-- **Theorem 3 over the ideal tools,** for one key, at the order 256, for each sampler within the factor `F` of a public move and the exact draw. -/
def Unforgeable : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ)
  (A : KeyShown → X.Player (Bytes × Sig)) (h h' m : ℕ), X.Fine C C' ε → Under 17 p.dev ν μ F → 1 ≤ F → Q ≤ 2 ^ 65 → (∀ w, (A w).Calls h h' m) →
  Pr (game C C' Q ν A) ≤ 1.0018 * F ^ (Q * p.N) * ((3 * h' + 34 * m) * ε + floor Q (h + 1088 * m) (66 * m) +
    smoothFactor ^ (3 * Q) * Real.exp (Q * Row.three.loss) * endTerm C C' Q (reduce C C' Q ν μ A) (h + 1088 * m) (66 * m) ^ (1 - 1 / 256 : ℝ))
/-- **In numbers,** with the noise from fitting chains on uniform bytes. At `ε = 2^-256`, `h' = 2^128` and `m = 2^120` the first term is under `2^-126`. At `m = 2^128` it is
`2^-122.8`, where Theorem 3 of proofs/frazil-robust.md gives `2^-124.3`, with the term for messages. The floor is
`2^-94` at `2^65` attempts, so the loss that proofs/frazil.md prints at `2^-128` is no claim at that cap. -/
def InNumbers : Prop := (∀ (p : Profile) (X : Firm p) (d : MoulinTables.Chains) (C C' : Finset p.Party) (Q : ℕ) (ε a : ℝ)
    (A : KeyShown → X.Player (Bytes × Sig)) (h h' m : ℕ), X.Fine C C' ε → ChainsFit d → p.dev = devs 17 d → Q ≤ 2 ^ 65 → (∀ w, (A w).Calls h h' m) →
    Pr (game C C' Q (drawn 17 d) A) ≤ factors p.N * ((3 * h' + 34 * m) * ε + floor Q (h + 1088 * m) (66 * m) +
      2 ^ (0.19 + a / 256) * max (endTerm C C' Q (reduce C C' Q (drawn 17 d) (roundings 17) A) (h + 1088 * m) (66 * m)) (bits a))) ∧
  (3 * 2 ^ 128 + 34 * 2 ^ 120) * bits 256 ≤ bits 126 ∧ factors 25 ≤ 1.002

/-- **The bound ends in the lattice problems,** and the forger calls the hash at most `h + 36,992 m` times. -/
def ToLattices : Prop := ∀ (p : Profile) (X : Firm p) (d : MoulinTables.Chains) (C C' : Finset p.Party) (Q : ℕ) (ε a : ℝ)
  (A : KeyShown → X.Player (Bytes × Sig)) (h h' m : ℕ), X.Fine C C' ε → ChainsFit d → p.dev = devs 17 d → Q ≤ 2 ^ 65 → (∀ w, (A w).Calls h h' m) →
  let B := forger C C' Q (reduce C C' Q (drawn 17 d) (roundings 17) A)
  Pr (game C C' Q (drawn 17 d) A) ≤ factors p.N * ((3 * h' + 34 * m) * ε + floor Q (h + 1088 * m) (66 * m) +
    2 ^ (0.19 + a / 256) * max (latticeTerm B (h + 1088 * m) (66 * m)) (bits a)) ∧ ∀ k, Law.Calls (fun _ => true) (B k) (h + 36992 * m)

/-! ## Keys show on true values alone -/
section Shows
variable {p : Profile} {X : Firm p} (C : Finset p.Party) (key : Key) (V : Vault p) (v : View p) (chals : List Chal)
/-- The reported number of position `k` is the true one. -/
def TrueAt (k : ℕ) : Prop := reported v k = statistic key.2 (V.nonces (position v k).attempt) (chals.getD k 0) + (V.kits (position v k).kit).mask
/-- The verdict bit at the reported number. -/
def PassesAt (k : ℕ) : Prop := (V.kits (position v k).kit).Passes .three (index p.seeds (reported v k))
/-- What must hold if the key of `j` at position `i` has shown. A chain needs the true coin, refusals on true numbers at all earlier positions, and for a keeper
all numbers of the view. A seed needs all honest signers on this view, true values, refusals at all earlier positions, and the true bit. -/
def Shows (B : Book p) (i : ℕ) (j : p.Party) : X.Keyed → Prop
  | .chain _ => v.toss = V.coins v.list.coin ∧ (∀ k < i, TrueAt key V v chals k ∧ ¬ PassesAt V v k) ∧
      (j ∈ keepers v.list.signers → ∀ k < done v, TrueAt key V v chals k)
  | .seed b _ => B.Agreed C v ∧ v.toss = V.coins v.list.coin ∧ (∀ k < done v, TrueAt key V v chals k) ∧ (∀ k < i, ¬ PassesAt V v k) ∧
      (PassesAt V v i ↔ b = true)
/-- A view, a position, an owner and a value. -/
abbrev Try (X : Firm p) := View p × Fin 16 × p.Party × X.Keyed
/-- The adversary lists views, positions whose bodies were sent in them, owners and values. It wins if a value is the key of its owner `j ∉ C⁺`, though this key must be
shut. -/
def guessed (C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (A : X.Player (List (Try X))) : P Prop := do
  let (l, _, W, V) ← closed ν (played C C' Q key (do
    (← A).mapM fun g => (fun t : Prop => (g, t)) <$>
      call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (.inr (.late (.probe g.1 g.2.1 g.2.2.1 g.2.2.2)))))
  pure (∃ y ∈ l, let ((v, i, j, k), t) := y; t ∧ v ∈ W.desk.book.called j ∧ v.steps ≠ [] ∧ Released v i ∧
    ¬ Shows C key V v (((W.seen j v.list.coin).map (·.chals)).getD []) W.desk.book i j k)
end Shows
/-- **At a position whose body it has sent, a chain or a seed of a party outside `C⁺` shows only on true values, at a live position, and for the true bit** (Lemma 2 (c) of
the base, on these messages), for each function in place of `H`. A tag that is met by another value than the key is priced with progress. -/
def KeysShut : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key)
  (A : X.Player (List (Try X))) (H : Bytes → Out) (h h' m n : ℕ), X.Fine C C' ε → A.Calls h h' m → Leaves (·.length ≤ n) A →
  (Env.fixed H : Hashing).Pr (guessed C key C' Q ν A) ≤ (3 * (h' + n) + 34 * m) * ε
/-- **No pair key of an honest pair opens in (D3),** and an honest party is cleared on each statement about values that it has sent, whatever the oracles answer. -/
def PairsShut : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (key : Key) (α : Type) (A : X.Player α)
  (g : (z : ((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead) → Two (Two (Two (fun _ => Out) Table.Val) After.Val) Ahead.Val z), X.Fine C C' ε →
  ∀ r ∈ (fixed g (played C C' Q key A)).support, let (_, F, W, V) := r
    (∀ e ∈ W.opened, Meets C e) ∧ ∀ j, (∀ c ∈ F.told j, fixed g (c.holds C' F V j) = pure True) ∧
      ∀ c ∈ W.told j, fixed g (lift (V := Ahead.Val) (c.holds C' key W.desk V j)) = pure True

end RobustTables
