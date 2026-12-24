import Freshet.Dealing.Statement.Reduction
import Freshet.Statement.Claims
import Freshet.Statement.Late
/-! # Freshet: the preparation and the views, joined

The preparation's game is forged at most as often as its identity keys are, plus one views game under `toViews`, which holds
all sessions, plus the loss of the dealing (`Simulates`). With the views game's reduction to the core and the core's bound
(`Views.Reduces`, `Core.BoundAnswer`) and the counts of
`toViews` (`Counts`) this gives the forgery theorem of the preparation and the views together, against a corrupt coordinator
and `f` corrupt parties (`Unforgeable`). The core's second bound (`Core.Late.Bound`) gives a second form of the theorem, with
one term of MLWE for each key (`UnforgeableLate`). `Dealing.Statement.Carries` says when the views game is won on runs whose
output passes with an honest vouch. The list of theorems says which of these claims are proved.

**Against Theorem 1 of `proofs/freshet.md`.** The event is the same. The game is narrower: one list of parties; one shape for all
sessions, each of `K L` views from a multiple of `L`, with views and terms fixed ahead; ideal links and ideal coins, so no
term for ML-KEM, one-time signatures, fresh seeds, streams or tags; and ideal signatures on notarize votes, so `forged` pays
for vouches alone. The game's file lists the rest. The loss is larger.
* *Attempts.* `U` is fixed ahead and counts each attempt at a session that might run, and a corrupt coordinator fails
  attempts at no cost. Each term of `perKey` or `perKeyLate` is paid `U K` times: the lattice terms, the budget, `δ` and the core's small terms.
  So `A` attempts at each range of views cost `log₂ A` bits on each of them.
* *The locks.* Their loss is paid once for the one list of parties, also where sessions serve the same views. Theorem 1 pays it once for all lists. Here each
  further list would pay it again, which is `2^-58.0` at `2^128` calls for `2^20` lists, and no
  claim sums over lists. Paying once rests on the game's numbering of a table's entries by session and key, which the
  specification and the code lack. `Dealing.Statement.Unnumbered` carries both forms to tables with no such numbers. There it
  rests on the digest of plan and keys, one call of an oracle that names the session. No claim makes the step from this call
  to the specification's chain of digests, which costs `Q²/2^512` in Lemma 3 of `proofs/freshet-adaptive.md`. The join of these bounds to the specified digests
  takes that step as a premise, and it is not shown that its term adds to them.
  The first term of the loss is `2 Q/|F|`, where Lemma 3 of `proofs/freshet.md` has `Q/|F|`, and `Setting.Valid` caps the field at `q^9` elements.
* *The core.* In `Unforgeable` there are `L + 1` terms of MLWE for each key where Theorem 1 has one (10 bits at `L = 1024`). The
  budget's failure, `δ` and the collision term `Q²/2^512` are paid for each guessed nonce, and the salt term is about
  `16 L (L + 1) Q/2^384` against `L Q/2^383`. `UnforgeableLate` pays MLWE, the budget and `δ` once for each key, as Theorem 1 does, and `Freshet.Statement.Late` lists what it still loses.
* *The dealing.* The test at degree `f` costs three times the term of Theorem 1.

**Figures**, for `2^30` views under one list of parties, in sessions of 1,024 views with `A` attempts at each. A chain makes up to `f + 1` tries, and the
specification numbers attempts in one byte. `JoinedFigures`, `JoinedAttempts`, `LateFigures` and `LateAttempts` in
`Dealing.Witness.Committee` give the factors and the statistical terms. The bits left on the two lattice problems are computed from these factors and the
estimates 181.0 and 186.3 for one instance (core-SVP). They take the advantage as linear in the work, which is a
heuristic, and a solver's time as the forger's. This last step leaves out, in both forms, that a solver draws a whole answer at one call, up to
`2^10.5` blocks of the hash for `draw`, and for `weights` at 16 keys `2^11.7` at 25 parties and `2^12.0` at 4 (computed).

| `N` | `A` | `K` | MLWE | budget | MLWE, second form | budget, second form | SelfTargetMSIS, both |
|-|-|-|-|-|-|-|-|
| 25 | 1 | 1 | 151.0 | `2^-130.0` | 161.0 | `2^-140.0` | 156.3 |
| 25 | 9 | 1 | 147.8 | `2^-126.8` | 157.8 | `2^-136.8` | 153.1 |
| 128 | 43 | 4 | 145.6 | `2^-124.6` | 153.6 | `2^-132.6` | 150.9 |
| 128 | 256 | 4 | 143.0 | `2^-122.0` | 151.0 | `2^-130.0` | 148.3 |

At 128 parties `L = 256`, so a session has `K = 4` keys. In each line the second form raises the weaker of the two lattice
figures by 5.3 bits (from 151.0 to 156.3 in the first line), since SelfTargetMSIS then binds. The budget's columns are fixed terms. Lean proves `2^-160` for a key,
which the first form pays for each key and guess and the second for each key (the `2^-168` of Theorem 1 would give 8 bits
more). In each line and both forms the locks of the one list cost `2^-206.0` a call, which is `2^-78.0` at `2^128`
calls. They count `qh + (2N + K + 10) qm + N U K` calls of `G`, so a move that is no call costs as much as 61 calls at 25
parties with one key a session. The locks' term passes the budget's figure near `A 2^76` such calls in the first form and
`A K 2^66` in the second, and is the largest statistical term from there on. The table leaves out `forged`, which holds `N`
terms of the identity scheme's EUF-CMA (4.6 bits at 25 parties and 7 at 128). For Theorem 1, Table 3 of `proofs/freshet.md` prints 161.0 and 156.3 bits, `2^-148` for the budget and
`2^-78.9` for the locks at `2^128` calls.

**What the solvers inherit** from the one-signer bound.
* In both forms the MLWE solver draws continuous Gaussians exactly, on `2,816 L` coordinates (2.9 million at `L = 1024`), and
  the SelfTargetMSIS solvers draw discrete Gaussians exactly. No term pays for finite precision. `Cost.oneSigner` bounds the
  game of `ShortLived` by other programs, with counted steps and `2^-199` a reduction for precision, in ranges that these
  parameter sets meet. The first form reaches that game, by `embed` and `embedAt`. The composition is not made, and would add
  about `2^-169 A` over the `2^30 A` solvers. The solvers of the second form (`Core.Late.toKey`, `Core.Late.toSis`) skip that
  game. So the second form's figures for MLWE (161.0 bits) rest on `Core.Late.Bound` with exact draws alone. No form with
  finite precision or counted steps backs them, and the path through `Cost.oneSigner` gives the first form's 151.0.
* SelfTargetMSIS is the form with the verifier's two calls of `H`. `Ladder.OneOracle` carries a solver with `n` calls to one
  oracle at `(n + 2)²/2^384`, which is `2^-98 A` over the solvers at `2^128` calls. This is above the budget's figure in the first
  form, about `2^42` times that of the second (`2^40` at `K = 4`), and under the locks' term for `A ≤ 256`.
  `Ladder.UniformBall` goes on to the published form at `(n + 1)/2^400`.
* One uniform matrix, apart from `ρ`, serves all keys, so work on the matrix ahead of time is not counted.

`Dealing.Statement.Costs` counts the calls of each solver. Running time is not counted, and the game's file says where calls
and work part.

**The loss of the dealing** has five parts. False rows under a held deal (as in `RowsConsistent`): `3 Q C(N - f, f + 2) (2/q)^reps`
and `9 Q²/2^512`. A call, or a first use, that meets a hidden value of an honest dealer before the lazy run draws it (a
seed, the opening of a lot, a master): at most `4 (U N (Λ + 1) + 1) Q / q^17`. A call of a root at the hidden salt of a link
between honest parties, which names its link: `Q/2^256`. Two openings with one digest, or a corrupt lot's digest met only
after an honest party took it: `(3 Q² + (N + 3) Q)/2^512`, since a fresh digest meets the others at its label, the sent one
and the `N` taken ones. A fresh `tab` that meets an earlier `tab`, or the first 64 bytes of an earlier input of a block's digest,
so that `toViews` has named a block after the wrong session: `Q²/2^512`. Here `Q` counts one for each of the adversary's calls, and `perMove` for each of its other moves,
which covers the game's calls of all oracles but `H`. No part of this loss reads `H`. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- What the claims need of the parameters: the sizes and the sampler (`Setting.Valid` and the views game's), strings of
vouches that name their key and terms, and terms that cover only the views of their key's range. -/
def Setting.Fit (G : Setting) : Prop := G.Valid ∧ G.views.Valid ∧
  (∀ pk terms pk' terms', G.str pk terms = G.str pk' terms' → pk.encode = pk'.encode ∧ terms = terms') ∧
  ∀ (s : Fin G.U) (k : Fin G.K) (tab : Dig) (v : ℕ), G.covers (List.ofFn tab ++ G.terms s k) v → v / G.L = G.first s + k.val
/-- A bound on the calls of all oracles but `H` that the game makes for one move of the adversary (`MoveCalls` in
`Dealing.Statement.Costs`). It is a loose bound, `2^23.9` at 25 parties with one key a session and `2^31.7` with 16 keys. -/
def Setting.perMove (G : Setting) : ℕ := (G.N + 8) * (G.Λ + 8) * (G.V + G.K * G.D + 8)
/-- The loss of the dealing, for `Q` calls of oracles in all. -/
def lossDeal (G : Setting) (Q : ℕ) : ℝ :=
  3 * Q * ((G.N - G.f).choose (G.f + 2) : ℝ) * (2 / (Common.q : ℝ)) ^ G.reps +
    (13 * (Q : ℝ) ^ 2 + (G.N + 3) * Q) / 2 ^ 512 +
    4 * Q * ((G.U * G.N * (G.Λ + 1) + 1 : ℕ) : ℝ) / (Common.q : ℝ) ^ 17 + Q / 2 ^ 256

/-! ## Forged vouches -/
/-- Runs code of the game with `H` answered by `h`, and the other oracles as private ones. -/
def apart {Q : Type} {R : Q → Type} (h : Bytes → Prog Q R Out) : (z : Point G) → Prog (Q ⊕ Point G) (Two R Point.Ans) z.Ans
  | .h x => (h x).via fun y => call (Sum.inl y)
  | z => call (Sum.inr z)
/-- The identity key of party `i` is the challenge. The output is `i`'s vouch in the card. -/
def toEuf (𝒜 : Adversary G) (i : Party G) : G.Γ.Forger (Bytes × G.Γ.Sig) := fun pk => aside Point.law do
  let h (x : Bytes) : Prog _ (Two (fun _ => Out) fun _ : Bytes => Option G.Γ.Sig) Out := call (Sum.inl x)
  let a ← sample (unif (Rho × Mat))
  let k ← (each G.N fun _ => G.Γ.keygen.via fun x => read (.h x)).via (apart h)
  let r ← ((𝒜 (a, update (fun j => (k j).1) i pk)).serve (host a) .empty).via fun x =>
    match x with
    | .inr (j, m) => if j = i then call (Sum.inl (Sum.inr m)) else (below (fun j => (k j).2) (.inr (j, m))).via (apart h)
    | .inl y => (read y).via (apart h)
  pure (G.str r.1.pk r.1.terms, r.1.vouches (if e : ∃ n, r.1.who n = i then e.choose else 0))
/-- The forged vouches: the sum over parties of the advantage of `toEuf` against the identity scheme. -/
def forged (𝒜 : Adversary G) : ℝ := ∑ j, G.Γ.euf World.rom.env (toEuf 𝒜 j)

/-! ## Claims -/
/-- **The dealing simulates.** For an adversary with at most `qh` calls of oracles and `qm` other moves, the preparation's
game is forged with chance at most the sum over the `N` parties of a forgery of the party's identity key (`forged`), plus the
views game under `toViews`, plus the loss of the dealing at `qh + qm perMove` calls. One views game holds all sessions, since
the entries of a table are numbered by session. -/
def Simulates : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G) (qh qm : ℕ), (∀ i, (𝒜 i).Calls Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  chance 𝒜 Ending.Forged ≤ forged 𝒜 + Views.chance G.views Views.fewFinal (toViews 𝒜) +
    lossDeal G (qh + qm * G.perMove)

/-- The identity scheme makes a key, and signs, with at most `w` calls of `H`. -/
def Setting.SchemeCalls (G : Setting) (w : ℕ) : Prop :=
  G.Γ.keygen.Calls (fun _ => true) w ∧ ∀ k m, (G.Γ.sign k m).Calls (fun _ => true) w
/-- **What `toViews` asks of the views game**, for an adversary with at most `qh` calls of oracles and `qm` other moves. The
calls of `H` and those of `G` are bounded separately, each with the whole of `qh`. The other moves add `w + 4` calls of `H`
each (a signature, or the challenge of a finalize vote), `K + 2` of `G` (a vote makes two, and a table `K + 1`)
and one vote, and the `N` identity keys add `N w` calls of `H`. The bounds of the views game do not count its moves
`key`, `table`, `entry` and `deal`, which `ViewsMoves` in `Dealing.Statement.Costs` counts. -/
def Counts : Prop := ∀ (G : Setting) (w : ℕ), G.SchemeCalls w → ∀ (𝒜 : Adversary G) (qh qm : ℕ),
  (∀ i, (𝒜 i).Calls Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  (∀ a, (toViews 𝒜 a).Calls Views.Move.isH (qh + qm * (w + 4) + G.N * w)) ∧
  (∀ a, (toViews 𝒜 a).Calls Views.Move.isG (qh + (G.K + 2) * qm)) ∧
  ∀ a, (toViews 𝒜 a).Calls Views.Move.isVote qm

/-- The core's bound for one key, at an adversary `𝔅` of the core with `h` calls of `H`: the one-signer bound with no guess
and with the guess of each nonce, which rests on ML-DSA-65's own MLWE and SelfTargetMSIS, and for each of these the budget's
failure and the small terms. -/
def perKey (W : Widths) (eS μ e δ : ℝ) (o₀ : G.views.S.Off) (h : ℕ) (𝔅 : Core.Adversary G.views.S) : ℝ :=
  Core.shortBound G.views.S W eS μ h (Core.embed o₀ 𝔅) +
    ∑ n ∈ range G.views.S.cap, ((1 + e) * Core.shortBound G.views.S W eS μ h (Core.embedAt o₀ n 𝔅) + δ) +
    (G.views.S.cap + 1) * (Core.overBudget G.views.S + Core.small G.views.S h)
/-- The calls of `H` that reach the core: those of `toViews` (`Counts`) and four for each vote. -/
def Setting.coreCalls (G : Setting) (w qh qm : ℕ) : ℕ := qh + qm * (w + 4) + G.N * w + 4 * qm
/-- The bound for an adversary with `qh` calls of oracles and `qm` other moves: forged identity keys, the loss of the
dealing, the core's bound for each of the `U K` keys, and the loss of the locks, once for the one list and for tables
numbered by session. -/
def bound (w : ℕ) (W : Widths) (eS μ e δ : ℝ) (o₀ : G.views.S.Off) (𝒜 : Adversary G) (qh qm : ℕ) : ℝ :=
  forged 𝒜 + lossDeal G (qh + qm * G.perMove) +
    ∑ j ∈ range (G.U * G.K), perKey W eS μ e δ o₀ (G.coreCalls w qh qm) (Views.toCore j (toViews 𝒜)) +
    Views.lockLoss G.views (Views.gCalls G.views (qh + (G.K + 2) * qm) qm)
/-- **The forgery theorem of the preparation and the views.** Besides `Setting.Fit` and the identity scheme's calls, it takes
the premises of the core's bound: those of the one-signer bound on the signer's widths (`Signer.Fit`), and a nonce's image
near uniform (`Core.ImageNear`). -/
def Unforgeable : Prop := ∀ (G : Setting) (w : ℕ), G.Fit → G.SchemeCalls w → ∀ (W : Widths) (eS μ e δ : ℝ),
  G.views.S.Fit W eS μ → 0 ≤ e → Core.ImageNear G.views.S e δ → 0 ≤ δ →
  ∀ (o₀ : G.views.S.Off) (𝒜 : Adversary G) (qh qm : ℕ),
  (∀ i, (𝒜 i).Calls Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  chance 𝒜 Ending.Forged ≤ bound w W eS μ e δ o₀ 𝒜 qh qm

/-- The core's second bound for one key (`Core.Late.Bound`), at an adversary `𝔅` of the core with `h` calls of `H`: one term of
MLWE, `L + 1` terms of SelfTargetMSIS, and the budget's failure once. -/
def perKeyLate (W : Widths) (eS e δ : ℝ) (h : ℕ) (𝔅 : Core.Adversary G.views.S) : ℝ :=
  Core.Late.fresh G.views.S h + Core.overBudget G.views.S + G.views.S.cap ^ 2 / 2 ^ 384 +
    keyFactor G.views.S W eS * World.rom.mlwe65 (Core.Late.toKey W 𝔅) +
    endFactor G.views.S W eS * (World.rom.stmsis65 (Core.Late.toSis W none 𝔅) + δ +
      (1 + e) * (∑ n ∈ range G.views.S.cap, World.rom.stmsis65 (Core.Late.toSis W (some n) 𝔅) + Core.Late.fresh G.views.S h))
/-- The bound with this term for each of the `U K` keys. -/
def boundLate (w : ℕ) (W : Widths) (eS e δ : ℝ) (𝒜 : Adversary G) (qh qm : ℕ) : ℝ :=
  forged 𝒜 + lossDeal G (qh + qm * G.perMove) +
    ∑ j ∈ range (G.U * G.K), perKeyLate W eS e δ (G.coreCalls w qh qm) (Views.toCore j (toViews 𝒜)) +
    Views.lockLoss G.views (Views.gCalls G.views (qh + (G.K + 2) * qm) qm)
/-- **The forgery theorem with one term of MLWE for each key.** The game and the event are those of `Unforgeable`. The premise
on a nonce's image is that of the core's second bound (`Core.Late.RawNear`). -/
def UnforgeableLate : Prop := ∀ (G : Setting) (w : ℕ), G.Fit → G.SchemeCalls w → ∀ (W : Widths) (eS μ e δ : ℝ),
  G.views.S.Fit W eS μ → 0 ≤ e → Core.Late.RawNear W e δ → 0 ≤ δ → ∀ (𝒜 : Adversary G) (qh qm : ℕ),
  (∀ i, (𝒜 i).Calls Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  chance 𝒜 Ending.Forged ≤ boundLate w W eS e δ 𝒜 qh qm
end Freshet.Dealing
