import Seed.Statement.LazyEpoch
import Seed.Statement.LazyPhaseDigests
import Seed.Statement.EpochSeeded
/-! # The reductions of the epoch over the real layers are local

The reductions of Seed.Statement.EpochReal draw their tables whole, and toEuf, toOpen and toKey replay the session's
calls at each answer, in about 2^145 steps at the sizes below. Each reduction is also its draw followed by a host. At
its start the host reads the seeds of all keys, the long-term secrets and what they give, and a sign and a fresh value
for each shared value. Then a round of the session or the phase reads 4 roundReads cells at most, and each call a number
that grows with N and the keyed views, calls passed on included. The claim counts cells and does not name the host, so a
host that replays would meet it too. The hosts of the proof keep the states of session and phase. They are openHost,
outerHost, sessionHost and keyHostOn in Seed.Proof.LazyEpochRealOpen, LazyEpochRealEuf and LazyEpochRealSim, over xKept
and leftKept in LazyEpochRealSession.

toEuf is local once it has the key, and it alone ends in a hardness game. The other reductions are covered stage by
stage, and each stage that has a clause passes rounds on one for one.
* The session's KEM keys: toSession for each table of phase keys, then toSigned, unsign and toCca of LazySession.
* Session and long-term signing keys (toEufAt): toSession, then toSigned and forgeOn of LazySession.
* The phase's KEM keys: toOpen, upTo and rest, then the reductions of LazyPhaseDigests and LazyPhaseKem.
* The named view's key: toKey, then the reductions for one key in Seed.Statement.Lazy.

With hashed seeds the simulator of Seed.Statement.EpochSeeded comes first, and it is local too. At N = 128, 1,960 rows,
16 keyed views, 2^39 processes, 2^64 calls and 2^43 rounds of session and phase together, the bound on calls and reads
for toEuf, toOpen, toSession or toKey is near 2^77.6, and near 2^83.1 at 2^14 rows and keyed views. With the stages for
the session's KEM keys it is near 2^79.1, and 2^88.9 over hashed seeds with 2^10 restarts. It counts all points of F and
is not tight.

Limits. No clause covers upTo, which answers as the sender up to the call begin, nor toKem's draw of the seeds of phase
keys, which later stages read free, nor a finder for the collisions of digests. The clause on rest draws the sender's
values afresh, where KeysOpen.toCca has drawn them and upTo has read them. No theorem or witness joins the stages to a
term of the bounds. Not counted: steps of computation, among them the search through kept digests, and the fixed parts
of the world and the code for digests, which are read free. Adversaries are classical. -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Common Cells Keys KeysSim
open Session.Real (secretCells drawCells expandCells roundReads)
variable (w : World) {Q : Type} {A : Q → Type}

/-! ## Cells -/
/-- One cell for each phase key's seed, and those of the session on expanded secrets. -/
def seedCells : Cells w.Seeds := (table w.Pr (one w.Ss)).prod <|
  (((secretCells w.seed).prod (drawCells w.seed w.Dg w.Y)).prod (table (w.Pr ⊕ w.P) (one w.Ss))).prod <|
    (table w.Pr (one w.Gs)).prod <| (table w.P (one w.Lg)).prod (expandCells w.seed w.Ss w.Gs w.Lg)
def sealedCells : Cells (Sealed w.Lb w.C) := (one _).prod <| (one _).prod (tablesCells w.Lb w.C)
/-- One cell for each batch seed, key seed and coins of a ciphertext. -/
def batchCells : Cells (Phase.Real.Secrets Zp w.Bs w.Sd w.Cn w.EK w.f) :=
  (table (Phase.Name Zp w.f) (table Zp (one w.Bs))).prod <| (table _ (one w.Sd)).prod (table _ (one w.Cn))
def digestCells : Cells (Phase.Real.Hashes w.keys.keys w.Dg) := Phase.Real.hashCells (KeysOpen.base w.keys) w.Dg
def keysCells : Cells w.KeysDraws := (w.batchCells.prod <|
  ((table w.keys.keys.τ.Run (table Zp (table w.Bs (one (w.I → Zp))))).prod
    (table w.keys.keys.τ.Run (table Zp (table w.Bs (one (Fin w.k' → Zp)))))).prod w.digestCells).prod w.sealedCells
def fixedCells : Cells w.Fixed := w.batchCells.prod w.digestCells
variable {w}
/-- The simulator's draws, in a type that does not name the secrets. -/
def plain {x : w.Fixed} (z : (sim x).keys.Draws) : w.keys.keys.Draws :=
  ⟨z.values, z.blind, z.stream, z.weigh, z.flip, z.fresh⟩
variable (w)
abbrev SessionDraws := w.Fixed × w.keys.Draws w.Lb × (w.Run → w.U → w.Y)
abbrev KeyDraws := w.Seeds × w.Fixed × w.keys.keys.Draws × (Fin 205 → Zp) × Bool
instance : Fintype w.SessionDraws := .ofFinite _
instance : Fintype w.KeyDraws := .ofFinite _
/-- The draws of toSession and toKey, in the order in which they are made. -/
def sessionDraw : Prog Q A w.SessionDraws := do
  let x ← whole w.Fixed
  let z ← whole ((sim x).Draws w.Lb)
  let g ← whole (w.Run → w.U → w.Y)
  pure (x, (plain z.1, z.2), g)
def keyDraw : Prog Q A w.KeyDraws := do
  let y ← whole w.Seeds
  let x ← whole w.Fixed
  let e ← whole ((sim x).keys.Draws × (Fin 205 → Zp) × Bool)
  pure (y, x, plain e.1, e.2)

/-! ## The claims -/
/-- The cells and calls for one call of the adversary, with N parties at most in a committee. -/
def reads (N : ℕ) (x : w.Call) : ℕ :=
  cost (· matches .seed (.signed (.round ..)) | .round ..) (4 * roundReads w.V Zp) 0 x +
    16 * (4 * N + 2 * Fintype.card w.R + 1)
/-- The cells read at the start: seeds, long-term secrets and what they give, and a sign and a value for each shared
value. -/
def opening : ℕ := 3 * Fintype.card (w.Pr ⊕ w.P) + 2 * Fintype.card (Phase.KeyV w.R) + 5
/-- toEuf, toOpen, rest, toSession and toKey are local, and two draws in parts are whole draws. -/
def RealLazy : Prop := ∀ N, 1 ≤ N → (∀ s, (w.p.committee s).card ≤ N) →
  (∀ seeds π, ∃ B : w.VK → w.Adversary → _,
    (∀ 𝒜, toEuf seeds π 𝒜 = call (R := Sig.Reply w.VK w.Sg) none >>= fun key => B key 𝒜) ∧
    ∀ key, Local (w.seedCells.prod w.keysCells) (whole _) (w.reads N) w.opening (B key)) ∧
  (∀ seeds, Local w.seedCells (whole _) (w.reads N) w.opening (toOpen seeds)) ∧
  (∀ α v h, Local w.sealedCells (whole _) (fun _ => 9) 0
    (fun 𝒜 : KeysOpen.Adversary w.keys w.Dg w.Sd w.Cn w.Lb α => whole _ >>= fun s => KeysOpen.rest s v 𝒜 h)) ∧
  ∀ c, (∀ ψ own, Local (w.fixedCells.prod <| ((phaseCells w.keys.keys).prod <| w.sealedCells.prod (one _)).prod
      (table w.Run (table w.U (one w.Y)))) w.sessionDraw (w.reads N) w.opening (toSession c ψ own)) ∧
    Local (w.seedCells.prod <| w.fixedCells.prod <| (phaseCells w.keys.keys).prod <| (one _).prod (one _)) w.keyDraw
      (w.reads N) w.opening (toKey c) ∧
    ∀ (Q : Type) (A : Q → Type), (w.sessionDraw : Prog Q A _).Same (whole _) ∧ (w.keyDraw : Prog Q A _).Same (whole _)
/-- The first stages pass rounds on one for one, and make a bounded number of calls for one. -/
def Stages : Prop := ∀ N, 1 ≤ N → (∀ s, (w.p.committee s).card ≤ N) →
  (∀ (𝒜 : w.Adversary) n,
    (𝒜.Calls (· matches .seed (.signed (.round ..))) n →
      ∀ c ψ own, (toSession c ψ own 𝒜).Calls (· matches .signed (.round ..)) n) ∧
    (𝒜.Calls (· matches .round ..) n → ∀ seeds, (toOpen seeds 𝒜).Calls (· matches .play (.act (.round ..))) n) ∧
    (𝒜.Calls (fun _ => true) n →
      (∀ c ψ own, (toSession c ψ own 𝒜).Calls (fun _ => true) ((4 * N + 2 * Fintype.card w.R + 1) * n)) ∧
      ∀ seeds, (toOpen seeds 𝒜).Calls (· matches .play _) ((3 * N + 1) * n))) ∧
  ∀ α (𝒜 : KeysOpen.Adversary w.keys w.Dg w.Sd w.Cn w.Lb α) s v h n,
    (𝒜.Calls (· matches .play (.act (.round ..))) n → (KeysOpen.rest s v 𝒜 h).Calls (· matches .act (.round ..)) n) ∧
    (𝒜.Calls (· matches .play _) n → (KeysOpen.rest s v 𝒜 h).Calls (fun _ => true) (2 * n))
variable (Φ : Type) [Fintype Φ] [Nonempty Φ]
/-- One cell for each phase seed, each batch seed and each seed of a phase key. -/
def drawnCells : Cells ((w.Pr → Φ) × (w.Pr → w.Name → w.Bs) × w.Oracles Φ) :=
  (table w.Pr (one Φ)).prod <| (table w.Pr (table w.Name (one w.Bs))).prod <|
    (table _ (one Φ)).prod (table _ ((one w.Ss).prod (table w.Name (one w.Bs))))
/-- The simulator for hashed seeds reads each phase seed at its start, and makes L + 1 calls and reads an answer at
most. -/
def DrawnLazy : Prop := ∀ L, Session.Real.Restarts w.seed L →
  Local (w.drawnCells Φ) (whole _) (fun _ => L + 1) (Fintype.card w.Pr) (toDrawn (w := w) (Φ := Φ))
end Seed.EpochReal.World
