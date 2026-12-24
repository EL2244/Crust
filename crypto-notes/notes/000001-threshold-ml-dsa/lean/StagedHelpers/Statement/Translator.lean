import StagedHelpers.Statement.Parties
import StagedHelpers.Statement.Steps
/-! # Staged openings on three helpers: the translator

The translator turns a forger on messages into a forger of the ideal steps. It runs the code of the honest parties on a source of its own, which holds no key
and none of the hidden pieces. It draws the random functions itself.

* Each row that reads the hidden piece `J`, and each list of `w~₁`, is uniform. The other rows follow from named values.
* Seeds and subkeys for `J` are uniform. When a seed shows, the translator sets `G` there to fit what the ideal steps have shown: at `R^η` when an attempt is
  settled, at each subkey that is sent, at `R^V` when its last share leaves, and at `R^m` and `R^u` in a true release.
* A share of `ψ'`, of `ψ` or of a lock on a known piece is uniform, but for the last honest one, which completes the sum. One honest signer of each pool, the
  *lead*, carries the hidden part of the key. So a sum is a value of the ideal steps at the lead's challenge, plus known values.
* It takes a MAC only on a value that its helper gave.

It runs the forger once and makes no search. A move costs sums over the signers and attempts of at most one batch for each honest signer, but the model draws the streams of a batch as one
record. Running time is not counted. No theorem shows that the translator keeps a forger's chance of a win, counts its calls, or gives a bound on forgery on messages.

**The terms.** `ε` stands for `q^-11`. The term `2 (h + m) ε` pays for calls at hidden seeds and subkeys, those of honest signers on seeds that they are told among
them, and for false verdicts and tokens. Its square pays for two views with one hash, which is a random oracle here. The cap `N` counts attempts that take a
message, as `Q_s` of proofs/nunatak.md does. -/
noncomputable section
namespace StagedHelpers
open Classical Finset Function Common Common.Regularity Nunatak
open scoped BigOperators
open Nunatak.Protocol (Party Role Roles ModPair lackedBy lacking xi xi')
variable {L : Lock} (Γ : Setting) (W : World)

variable (L) in
/-- The translator's own random functions: those of the game, and the uniform rows and list of each batch. -/
abbrev Own := Table L ⊕ ℕ
abbrev Own.Val : Own L → Type := Two Table.Val fun _ => (Role → Rows L) × (Ix → High)
def Own.law : (z : Own L) → PMF z.Val | .inl z => z.law | .inr _ => unif _
variable (L) in
/-- Code that calls the ideal steps and the translator's own functions. -/
abbrev Relay := Prog ((W.Q ⊕ Steps.Ask) ⊕ Own L) (Two (Two W.R Steps.Ask.Reply) Own.Val)
def ideal (x : Steps.Ask) : Relay L W x.Reply := call (R := Two (Two W.R Steps.Ask.Reply) Own.Val) (.inl (.inr x))
def own (z : Table L) : Relay L W z.Val := call (R := Two (Two W.R Steps.Ask.Reply) Own.Val) (.inr (.inl z))
def drawnFor (b : ℕ) : Relay L W ((Role → Rows L) × (Ix → High)) := call (R := Two (Two W.R Steps.Ask.Reply) Own.Val) (.inr (.inr b))

variable (L) in
/-- The values set over `G`, the numbers of nonces and attempts in the ideal steps with what these have shown, and what honest signers have sent. -/
structure Notes where
  set : (z : Hash L) → Option z.Val := fun _ => none
  (nonce : Item → Option (ℕ × Top) := fun _ => none) (attempt : Item → ℕ := 0) (nonces attempts : ℕ := 0)
  (stored low : Item → Vec 6 Fq := 0) (opened : Item → Vec 5 Fq := 0) (rel : Item → Option Rel := fun _ => none)
  (sentLow : Item → ℕ → Vec 6 Fq := 0) (sentResponse : Item → ℕ → Vec 5 Fq := 0) (sentLock : Item → ℕ → Piece → L.F × L.F := 0)
namespace Notes
variable (z : Notes L)
def put (y : Hash L) (v : y.Val) : Notes L := { z with set := update z.set y (some v) }
def top (ν : Item) : Top := ((z.nonce ν).map (·.2)).getD 0
def number (ν : Item) : ℕ := ((z.nonce ν).map (·.1)).getD 0
end Notes

section Known
variable (pk : Key) (named : Party → Vec 5 Fq) (B : Book L)
/-- The two pieces that the corrupt helper holds in the batch `b`. -/
def known (b : ℕ) : Finset Piece := univ.erase (Γ.hidden (B.pool b))
/-- The lead of the batch `b`, its first honest signer. -/
def lead (b : ℕ) : ℕ := sInf (Γ.honest (B.pool b).signers : Set ℕ)
/-- The challenge that `j` fixed. -/
def Book.chal (α : Item) (j : ℕ) : Chal := ((B.fixed α j).map (·.2)).getD 0
/-- The true seeds `R^η`. -/
def etaSeeds (σ : Seeds L) (α : Item) : Piece → L.F := fun K => σ.total (B.pool α.1).signers K (·.reta α.2)
/-- The known pieces of an attempt. -/
def knownParts (z : Notes L) (α : Item) : Relay L W Parts := partsOf Γ (own W) B (known Γ B α.1) (fun _ => z.top (B.nonce α)) α
/-- The rows of all three roles: those that an honest helper sends, and those that the corrupt helper would send if it followed the protocol. -/
def allRows (z : Notes L) (b : ℕ) : Relay L W (Role → Rows L) := do
  let rq := (B.batch b).rq; let J := Γ.hidden rq.pool; let n := rq.plan.attempts.length
  let (σ, _) ← seedsOf Γ (own W) B b; let (u, _) ← drawnFor W b
  let v ← below n {} fun t => knownParts Γ W B z (b, t)
  pure fun r => let y := rowsOf pk rq σ (fun K => named (rq.pool.roles (lacking K))) v r; let r' : Role := if r = 0 then 0 else 1
    if rq.pool.roles r = Γ.corrupt then y else Rows.trim (r := r) (n := n) { u r with
      s := if J ∈ sends r then (u r').s else y.s, v := if J ∈ sends r then (u r').v else y.v, view := update y.view J ((u 0).view J) }
/-- The streams of a batch, where the lead's shares of `s₁` and of the tags on the key are what the rows leave if the hidden parts are zero. -/
def zeroed (rows : Role → Rows L) (σ : Seeds L) (b : ℕ) : (ℕ → Vec 5 Fq) × (Piece → ℕ → Fin 256 → L.F) :=
  let rest := (B.pool b).signers.erase (lead Γ B b)
  let s (j : ℕ) := σ.share j (·.s); let g (K : Piece) (j : ℕ) := partShare σ j K fun r y => y.sigma K r
  (update s (lead Γ B b) (-(rows 0).s - (rows 1).s - ∑ j ∈ rest, s j), fun K => update (g K) (lead Γ B b) (-∑ r, (rows r).sigma K - ∑ j ∈ rest, g K j))
/-- A uniform message, or the one that completes the sum `total` if `j` is the last honest sender. -/
def complete {M : Type} [AddCommGroup M] [Fintype M] (b j : ℕ) (total : Option M) (sent : ℕ → M) : Relay L W M :=
  total.elim (sample (unif M)) fun y => pure (y - ∑ i ∈ (Γ.honest (B.pool b).signers).erase j, sent i)
/-- All honest signers took one message and fixed on the true seeds. -/
def Faithful (σ : Seeds L) (α : Item) : Prop := ∃ msg, B.Agreed Γ α msg (etaSeeds B σ α)
end Known

section Simulator
variable (pk : Key) (named : Party → Vec 5 Fq)
/-- The low part of attempt `α` shows, at the true challenge or at the lead's. -/
def showLow (B : Book L) (σ : Seeds L) (α : Item) (z : Notes L) : Relay L W (Notes L) :=
  (fun v : Option (Vec 6 Fq) => { z with low := update z.low α (v.getD 0) }) <$>
    ideal W (.low (z.attempt α) (if Faithful Γ B σ α then none else some (B.chal α (lead Γ B α.1))))
/-- The share `ψ_j` on attempt `α`. The last honest one on a nonce opens it, truly or at the lead's challenge. The honest signers may have spent the nonce on attempts
of several batches, which have one pool. -/
def respond (B : Book L) (j : ℕ) (α : Item) (last : Prop) (z : Notes L) : Relay L W (Vec 5 Fq × Notes L) := do
  let ν := B.nonce α; let S := (B.pool α.1).signers; let used (i : ℕ) := (B.spent ν i).getD α; let first := lead Γ B α.1
  let (σ, _) ← seedsOf Γ (own W) B α.1; let (σ', _) ← seedsOf Γ (own W) B ν.1
  let (total, z) ← if last then do
      let o : Option (Vec 5 Fq × Option Rel) ← if B.SpentOn Γ α ∧ Faithful Γ B σ α then ideal W (.reveal (z.attempt α)) else
        Option.map (·, none) <$> ideal W (.stray (z.number ν) (B.chal (used first) first))
      let ψ := (o.map (·.1)).getD 0
      let keyed ← (Γ.honest S).toList.mapM fun i => do
        let (τ, _) ← seedsOf Γ (own W) B (used i).1
        pure (8 • scale (B.chal (used i) i) ((zeroed Γ B (← allRows Γ W pk named B z (used i).1) τ (used i).1).1 i))
      pure (some (ψ - ∑ i ∈ S \ Γ.honest S, σ'.share i (·.xi ν.2) + keyed.sum),
        { z with opened := update z.opened ν ψ, rel := update z.rel α (o.bind (·.2)) })
    else pure (none, z)
  let y ← complete Γ W B α.1 j total (z.sentResponse ν)
  pure (y, { z with sentResponse := update z.sentResponse ν (update (z.sentResponse ν) j y) })
/-- Sets the pad of the hidden piece at the seed `R`, so that the rows open to `V`. -/
def setPad (B : Book L) (α : Item) (R : L.F) (V : Vec 6 Fq) (z : Notes L) : Relay L W (Notes L) := do
  let rows ← allRows Γ W pk named B z α.1; let v ← knownParts Γ W B z α
  pure (z.put (.pad α (Γ.hidden (B.pool α.1)) R) (V - (rows 0).v α.2 - (rows 1).v α.2 - ∑ K, v.pad K))
/-- The source of the translator. -/
def simulator : Source L ((W.Q ⊕ Steps.Ask) ⊕ Own L) (Two (Two W.R Steps.Ask.Reply) Own.Val) (Notes L) where
  hash y z := (·, z) <$> (z.set y).elim (own W (.hash y)) pure
  mac y := own W (.mac y)
  test B y v := (fun w => v = w ∧ y ∈ B.given) <$> own W (.mac y)
  outputs B b z := do
    let z ← ((List.finRange 64).filter (·.val < (B.plan b).fresh)).foldlM (fun (z : Notes L) n => if (z.nonce (b, n)).isSome then pure z else do
      let g : Top ← ideal W (.nonce (Γ.hidden (B.pool b)) (← pointsOf Γ (own W) B (known Γ B b) (b, n)))
      pure { z with nonce := update z.nonce (b, n) (some (z.nonces, g)), nonces := z.nonces + 1 }) z
    let (_, list) ← drawnFor W b
    pure ((fun n => if n.val < (B.plan b).fresh then z.top (b, n) else 0, fun t => if t.val < (B.plan b).attempts.length then list t else 0), z)
  rows B b r z := (fun rows => (rows r, z)) <$> allRows Γ W pk named B z b
  start B j α z := do
    let (σ, _) ← seedsOf Γ (own W) B α.1; let J := Γ.hidden (B.pool α.1); let R := etaSeeds B σ α J; let early := decide ((B.pool α.1).form = .early)
    let z ← if B.All Γ α.1 fun i => B.took α i ≠ none then do
        let v ← knownParts Γ W B z α; let (_, list) ← drawnFor W α.1
        let msg := if B.All Γ α.1 fun i => B.took α i = B.took α j then B.took α j else none
        let y := (← ideal W (.attempt (z.number (B.nonce α)) v.P msg early) : Option (High × Vec 6 Fq)).getD 0
        let z := { z.put (.eta α J R) (list α.2 - y.1 - ∑ K, v.eta K) with
          attempt := update z.attempt α z.attempts, attempts := z.attempts + 1, stored := update z.stored α y.2 }
        if early then setPad Γ W pk named B α R y.2 z else pure z
      else pure z
    pure (fun K => (σ K j).reta α.2, z)
  fix B j α z := do
    let S := (B.pool α.1).signers; let form := (B.pool α.1).form; let last := B.All Γ α.1 fun i => B.fixed α i ≠ none
    let ν := B.nonce α; let c := B.chal α (lead Γ B α.1); let A := pk.1.2
    if form = .seeds then pure (0, z) else if form = .early then do
      let (y, z) ← respond Γ W pk named B j α last z
      pure ((y, 0), if last then { z with low := update z.low α (2 • A.app (z.opened ν) - 16 • scale c pk.2 + offset A (z.top ν) + z.stored α) } else z)
    else do
      let (σ, _) ← seedsOf Γ (own W) B α.1; let (σ', _) ← seedsOf Γ (own W) B ν.1
      let (total, z) ← if last then do
          let z ← showLow Γ W B σ α z; let rows ← allRows Γ W pk named B z α.1; let s := (zeroed Γ B rows σ α.1).1
          let theirs ← (S \ Γ.honest S).toList.mapM fun i => if form = .bare then pure (σ.share i (·.low α.2)) else
            (2 • A.app (σ'.share i (·.xi ν.2)) + ·) <$> padShare (own W) univ σ α i
          pure (some (z.low α + 16 • scale c pk.2 - (if form = .bare then 0 else offset A (z.top ν)) - (rows 0).v α.2 - (rows 1).v α.2 - theirs.sum +
            ∑ i ∈ Γ.honest S, 16 • A.app (scale (B.chal α i) (s i))), z)
        else pure (none, z)
      let y ← complete Γ W B α.1 j total (z.sentLow α)
      pure ((0, y), { z with sentLow := update z.sentLow α (update (z.sentLow α) j y) })
  spend B j α z := do
    let (σ, _) ← seedsOf Γ (own W) B α.1; let J := Γ.hidden (B.pool α.1); let form := (B.pool α.1).form; let ν := B.nonce α; let A := pk.1.2
    let opens := form = .seeds ∧ B.SpentOn Γ α
    let z ← if opens then showLow Γ W B σ α z else pure z
    let (y, z) ← respond Γ W pk named B j α (B.All Γ α.1 fun i => B.spent ν i ≠ none) z
    let V := z.low α - 2 • A.app (z.opened ν) + 16 • scale (B.chal α (lead Γ B α.1)) pk.2 - offset A (z.top ν)
    let fit (v : Vec 6 Fq) := z.put (.sub α J j ((σ J j).sub α.2)) (z.sentLow α j - 2 • A.app y - v)
    let z ← (if opens then setPad Γ W pk named B α (σ.total (B.pool α.1).signers J (·.rv α.2)) V z
      else if form = .late then fit <$> padShare (own W) (known Γ B α.1) σ α j else pure z)
    pure ((y, fun K => if form = .late then (σ K j).sub α.2 else 0, fun K => if form = .seeds then (σ K j).rv α.2 else 0), z)
  release B j α z := do
    let S := (B.pool α.1).signers; let J := Γ.hidden (B.pool α.1); let ν := B.nonce α; let t := α.2
    let (σ, _) ← seedsOf Γ (own W) B α.1; let (σ', _) ← seedsOf Γ (own W) B ν.1; let rows ← allRows Γ W pk named B z α.1
    let r := (B.signer j).records α; let y := (B.answered α j).getD 0; let R := etaSeeds B σ α; let v : ModPair := (z.opened ν, z.low α)
    let last := B.All Γ α.1 fun i => B.answered α i ≠ none
    -- For a known lock the first part of a note is the share of the tag.
    let sent ← each 3 fun K => if K = J then sample (unif (L.F × L.F)) else (·, 0) <$> complete Γ W B α.1 j (if last then some
      (dot (σ.total S K (·.key)) (L.pack v, R) - ∑ r, (rows r).tau K t - ∑ i ∈ S \ Γ.honest S, partShare σ i K (fun r y => y.tau K r t) +
        ∑ i ∈ Γ.honest S, along (B.chal α i) ((zeroed Γ B rows σ α.1).2 K i)) else none) fun i => (z.sentLock α i K).1
    let z := { z with sentLock := update z.sentLock α (update (z.sentLock α) j sent) }
    let out (K : Piece) := if K = J then sent K else locked σ j σ' t ν.2 K ((sent K).1 - toldShare σ j y.1 r.told y.2 K)
    -- A true release: all honest signers were told the true values and hold one hash.
    let l := ∑ i ∈ Γ.honest S, along (B.chal α i) ((zeroed Γ B rows σ α.1).2 J i) - ∑ r, (rows r).tau J t - ∑ i ∈ S \ Γ.honest S, partShare σ i J (fun r y => y.tau J r t) +
      ∑ i ∈ S \ Γ.honest S, toldShare σ i v R y.2 J - dot₂ ((rows (if J = 1 then 2 else 1)).view J) y.2
    let seed := ∑ i ∈ Γ.honest S, z.sentLock α i J - (l, 2 * l) + ∑ i ∈ S \ Γ.honest S, ((σ J i).rm t, (σ' J i).ru ν.2)
    let o := (z.rel α).getD 0
    pure (out, if Faithful Γ B σ α ∧ B.All Γ α.1 fun i => B.answered α i = some (v, y.2) then
      (z.put (.mask α J seed.1) o.2.1).put (.digit ν J seed.2) o.1 else z)
end Simulator

/-- The forger of the ideal steps. It runs the forger on messages once. -/
def translate (H : Bytes → Out) (A : Forger L) : Steps.Forger W := fun pk => aside Own.law do
  let (named, x) ← (A.first pk).via fun y => own W (.hash y)
  Prod.fst <$> (A.rest x).serve (parties Γ (fun _ => True) H pk (simulator Γ W pk named)) ({}, {})

/-! ## Counts and terms -/
def Move.isHash : Move L → Bool | .hash _ => true | _ => false
/-- The forger makes at most `h` calls of `G` and of the hash of views in each stage, and `m` other moves. -/
def Forger.Calls (A : Forger L) (h m : ℕ) : Prop :=
  (∀ pk, (A.first pk).Calls (fun _ => true) h) ∧ ∀ x, (A.rest x).Calls Move.isHash h ∧ (A.rest x).Calls (!·.isHash) m
/-- The terms for guesses and for collisions of views. -/
def layerError (ε : ℝ) (h m : ℕ) : ℝ := 2 * (h + m) * ε + (2 * (h + m) * ε) ^ 2
/-- All rules are kept. -/
abbrev allRules : Rule → Prop := fun _ => True

end StagedHelpers
