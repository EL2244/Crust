import ExactSeeds.Statement.RoundsViews
/-! # Batches in rounds: the chance of output, and honest runs

A batch gives output only if enough of its lines are kept. The first claims bound the chance that a part or an attempt stays short, for
the one stock of nonce lines and the six stocks of digit lines of `Statement.Batch`. The counts of lines are of the form
`a · need + b`, so they serve requests of each size, with or without carried parts. Kept lines fill parts in order, so the claims speak
of the first `m` parts of each kind. For `m` at least the size of the request these are all parts and attempts.

Then the honest coordinator of `Statement.Completes` runs its batches in rounds. Corrupt dealers name pieces and numbers with true ties,
and all public values are given truly. The families are entered in one order. Entries read only what their own batch has opened, so
those of a second batch do not read the first batch or run. The coordinator fixes ahead the number `m` of attempts on which it runs, and
stops if one of the first `m` parts of a kind gives no output. So it never signs on a spare draw. It leaves other attempts unused, where
the parties of the design close those that gave no output. No claim covers a coordinator that picks `m` after the openings, or a
later run on the other attempts. The model is that of `Statement.Rounds`, and the limits of
`Statement.Completes` hold here too. -/
noncomputable section
namespace ExactSeeds.Batch
open Classical Finset Common Protocol
open Completes (Session Outcome Fits expected toAll cappedPass)
open LowerBounds.Exact (law fixedHash plainWorld)

/-! ## The chance of output -/

section Output
variable {N : ℕ} (G : Program N)
/-- The first `m` new parts of each kind and the first `m` attempts give output, as far as the request has them. -/
def Opened.UpTo (o : Opened) (b : ℕ) (r : BatchReq N) (m : ℕ) : Prop := ∀ P, ∀ i < min m (made r P), o.Gives G b r P i
/-- Under the index of their own batch, the first `m` attempts name only parts among the first `m` that the batch makes. A party joins
only a request whose attempts name, under this index, parts that the batch makes. -/
def Names (b : ℕ) (r : BatchReq N) (m : ℕ) : Prop := ∀ k, ∀ x ∈ (partsOf r k).take m, x.1 = b → x.2 < min m (newOf r k)
/-- Nothing is needed, or `n` is at least `a need / 1000 + b` for one of the pairs `(a, b)`. -/
def Covers (pairs : List (ℕ × ℕ)) (n need : ℕ) : Prop := need = 0 ∨ ∃ x ∈ pairs, x.1 * need + 1000 * x.2 ≤ 1000 * n
/-- The stocks of lines cover the first `m` parts of each kind. The need is one nonce line that is not dropped for each place of all new
kept parts, which come first, and of the first `m` fresh parts. For each use it is one digit line that is not dropped for each slot of the
first `m` parts. In the mean, 1.142 nonce lines and 1.064 digit lines give one that is not dropped. -/
def Stocked (r : BatchReq N) (m : ℕ) : Prop :=
  Covers [(1196, 92), (1162, 214), (1151, 456)] (G.lines r) (768 * r.kept + 512 * min m r.fresh) ∧
  ∀ u, Covers [(1315, 21), (1168, 31), (1112, 50)] (G.digits r u) ((G.lay u.1).slots * min m (made r u.1))
/-- The chance that one of the first `m` parts of a kind or attempts gives no output. -/
def short (b : ℕ) (r : BatchReq N) (m : ℕ) : ENNReal := (openings G r).toOuterMeasure {o | ¬ o.UpTo G b r m}
end Output

/-- **Output.** Let the circuits be sound, and let the first `m` attempts name new parts only among the first `m` of their kind. If the
stocks cover them, the first `m` parts of each kind and attempts give output, except with chance `7 · 2^-70`. This holds
under `openings`, and for the circuits on uniform residues under each rule for entries with true ties. -/
def Output : Prop := ∀ (N : ℕ) (G : Program N) (s : Start G) (m : ℕ), G.Sound → Names s.b s.r m → Stocked G s.r m →
  short G s.b s.r m ≤ 7 / 2 ^ 70 ∧ ∀ rule, Picks G s rule →
    (do let ξ ← draw G s.r; pure (Run.opened ⟨s, ξ, ← rule ξ⟩)).toOuterMeasure {o | ¬ o.UpTo G s.b s.r m} ≤ 7 / 2 ^ 70
/-- A size `k` of requests, a number `m` of first parts, the nonce lines, and the digit lines for each of the two uses of a part. -/
structure Stocks where (k m nonce low kept fresh : ℕ)
/-- The first three rows serve all parts and attempts of batches of 1, 8 and 32. The last row has the mean counts for 32 attempts on
new parts, rounded up. The costs of the design use mean counts. At these each stock runs short of 32 parts almost half of the time
(computed, not claimed), and the row speaks of the first 27. So it pays the lines of 32 attempts for 27, and does not give the
design's cost for each attempt. -/
def stockRows : List Stocks :=
  [⟨1, 1, 1623, 56, 44, 41⟩, ⟨8, 8, 12113, 274, 190, 172⟩, ⟨32, 32, 47601, 976, 655, 584⟩, ⟨32, 27, 46766, 885, 579, 511⟩]
/-- **Counts at the design's slots.** A request has at most `k` attempts, new kept parts and new fresh parts, and its first `m` attempts
name new parts only among the first `m`. With at least the lines of a row, the stocks cover the first `m` parts of each kind, and these
parts and attempts give output except with chance `7 · 2^-70`. -/
def Counts : Prop := ∀ (N : ℕ) (G : Program N) (b : ℕ) (r : BatchReq N), G.Sound → G.slots = design → ∀ x ∈ stockRows,
    (∀ P, made r P ≤ x.k) → Names b r x.m → x.nonce ≤ G.lines r →
    (∀ s, x.low ≤ G.digits r (.low, s) ∧ x.kept ≤ G.digits r (.kept, s) ∧ x.fresh ≤ G.digits r (.fresh, s)) →
  Stocked G r x.m ∧ short G b r x.m ≤ 7 / 2 ^ 70

/-! ## The honest coordinator -/

/-- What corrupt dealers name in a batch: their pieces, and the numbers of each family, which may read what has opened. -/
structure Entering {N : ℕ} {G : Program N} (Δ : Dealing G) where (pieces : Δ.Pieces) (named : Family → Opened → Δ.Named)
/-- The numbers meet their ties, whatever has opened. -/
def Entering.True {N : ℕ} {G : Program N} {Δ : Dealing G} (e : Entering Δ) (r : BatchReq N) : Prop :=
  ∀ F o, Δ.Tie r e.pieces F (e.named F o) (if F = .round then o.diff else 0)

section Driver
variable (H : Bytes → Out) {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} (C : Finset (Fin Γ.N)) (pk : Online.Key) {α : Type}
/-- A program of the coordinator, under a fixed function in place of the hash. -/
abbrev Driver (Δ : Dealing G) := Prog (Empty ⊕ Move Δ) (Two (fun _ => Unit) fun _ => Shown Δ)
def move (x : Move Δ) : Driver Δ (Shown Δ) := call (R := Two (fun _ => Unit) fun _ => Shown Δ) (Sum.inr x)
/-- A program of the coordinator of `Statement.Completes`, whose asks are passed on. -/
def outer (P : Completes.Driver Γ Δ.rule α) : Driver Δ α := P.via fun
  | .inl y => y.elim
  | .inr x => (·.elim id fun _ => .refused) <$> move (.outer x)
/-- Batch `b` is named and joined. It begins, takes the four families in turn, and ends. This gives the last answer and all that opened. -/
def prepare (b : ℕ) (q : BatchReq Γ.N) (e : Entering Δ) : Driver Δ (Shown Δ × Opened) := do
  let _ ← move (.outer (.name q))
  let _ ← outer (toAll Γ Δ.rule C q.prep (.join · b))
  let seen (y : Shown Δ) : Opened := y.elim (fun _ => .blank) id
  let o ← [Family.nonce, .round, .digit, .mask].foldlM (fun o F => seen <$> move (.enter b F (e.named F o) o))
    (seen (← move (.begin b e.pieces)))
  pure (← move (.finish b o), o)
/-- If the batch goes on and its first `m` parts of each kind and attempts give output, the honest preparers pass it and `next` runs.
Else the coordinator stops. -/
def batch (b : ℕ) (q : BatchReq Γ.N) (m : ℕ) (e : Entering Δ) (next : Driver Δ (Option α)) : Driver Δ (Option α) := do
  let (y, o) ← prepare C b q e
  if y = .inl .done ∧ o.UpTo G b q m then outer (toAll Γ Δ.rule C q.prep (.verdict · b true)) >>= fun _ => next else pure none
variable (x : Session Γ Δ.rule)
/-- The approval, one batch of `k` attempts and `g` gates, and one run on its first `m` attempts. The field `z` of the session is not read. -/
def sign (k m g : ℕ) (e : Entering Δ) : Driver Δ (Option Sig) := do
  let _ ← outer (toAll Γ Δ.rule C x.S (.approve · x.msg))
  batch C 0 (x.first k g) m e (Prod.fst <$> outer (Completes.run H Γ Δ.rule C pk (x.request m g) 0))
/-- The second batch of `Completes.signCarried`, which makes a fresh part and carries the kept part. -/
def second : BatchReq Γ.N := ⟨x.prep, x.online, 0, 1, 0, [((0, 0), (1, 0))]⟩
/-- `Completes.signCarried` with both batches in rounds. -/
def signCarried (e e' : Entering Δ) : Driver Δ (Option Sig) := do
  let _ ← outer (toAll Γ Δ.rule C x.S (.approve · x.msg))
  batch C 0 (x.first 1 1) 1 e do
    let (o, v) ← outer (Completes.run H Γ Δ.rule C pk (x.request 1 1) 0)
    if v.length = 3 then
      let _ ← outer (toAll Γ Δ.rule C (x.prep \ x.O) (.closeAttempt · (0, 0)))
      batch C 1 (second x) 1 e' (Prod.fst <$> outer (Completes.run H Γ Δ.rule C pk ⟨x.msg, x.O, x.S, [(1, 0)], [(0, 0)], Γ.approval⟩ 1))
    else pure o
/-- The distribution of the view of a coordinator `P` against the parties with batches in rounds, under the key `s`. -/
def view (cap : ℕ) (a : Rho × Mat) (s : Pair) (P : Driver Δ α) : PMF (α × Desk Δ × State Γ.N (Held Δ.rule)) :=
  law (inRounds (plainWorld H fun _ => a.2) Γ Δ C cap (a, image a.2 s) s P)
/-- Its output, the pairs for which an honest party has sent Release, and the signed messages. -/
def outcome (cap : ℕ) (a : Rho × Mat) (s : Pair) (P : Online.Key → Driver Δ (Option Sig)) : PMF Outcome :=
  (view H C cap a s (P (a, image a.2 s))).map fun r => (r.1, {y | y ∈ r.2.2.given}, {m | m ∈ r.2.2.signed})
end Driver
/-- The mixture over the openings of a batch: `full` if its first `m` parts of each kind and attempts give output, and else `stop`. -/
def unlessShort {N : ℕ} (G : Program N) (b : ℕ) (r : BatchReq N) (m : ℕ) (full stop : PMF Outcome) : PMF Outcome :=
  (openings G r).bind fun o => if o.UpTo G b r m then full else stop

/-! ## The claims on honest runs -/

/-- The premises of `Statement.Completes`, a program that suits the profile, and true entries for the first batch `q`, whose pieces give
the known summands of gates. -/
structure Honest {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} (C : Finset (Fin Γ.N)) (s : Pair) (x : Session Γ Δ.rule)
    (q : BatchReq Γ.N) (e : Entering Δ) : Prop where
  (fits : Fits C s x) (suits : Suits Γ G) (ties : e.True q) (named : x.named = (Δ.known e.pieces).named)
/-- **A batch with true entries goes on.** Its last step is accepted, what opens has the distribution `openings`, and the note with which
the batch goes on marks exactly the parts and attempts that give output by these openings. For these `circuitValues` takes the wires of
the circuits. -/
def GoesOn : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (x : Session Γ Δ.rule) (k g : ℕ) (e : Entering Δ), Honest C s x (x.first k g) e → k ≤ cap →
  (view H C cap a s (prepare C 0 (x.first k g) e)).map (fun r => (r.1, r.2.1.gone 0, (r.2.1.note 0).map Note.Gives)) =
    (openings G (x.first k g)).map fun o => ((.inl .done, o), true, some (o.Gives G 0 (x.first k g)))
/-- **A run on the first `m` attempts of a batch.** With the chance that the batch is short, nothing is signed or given. Else the outcome
is that of a batch and a run on `m` attempts over the ideal preparation, which `Completes.Signs`, `Completes.OneAttempt` and
`Completes.StockLoop` describe. With a gate for each of the `m` attempts and stocks that cover them, the outcome lies within `7 · 2^-70`
of the standard's loop of `m` passes, in which a pass also fails if a part overflows. -/
def Signs : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (x : Session Γ Δ.rule) (k m g : ℕ) (e : Entering Δ), Honest C s x (x.first k g) e →
    0 < m → m ≤ k → 0 < g → k ≤ cap →
  let got := outcome H C cap a s (sign H C · x k m g e)
  got = unlessShort G 0 (x.first k g) m (Completes.outcome H C cap a s (Completes.sign H C · x m g)) (pure (none, ∅, ∅)) ∧
  (m ≤ g → Stocked G (x.first k g) m →
    statDist got (expected H a s x.msg fun mu => firstSome (cappedPass (fixedHash H) Γ.σ a.2 s mu) m) ≤ 7 / 2 ^ 70)
/-- **A carried part.** The outcome is a mixture over independent openings of both batches. Nothing is signed if the first is short. If
the second would be short, the outcome is that of one attempt. Else it is the outcome on a carried part over the ideal preparation, which
`Completes.Carried` describes. With stocks that cover both batches, the outcome lies within `14 · 2^-70` of this last one. -/
def Carried : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (x : Session Γ Δ.rule) (e e' : Entering Δ), Honest C s x (x.first 1 1) e → e'.True (second x) →
    Γ.carry = true → 2 ≤ cap →
  let got := outcome H C cap a s (signCarried H C · x e e')
  let full := Completes.outcome H C cap a s (Completes.signCarried H C · x)
  got = unlessShort G 0 (x.first 1 1) 1 (unlessShort G 1 (second x) 1 full (Completes.outcome H C cap a s (Completes.sign H C · x 1 1)))
    (pure (none, ∅, ∅)) ∧
  (Stocked G (x.first 1 1) 1 → Stocked G (second x) 1 → statDist got full ≤ 14 / 2 ^ 70)
/-- **The stock verifier accepts** each signature that these coordinators give out. -/
def Accepted : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (x : Session Γ Δ.rule) (k m g : ℕ) (e e' : Entering Δ) (o : Outcome) (σ : Sig), o.1 = some σ →
  (Honest C s x (x.first k g) e ∧ 0 < m ∧ m ≤ k ∧ 0 < g ∧ k ≤ cap ∧ o ∈ (outcome H C cap a s (sign H C · x k m g e)).support) ∨
    (Honest C s x (x.first 1 1) e ∧ e'.True (second x) ∧ Γ.carry = true ∧ 2 ≤ cap ∧
      o ∈ (outcome H C cap a s (signCarried H C · x e e')).support) →
  accepts (fixedHash H) 55 (.of a (image a.2 s)) x.msg σ = pure True
/-- **A run can sign.** At the design's slots, with stocks that cover its attempts, a run gives a signature with positive chance. -/
def CanSign : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (x : Session Γ Δ.rule) (k m g : ℕ) (e : Entering Δ), Honest C s x (x.first k g) e → Γ.σ = design →
    Stocked G (x.first k g) m → 0 < m → m ≤ k → 0 < g → k ≤ cap →
  0 < (outcome H C cap a s (sign H C · x k m g e)).toOuterMeasure {o | o.1 ≠ none}
end ExactSeeds.Batch
