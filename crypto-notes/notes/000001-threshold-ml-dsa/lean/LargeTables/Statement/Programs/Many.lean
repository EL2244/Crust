import LargeTables.Statement.Programs.Joined

/-! # Frazil for large groups on the engine: many runs of key generation

The factor n_key of Theorem 7 of proofs/frazil-large.md. Holders make any number of keys on one engine, one set-up and one hash, and sign under all
of them. The model is that of Joined, and each run is the code of Game.

* The adversary numbers the runs from 0 to k - 1, and names the number in each move. A holder joins one first batch for each number. A request belongs to the
  number under which a holder first took it. The number k counts the runs that at least one honest holder joins, failed ones too, and callers must cap it. An adversary of Theorem 7 with
  n_key runs and no dealer gives each first batch a number of its own. This step from labels to numbers is not proved, and its clashes and guesses of a kid are not priced.
  Several requests may also share a number.
* Salts are shared. A holder keeps its newest one, which serves any key, where proofs/seed-engine.md draws it for one kid. So a draw ends the open salt of each
  other key, and batches that are joined in crossed order are not covered. A request that has no number yet, or this one,
  spends the salt also if the holder refuses, as in the specification of the signer, specs/frazil-large.md. Game and proofs/seed-engine-large.md keep it. An
  adversary foresees a refusal, except
  after a guessed sum of MACs, and need not send such a request.
* Each run has H₊, Hash, pads, keys and MACs of its own, since their labels name kid or the first batch, and a matrix of its own. H, H' and the weights are shared.
  Matrices are independent also at equal seeds, which are not priced. A restart reaches one run. Salts, calls of the engine and the weights read no number.
* The cap on attempts holds for each key. All keys have one profile and one corrupt set, and none comes from a dealer.

**Against proofs/frazil-large.md.** The term of key generation and the term for keys that Hash hides are paid for each run, where Theorem 7 pays them once. The count c
multiplies calls of H' by the length of a pass twice, so at 2^128 calls the tie of the two copies costs 2^-121.8 for each run, where that file has 2^-135 once.
At k = 2^20 and Q = 2^30 the added terms are 2^-101, where those of Theorem 7 come to 2^-108, led by n_key Q_h 2^-256. Collisions of μ are paid in each end
term, where Theorem 7 pays them once.
The term ε_keys is not covered.

**Running time** is not counted. The adversary against run i runs the adversary once, does the work of the honest holders in the other runs and of the
functionality in all runs, and reads a matrix when its run first needs it. -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting
open MoulinTables (Shares ChainsFit)

namespace Frame
variable {p : Profile} (F : Frame p) (k : ℕ)
/-- The adversary calls H, or moves in a run. -/
abbrev Players (Z β : Type) (B : Z → Type) (α : Type) := Prog (Bytes ⊕ Fin k × F.Turn Z) (Two (fun _ => Out) fun x => x.2.Reply β B) α
/-- The oracles of all runs. The weights name no run. -/
abbrev Tagged := Option (Fin k) × F.Table ⊕ Fin k × Wire.Table F.rings
/-- The memory of each run, the number of salts, the holders whose newest salt is unspent, and the run of each request. -/
structure Homes where
  home : Fin k → F.Home := fun _ => {}
  salts : p.Party → ℕ := 0
  ready : Set p.Party := ∅
  owner : F.Order × (p.Party → F.Dg) → Option (Fin k) := fun _ => none
variable {F k}
abbrev Tagged.Val : F.Tagged k → Type := Two (fun z => z.2.Val) fun z => z.2.Val
def Tagged.law : (z : F.Tagged k) → PMF z.Val | .inl z => z.2.law | .inr z => z.2.law
variable (F k) in
/-- Code that calls the engine, H and these oracles. -/
abbrev Codes (Q : Type) (A : Q → Type) := Prog ((Q ⊕ Bytes) ⊕ F.Tagged k) (Two (Two A fun _ => Out) Tagged.Val)
variable (C C' : Finset p.Party) (N : ℕ) {Q Z β : Type} {A : Q → Type} {B : Z → Type}
/-- The code of run r, on its oracles. -/
def tag (r : Fin k) {α : Type} (x : F.Code Q A α) : F.Codes k Q A α := let ask := call (R := Two (Two A fun _ => Out) (Tagged.Val (F := F) (k := k)))
  x.via fun
    | .inl (.inl z) => ask (.inl z)
    | .inl (.inr (.weights g)) => ask (.inr (.inl (none, .weights g)))
    | .inl (.inr (.mac l i j y)) => ask (.inr (.inl (some r, .mac l i j y)))
    | .inr z => ask (.inr (.inr (r, z)))
/-- One move in run r, where run gives the code of a run. -/
def Homes.move (s : F.Homes k) (run : (x : F.Turn Z) → F.Home → F.Codes k Q A (x.Reply β B × F.Home)) (r : Fin k) :
    (x : F.Turn Z) → F.Codes k Q A (x.Reply β B × F.Homes k) :=
  let go (x : F.Turn Z) : F.Codes k Q A (x.Reply β B × F.Homes k) :=
    (fun o => (o.1, { s with home := update s.home r o.2, salts := o.2.salts })) <$> run x { s.home r with salts := s.salts }
  fun
  | .draw j => (fun o => (o.1, if o.1.isSome then { o.2 with ready := insert j s.ready } else o.2)) <$> go (.draw j)
  | .start j y => if j ∈ s.ready ∧ ∀ r' ∈ s.owner y, r' = r then (fun o => (o.1, { o.2 with
        ready := s.ready \ {j}, owner := if o.1.isSome then update s.owner y (some r) else s.owner })) <$> go (.start j y)
      else pure (none, s)
  | x => go x
/-- The code of run r under the matrix M. -/
def within (E : Ports F Q A Z β B) (ν : Shares → PMF Pair) (M : Mat) (r : Fin k) (x : F.Turn Z) (h : F.Home) : F.Codes k Q A (x.Reply β B × F.Home) :=
  tag r (turn C C' N E none M (fun _ => masks) (fourthList · M) ν x h)
/-- **The game.** The adversary wins with a forgery under the key of the run that it names, or if two holders have stored different keys in one run. -/
def playAll (E : Ports F Q A Z β B) (ν : Shares → PMF Pair) (P : F.Players k Z β B (Fin k × Bytes × Sig)) : Prog (Q ⊕ Bytes) (Two A fun _ => Out) Prop := do
  let M ← sample (unif (Fin k → Mat))
  let ((r, msg, σ), s) ← aside Tagged.law (P.serve (σ := F.Homes k) (fun
    | .inl z, s => (·, s) <$> call (R := Two (Two A fun _ => Out) Tagged.Val) (.inl (.inr z))
    | .inr x, s => s.move (within C C' N E ν (M x.1) x.1) x.1 x.2) {})
  let forged ← (s.home r).desk.book.key.elim (pure False) fun key => do
    pure ((← accepts (fun z => call (R := Two A fun _ => Out) (.inr z)) 55 key.pk msg σ) ∧ msg ∉ (s.home r).desk.book.signed)
  pure (forged ∨ ∃ i, (s.home i).desk.book.key ≠ none ∧ (s.home i).split)
variable (F k) in
abbrev Forgers := F.Players k F.Mail F.setting.Sent (fun z => Call.Ans _ z.call) (Fin k × Bytes × Sig)
variable (F k) in
abbrev Runners := F.Players k F.setting.Adv ℕ (Adv.Ans _) (Fin k × Bytes × Sig)
variable (X : F.Rules) (ν : Shares → PMF Pair)
def allOnMessages (P : F.Forgers k) : ℝ := (real C C' X.profile).Pr (closed (playAll C C' N F.mailPorts ν P))
def allOnRuns (P : F.Runners k) : ℝ := (func C C' X.profile).Pr (closed (playAll C C' N F.runPorts ν P))

/-! ## The reductions -/
/-- The forger behind the simulator of the engine, as toRuns. -/
def allToRuns (P : F.Forgers k) : F.Runners k := do
  let ask := call (R := Two (fun _ => Out) fun x : Fin k × F.Turn F.setting.Adv => x.2.Reply ℕ (Adv.Ans F.setting))
  let adv {α : Type} (r : Fin k) (x : Prog F.setting.Both (Both.Ans _) α) (user : (c : F.setting.User) → F.Players k _ ℕ (Adv.Ans _) (User.Ans _ c)) :=
    x.via fun | .inl c => user c | .inr c => ask (.inr (r, .engine c))
  let t ← sample (unif F.setting.Table)
  Prod.fst <$> P.serve (σ := F.setting.Sim) (fun
    | .inl z, s => (·, s) <$> ask (.inl z)
    | .inr (r, .start j x), s => adv r (front C C' X.profile (.start j (.inl x) 0) s) fun
      | .start .. => ask (.inr (r, .start j x)) | .store .. => pure () | .draw _ | .result .. => pure none
    | .inr (r, .engine z), s => adv r (front C C' X.profile z.call s) fun | .store .. => pure () | .start .. | .draw _ | .result .. => pure none
    | .inr (r, .key), s => (·, s) <$> ask (.inr (r, .key)) | .inr (r, .share y a), s => (·, s) <$> ask (.inr (r, .share y a))
    | .inr (r, .draw j), s => (·, s) <$> ask (.inr (r, .draw j)) | .inr (r, .collect j n), s => (·, s) <$> ask (.inr (r, .collect j n))
    | .inr (r, .take j a y), s => (·, s) <$> ask (.inr (r, .take j a y)) | .inr (r, .weights g), s => (·, s) <$> ask (.inr (r, .weights g))
    | .inr (r, .matrix), s => (·, s) <$> ask (.inr (r, .matrix)) | .inr (r, .move x), s => (·, s) <$> ask (.inr (r, .move x))) { parties := { hid := t } }

variable (F) in
/-- Calls of the functionality by the other runs, and moves of the chosen run. -/
abbrev Inner := F.setting.Both ⊕ F.Turn F.setting.Adv
abbrev Inner.Ans : F.Inner → Type := Two (Both.Ans _) (Turn.Reply ℕ (Adv.Ans _))
variable (F k) in
/-- Code that plays the game of one run, beside oracles of its own. -/
abbrev Outer := Prog ((Bytes ⊕ F.Turn F.setting.Adv) ⊕ F.Tagged k) (Two (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _))) Tagged.Val)
def handed (x : F.Turn F.setting.Adv) : F.Outer k (x.Reply ℕ (Adv.Ans _)) :=
  call (R := Two (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _))) Tagged.Val) (.inl (.inr x))
/-- **The copy t of the functionality** serves the other runs, and follows the chosen one with zero for its private values. The set ours holds the requests of
the chosen run. A start or a pass of this run is handed on only if no name or digest of another run stands in its way. No request carries a wire of another
run, since a holder takes it only on the digest of its own first batch in this run. -/
def shadow (ours : F.setting.Name → Prop) : (c : (F.Inner ⊕ Bytes) ⊕ F.Tagged k) → F.setting.Func →
    F.Outer k (Two (Two Inner.Ans fun _ => Out) Tagged.Val c × F.setting.Func) :=
  let own {α : Type} (x : F.setting.Code α) : F.Outer k α := x.via fun z => handed (.engine (.hash z))
  let chosen (t : F.setting.Func) (j : p.Party) (n : ℕ) : Prop := ∃ R ∈ (t.joined j n).bind t.records, ours R.x
  fun
  | .inl (.inl (.inl (.inl (.draw j)))), t => (fun a => (a, a.elim t fun a => { t with salts := t.salts.draw j a })) <$> handed (.draw j)
  | .inl (.inl (.inl (.inl c))), t => own (user C X.profile c t)
  | .inl (.inl (.inl (.inr .ready))), t => (·, { t with ready := True }) <$> handed (.engine .ready)
  | .inl (.inl (.inl (.inr (.chosen j n)))), t => if chosen t j n then (·, t) <$> handed (.engine (.chosen j n)) else own (adversary C C' (.chosen j n) t)
  | .inl (.inl (.inl (.inr (.pass j n e a y)))), t => do
    let o ← own (adversary C C' (.pass j n e a y) t)
    if chosen t j n ∧ t.passed j n = none ∧ o.2.passed j n ≠ none then (·, o.2) <$> handed (.engine (.pass j n e a y)) else pure o
  | .inl (.inl (.inl (.inr c))), t => own (adversary C C' c t)
  | .inl (.inl (.inr (.start j y))), t => do
    let rid : F.Dg ← handed (.engine (.hash (.name (.inl y))))
    if ∃ R ∈ t.records rid, R.x ≠ .inl y then pure (none, t) else do
      let b ← handed (.start j y)
      if b.isSome then (fun o => (b, o.2)) <$> own (user C X.profile (.start j (.inl y) 0) t) else pure (b, t)
  | .inl (.inl (.inr x)), t => (·, t) <$> handed x
  | .inl (.inr z), t => (·, t) <$> call (R := Two (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _))) Tagged.Val) (.inl (.inl z))
  | .inr (.inl (_, .weights g)), t => (·, t) <$> handed (.weights g)
  | .inr z, t => (·, t) <$> call (R := Two (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _))) Tagged.Val) (.inr z)
variable (F) in
/-- The ports of the other runs. -/
def innerPorts : Ports F F.Inner Inner.Ans F.setting.Adv ℕ (Adv.Ans _) :=
  let lift {α : Type} (x : Prog F.setting.Both (Both.Ans _) α) : Prog F.Inner Inner.Ans α := x.via fun c => call (R := Inner.Ans) (.inl c)
  ⟨fun e y => lift (F.runPorts.store e y), fun j => lift (F.runPorts.draw j), fun j x a => lift (F.runPorts.start j x a),
    fun j n => lift (F.runPorts.result j n), fun z => lift (F.runPorts.pass z)⟩
/-- The moves that the chosen run answers itself. -/
def Turn.Local : F.Turn Z → Prop | .draw _ | .engine _ => False | _ => True
/-- **The adversary against run i.** It hands on the moves of this run, and plays all other runs itself. -/
def against (i : Fin k) (P : F.Runners k) : F.Runner := do
  let M ← sample (unif (Fin k → Mat))
  (fun o => o.1.2) <$> aside Tagged.law (P.serve (σ := F.Homes k × F.setting.Func) (fun
    | .inl z, s => (·, s) <$> call (R := Two (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _))) Tagged.Val) (.inl (.inl z))
    | .inr x, s => (fun o => (o.1.1, o.1.2, o.2)) <$> (s.1.move (fun y h => if x.1 = i ∧ y.Local then
          (·, h) <$> call (R := Two (Two Inner.Ans fun _ => Out) Tagged.Val) (.inl (.inl (.inr y)))
        else within C C' N F.innerPorts ν (M x.1) x.1 y h) x.1 x.2).serve
        (shadow C C' X fun z => ∃ y, z = .inl y ∧ s.1.owner y = some i) s.2) ({}, {}))

/-! ## Counts -/
/-- The moves, without their numbers. -/
def Players.plain {α : Type} (P : F.Players k Z β B α) : F.Player Z β B α := let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) β B))
  P.via fun | .inl z => ask (.inl z) | .inr x => ask (.inr x.2)
/-- The counts of the engine, over all runs. -/
def Forgers.Counts (P : F.Forgers k) (N : Setting.Counts) : Prop := Forger.Counts ((·.2) <$> P.plain) N
end Frame
open Run.Frame

/-- **The engine, for many runs:** ε_large is paid once. -/
def AllToRuns : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (Q k : ℕ) (ν : Shares → PMF Pair) (P : F.Forgers k)
  (N : Setting.Counts) (h h' n m : ℕ), Setup F X C C' → P.Counts N → P.plain.Calls h h' n m →
  allOnMessages C C' Q X ν P ≤ allOnRuns C C' Q X ν (allToRuns C C' X P) + F.setting.bound N F.load ∧
  (allToRuns C C' X P).plain.Calls h h' n m ∧ Runner.Counts (allToRuns C C' X P).plain (N.hashes + 2 * N.steps) (F.top + 3)
/-- **Each run.** Over the functionality, the chance of a win is at most the sum over the runs of the chances of the adversaries against one run. Each of them
makes the calls of H and of the weights of the other runs itself. -/
def EachRun : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (Q k : ℕ) (ν : Shares → PMF Pair) (P : F.Runners k)
  (h h' n m e l : ℕ), P.plain.Calls h h' n m → Runner.Counts P.plain e l →
  allOnRuns C C' Q X ν P ≤ ∑ i, onRuns C C' Q X false ν (against C C' Q X ν i P) ∧
  ∀ i, (against C C' Q X ν i P).Calls (h + 544 * m) h' n (m + n) ∧ Runner.Counts (against C C' Q X ν i P) (e * (l + 1) + 2 * m) l
/-- The forger over the ideal steps for run i. -/
def reducedAt {p : Profile} {F : Frame p} {k : ℕ} (X : F.Rules) (d : Chains) (C C' : Finset p.Party) (Q : ℕ) (P : F.Forgers k) (i : Fin k) :
    Adversary p (Bytes × Sig) :=
  moving roundings (Wire.translate C Q C' (toWire C C' Q X false (against C C' Q X (drawn d) i (allToRuns C C' X P))))
/-- **Theorem 7, for k runs of key generation.** The proof in proofs/frazil-large.md has one forger, which guesses the run. Its end term is the mean of these k, and by concavity the sum of
their powers is at most k times the power of the mean. This last step is not stated, and it holds for this claim alone. -/
def JoinedAll : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (C C' : Finset p.Party) (Q k : ℕ) (P : F.Forgers k)
  (N : Setting.Counts) (h h' n m : ℕ), Setup F X C C' → ChainsFit d → p.dev = devs d → Q ≤ 2 ^ 65 → P.Counts N → P.plain.Calls h h' n m →
  let h₁ := h + 544 * m; let m' := F.moves n (m + n); let c := ((N.hashes + 2 * N.steps) * (F.top + 4) + 2 * m) * (F.top + 4) + 2 * n + m
  (∀ i, (reducedAt X d C C' Q P i).Calls h₁ (17 * m') m') ∧ allOnMessages C C' Q X (drawn d) P ≤ F.setting.bound N F.load +
    ∑ i, (F.keyTerm c (m + n) + (1 + MoulinCores.bits 14) * (2 * (h' + m') * p.luck + Real.exp (Q * p.N * MoulinCores.bits 88.4) * (p.floor Q h₁ (17 * m') m' +
      MoulinCores.smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * endTerm C Q (reducedAt X d C C' Q P i) h₁ (17 * m') ^ (1 - 1 / 256 : ℝ))))
/-- **In numbers,** for each profile in bounds. With 2^128 calls of H, of Hash and of H' with the steps of the engine, 2^128 moves (calls of H₊ and of the weights among them,
and one more than four times the largest batch for each collected result), salts and names, and Q ≤ 2^65
attempts for each key, the engine adds 2^-120 once. Each run adds 2^-121, the far end and its end term. The far end is 2^-165 for each attempt, which is 2^-100 at 2^65. The end term is raised by at
most 0.191 + a/256 bits from 2^-a on. It holds 2^-211 for collisions. The file Ends counts the calls of its forger. Each run pays for the calls of all runs. At k = 2^20 the added terms are 2^-80 for Q = 2^65 and 2^-101 for Q = 2^30, and the bound is
void from k = 2^100 or 2^121 on. The k end terms may lead, and then the bound is void sooner. -/
def DeployedAll : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (C C' : Finset p.Party) (Q k : ℕ) (P : F.Forgers k)
  (N : Setting.Counts) (h h' n m : ℕ) (a : ℝ), Setup F X C C' → F.Sized → ChainsFit d → p.dev = devs d → Q ≤ 2 ^ 65 → P.Counts N → P.plain.Calls h h' n m →
  N.calls ≤ 2 ^ 128 → N.salts ≤ 2 ^ 128 → N.names ≤ 2 ^ 128 → h ≤ 2 ^ 128 → h' ≤ 2 ^ 128 → F.moves n (m + n) ≤ 2 ^ 128 →
  (∀ i, (reducedAt X d C C' Q P i).Calls (h + 544 * m) (17 * F.moves n (m + n)) (F.moves n (m + n))) ∧
  allOnMessages C C' Q X (drawn d) P ≤ MoulinCores.bits 120 + k * (MoulinCores.bits 121 + 1.0001 * Q * MoulinCores.bits 165) +
    2 ^ (0.191 + a / 256) * ∑ i, max (endTerm C Q (reducedAt X d C C' Q P i) (h + 544 * m) (17 * F.moves n (m + n))) (MoulinCores.bits a)

end LargeTables.Run
