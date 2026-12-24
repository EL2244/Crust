import Glaze.Game.Statement.RimeKeys
import Glaze.Game.Statement.Generated

/-! # Glaze under Rime's key generation: unforgeability

Corollary 2 (a) of the proof. The adversary is the network, and it corrupts all parties of `C` at the start. It starts runs of key generation, Recover in any process and
sessions under all certified keys, in any order. The claims name one honest party `j`, whose piece stays hidden.

* `offered` is what key generation leaves to a coalition. It gets `R` keys with all pieces but that of `j`. It may drop each key, move its `t` by false images and sign under all.
* `planting` runs the adversary against this game (`Plants`, Rime's Lemma 1). It sends uniform values for the digest and the padded image of `j`. When `j` opens its coin, it
  writes the next matrix and pair keys. When `j` opens its pad, it reads the other images from its table and names the shift. It runs all processes of a party as one.
* `picking` guesses the key, and takes one sample for the piece of `j` (`Picks`). `Single` has the rest, by the reductions of `Statement/Shifted`.

**The premise on the check** is `OneProgram`. It guards the secrecy of the key, since Recover under another check can show a bit of the piece (`Leaks`). That all processes form one `κ`
is built into the setting. **The end** is MLWE at the deviations 7.2 and 1.475, which is not ML-DSA-65's instance, and ML-DSA-65's SelfTargetMSIS.
**Beside proofs/glaze.md.** `R` bounds the runs of `j`. If it bounds the runs of some honest party that is not named before the game, the bound
is summed over the honest parties. The factor `R/p` multiplies all terms but `ε_gen`. All that `Statement/RimeKeys` and `Statement/Whole` keep ideal stays ideal, so the terms for
ML-DSA-87, ML-KEM-1024, the PRF, the engine and the samplers are absent. **Work** is not counted. As written, `picking` draws all `R` keys at its start, with 64 samples
and their checks for each party, which a program can do at the first use of a key. Under another key it makes up to `2³⁰` oracle calls for a step. -/
noncomputable section
namespace Glaze.Game.RimeKeys
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Generated (Early early Drawn PairKeys Shifter shifting begun₃ Offer OnOffer moveAt offering picker Forger solver' Checks guessed)
variable {ρ : Row} {Γ : Setting}

/-! ## What a coalition can do -/
/-- The piece of each party, if its samples hold one. -/
abbrev Pieces (ρ : Row) := Party ρ → Option Pair
def Pieces.deal (s : Pieces ρ) : Deal ρ := dealOf fun i => (s i).getD 0
/-- Matrix, pieces and pair keys. -/
abbrev Made (ρ : Row) := (Rho × Mat) × Pieces ρ × PairKeys ρ
def making (δ : PMF (Pieces ρ)) : PMF (Made ρ) := do pure (← Common.unif _, ← δ, ← Common.unif _)
def Made.drawn (x : Made ρ) : Drawn ρ := (x.1, x.2.1.deal, x.2.2)
/-- What the adversary gets first: all pieces but that of `j`, whether `j` has one, the matrix and the pair keys of `C`. -/
abbrev Shown (ρ : Row) := Pieces ρ × Early ρ
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (j : Party Γ.ρ) (n : Numbers) (Qr : ℕ) {R : ℕ}
def shown (x : Made Γ.ρ) : Shown Γ.ρ := (update x.2.1 j ((x.2.1 j).map fun _ => 0), early C x.drawn)
/-- The pieces that honest runs make. -/
def redrawn (ρ : Row) : PMF (Pieces ρ) := indep fun _ => samples.map (piece test)
/-- `p`, the chance that one sample passes. -/
def passRate : ℝ := ((gauss₂ 7.2 1.475).toOuterMeasure {x | test x}).toReal
/-- A forgery under a key whose shift was named. -/
def forgery (f : Forgery (types Γ)) (g : Option (Config (scheme₃ Γ))) : (world₃ Γ).Prog Prop :=
  g.elim (pure False) ((model₃ Γ n.Qa n.Qs Qr).unapproved 0 f)
abbrev Chooser (Γ : Setting) (R : ℕ) := (Fin R → Shown Γ.ρ) → OnOffer Γ R (Option (Fin R) × Forgery (types Γ))
def draws (R : ℕ) : PMF (Fin R → Made Γ.ρ) := each R fun _ => making (redrawn test Γ.ρ)
/-- The chance of a forgery under one of `R` keys, for which `j` has a piece. -/
def offered (A : Chooser Γ R) : ℝ := (world₃ Γ).Pr do
  let X ← sample (draws test R)
  let ((r, f), g) ← (A fun r => shown C j (X r)).serve (offering (fun _ => True) C n Qr fun r => (X r).drawn) fun _ => none
  r.elim (pure False) fun r => do pure ((← forgery n Qr f (g r)) ∧ (X r).2.1 j ≠ none)
/-- The chance of a forgery under one key, where the piece of `j` is one sample and passes, and the other pieces come from `δ`. -/
def single (δ : PMF (Pieces Γ.ρ)) (A : Pieces Γ.ρ → Shifter (scheme₃ Γ) (Forgery (types Γ))) : ℝ := (world₃ Γ).Pr do
  let s ← sample (gauss₂ 7.2 1.475); let x ← sample (making (δ.map (update · j (some s)))); let e := shown C j x
  let (f, g) ← (A e.1 e.2).serve (shifting (model₃ Γ n.Qa n.Qs Qr) C (begun₃ x.drawn)) none
  pure ((← forgery n Qr f g) ∧ test s)

/-! ## The simulator of key generation -/
/-- What the simulator keeps: its oracles and resources, the number of each view, the keys that each process loaded, and the process that holds a pool. -/
structure Lab (Γ : Setting) (R : ℕ) where
  (table : (z : Ora₇ Γ.ρ) → Option z.Ans := fun _ => none) (board : Board Γ := {}) (count : ℕ := 0)
  (number : Entries Γ.ρ → Option (Fin R) := fun _ => none) (loaded : Set (Party Γ.ρ × Data Γ.ρ × ℕ) := ∅)
  (holder : Party Γ.ρ × Data Γ.ρ × B32 → Option ℕ := fun _ => none)
/-- Answers calls of oracles and resources. -/
def below₇ (c : Option (Party Γ.ρ)) : (y : _ ⊕ Ask₇ Γ) → Lab Γ R → OnOffer Γ R (Two (Hashes₇ Γ) Ask₇.Ans y × Lab Γ R) :=
  let own (x : Ask₇ Γ) (g : Lab Γ R) : OnOffer Γ R (x.Ans × Lab Γ R) := (fun r => (r.1, { g with board := r.2 })) <$> board (· ∈ C) c x g.board
  fun
  | .inl (.inl z), g => (·, g) <$> call (R := Offer.Reply) (.inl z)
  | .inl (.inr z), g => (g.table z).elim ((fun v => (v, { g with table := update g.table z (some v) })) <$> sample z.law) fun v => pure (v, g)
  | .inr (.coins x y), g => do
    let some r := if g.board.Certified x then g.number x.first else none | own (.coins x y) g
    (← moveAt r (.inl (.ideal c y))).elim (own (.coins x y) g) fun a => pure (a, g)
  | .inr x, g => own x g
/-- The coins behind the digests of the view `v`, where `c` is that of `j`. -/
def coinsOf (T : (z : Ora₇ Γ.ρ) → Option z.Ans) (v : Entries Γ.ρ) (c : B32) (l : Party Γ.ρ) : B32 :=
  if l = j then c else (anyOf fun c => T (.coin l c) = some (v l).digest).getD 0
/-- The image that `l` hid in the view `t` of rounds 1 to 3. -/
def imageOf (T : (z : Ora₇ Γ.ρ) → Option z.Ans) (t : Trail Γ.ρ) (l : Party Γ.ρ) : Image := (t.step 3 l).hidden -
  (anyOf fun pad : Dig × Image => pad.1 = (t.step 3 l).digest ∧ ∃ op, T (.pad (t.take 2) l op) = some pad).elim 0 (·.2)
/-- The view `v` gets the number `r`. The salt and the matrix are written at the coins, and the pair keys that `e` shows at the salt. -/
def plant (g : Lab Γ R) (v : Entries Γ.ρ) (c : B32) (r : Fin R) (e : Early Γ.ρ) (salt : Dig) : Lab Γ R := { g with
  table := update (update g.table (.salt v (coinsOf j g.table v c)) (some (salt, e.1.1))) (.matrix e.1.1) (some e.1.2)
  board := { g.board with keys := fun z => if z.1 = salt then ((e.2.2 z.2.1).map (·.2 z.2.2)).or ((e.2.2 z.2.2).map (·.2 z.2.1)) else g.board.keys z }
  count := g.count + 1, number := update g.number v (some r) }
/-- The pool that an input names. -/
def poolOf : In₂ Γ → B32
  | .pool1 id .. | .pool2 id _ | .pool3 id _ | .pool4 id _ | .pool5 id _ | .pool6 id _ | .pool7 id _ | .commit id _ | .reveal id .. | .score id ..
  | .prove id .. | .answer id .. => id
/-- How the simulator answers the operations of the honest party `i`, for the keys that show `E`. A process refuses a step of a pool that it does not hold. -/
def pretend₇ (E : Fin R → Shown Γ.ρ) (i : Party Γ.ρ) (run : ℕ) : (x : Op₇ Γ) → Secrets × Lab Γ R → OnOffer Γ R (x.Ans × Secrets × Lab Γ R) :=
  let own (x : Op₇ Γ) (s : Secrets × Lab Γ R) : OnOffer Γ R (x.Ans × Secrets × Lab Γ R) := (fun r => (r.1.1, r.1.2.1, r.2)) <$>
    (operate₇ test True i run x (s.1, fun _ => none, fun _ => none)).serve (below₇ C (some i)) s.2
  fun
  | .toss, s => if i = j then (·, s) <$> sample (Common.unif Dig) else own .toss s
  | .coin v, (s, g) => if i = j then do
      let c ← sample (Common.unif B32); let g := { g with table := update g.table (.coin j c) (some (v j).digest) }
      if h : g.count < R then (fun salt => (c, s, plant j g v c ⟨_, h⟩ (E ⟨_, h⟩).2 salt)) <$> sample (Common.unif Dig) else pure (c, s, g)
    else own (.coin v) (s, g)
  | .hide t _ A, (s, g) => ((g.number (t.step 1)).bind fun r => (E r).1 i).elim (pure (none, s, g)) fun p =>
    if i = j then (some ·, s, g) <$> sample (Common.unif (Dig × Image)) else do
      let op ← sample (Common.unif B32)
      (fun r => (some (r.1.1, image A p + r.1.2), { s with op }, r.2)) <$> below₇ C (some i) (.inl (.inr (.pad t i op))) g
  | .open t, (s, g) => if i = j then do
      let some r := g.number (t.step 1) | pure (0, s, g)
      let y := ∑ l ∈ univ.erase j, imageOf g.table t l
      let t' := (← moveAt r (.inr ((E r).1.deal.secret - (0, centred y)))).elim 0 (·.1.1.2)
      let op ← sample (Common.unif B32)
      pure (op, s, { g with table := update g.table (.pad (t.take 2) j op) (some ((t.step 3 j).digest, (t.step 3 j).hidden - (t' - y))) })
    else own (.open t) (s, g)
  | .keep _, s => pure (True, s)
  | .load x, (s, g) => pure (True, s, { g with loaded := insert (i, x, process run) g.loaded })
  | .session x y, (s, g) => do
    let some r := if (i, x, process run) ∈ g.loaded then g.number x.first else none | pure (none, s, g)
    let pass := (·.map (·.1)) <$> moveAt r (.inl (.step i run y))
    match y with
    | .inr (.pool1 id .., _) => (fun o => (o, s, if o matches some (.line _, _) then
        { g with holder := update g.holder (i, x, id) (some (process run)) } else g)) <$> pass
    | .inr (z, _) => if g.holder (i, x, poolOf z) = some (process run) then (·, s, g) <$> pass else pure (some (.inner .refused, none), s, g)
    | .inl _ => (·, s, g) <$> pass
  | x, s => own x s
variable (tests : ℕ → Pair → Prop) (runs : Party Γ.ρ → ℕ)
/-- How the simulator answers the moves of the adversary. -/
def planter (E : Fin R → Shown Γ.ρ) : (x : Move (scheme₇ Γ tests)) → Log (scheme₇ Γ tests) × (Party Γ.ρ → ℕ → Option (Run Γ.ρ) × Secrets) × Lab Γ R →
    OnOffer Γ R (x.Reply × Log (scheme₇ Γ tests) × (Party Γ.ρ → ℕ → Option (Run Γ.ρ) × Secrets) × Lab Γ R)
  | .oracle y, g => (fun r => (r.1, g.1, g.2.1, r.2)) <$> below₇ C none (.inl y) g.2.2
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ C then (fun r => (some r.1, g.1, g.2.1, r.2)) <$> below₇ C c (.inr x) g.2.2 else pure (none, g)
  | .step i run x, (w, st, g) => if i ∉ C ∧ (model₇ Γ tests True runs n.Qa n.Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then do
      let ((y, r), s, g) ← (control₇ True i x (st i run).1).serve (pretend₇ test C j E i run) ((st i run).2, g)
      let notes := match y with | .loaded x => [.key x.k.pk] | _ => []
      pure (some (y, notes), w.add (.step i run x y notes), update st i (update (st i) run (r, s)), g)
    else pure (none, w, st, g)
/-- The adversary of the game with as many keys as `j` has runs. -/
def planting (A : Adversary (scheme₇ Γ tests) (Data Γ.ρ × Bytes × Sig)) : Chooser Γ (runs j) := fun E => do
  let ((x, M, σ), g) ← (A ((), fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none, fun _ => none) else none)).serve
    (planter test C j n Qr tests runs E) (⟨(), C.toList.map .corrupt⟩, fun _ _ => (none, {}), {})
  pure (g.2.2.number x.first, ⟨holding x.k, M, σ⟩)

/-! ## The guess, and the end -/
/-- The adversary under one key. It runs the other keys itself. -/
def picking [NeZero R] (A : Chooser Γ R) (o : Pieces Γ.ρ) : Shifter (scheme₃ Γ) (Forgery (types Γ)) := fun e => do
  let r ← sample (Common.unif (Fin R)); let X ← sample (draws test R)
  (·.1.2) <$> (A (update (fun r => shown C j (X r)) r (o, e))).serve (picker (fun _ => True) C n Qr r 0 fun r => (X r).drawn) fun _ => none
/-- The advantages at the end, as in `hardness` at `T = N`. The reductions draw the open pieces from `δ`. -/
def lattices (δ : PMF (Pieces Γ.ρ)) (B : Pieces Γ.ρ → Forger Γ) : ℝ := let known : PMF (Pieces Γ.ρ) := δ.map (update · j (some 0))
  World.rom.mlwe (gauss₂ 7.2 1.475) (fun a t => do
      let o ← sample known; let (k, msg, s) ← B o o.deal a fun w => t + image a.2 (o.deal.secret - w)
      k.elim (pure False) fun k => accepts call 55 k.pk msg s) +
    World.rom.stmsis65 (solving known fun o k => (·.2) <$> B o o.deal k.1 fun _ => k.2)

/-! ## The claims -/
variable (A : Adversary (scheme₇ Γ tests) (Data Γ.ρ × Bytes × Sig))
/-- The chance of a forgery. `aside` answers the oracles of key generation at random. -/
def generated : ℝ := (world₃ Γ).Pr (aside Ora₇.law ((model₇ Γ tests True runs n.Qa n.Qs Qr).game C forged A))
variable {tests} in
/-- At most `q` calls of oracles and pair keys, and `qM` steps and calls of the coins. Calls of signatures are not counted. -/
def Counted₇ : Prop := ∀ x, Law.Calls (· matches .oracle _ | .ideal _ (.key ..)) (A x) n.q ∧ Law.Calls (· matches .step .. | .ideal _ (.coins ..)) (A x) n.qM
/-- At most `q` calls of oracles, and `m` other moves. -/
def Chooser.Calls (A : Chooser Γ R) (q m : ℕ) : Prop := ∀ E, Law.Calls Sum.isLeft (A E) q ∧ Law.Calls Sum.isRight (A E) m
/-- `ε_gen` for `R₀` runs in all: guessed coins, openings and seeds of matrices, then collisions and late preimages. -/
def generationLoss (R₀ : ℕ) : ℝ := let Q : ℝ := n.q + 2 ^ 5 * n.qM; 8 * R₀ * Q / 2 ^ 256 + 4 * Q ^ 2 / 2 ^ 512
/-- **All processes run one program.** -/
def OneProgram : Prop := ∀ p, tests p = test
/-- A row with `T = N`, where a rest is the piece. -/
def Square (Γ : Setting) : Prop := Γ.ρ ∈ rows ∧ Γ.ρ.T = Γ.ρ.N ∧ ∀ S i e, Γ.Δ.cut S i e = 0
/-- Such a row, a check that implies the check of the proof, a rotation that is near Haar, a sampler that covers, and the figures and caps. -/
structure Ready (Γ : Setting) (test : Pair → Prop) (n : Numbers) : Prop where
  row : Square Γ
  check : Checks Γ.Δ test
  rotation : Γ.R.NearHaar
  covers : CoversUpTo n.Z n.spill Γ.heavy
  caps : n.extracted.realized.AtCaps ∧ n.total ≤ 2 ^ 180 ∧ n.R = 1
/-- **Rime's Lemma 1, but for the guess.** -/
def Plants : Prop := ∀ (Γ : Setting) test tests (C : Finset (Party Γ.ρ)) j (n : Numbers) Qr runs A, Square Γ → OneProgram test tests → j ∉ C → Counted₇ n A →
  generated C n Qr tests runs A ≤ offered test C j n Qr (planting test C j n Qr tests runs A) + generationLoss n (∑ i, runs i) ∧
  (planting test C j n Qr tests runs A).Calls n.q n.qM
/-- **The guess and the redraw** cost the factor `R/p`. -/
def Picks : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) j (n : Numbers) Qr R [NeZero R] (A : Chooser Γ R), Γ.ρ ∈ rows → A.Calls n.q n.qM →
  passRate test * offered test C j n Qr A ≤ R * single test C j n Qr (redrawn test Γ.ρ) (picking test C j n Qr A) ∧
  ∀ o e, Law.Calls (Generated.Late.isOracle _) (picking test C j n Qr A o e) (guessed n).q ∧
    Law.Calls (! Generated.Late.isOracle _ ·) (picking test C j n Qr A o e) n.qM
/-- **One key.** The bound in print holds with `R = 1`, for each distribution of the open pieces. -/
def Single : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) j (n : Numbers) Qr (U : PieceSet Γ.ρ) δ
  (A : Pieces Γ.ρ → Shifter (scheme₃ Γ) (Forgery (types Γ))), Ready Γ test n → C ⊆ U.1 → j ∉ U.1 →
  (∀ o e, Law.Calls (Generated.Late.isOracle _) (A o e) n.q ∧ Law.Calls (! Generated.Late.isOracle _ ·) (A o e) n.qM) →
  single test C j n Qr δ A ≤ n.inPrint Qr (lattices j δ fun o => solver' C n Qr U j (A o)) ∧
  ∀ o d a key, Law.Calls (fun _ => true) (solver' C n Qr U j (A o) d a key) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- **Corollary 2 (a)**, in the model of these files. The bound in print holds under the factor `R/p`, beside `ε_gen`. It does not cover pair keys that a corrupt
party picks. -/
def Unforged : Prop := ∀ (Γ : Setting) test tests (C : Finset (Party Γ.ρ)) j (n : Numbers) Qr runs [NeZero (runs j)] (U : PieceSet Γ.ρ) A,
  Ready Γ test (guessed n) → OneProgram test tests → 0 < passRate test → C ⊆ U.1 → j ∉ U.1 → Counted₇ n A →
  let B o := solver' C (guessed n) Qr U j (picking test C j n Qr (planting test C j n Qr tests runs A) o)
  generated C n Qr tests runs A ≤ generationLoss n (∑ i, runs i) +
    runs j / passRate test * (guessed n).inPrint Qr (lattices j (redrawn test Γ.ρ) B) ∧
  ∀ o d a key, Law.Calls (fun _ => true) (B o d a key) ((guessed n).extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)

end Glaze.Game.RimeKeys
