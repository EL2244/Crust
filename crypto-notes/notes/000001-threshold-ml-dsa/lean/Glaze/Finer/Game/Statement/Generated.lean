import Glaze.Finer.Game.Statement.KeyGen
-- A copy of `Glaze.Game.Statement.Generated` for cells of 11 bits and more signers.
/-! # Glaze with key generation: unforgeability

Lemma G and Corollary 2 (b) of proofs/glaze.md, on the seven rows of Corollary 3 for ML-DSA-65. The adversary is the network, and it corrupts fewer than `T`
parties at the start. It starts runs of key
generation and sessions under all certified keys, in any order.

* `offered` is what key generation leaves to a coalition. It gets `R` deals with no check. It may drop each of them, shift it by false contributions, learn the
  verdicts of the honest key checks, and sign under all of them.
* `planting` runs the adversary against this game (`Plants`). It sends uniform values for honest commitments and hidden digests. When the last honest coin on a
  view opens, it writes the next deal into the oracles. At the first honest opening it reads the corrupt contributions from its table and names the shift.
* `picking` guesses one of the deals and runs the others itself (`Picks`). `Statement/Shifted` has the rest.

**Beside proofs/glaze.md.** `R` (not the field `n.R`, which is 1 here) counts the views on which all honest parties open their coins. The network can raise it
to `R₀`, and no further (`AllViews`). It multiplies all
terms but `ε_gen`. The factor for `m ≤ 9` noises stands outside the power. All that `Statement/KeyGen` and `Statement/Whole` keep ideal stays ideal. So the terms for
ML-DSA-87, ML-KEM-1024, the engine and the samplers are absent, with the lemmas of that proof on them and its Corollary 1. No claim, here or in the source, joins key generation to samplers.

**Limits.** The two limits of `Statement` hold: the MLWE at the end is not ML-DSA-65's instance, and SelfTargetMSIS calls the hash twice. An oracle call costs `R/2^191.8`, a first step of a pool
`R/2^130.7` and any step `R/2^161.8`. A key needs at least `9 m` honest steps, so at 17 of 25 no bound with a certified key falls under `R · 2^-155.5` (computed), and from one first step of a pool on
none falls under `R · 2^-130.7`. So `R` costs `log₂ R` bits.

**Work** is not counted. `picking` draws all `R` deals at the start, up to `2^33.4` Gaussian values each, where a program could draw each at its first use. Under another key
it runs the key check on up to 346,104 rests for a verdict, and makes up to `2³⁰` oracle calls for a step. At 17 of 25 with 18 signers, as the programs are written, a deal takes
`2^41.5` additions. If zero terms are skipped, a verdict takes `2^50.2` and all verdicts on a key up to `2^54.8`, and else `2^53.9` and `2^58.6`. At `R = 2⁵⁰` the deals take `2^91.5` additions
whatever the adversary does, and the verdicts up to `2^104.8`, or `2^108.6` (computed). -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {ρ : Row} {Γ : Setting} {α : Type}

/-! ## What a coalition can do -/
/-- A deal whose `u₀` holds the noises of `h` parties. -/
def summed (ρ : Row) (h : ℕ) : PMF (Deal ρ) := do
  let d ← deal ρ; let ψ ← each h fun _ => ownNoise ρ
  pure ⟨d.piece, update d.estimate ∅ (if ρ.α₀ = none then 0 else ∑ U, d.piece U + ∑ l, ψ l)⟩
/-- A call of an oracle, a move under one of `R` keys, or the verdict of an honest party on one of them. -/
abbrev Offer (Γ : Setting) (R : ℕ) := (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Fin R × (Late (scheme₃ Γ) ⊕ Party Γ.ρ)
abbrev Offer.Reply {R : ℕ} : Offer Γ R → Type := Two (Hashes₃ Γ) fun x => Two (Late.Reply _) (fun _ => Prop) x.2
abbrev Chooser (Γ : Setting) (R : ℕ) := (Fin R → Early Γ.ρ) → Prog (Offer Γ R) Offer.Reply (Option (Fin R) × Forgery (types Γ))
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) {R : ℕ}
/-- The draws for `R` keys. -/
def draws (R : ℕ) : PMF (Fin R → Drawn Γ.ρ) := each R fun _ => drawing (summed Γ.ρ #Cᶜ)
def offering (X : Fin R → Drawn Γ.ρ) : (x : Offer Γ R) → (Fin R → Option (Config (scheme₃ Γ))) →
    (world₃ Γ).Prog (x.Reply × (Fin R → Option (Config (scheme₃ Γ))))
  | .inl z, g => (·, g) <$> call z
  | .inr (r, .inl x), g => (fun y => (y.1, update g r y.2)) <$> shifting (model₃ Γ n.Qa n.Qs Qr) C (begun₃ (X r)) x (g r)
  | .inr (r, .inr i), g => pure (i ∉ C → Clear Γ.Δ test (X r).2.1 i, g)
/-- The chance of a forgery under one of the keys, for which all honest rests pass. -/
def offered (A : Chooser Γ R) : ℝ := (world₃ Γ).Pr do
  let X ← sample (draws C R)
  let ((r, f), g) ← (A fun r => early C (X r)).serve (offering test C n Qr X) fun _ => none
  r.elim (pure False) fun r => verdict test C n Qr (X r).2.1 f (g r)

/-! ## The simulator of key generation -/
/-- What the simulator keeps: its oracles and resources, the digests of hidden pieces, the coins and seeds of honest parties that opened on a view, the
number of each view, the honest openings, and the keys that each party loaded. -/
structure Lab (Γ : Setting) (R : ℕ) where
  (table : (z : Ora₅ Γ.ρ) → Option z.Ans := fun _ => none) (board : Board Γ := {}) (hidden : Entries Γ.ρ × PieceSet Γ.ρ → Option Dig := fun _ => none)
  (opened : Entries Γ.ρ → Party Γ.ρ → Option (B32 × SeedList Γ.ρ) := fun _ _ => none) (count : ℕ := 0) (number : Entries Γ.ρ → Option (Fin R) := fun _ => none)
  (parts : Entries Γ.ρ → Option (Party Γ.ρ → Part) := fun _ => none) (loaded : Set (Party Γ.ρ × Ident Γ.ρ) := ∅)
abbrev OnOffer (Γ : Setting) (R : ℕ) := Prog (Offer Γ R) Offer.Reply
def moveAt (r : Fin R) (x : Late (scheme₃ Γ)) : OnOffer Γ R (Late.Reply _ x) := call (R := Offer.Reply) (.inr (r, .inl x))
/-- Answers calls of oracles and resources. An honest caller reads the digest of a piece that `C` lacks from a table apart. -/
def below₅ (c : Option (Party Γ.ρ)) (honest : Prop) : (y : _ ⊕ Ask₅ Γ) → Lab Γ R → OnOffer Γ R (Two (Hashes₅ Γ) Ask₅.Ans y × Lab Γ R) :=
  let read (z : Ora₅ Γ.ρ) (g : Lab Γ R) : OnOffer Γ R (z.Ans × Lab Γ R) :=
    (g.table z).elim ((fun v => (v, { g with table := update g.table z (some v) })) <$> sample z.law) fun v => pure (v, g)
  let own (x : Ask₅ Γ) (g : Lab Γ R) : OnOffer Γ R (x.Ans × Lab Γ R) := (fun r => (r.1, { g with board := r.2 })) <$> board (· ∈ C) c x g.board
  fun
  | .inl (.inl z), g => (·, g) <$> call (R := Offer.Reply) (.inl z)
  | .inl (.inr (.digest v U s)), g => if honest ∧ C ⊆ U.1 then
      (fun r => (r.1, { g with hidden := r.2 })) <$> cell g.hidden (v, U) (sample (Common.unif Dig)) else read (.digest v U s) g
  | .inl (.inr z), g => read z g
  | .inr (.coins x y), g => do
    let some r := if g.board.Certified x then g.number x.first else none | own (.coins x y) g
    (← moveAt r (.inl (.ideal c y))).elim (own (.coins x y) g) fun a => pure (a, g)
  | .inr x, g => own x g
/-- The table after the deal that shows `e` is written for the view `v`: salt and seed at the coins, the matrix at the seed, and pieces, noise keys, noises and pair keys
that honest and corrupt parties share. The salt is fresh, and so are the noise keys `κ` where the table has none. -/
def plant (g : Lab Γ R) (v : Entries Γ.ρ) (e : Early Γ.ρ) (salt : Dig) (κ : Finset (Party Γ.ρ) → B32) : (z : Ora₅ Γ.ρ) → Option z.Ans :=
  let coins (l) : B32 := (g.opened v l).elim ((anyOf fun c => g.table (.coin l c) = some (v l).digest).getD 0) (·.1)
  let seeds : SeedList Γ.ρ := fun U => do (← g.opened v (← anyOf fun l => l ∉ C ∧ l ∉ U.1)).2 U
  let key (G) : B32 := (g.table (.noiseKey G (among seeds G))).getD (κ G)
  let part (G : Finset (Party Γ.ρ)) := (anyOf (· ∈ C ∩ G)).bind e.2.2
  fun z => Option.or (Option.join (match z with
    | .salt v' c => if v' = v ∧ c = coins then some (some (salt, e.1.1)) else none
    | .matrix rho => if rho = e.1.1 then some (some e.1.2) else none
    | .piece s salt' U => if salt' = salt ∧ seeds U = some s then some ((part U.1ᶜ).map (·.1.piece U)) else none
    | .noiseKey G s => if ¬ G ⊆ C ∧ Γ.ρ.noise G ≠ none ∧ s = among seeds G then some ((part G).map fun _ => key G) else none
    | .noise x salt' G => if ¬ G ⊆ C ∧ Γ.ρ.noise G ≠ none ∧ salt' = salt ∧ x = key G then
        some ((part G).map fun p => p.1.estimate G - ∑ U with Disjoint U.1 G, p.1.piece U) else none
    | .pairKey i l s salt' => if i < l ∧ ¬ {i, l} ⊆ C ∧ salt' = salt ∧ s = among seeds {i, l} then
        some ((part {i, l}).map fun p => p.2 (if i ∈ C then l else i)) else none
    | _ => none)) (g.table z)
/-- The honest openings on the view `t` of steps 1 to 6, for the deal `r` that shows `e`. The simulator reads the corrupt contributions `y` and the masks
shared with `C`. These give `u₀` and the shift, which gives `t`. The honest openings are uniform under their two sums, as when all but one are drawn
and the last is solved for. -/
def openings (t : Trail Γ.ρ) (r : Fin R) (e : Early Γ.ρ) (g : Lab Γ R) : OnOffer Γ R ((Party Γ.ρ → Part) × Lab Γ R) := do
  let y := ∑ l ∈ C, (anyOf fun x : Part × B32 => g.table (.commit l (t.take 4) x.1 x.2) = some (t.step 5 l).digest).elim 0 (trim Γ.ρ ·.1)
  let (m, b) ← (across (M := Prog (Party Γ.ρ × Party Γ.ρ) fun _ => Part) fun p => if p.1 ∉ C ∧ p.2 ∈ C then call p else pure 0).serve
    (fun p => board (· ∈ C) (some p.1) (.mask (t.step 1) p.2)) g.board
  let c := y + trim Γ.ρ (∑ i ∈ Cᶜ, signed C i fun l => m (i, l))
  let x := e.2.1 - ∑ l ∈ C, ∑ U with Deals l U, (e.2.2 l).elim 0 (·.1.piece U)
  let u := (trim Γ.ρ (modPair x + c.1, 0)).1
  let t' := (← moveAt r (.inr (centredPair u - x - (0, centred c.2)))).elim 0 (·.1.1.2)
  let parts ← sample (given (Common.unif (Party Γ.ρ → Part)) fun p =>
    (∀ l, trim Γ.ρ (p l) = p l) ∧ ∑ l ∈ Cᶜ, p l + y = (u, t' + image e.1.2 (centredPair u)))
  pure (parts, { g with board := b, parts := update g.parts (t.step 1) (some parts) })
/-- How the simulator answers the operations of the honest party `i`, for the deals that show `E`. It deals and reads seeds by the party's own code. -/
def pretend₅ (E : Fin R → Early Γ.ρ) (i : Party Γ.ρ) (run : ℕ) : (x : Op₅ Γ) → Secrets Γ.ρ × Lab Γ R → OnOffer Γ R (x.Ans × Secrets Γ.ρ × Lab Γ R)
  | .toss, s | .commit .., s => (·, s) <$> sample (Common.unif Dig)
  | .coin v, (s, g) => do
    let c ← sample (Common.unif B32)
    let g := { g with table := update g.table (.coin i c) (some (v i).digest), opened := update g.opened v (update (g.opened v) i (some (c, s.seeds))) }
    if h : (∀ l ∉ C, g.opened v l ≠ none) ∧ g.number v = none ∧ g.count < R then
      let salt ← sample (Common.unif Dig); let κ ← sample (Common.unif _); let r : Fin R := ⟨g.count, h.2.2⟩
      pure (c, s, { g with table := plant C g v (E r) salt κ, count := g.count + 1, number := update g.number v (some r) })
    else pure (c, s, g)
  | .open t, (s, g) => do
    let some r := g.number (t.step 1) | pure (0, s, g)
    let (parts, g) ← (g.parts (t.step 1)).elim (openings C t r (E r) g) fun p => pure (p, g)
    let fresh ← sample (Common.unif B32)
    pure ((parts i, fresh), s, { g with table := update g.table (.commit i (t.take 4) (parts i) fresh) (some (t.step 5 i).digest) })
  | .test x, s => (s.2.number x.first).elim (pure (False, s)) fun r => (·, s) <$> call (R := Offer.Reply) (.inr (r, .inr i))
  | .load x, (s, g) => pure ((), s, { g with loaded := insert (i, x) g.loaded })
  | .session x y, s => do
    let some r := if (i, x) ∈ s.2.loaded then s.2.number x.first else none | pure (none, s)
    (fun o => (o.map (·.1), s)) <$> moveAt r (.inl (.step i run y))
  | x, (s, g) => (fun r => (r.1.1, r.1.2.1, r.2)) <$> (operate₅ test i run x (s, fun _ => none)).serve (below₅ C (some i) True) g
variable (R₀ : ℕ)
/-- How the simulator answers the moves of the adversary. -/
def planter (E : Fin R → Early Γ.ρ) : (x : Move (scheme₅ Γ test)) → Log (scheme₅ Γ test) × (Party Γ.ρ → ℕ → Option (Run Γ.ρ) × Secrets Γ.ρ) × Lab Γ R →
    OnOffer Γ R (x.Reply × Log (scheme₅ Γ test) × (Party Γ.ρ → ℕ → Option (Run Γ.ρ) × Secrets Γ.ρ) × Lab Γ R)
  | .oracle y, g => (fun r => (r.1, g.1, g.2.1, r.2)) <$> below₅ C none False (.inl y) g.2.2
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ C then (fun r => (some r.1, g.1, g.2.1, r.2)) <$> below₅ C c False (.inr x) g.2.2 else pure (none, g)
  | .step i run x, (w, st, g) => if i ∉ C ∧ (model₅ Γ test True R₀ n.Qa n.Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then do
      let ((y, r), s, g) ← (control₅ True i x (st i run).1).serve (pretend₅ test C E i run) ((st i run).2, g)
      let notes := match y with | .loaded x => [.key x.k.pk] | _ => []
      pure (some (y, notes), w.add (.step i run x y notes), update st i (update (st i) run (r, s)), g)
    else pure (none, w, st, g)
/-- The adversary of the game with `R` deals. -/
def planting (R : ℕ) (A : Adversary (scheme₅ Γ test) (Ident Γ.ρ × Bytes × Sig)) : Chooser Γ R := fun E => do
  let ((x, M, σ), g) ← (A ((), fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none) else none)).serve (planter test C n Qr R₀ E)
    (⟨(), C.toList.map .corrupt⟩, fun _ _ => (none, {}), {})
  pure (g.2.2.number x.first, ⟨holding x.k, M, σ⟩)

/-! ## The guess -/
/-- Moves under the key `r` pass on, with `extra` added to the shift and all verdicts taken as true. The other keys run here. -/
def picker (r : Fin R) (extra : Pair) (X : Fin R → Drawn Γ.ρ) : (x : Offer Γ R) → (Fin R → Option (Config (scheme₃ Γ))) →
    Prog (Late (scheme₃ Γ)) (Late.Reply _) (x.Reply × (Fin R → Option (Config (scheme₃ Γ)))) :=
  let here (x g) := (offering test C n Qr X x g).via fun z => call (R := Late.Reply (scheme₃ Γ)) (.inl (.oracle z))
  fun
  | .inr (r', .inl (.inl x)), g => if r' = r then (·, g) <$> call (R := Late.Reply _) (.inl x) else here (.inr (r', .inl (.inl x))) g
  | .inr (r', .inl (.inr w)), g => if r' = r then (·, g) <$> call (R := Late.Reply _) (.inr (extra + w)) else here (.inr (r', .inl (.inr w))) g
  | .inr (r', .inr i), g => if r' = r then pure (True, g) else here (.inr (r', .inr i)) g
  | x, g => here x g
/-- The adversary under one shifted key. The noise in `u₀` stands for `m` noises, and it draws the others. -/
def picking [NeZero R] (A : Chooser Γ R) : Shifter (scheme₃ Γ) (Forgery (types Γ)) := fun e => do
  let r ← sample (Common.unif (Fin R)); let X ← sample (draws C R)
  let extra := ∑ l, (← sample (each (#Cᶜ - Γ.ρ.m) fun _ => ownNoise Γ.ρ)) l
  let e : Early Γ.ρ := (e.1, e.2.1 + extra, fun i => (e.2.2 i).map fun p => (shift p.1 extra, p.2))
  (·.1.2) <$> (A (update (fun r => early C (X r)) r e)).serve (picker test C n Qr r extra X) fun _ => none

/-! ## The claims -/
variable (R) (A : Adversary (scheme₅ Γ test) (Ident Γ.ρ × Bytes × Sig))
/-- The chance of a forgery. `aside` answers the oracles of key generation at random. -/
def generated : ℝ := (world₃ Γ).Pr (aside Ora₅.law ((model₅ Γ test True R₀ n.Qa n.Qs Qr).game C (forged R) A))
variable {test} in
/-- At most `q` oracle calls, and `qM` steps and calls of the coins. Calls of signatures and channels are not counted. -/
def Counted₅ : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (· matches .step .. | .ideal _ (.coins ..)) (A x) n.qM
variable {R} in
/-- At most `q` calls of oracles in their own form, and `m` other moves. -/
def Chooser.Calls (A : Chooser Γ R) (q m : ℕ) : Prop := ∀ E, Law.Calls Sum.isLeft (A E) q ∧ Law.Calls Sum.isRight (A E) m
/-- `ε_gen` with ideal signatures and channels: guessed coins, seeds, keys and fresh strings, then collisions and late preimages. `Q` bounds all calls
of the oracles of key generation. -/
def generationLoss (N : ℕ) : ℝ := let Q : ℝ := n.q + 2 ^ (N + 2) * n.qM; 8 * N * R₀ * Q / 2 ^ 256 + 4 * Q ^ 2 / 2 ^ 512
/-- The counts under the guessed key. -/
def guessed : Numbers := { n with q := n.q + 2 ^ 30 * n.qM }
/-- **Lemma G (a) to (d)**, for pair keys under the salt. Key generation gives no more than `R` deals that the coalition may shift. -/
def Plants : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr R R₀ A, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → Unweighted Γ.Δ →
  #C < Γ.ρ.T → Counted₅ n A → generated test C n Qr R R₀ A ≤ offered test C n Qr (planting test C n Qr R₀ R A) + generationLoss n R₀ Γ.ρ.N ∧
  (planting test C n Qr R₀ R A).Calls n.q n.qM
/-- **Lemma G (e) and (f).** A guess of the deal costs the factor `R`, and one noise for `m` noises the factor `1 + 2⁻⁵³`. -/
def Picks : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr R [NeZero R] (A : Chooser Γ R), Γ.ρ ∈ rows → Unweighted Γ.Δ →
  #C < Γ.ρ.T → A.Calls n.q n.qM → let B := picking test C n Qr A
  offered test C n Qr A ≤ (1 + 2⁻¹ ^ 53) * R * shifted test C n Qr B ∧
  ∀ e, Law.Calls (Late.isOracle _) (B e) (guessed n).q ∧ Law.Calls (! Late.isOracle _ ·) (B e) n.qM
/-- **Corollary 2 (b)**, in the model of these files. With key generation in place of the dealer, the bound in print holds under the factor `R`, beside `ε_gen`. -/
def Unforged : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr R [NeZero R] R₀ (U : PieceSet Γ.ρ) j A,
  Ready Γ test (guessed n) → C ⊆ U.1 → Counted₅ n A →
  let B := solver' C (guessed n) Qr U j (picking test C n Qr (planting test C n Qr R₀ R A))
  generated test C n Qr R R₀ A ≤ generationLoss n R₀ Γ.ρ.N + (1 + 2⁻¹ ^ 53) * R * (guessed n).inPrint Qr (lattices U B) ∧
  ∀ o a key, Law.Calls (fun _ => true) (B o a key) ((guessed n).extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- **At `R = R₀` the clause on `R` never binds**, if some party is honest. -/
def AllViews : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr R₀ A, C ≠ univ →
  (world₃ Γ).Pr (aside Ora₅.law ((model₅ Γ test True R₀ n.Qa n.Qs Qr).game C (fun a g => forged #(numbered g.log) a g) A)) =
    generated test C n Qr R₀ R₀ A

end Glaze.Game.Generated
