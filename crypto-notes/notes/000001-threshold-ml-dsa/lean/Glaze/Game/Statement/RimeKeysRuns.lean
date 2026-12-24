import Glaze.Game.Statement.RimeKeysClaims
import Glaze.Game.Statement.Closed
import Glaze.Game.Statement.HonestWhole

/-! # Glaze under Rime's key generation: all choices made, honest runs and controls

`ClosedKeys` is `Unforged` for the setting of `Statement/Closed`, with the check of its named dealer or with the specification's rule alone. Both compute with exact reals.
No claim here covers the check in integers. `Completes` gives the distribution of the states after key generation and Recover, and `SignsAfter` says that these states sign. `Leaks` drops the premise
on one program, and `Rushes` and `Usurps` drop the pads on the images. No control covers the signatures, the commitments to coins, the approval or the memory of the coins. -/
noncomputable section
namespace Glaze.Game.RimeKeys
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Generated (begun₃ solver' guessed)
variable {Γ : Setting} {tests : ℕ → Pair → Prop} {hides : Prop}

/-- The check of `Statement/KeyRate`: the specification's rule or one of the rules `l` gives a `κ` that clears. -/
def tried (ρ : Row) (l : List Rule) (x : Pair) : Prop := ∃ κ ∈ ρ.printed x :: l.map (ρ.propose x), ρ.Clears x κ
/-- The further rules with a bound on `1/p`, and no further rule with its bound. -/
def checks (ρ : Row) : List (List Rule × ℝ) := [(ρ.rules, 1.02), ([], 1.08)]
/-- **One sample passes** with at least these chances. -/
def PassRates : Prop := ∀ ρ ∈ rows, ρ.T = ρ.N → ∀ c ∈ checks ρ, 1 / c.2 ≤ passRate (tried ρ c.1)
/-- **All choices made**, where each process runs that check. No premise on check, sampler or figures is left. Here `Q = q + 2³⁰ qM + 2²³ (qM + 1) + 2¹⁷ Qa`. -/
def ClosedKeys : Prop := ∀ ρ ∈ rows, ρ.T = ρ.N → ∀ c ∈ checks ρ, ∀ L Qa Qs q qM, let Γ : Setting := { ρ.written L with Δ := ρ.trier c.1 L }
  let n := { Numbers.proved Qa Qs q qM with R := 1 }; let test := tried ρ c.1
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (guessed n).total ≤ 2 ^ 180 → ∀ (C : Finset (Party ρ)) j Qr runs [NeZero (runs j)] (U : PieceSet ρ) A, C ⊆ U.1 → j ∉ U.1 → Counted₇ n A →
  let B o := solver' (Γ := Γ) C (guessed n) Qr U j (picking test C j n Qr (planting test C j n Qr (fun _ => test) runs A) o)
  generated (Γ := Γ) C n Qr (fun _ => test) runs A ≤ generationLoss n (∑ i, runs i) + c.2 * runs j * (guessed n).inPrint Qr (lattices j (redrawn test ρ) B) ∧
  ∀ o d a key, Law.Calls (fun _ => true) (B o d a key) ((guessed n).total + 2 ^ 22 * Qa)
/-- The terms outside the maximum are at most `R/2^63.4` at `Q = 2¹²⁸` (so `2⁹⁸` steps), `Qr = 2⁶⁴`, `Qa = 2⁷²` and `2⁵⁵` runs in all. This is `2^-39.4` at `R = 2²⁴` and `2^-8.4` at
`R = 2⁵⁵`. At `Q = 2¹⁸⁰` the bound is void from 3,500 runs on. The network can use up each run by dropping a message. -/
def Figure : Prop := ∀ (n : Numbers) (R R₀ Qr : ℕ), 1 ≤ R → R₀ ≤ 2 ^ 55 → (guessed n).total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → n.Qa ≤ 2 ^ 72 →
  generationLoss n R₀ + 1.08 * R * ((guessed n).total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162) ≤ R / 2 ^ (63.4 : ℝ)

/-! ## Networks -/
abbrev Net (Γ : Setting) (tests : ℕ → Pair → Prop) (hides : Prop) := Prog (Move (scheme₇ Γ tests hides)) Move.Reply
abbrev Held₇ (Γ : Setting) (tests : ℕ → Pair → Prop) (hides : Prop) := Party Γ.ρ → Option (scheme₇ Γ tests hides).State
/-- One step of each party in the run `run`. The network runs the parties whose states it holds by their code. -/
def everyone (run : ℕ) (x : Command (types₇ Γ) ⊕ In₇ Γ) (st : Held₇ Γ tests hides) : Net Γ tests hides ((Party Γ.ρ → Said₇ Γ) × Held₇ Γ tests hides) :=
  (List.finRange Γ.ρ.N).foldlM (fun (y, st) i => (st i).elim
    ((fun r => (update y i (r.elim .quiet (·.1)), st)) <$> call (Q := Move (scheme₇ Γ tests hides)) (.step i run x)) fun s =>
    (·.elim (y, st) fun r => (update y i r.1.1, update st i (some r.2))) <$> Rounds.obey i ((scheme₇ Γ tests hides).step i run x () s)) (fun _ => .quiet, st)
/-- The entries that the parties sent. -/
def entries (y : Party Γ.ρ → Said₇ Γ) : Entries Γ.ρ := fun i => match y i with | .entry b => b | _ => {}
/-- Round 1 and `s` replies, in the run 0 of process 0. -/
def relayed (st : Held₇ Γ tests hides) : ℕ → Net Γ tests hides ((Party Γ.ρ → Said₇ Γ) × Held₇ Γ tests hides)
  | 0 => everyone 0 (.inl (.keygen ⟨Γ.ρ.T, univ, 0⟩ ⟨[], 0, 0, 0⟩)) st
  | s + 1 => do let r ← relayed st s; everyone 0 (.inr (.next (entries r.1))) r.2
/-- The data that some party signed. -/
def signedData (y : Party Γ.ρ → Said₇ Γ) : Data Γ.ρ := (anyOf fun z => ∃ i, y i = .signed z).getD ⟨[], 0, 0, 0⟩
/-- The honest network: key generation, and Recover in the process `p` of each party. -/
def relay (p : ℕ) : Adversary (scheme₇ Γ tests hides) (Data Γ.ρ × Held₇ Γ tests hides) := fun x => do
  let r ← relayed x.2 4; (signedData r.1, ·.2) <$> everyone (Nat.pair p 1) (.inl (.other (signedData r.1))) r.2
/-- The states of the processes `p` of all parties under certified data. -/
def ended (p : ℕ) (st : Held₇ Γ tests hides) (g : Config (scheme₇ Γ tests hides)) : Option (Party Γ.ρ → (scheme₃ Γ).State) :=
  anyOf fun s => ∃ x, g.shared.Certified x ∧ ∀ i, ((st i).getD (g.state i)).2.2 (x, p) = some (s i)
/-- The distribution of these states after the honest network. -/
def outcome (tests : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (runs : Party Γ.ρ → ℕ) (Qa Qs Qr p : ℕ) : PMF (Option (Party Γ.ρ → (scheme₃ Γ).State)) :=
  (world₃ Γ).env.law (aside Ora₇.law ((fun r => ended p r.1.2 r.2) <$> (model₇ Γ tests True runs Qa Qs Qr).play C (relay p)))
/-- **An honest key generation ends in a key** if each party finds a piece. Each party, corrupt or not, then loads its piece, with a uniform matrix and uniform pair keys. -/
def Completes : Prop := ∀ (Γ : Setting) test C runs Qa Qs Qr p, Square Γ → (∀ i, 0 < runs i) → outcome (fun _ => test) C runs Qa Qs Qr p =
  (making (redrawn test Γ.ρ)).map fun x => if ∀ i, x.2.1 i ≠ none then some (begun₃ x.drawn 0).2.1 else none
/-- **Control: one program.** Under any checks, the processes `p` load exactly if their first passing samples have the images of the pieces that process 0 made. A process with the check
"`test` and `φ`" finds the piece if `φ` holds of it, and else another sample or none. So a share can be lost, and the reply to Recover can show a bit of the piece. The claim
shows only whether all parties load. It does not bound the chance of a second sample with the same image, and it shows no forgery. -/
def Leaks : Prop := (∀ (Γ : Setting) tests C runs Qa Qs Qr p, Square Γ → (∀ i, 0 < runs i) → outcome (Γ := Γ) tests C runs Qa Qs Qr p = do
    let a : Rho × Mat ← Common.unif _; let x ← indep fun _ : Party Γ.ρ => samples; let K ← Common.unif _
    pure (if ∀ i, ∃ s ∈ piece (tests 0) (x i), ∃ s' ∈ piece (tests p) (x i), image a.2 s' = image a.2 s then
      some (begun₃ (a, Pieces.deal fun i => piece (tests p) (x i), K) 0).2.1 else none)) ∧
  ∀ (test φ : Pair → Prop) x s, piece test x = some s →
    (φ s → piece (fun y => test y ∧ φ y) x = some s) ∧ (¬ φ s → piece (fun y => test y ∧ φ y) x ≠ some s)
/-- The moves of a session, under the data `x` and in later runs of the process `p`. -/
def inside (p : ℕ) (x : Data Γ.ρ) : (y : Move (scheme₃ Γ)) → Net Γ tests hides y.Reply :=
  let step (i run y) : Net Γ tests hides (Option ((scheme₃ Γ).Out × List (Note (types Γ)))) :=
    (fun | some (.inner o, _) => some (o, []) | _ => none) <$> call (Q := Move (scheme₇ Γ tests hides)) (.step i (Nat.pair p (run + 2)) y)
  fun
  | .oracle z => call (Q := Move (scheme₇ Γ tests hides)) (.oracle (.inl z))
  | .ideal c y => call (Q := Move (scheme₇ Γ tests hides)) (.ideal c (.coins x y))
  | .step i run (.inl (.sign r)) => step i run (.inl (.sign ⟨⟨r.share.key, r.share.com.T, r.share.com.parties, r.share.com.label⟩, r.signers, r.msg, x⟩))
  | .step i run (.inr y) => step i run (.inr (.session x y))
  | .step .. | .corrupt _ => pure none
/-- The honest network above, and then that of `Statement/HonestWhole` under the new key. -/
def signingAfter (p : ℕ) (J : Job Γ) (last : Party Γ.ρ) : Adversary (scheme₇ Γ tests hides) (Option (Data Γ.ρ × Sig)) := fun x => do
  let (y, st) ← relay p x
  (·.map (y, ·)) <$> (J.network₃ last ((y.k, 0), fun i => (st i).bind (·.2.2 (y, p)))).via (inside p y)
/-- **A generated key signs**, with a positive chance, under the printed rotation and each check that implies the check of the proof. This holds under each key whose matrix has
even cosets and whose `t` is the image of pieces that pass. No rate is shown. -/
def SignsAfter : Prop := ∀ (Γ : Setting) test runs Qa Qs Qr C p (J : Job Γ) last, Square Γ → Γ.R = .spec → Generated.Checks Γ.Δ test → (∀ i, 0 < runs i) → J.Fits Qa Qs →
  0 < J.B → Γ.ρ.T ≤ Qr → last ∈ J.S → last ∉ C → ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2 → ∀ s : Party Γ.ρ → Pair, (∀ i, test (s i)) →
  0 < (world₃ _).Pr (aside Ora₇.law ((model₇ _ (fun _ => test) True runs Qa Qs Qr).game C (fun y g => y.elim (pure False) fun y => do
    pure ((← onOracles (accepts (world₃ _).hash 55 y.1.k.pk J.M y.2)) ∧ g.shared.Certified y.1 ∧ y.1.k = (a, image a.2 (∑ i, s i)))) (signingAfter p J last)))
/-- The corrupt party `l` waits for the honest entries of round 3, and lists the image that gives `t = τ`. It returns what the parties said at the certification. -/
def rush (l : Party Γ.ρ) (τ : Image) : Adversary (scheme₇ Γ tests hides) (Party Γ.ρ → Said₇ Γ) := fun x => do
  let (y, st) ← relayed x.2 2
  let b := { entries y l with hidden := τ - ∑ i ∈ univ.erase l, (entries y i).hidden }; let op := (st l).elim 0 fun s => (s.1 0).2.op
  let (y, st) ← everyone 0 (.inr (.next (update (entries y) l b))) st
  let (y, _) ← everyone 0 (.inr (.next (update (entries y) l { bytes := op }))) st
  let _ ← call (Q := Move (scheme₇ Γ tests hides)) (R := Move.Reply) (.ideal (some l) (.sign (.inr (signedData y))))
  pure y
/-- The chance that each party finds a piece. -/
def allFind (test : Pair → Prop) (ρ : Row) : ℝ := ((redrawn test ρ).toOuterMeasure {s | ∀ i, s i ≠ none}).toReal
/-- **Each party finds a piece** but for `2⁻²³⁰`, under both checks. -/
def Finds : Prop := ∀ ρ ∈ rows, ρ.T = ρ.N → ∀ c ∈ checks ρ, 1 - 2⁻¹ ^ 230 ≤ allFind (tried ρ c.1) ρ
/-- **Control: the images must be hidden.** Without the pads, one corrupt party gets any `t` certified, at least as often as each party finds a piece. -/
def Rushes : Prop := ∀ (Γ : Setting) test runs Qa Qs Qr l τ, Square Γ → (∀ i, 0 < runs i) →
  allFind test Γ.ρ ≤ (world₃ Γ).Pr (aside Ora₇.law ((model₇ Γ (fun _ => test) False runs Qa Qs Qr).game {l}
    (fun _ g => pure (∃ x, g.shared.Certified x ∧ x.k.2 = τ)) (rush l τ)))
/-- Under `t = 0` the response 0 is a signature on each message. -/
def usurp (l : Party Γ.ρ) (M : Bytes) : Adversary (scheme₇ Γ tests hides) (Data Γ.ρ × Bytes × Sig) := fun x => do
  let z := signedData (← rush l 0 x)
  let hash (b : Bytes) : Net Γ tests hides Out := call (Q := Move (scheme₇ Γ tests hides)) (.oracle (.inl (.inl b)))
  pure (z, M, ⟨(← challengeOf hash (← digest hash z.k.pk M) 0).1, 0, fun _ => false⟩)
/-- **The same party forges**, at least as often. -/
def Usurps : Prop := ∀ (Γ : Setting) test runs Qa Qs Qr l M, Square Γ → (∀ i, 0 < runs i) →
  allFind test Γ.ρ ≤ (world₃ Γ).Pr (aside Ora₇.law ((model₇ Γ (fun _ => test) False runs Qa Qs Qr).game {l} forged (usurp l M)))

end Glaze.Game.RimeKeys
