import Glaze.Game.Statement.Whole

/-! # Glaze under a key that the adversary shifts

Key generation lets a coalition add a vector of its choice to the key, after it has seen the matrix and its own parts and before it sees
`t`. This file states that step alone. One deal is drawn with no check. The adversary gets the matrix, `u₀` and the parts of the corrupt parties, and
it may call all oracles. It then names a *shift* `w`, which is added to `u₀`. The key is the dealt key less `w`, so `t` moves by any vector
modulo `q`, and the shares need not fit it. From then on the game is that of `Statement/Extract`. A forgery counts if the rests of all honest parties pass.

The reductions are those of the dealt key. `carry` runs each of them with tables that it keeps from before the shift. All that
`Statement/Whole` keeps ideal stays ideal. `Statement/Generated` reduces key generation to this game. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {ρ : Row} {Γ : Setting} {α σ : Type}

/-- The deal with `w` added to `u₀`. -/
def shift (d : Deal ρ) (w : Pair) : Deal ρ := ⟨d.piece, update d.estimate ∅ (d.estimate ∅ + w)⟩
/-- Rests give `u₀` no weight. -/
def Unweighted (Δ : Dealer ρ) : Prop := ∀ S i e u, Δ.cut S i (update e ∅ u) = Δ.cut S i e
/-- A check of one rest that implies the check of the proof. -/
def Checks (Δ : Dealer ρ) (test : Pair → Prop) : Prop :=
  ∀ x, test x → Short (Δ.shape x) ∧ (ρ.checked x (Δ.shape x)).Passes 49 44.76 0.0159925
/-- The rest of `i` in each listed set passes. -/
def Clear (Δ : Dealer ρ) (test : Pair → Prop) (d : Deal ρ) (i : Party ρ) : Prop :=
  ∀ S, #S = ρ.T → Δ.listed S → i ∈ S → test (Δ.rest d S i)
abbrev PairKeys (ρ : Row) := Party ρ → Party ρ → B32
/-- Matrix, deal and pair keys. -/
abbrev Drawn (ρ : Row) := (Rho × Mat) × Deal ρ × PairKeys ρ
def drawing (δ : PMF (Deal ρ)) : PMF (Drawn ρ) := do pure (← Common.unif _, ← δ, ← Common.unif _)
/-- What the adversary gets before the shift: the matrix, `u₀`, and the parts and pair keys of some parties. -/
abbrev Early (ρ : Row) := (Rho × Mat) × Pair × (Party ρ → Option (Deal ρ × (Party ρ → B32)))
def early (C : Finset (Party ρ)) (x : Drawn ρ) : Early ρ :=
  (x.1, x.2.1.estimate ∅, fun i => if i ∈ C then some (x.2.1.heldBy i, fun l => x.2.2 (min i l) (max i l)) else none)

/-! ## The game, for each layer -/
section Late
variable {O O' : Type} {RO : O → Type} {RO' : O' → Type} (S : Scheme (types Γ) O RO) {S' : Scheme (types Γ) O' RO'}
/-- What an adversary of a dealt key gets at the start. -/
abbrev Input := (types Γ).Pub × (Party Γ.ρ → Option S.State)
/-- The moves of the game, and the shift. -/
abbrev Late := Move S ⊕ Pair
abbrev Late.Reply : Late S → Type := Two Move.Reply fun _ => Option (Input S)
abbrev Shifter (α : Type) := Early Γ.ρ → Prog (Late S) (Late.Reply S) α
def Late.isOracle : Late S → Bool | .inl x => x.isOracle | .inr _ => false
variable {S}
/-- Before the shift, calls of oracles are answered and other moves are refused. -/
def idle {Q : Type} {R : Q → Type} (read : (z : O) → Prog Q R (RO z × σ)) (s : σ) : (x : Move S) → Prog Q R (x.Reply × σ)
  | .oracle z => read z
  | .step .. | .corrupt _ | .ideal .. => pure (none, s)
/-- How the game answers. `start w` is the result of the set-up under the shift `w`, which is named once. -/
def shifting (M : Model S) (C : Finset (Party Γ.ρ)) (start : Pair → (types Γ).Pub × (Party Γ.ρ → S.State) × S.Shared) :
    (x : Late S) → Option (Config S) → Prog O RO (Late.Reply S x × Option (Config S))
  | .inl x, none => idle (fun z => (·, none) <$> call z) none x
  | .inl x, some g => (fun r => (r.1, some r.2)) <$> M.answer x g
  | .inr w, none => let y := start w
    pure (some (y.1, fun i => if i ∈ C then some (y.2.1 i) else none), some ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩)
  | .inr _, some g => pure (none, some g)
/-- A reduction with the host `host`, across the shift. There it passes the input `up`, and `enter` sets its state and keeps its tables. -/
def carry (host : Input S' → (x : Move S) → σ → Prog (Move S') Move.Reply (x.Reply × σ)) (up : Input S' → Input S)
    (enter : Input S' → σ → σ) : (x : Late S) → Option (Input S') × σ → Prog (Late S') (Late.Reply S') (Late.Reply S x × Option (Input S') × σ) :=
  let run (y x s) := (host y x s).via fun z => call (R := Late.Reply S') (.inl z)
  fun
  | .inl x, (none, s) => idle (fun z => (fun r => (r.1, none, r.2)) <$> run (0, fun _ => none) (.oracle z) s) (none, s) x
  | .inl x, (some y, s) => (fun r => (r.1, some y, r.2)) <$> run y x s
  | .inr w, (none, s) => (fun y => (y.map up, y, y.elim s (enter · s))) <$> call (R := Late.Reply S') (.inr w)
  | .inr _, g => pure (none, g)
end Late
/-- The set-up over the check, for the draws `x` and the shift `w`. -/
def begun (x : Drawn Γ.ρ) (w : Pair) : (types Γ).Pub × (Party Γ.ρ → (scheme Γ).State) :=
  let d := shift x.2.1 w; let k : Public := (x.1, image x.1.2 d.secret)
  ((k, d.estimate ∅), dealt k d x.2.2)
/-- The same for the whole protocol. -/
def begun₃ (x : Drawn Γ.ρ) (w : Pair) : (types Γ).Pub × (Party Γ.ρ → (scheme₃ Γ).State) × Ideal Γ :=
  ((begun x w).1, fun i => (((begun x w).2 i, fun _ => none), 0, fun _ => none), {})
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ)
/-- The verdict at the end: a forgery under the shifted key, and all honest rests pass. -/
def verdict (d : Deal Γ.ρ) (f : Forgery (types Γ)) (g : Option (Config (scheme₃ Γ))) : (world₃ Γ).Prog Prop :=
  g.elim (pure False) fun g => do pure ((← (model₃ Γ n.Qa n.Qs Qr).unapproved 0 f g) ∧ ∀ i ∉ C, Clear Γ.Δ test d i)
/-- The chance of a forgery under a shifted key. -/
def shifted (A : Shifter (scheme₃ Γ) (Forgery (types Γ))) : ℝ := (world₃ Γ).Pr do
  let x ← sample (drawing (deal Γ.ρ))
  let (f, g) ← (A (early C x)).serve (shifting (model₃ Γ n.Qa n.Qs Qr) C (begun₃ x)) none
  verdict test C n Qr x.2.1 f g

/-! ## The reductions -/
/-- `extracting`. -/
def extracting' (A : Shifter (scheme₃ Γ) α) : Shifter (scheme₂ Γ) α := fun e =>
  let fresh (y : Input (scheme₂ Γ)) (g : Desk Γ) : Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Desk Γ :=
    (⟨y.1, []⟩, fun _ => ((y.1.1, {}, { key := ⟨0, 0⟩, pair := 0 }), fun _ => none), g)
  Prod.fst <$> (A e).serve (carry (fun y => extractor C n.Qa n.Qs Qr y.1.1) (fun y => (y.1, fun i => (y.2 i).map (·, 0, fun _ => none)))
    fun y g => fresh y g.2.2) (none, fresh (0, fun _ => none) {})
/-- `realize`. -/
def realize' (A : Shifter (scheme₂ Γ) α) : Shifter (scheme Γ) α := fun e =>
  let fresh (y : Input (scheme Γ)) (g : Stand Γ) : Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Stand Γ :=
    (⟨y.1, C.toList.map .corrupt⟩, fun i => ((y.1.1, {}, { key := ⟨0, 0⟩, pair l := if l ∈ C then (y.2 l).elim 0 (·.2.2.pair i) else 0 }),
      fun _ => none), g)
  Prod.fst <$> (A e).serve (carry (fun y => standing C n.Qa n.Qs Qr y.1.1) (fun y => (y.1, fun i => (y.2 i).map (·, fun _ => none)))
    fun y g => fresh y g.2.2) (none, fresh (0, fun _ => none) {})
/-- `fill`. -/
def fill' (A : Shifter (scheme Γ) α) : Shifter (scheme Γ) α := fun e =>
  Prod.fst <$> (A (e.1, e.2.1, fun i => if i ∈ C then e.2.2 i else none)).serve (carry (fun _ => filling (model Γ n.Qa n.Qs) C)
    (fun y => (y.1, fun i => if i ∈ C then y.2 i else none)) fun y _ => (⟨y.1, C.toList.map .corrupt⟩, y.2)) (none, ⟨0, []⟩, fun _ => none)
/-- A forger that gets the open part of a deal and the matrix. It names a shift, for which `key` gives `t`. It returns the key under which it forges. -/
abbrev Forger (Γ : Setting) := Deal Γ.ρ → Rho × Mat → (key : Pair → Common.Vec 6 Fq) → P (Option Public × Bytes × Sig)
variable (U : PieceSet Γ.ρ) (j : Party Γ.ρ)
/-- The state of the simulators of sessions and of attempts. -/
abbrev Sims := (Log (scheme Γ) × (Party Γ.ρ → Ledger Γ) × Sim Γ) × ((ℕ → Option (Γ.test U n.Z).Plan) × ℕ) × List Bytes × KeyOnly.Table
/-- `simulating` over the simulator of attempts, across the shift. -/
def simulating' (o : Deal Γ.ρ) (a : Rho × Mat) (K : PairKeys Γ.ρ) (key : Pair → Common.Vec 6 Fq) : (x : Late (scheme Γ)) →
    Option (Public × Deal Γ.ρ) × Sims n U → P (Late.Reply _ x × Option (Public × Deal Γ.ρ) × Sims n U) :=
  let run (y : Public × Deal Γ.ρ) (x : Move (scheme Γ)) (s : Sims n U) : P (x.Reply × Sims n U) := (fun r => (r.1.1, r.1.2, r.2)) <$>
    (simulating U n.Z j n.Qa n.Qs y.1 y.2 K x s.1).serve (simHost ((Γ.test U n.Z).bare y.2 n.counts) y.1) s.2
  fun
  | .inl x, (none, s) => idle (fun z => (fun r => (r.1, none, r.2)) <$> run (0, o) (.oracle z) s) (none, s) x
  | .inl x, (some y, s) => (fun r => (r.1, some y, r.2)) <$> run y x s
  | .inr w, (none, s) => let k : Public := (a, key w); let o := shift o w; let pub := (k, o.estimate ∅)
    pure (some (pub, fun i => if i ∈ U.1 then some (dealt k o K i) else none), some (k, o), (⟨pub, U.1.toList.map .corrupt⟩, s.1.2), s.2)
  | .inr _, g => pure (none, g)
/-- `forger`, for an adversary over the check. -/
def forger' (A : Shifter (scheme Γ) (Forgery (types Γ))) : Forger Γ := fun o a key => do
  let K ← sample (Common.unif _)
  let (f, g) ← (fill' C n A (early U.1 (a, o, K))).serve (simulating' n U j o a K key)
    (none, (⟨0, []⟩, fun _ => {}, {}), (fun _ => none, 0), [], fun _ => none)
  pure (g.1.map (·.1), f.msg, f.sig)
/-- The forger that runs all simulators. -/
def solver' (A : Shifter (scheme₃ Γ) (Forgery (types Γ))) : Forger Γ :=
  forger' C n.extracted.realized U j (realize' C n Qr (extracting' C n Qr A))
/-- The advantages at the end. The test of grid MLWE takes the image of the shift off its vector. The solver for SelfTargetMSIS answers the shift by its target. -/
def lattices (B : Forger Γ) : ℝ := let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
  (1 + 2⁻¹ ^ 16 : ℝ) * (gridMlwe σ (fun r a b => do
      let o ← sample (toOpen U r); let (k, msg, s) ← B o.1 a fun w => b + image a.2 (o.2 - w)
      k.elim (pure False) fun k => accepts call 55 k.pk msg s) +
    World.rom.stmsis65 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) fun o k => (·.2) <$> B o k.1 fun _ => k.2))
/-- The same at MLWE with continuous errors (`Statement/Continuous`). `Statement/IntegerKeys` has the end at integer errors. -/
def latticesContinuous (B : Forger Γ) : ℝ := let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
  (1 + 2⁻¹ ^ 16 : ℝ) * ((1 + 2⁻¹ ^ 14 : ℝ) * (|continuousMlwe (narrower σ) rounding (normalForm fun r a b => do
      let o ← sample (toOpen U r); let (k, msg, s) ← B o.1 a fun w => b + image a.2 (o.2 - w)
      k.elim (pure False) fun k => accepts call 55 k.pk msg s)| +
    World.rom.stmsis65 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) fun o k => (·.2) <$> B o k.1 fun _ => k.2)))

/-! ## The claims -/
/-- A row with `T < N`, a rotation that is near Haar, rests with no weight on `u₀`, a check of rests, a sampler that covers, and the figures and caps. -/
structure Ready (Γ : Setting) (test : Pair → Prop) (n : Numbers) : Prop where
  row : Γ.ρ ∈ rows ∧ Γ.ρ.T < Γ.ρ.N
  rotation : Γ.R.NearHaar
  rests : Unweighted Γ.Δ ∧ Checks Γ.Δ test
  covers : CoversUpTo n.Z n.spill Γ.heavy
  caps : n.extracted.realized.AtCaps ∧ n.total ≤ 2 ^ 180 ∧ n.R = 1
/-- **A shift does not help to forge.** The bound in print holds with `R = 1`. The shift counts as a move. -/
def Shifted : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j (A : Shifter (scheme₃ Γ) _),
  Ready Γ test n → C ⊆ U.1 → (∀ e, Law.Calls (Late.isOracle _) (A e) n.q ∧ Law.Calls (! Late.isOracle _ ·) (A e) n.qM) →
  shifted test C n Qr A ≤ n.inPrint Qr (lattices U (solver' C n Qr U j A)) ∧
  ∀ o a key, Law.Calls (fun _ => true) (solver' C n Qr U j A o a key) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- **The same bound ends at MLWE with continuous errors.** -/
def ShiftedContinuous : Prop := ∀ (Γ : Setting) test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j (A : Shifter (scheme₃ Γ) _),
  Ready Γ test n → C ⊆ U.1 → (∀ e, Law.Calls (Late.isOracle _) (A e) n.q ∧ Law.Calls (! Late.isOracle _ ·) (A e) n.qM) →
  shifted test C n Qr A ≤ n.inPrint Qr (latticesContinuous U (solver' C n Qr U j A))

end Glaze.Game.Generated
