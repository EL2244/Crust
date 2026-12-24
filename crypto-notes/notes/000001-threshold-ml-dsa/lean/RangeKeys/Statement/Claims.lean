import Common.Hops.Statement.Rules
import RangeKeys.Statement.Game
import ShortLived.Statement.Bound
import ShortLived.Statement.Rounded
/-! # Range keys: the claims and their reductions

Three facts hold with certainty: quorums make each decision unique, a held request has `N - 2f` honest echoes, and the
layout gives each lot one use and each nonce an honest lot. The bound carries a forgery to a forged vouch, to MSIS, or,
for one of the `U` sessions, to the game of one honest signer (`ShortLived.Statement.Game`), whose own bound ends in
ML-DSA-65's instances of MLWE and SelfTargetMSIS, the second in the form with two calls of `H` throughout this folder. Each reduction runs the adversary once. The model and its limits
(static corruption, ideal channels, a matrix drawn for the run) are told in `RangeKeys.Statement.Game`. -/
noncomputable section
namespace RangeKeys
open Common ShortLived Classical Finset Function
variable {G : Setting} {Q α : Type} {R : Q → Type}

/-- At most `f` corrupt parties, listed among the `f` parties `E`, a vouch that names its key, and identity keys whose
programs call `H` at most `w` times. -/
structure Setting.Fit (G : Setting) (E : Fin G.f ↪ Party G) (w : ℕ) : Prop where
  size : 1 ≤ G.N ∧ G.N ≤ 128
  corrupt : ∀ j ∈ G.C, j ∈ Set.range E
  names : ∀ pk terms pk' terms', G.str pk terms = G.str pk' terms' → pk.encode = pk'.encode
  calls : G.Γ.keygen.Calls (fun _ => true) w ∧ (∀ k m, (G.Γ.sign k m).Calls (fun _ => true) w) ∧
    ∀ k m σ, (G.Γ.verify k m σ).Calls (fun _ => true) w

/-! ## What holds with certainty -/
/-- In any state, honest parties hold one deal, one plan, and for each index requests with one plan, digest and sum. A held
request has `N - 2f` honest echoes of its digest and sum. `OneMessage` takes the step from the digest to the message. -/
def Agree : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (s : State G) κ l l',
  (∀ d d', s.HoldsDeal κ l d → s.HoldsDeal κ l' d' → d = d') ∧
  (∀ π π', s.HoldsPlan κ l π → s.HoldsPlan κ l' π' → π = π') ∧
  ∀ π π' v r r', s.HoldsRequest κ l π v r → (G.N - 2 * G.f ≤ #{j | j ∉ G.C ∧ s.Echoed κ π v r j}) ∧
    (s.HoldsRequest κ l' π' v r' → π = π' ∧ r.mu = r'.mu ∧ r.sum = r'.sum)
/-- The key, or a nonce that the plan lays out. -/
def Plan.Uses (π : Plan G) (w : Option ℕ) : Prop := ∀ v ∈ w, v < π.size
/-- Each place names a kept lot of the right kind, no lot has two places, and the key and each nonce hold a lot of an
honest dealer. -/
def Layout : Prop := ∀ (G : Setting) E calls, G.Fit E calls → ∀ π : Plan G, π.Ok → π.deal.Ok → ∀ w, π.Uses w →
  (∃ i, (π.place w i).1 ∉ G.C) ∧ ∀ i, (π.place w i).1 ∈ π.deal.counted ∧ ¬ π.deal.Spare (π.place w i).1 (π.place w i).2 ∧
    (((π.place w i).2.val < G.ks) ↔ w = none) ∧ ∀ w' i', π.Uses w' → π.place w i = π.place w' i' → w = w' ∧ i = i'
/-- At the end of each run, a plan that an honest party echoed is well formed and rests on the one deal that can be held,
so by `Layout` no lot that it uses is opened as a spare. Keys stand under held plans, and requests at indexes that the plan lays out. -/
def Apart : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ 𝒜 : Adversary G, chance 𝒜 (fun e => ∀ κ l π,
  (e.s.proc κ l).plan = some π → π.Ok ∧ π.deal.Ok ∧ (∀ l' d, e.s.HoldsDeal κ l' d → d = π.deal) ∧
    ((e.s.proc κ l).t ≠ none → e.s.HoldsPlan κ l π) ∧ ∀ v, (e.s.proc κ l).req v ≠ none → v < π.size) = 1

/-! ## Forged vouches and two signatures at one point -/
/-- Runs code of the game with `H` answered by `h`, and with `G` and the coins as private oracles. -/
def apart (h : Bytes → Prog Q R Out) : (z : Point G) → Prog (Q ⊕ Point G) (Two R Point.Ans) z.Ans
  | .h x => (h x).via fun y => call (Sum.inl y)
  | z => call (Sum.inr z)
/-- The identity key of party `i` is the challenge. The output is the vouch of `i` in the card. -/
def toEuf (𝒜 : Adversary G) (i : Party G) : G.Γ.Forger (Bytes × G.Γ.Sig) := fun pk => aside Point.law do
  let h (x : Bytes) : Prog _ (Two (fun _ => Out) fun _ : Bytes => Option G.Γ.Sig) Out := call (Sum.inl x)
  let a ← sample (unif (Rho × Mat)); let k ← (each G.N fun _ => G.Γ.keygen.via hash).via (apart h)
  let r ← ((𝒜 (a, update (fun j => (k j).1) i pk)).serve (host a) .empty).via fun x =>
    match x with
    | .inr (j, m) => if j = i then call (Sum.inl (Sum.inr m)) else (below a.2 (fun j => (k j).2) (.inr (j, m))).via (apart h)
    | .inl y => (real a.2 y).via (apart h)
  pure (G.str r.1.pk r.1.terms, r.1.vouches (if e : ∃ n, r.1.who n = i then e.choose else 0))
/-- Plays the game on the challenge matrix. The output is the difference of two signatures with one `w₁`. -/
def toMsis (𝒜 : Adversary G) (a : Rho × Mat) : World.rom.Prog (Vec 5 Fq × Vec 6 Fq) := do
  let f := (← aside Point.law ((play a 𝒜).via (apart call))).f
  let w ← f.sigs.mapM fun σ => do pure (σ.z, (← recompute call f.pk f.msg σ).2.1)
  let x := epsilon fun x => ∃ y ∈ w, ∃ y' ∈ w, y.1 ≠ y'.1 ∧ y.2 = y'.2 ∧ x = y.1 - y'.1
  pure (x, -a.2.app x)

/-! ## The step to one honest signer -/
/-- The signer whose share is one honest key lot and whose nonces are honest nonce lots. An offset holds the matrix, which
steering reads, and the rest of the sum. -/
abbrev Setting.signer (G : Setting) : Signer := rounded G.share G.nonce G.B G.L G.b G.R
instance : Fact q.Prime := ⟨by norm_num [q]⟩
variable (E : Fin G.f ↪ Party G)
/-- The point 0 and the points of the parties in `E`. -/
def node : Option (Fin G.f) → Fq | none => 0 | some k => ((E k).val + 1 : ℕ)
/-- The value at party `l` of the polynomial of degree `f` through `v` at 0 and `u k` at party `E k`. -/
def through {M : Type} [AddCommGroup M] [Module Fq M] (v : M) (u : Fin G.f → M) (l : Party G) : M :=
  ∑ o, (∏ o' ∈ univ.erase o, (((l.val + 1 : ℕ) : Fq) - node E o') / (node E o - node E o')) • o.elim v u
/-- The reduction's own oracles: digests, pads by label and digest, and for each lot of an honest dealer its digest and
body, its points at `E` and its short vector. -/
inductive Own (G : Setting)
  | cm (e : Label G) (op : Op) | pad (e : Label G) (d : Dig) | sealed (e : Label G) | points (e : Label G) | vec (e : Label G)
abbrev Own.Ans : Own G → Type
  | cm .. => Dig | pad .. => Cover G | sealed _ => Dig × Cover G | points _ => Fin G.f → Dealt | vec _ => Pair
def Own.law : (z : Own G) → PMF z.Ans
  | cm .. => unif _ | pad .. => unif _ | sealed _ => unif _ | points _ => unif _ | vec e => lotLaw e.2.2
/-- The lots shown so far, each with its opening and its pad. -/
abbrev Shown (G : Setting) := Label G → Option (Op × Cover G)
abbrev ToSigner (G : Setting) := ShortLived.Move (Pad G.b) (Mat × Pad G.b)
abbrev Lower (G : Setting) := Prog (ToSigner G ⊕ Own G) (Two ShortLived.Move.Reply Own.Ans)
abbrev Sim (G : Setting) := StateT (Shown G) (Lower G)
def own (z : Own G) : Sim G z.Ans := StateT.lift (call (Sum.inr z))
def signer (m : ToSigner G) : Sim G m.Reply := StateT.lift (call (Sum.inl m))
/-- Shows the lot `e`, unless it is shown: its opening is drawn now, and its pad is set so that the body hides `c`. -/
def display (e : Label G) (c : Sim G (Cover G)) : Sim G Unit := do
  if (← get) e = none then do
    let c ← c; let o : Dig × Cover G ← own (.sealed e); let op ← StateT.lift (sample (unif Op))
    modify (update · e (some (op, o.2 - c)))
variable (A : Mat)
def reveal (e : Label G) : Sim G Unit := display e (content A e.2.2 <$> own (.vec e))
/-- Party `l`'s share of the opening of a shown lot, and of the short vector of a lot. -/
def opShare (e : Label G) (l : Party G) : Sim G Op := do
  let u : Fin G.f → Dealt ← own (.points e); pure (through E (((← get) e).elim 0 (·.1)) (fun n => (u n).1) l)
def vecShare (e : Label G) (l : Party G) : Sim G (Vec 5 Fq) := do
  let u : Fin G.f → Dealt ← own (.points e); let x : Pair ← own (.vec e); pure (through E (modq x.1) (fun n => (u n).2) l)
/-- The place of the key or nonce at which the signer stands: the first whose dealer is honest. -/
def Plan.first (π : Plan G) (w : Option ℕ) : Fin G.D := if h : ∃ i, (π.place w i).1 ∉ G.C then Fin.find _ h else 0
variable (κ : Fin G.U) (π : Plan G)
/-- The sum of the pads at the other places. Those of corrupt dealers are read by their digests. -/
def rest (w : Option ℕ) : Sim G (Cover G) := do
  let pad : Fin G.D → Cover G ← each G.D fun i => let e := π.place w i
    if i = π.first w then pure 0 else if e.1 ∈ G.C then own (.pad (κ, e) (π.deal.cm e.1 e.2))
    else do pure (((← get) (κ, e)).elim 0 (·.2))
  pure (∑ i, pad i)
/-- The content of the signer's lot: the signer gets the offset, and shows its key or its nonce's image. -/
def planted (w : Option (ℕ × Request G)) : Sim G (Cover G) := do
  let w' := w.map (·.1); let o : Dig × Cover G ← own (.sealed (κ, π.place w' (π.first w'))); let u := o.2 + (← rest κ π w')
  match w with
  | none => pure ((← signer (.key 0 (π.sum - u.1))).getD 0 - (π.sum - u.1), 0)
  | some (v, r) => pure (0, (← signer (.open v r.msg 0 (A, r.sum - u.2))).getD 0)
/-- The sum of `l`'s shares at the honest places but the first. -/
def side (w : Option ℕ) (l : Party G) : Sim G (Vec 5 Fq) := do
  let y : Fin G.D → Vec 5 Fq ← each G.D fun i =>
    if (π.place w i).1 ∈ G.C ∨ i = π.first w then pure 0 else vecShare E (κ, π.place w i) l
  pure (∑ i, y i)
/-- `G` answers from the lots shown, or else by a digest and the pad of that digest. -/
def answerG (e : Label G) (op : Op) : Sim G (Dig × Cover G) := do
  match ((← get) e).filter (·.1 = op) with
  | some y => (fun o : Dig × Cover G => (o.1, y.2)) <$> own (.sealed e)
  | none => do let d : Dig ← own (.cm e op); pure (d, ← own (.pad e d))
/-- How the reduction for session `τ` meets the needs of the steps. An opening of an honest dealer's lot passes a test only
if it is the one shown. -/
def simulated (τ : Option (Fin G.U)) : (x : Need G) → Sim G x.Ans
  | .hash x => signer (.hash x)
  | .commit e op => answerG e op
  | .test e op => do if e.2.1 ∈ G.C ∨ ((← get) e).map (·.1) = some op then some <$> answerG e op else pure none
  | .sealed e => own (.sealed e)
  | .points e => through E 0 <$> own (.points e)
  | .spare e l => do reveal A e; pure ((← opShare E e l, ← vecShare E e l), ← own (.vec e), ((← get) e).elim 0 (·.1))
  | .openings κ π w l => do
    let w' := w.map (·.1); let e := (κ, π.place w' (π.first w'))
    discard <| each G.D fun i => if (π.place w' i).1 ∈ G.C ∨ i = π.first w' then pure () else reveal A (κ, π.place w' i)
    if τ = some κ then display e (planted A κ π w) else reveal A e
    each G.D fun i => if (π.place w' i).1 ∈ G.C then pure 0 else opShare E (κ, π.place w' i) l
  | .response κ π v l c => do
    let y := (κ, π.place (some v) (π.first (some v))); let k := (κ, π.place none (π.first none))
    let top ← if τ = some κ then do
        let z ← signer (.answer v); let u : Fin G.f → Dealt ← own (.points y); let u' : Fin G.f → Dealt ← own (.points k)
        pure (through E (modq (z.getD 0)) (fun n => (u n).2 + scale c (u' n).2) l)
      else do pure ((← vecShare E y l) + scale c (← vecShare E k l))
    pure (top + (← side E κ π (some v) l) + scale c (← side E κ π none l))
/-- The adversary against the one signer, for session `τ`. It holds all identity keys. -/
def toOne (𝒜 : Adversary G) (τ : Fin G.U) : ShortLived.Adversary G.signer := fun a => aside (V := ShortLived.Move.Reply) Own.law do
  let h (x : Bytes) : Lower G Out := call (Sum.inl (ShortLived.Move.hash x : ToSigner G))
  let k ← each G.N fun _ => G.Γ.keygen.via h
  let r ← ((𝒜 (a, fun i => (k i).1)).serve (host a) .empty).serve (fun x K => match x with
    | .inl y => simulated E a.2 (some τ) y K
    | .inr y => (·, K) <$> (G.Γ.sign (k y.1).2 y.2).via h) (fun _ => none : Shown G)
  pure (r.1.1.msg, r.1.1.sigs)

/-! ## The bound -/
/-- At most `n` calls other than of the hashes, and at most `m` signatures in the output. -/
def Asks (𝒜 : Adversary G) (n m : ℕ) : Prop := Sends Move.isHash 𝒜 n ∧ ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)
/-- A bound on the calls of hashes that honest parties, the verifier and a reduction add. -/
def Setting.extra (G : Setting) (w n m : ℕ) : ℕ := (2 * G.N * G.Λ + G.N * w + 10 * m + 8) * (n + 2)
/-- The terms outside the lattice part: a forged vouch, and two signatures at one point. -/
def outer (𝒜 : Adversary G) (m : ℕ) : ℝ :=
  ∑ i ∈ G.Cᶜ, G.Γ.euf World.rom.env (toEuf 𝒜 i) + if m ≤ 1 then 0 else World.rom.msis65 (toMsis 𝒜)
/-- The value `x` of the lattice part, with what the adversary gains from its calls of the hashes: an opening found before it
is shown, two lots with one opening, pads read by digest, and collisions of 64-byte digests. -/
def Setting.lift (G : Setting) (v : Rules) (c : ℕ) (x : ℝ) : ℝ :=
  (√(x + v.collide 2 c (1 / 2 ^ 512) + v.factor 1 c (2 ^ 512) + v.hideE 1 c (1 / q ^ 17) + (G.U * G.N * G.Λ) ^ 2 / (2 * q ^ 17))
    + v.hideX 1 c (1 / q ^ 17)) ^ 2
/-- **The step to one signer.** The adversary's calls of the hashes enter through `v` alone, and the reduction passes
them on with at most two calls for a call. -/
def Reduces : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (𝒜 : Adversary G) n m (v : Rules), Asks 𝒜 n m →
  v.Bounds Move.isHash 𝒜 → let c := G.extra w n m
  chance 𝒜 Ending.Forged ≤ outer 𝒜 m + G.lift v c (∑ τ, ShortLived.chance G.signer (toOne E 𝒜 τ)) ∧
  ∀ τ, (v.under (max · 2) c).Bounds ShortLived.Move.isHash (toOne E 𝒜 τ) ∧ ∀ a, Leaves (·.2.length ≤ m) (toOne E 𝒜 τ a)
/-- ML-DSA-65's own MLWE and SelfTargetMSIS (two calls of `H`), once for each session. The reductions draw exact Gaussians, discrete and
continuous, and Lean counts their calls and not their time. -/
def lattice (𝒜 : Adversary G) (W : Widths) (eS : ℝ) : ℝ :=
  ∑ τ, (keyFactor G.signer W eS * World.rom.mlwe65 (toKey W (toOne E 𝒜 τ))
    + endFactor G.signer W eS * World.rom.stmsis65 (toSis W (toOne E 𝒜 τ)))
/-- The bound for the gains `v`. The term with `set` pays for the points at which the proof sets the commitment hash. -/
def bound (𝒜 : Adversary G) (W : Widths) (eS μ : ℝ) (w n m : ℕ) (v : Rules) : ℝ := let c := G.extra w n m
  outer 𝒜 m + G.lift v c (G.U * v.set 2 (4 * G.L + 8 * m + 4 + c) G.L (G.L * μ) + lattice E 𝒜 W eS)
/-- **Unforgeability** under the rules on oracles. `Signer.Fit` holds for the rows of the specification (`AtRows`). -/
def Unforgeable : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ W eS μ, G.signer.Fit W eS μ →
  ∀ (𝒜 : Adversary G) n m (v : Rules), Asks 𝒜 n m → v.Bounds Move.isHash 𝒜 →
  chance 𝒜 Ending.Forged ≤ bound E 𝒜 W eS μ w n m v
/-- **Classical adversaries** with at most `k` calls of the hashes. -/
def Classically : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ W eS μ, G.signer.Fit W eS μ →
  ∀ (𝒜 : Adversary G) (k n m : ℕ), Asks 𝒜 n m → (∀ i, Law.Calls Move.isHash (𝒜 i) k) → let c : ℝ := 2 * k + G.extra w n m
  chance 𝒜 Ending.Forged ≤ outer 𝒜 m + lattice E 𝒜 W eS + c ^ 2 / 2 ^ 512 + (c + (G.U * G.N * G.Λ) ^ 2) / q ^ 17
    + G.U * G.L * (c + 4 * G.L + 8 * m + 4) * μ
/-- **Quantum adversaries** with `k` quantum calls of the hashes in `d` layers and `h` classical calls. The game and
the reductions run the classical shadow, and `RangeKeys.Statement.Quantum` shows that they are quantum programs. -/
def Quantumly : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ W eS μ, G.signer.Fit W eS μ →
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × Keys G) (Move G) Move.Reply (Forgery G)) (k d h n m : ℕ),
  𝒜.Caps Move.isHash 1 k d h → Asks 𝒜.shadow n m →
  chance 𝒜.shadow Ending.Forged ≤ bound E 𝒜.shadow W eS μ w n m (.quantum k d h)
end RangeKeys
