import RangeKeys.Statement.Quantum
/-! # Range keys: seeds and scores

This game adds to `RangeKeys.Statement.Game` what a dealer deals beside its lots. A lot of an honest dealer comes from a
uniform seed `σ`: a random oracle (`G_draw` of the specification) gives, at the label and `σ`, the bits that the sampler
turns into the short vector, and the opening. The adversary calls this oracle too. The seed is dealt like the other
values, and holders of the deal give their shares of it for the spare lots. Each dealer also deals uniform masks and
publishes the scores of the test of degree: the masks plus combinations of all dealt values. The adversary names the
weights, as any linear map, once for each dealing. The sums of round 6 follow from the shares of spare lots, which the
adversary gets whole. Seeds, masks and coefficients are fresh coins, where the specification expands them from the
dealer's secret and from the keys of its links. The other limits of the first game stay.

A forger in this game gives a forger in the first game, which plays seeds, masks and scores itself (`toBase`). When a spare
lot is shown, it draws uniform bits among those that the sampler turns into the lot's vector. Lean counts its calls and
not the time of this draw, so the claims below bear on a sampler whose draw back is fast, and for any other they bound
nothing of use: a sampler that hides a one-way permutation has the right law too. `RangeKeys.Statement.Sampler` names the
specification's sampler (`Sampler.dealing`), gives its draw back from small tables and restates the bound at it. `G_draw`
answers here by parsed values, so setting it on bytes also needs bytes that parse to the opening: uniform values of 23
bits below `q`, with rejected values drawn between them. -/
noncomputable section
namespace RangeKeys.Full
open Common ShortLived Classical Finset Function

/-- The repeats of the test of degree, the bits that a lot reads for its short vector, and the sampler. -/
structure Dealing (G : Setting) where
  (repeats : ℕ) (Bits : Type) [finite : Fintype Bits] [some : Nonempty Bits] (shape : Lot G → Bits → Pair)
attribute [instance] Dealing.finite Dealing.some
variable {G : Setting} {X : Dealing G}
/-- On uniform bits the sampler has the distribution of the first game. -/
def Dealing.Fit (X : Dealing G) : Prop := ∀ a, (unif X.Bits).map (X.shape a) = lotLaw a
/-- The masks of a dealer, one for each repeat of the test. -/
abbrev Mask (X : Dealing G) := Fin X.repeats → Fq
/-- The value at party `l` of the polynomial with the value `v` at 0 and the coefficients `coef` of degree 1 to `f`. -/
def poly {M : Type} [AddCommGroup M] [Module Fq M] (v : M × (Fin G.f → M)) (l : Party G) : M :=
  v.1 + ∑ k, ((l.val + 1 : ℕ) : Fq) ^ (k.val + 1) • v.2 k
/-- The three hashes, and the coins of honest dealers: a lot's seed with its coefficients, the coefficients for the opening
and the short vector, and a dealer's masks with theirs. -/
inductive Point (G : Setting) (X : Dealing G)
  | h (x : Bytes) | g (e : Label G) (op : Op) | draw (e : Label G) (σ : Op)
  | seed (e : Label G) | coef (e : Label G) | mask (κ : Fin G.U) (i : Party G)
abbrev Point.Ans : Point G X → Type
  | h _ => Out | g .. => Dig × Cover G | draw .. => X.Bits × Op
  | seed _ => Op × (Fin G.f → Op) | coef _ => Fin G.f → Dealt | mask .. => Mask X × (Fin G.f → Mask X)
def Point.law : (z : Point G X) → PMF z.Ans
  | h _ => unif _ | g .. => unif _ | draw .. => unif _ | seed _ => unif _ | coef _ => unif _ | mask .. => unif _
abbrev Code (G : Setting) (X : Dealing G) := Prog (Point G X) Point.Ans
def read (z : Point G X) : Code G X z.Ans := call z
/-- The steps of the first game read a lot's coins from its seed. -/
def route : (z : RangeKeys.Point G) → Code G X z.Ans
  | .h x => read (.h x) | .g e op => read (.g e op)
  | .coins e => do let σ ← read (.seed e); let y ← read (.draw e σ.1); pure ⟨X.shape e.2.2 y.1, y.2, ← read (.coef e)⟩
/-- Weights for the scores: a linear map of one holding, which has a seed, an opening and a vector for each lot. -/
abbrev Weights (G : Setting) (X : Dealing G) := (Lot G → Op × Dealt) →ₗ[Fq] Mask X
/-- The moves of the first game, calls of `G_draw`, the corrupt parties' points of the seeds and masks of dealer `i`, party
`l`'s shares of the seeds of spare lots, and the scores of dealer `i` at all parties. -/
inductive Move (G : Setting) (X : Dealing G)
  | base (x : RangeKeys.Move G) | draw (e : Label G) (σ : Op) | points (κ : Fin G.U) (i : Party G)
  | seeds (κ : Fin G.U) (l : Party G) | scores (κ : Fin G.U) (i : Party G) (φ : Weights G X)
abbrev Move.Reply : Move G X → Type
  | base x => x.Reply | draw .. => X.Bits × Op | points .. => Option (Party G → (Lot G → Op) × Mask X)
  | seeds .. => Option (Party G → Lot G → Op) | scores .. => Option (Party G → Mask X)
def Move.isHash : Move G X → Bool | base x => x.isHash | draw .. => true | _ => false
/-- The state of the first game, and the dealings whose scores are out. -/
abbrev State (G : Setting) := RangeKeys.State G × Set (Fin G.U × Party G)
def host (a : Rho × Mat) (sk : Party G → G.Γ.SK) : (x : Move G X) → State G → Code G X (x.Reply × State G)
  | .base x, s => (fun y => (y.1, y.2, s.2)) <$> ((RangeKeys.host a x s.1).via (below a.2 sk)).via route
  | .draw e σ, s => (·, s) <$> read (.draw e σ)
  | .points κ i, s => if s.1.dealt κ i then do
      let σ ← each G.Λ fun b => read (.seed (κ, i, b)); let m ← read (.mask κ i)
      pure (some fun j => if j ∈ G.C then (fun b => poly (σ b) j, poly m j) else 0, s)
    else pure (none, s)
  | .seeds κ l, s => match (s.1.proc κ l).deal with
    | some d => if l ∉ G.C ∧ s.1.HoldsDeal κ l d then (some ·, s) <$> each G.N fun i => each G.Λ fun b =>
        if i ∉ G.C ∧ d.Spare i b then (poly · l) <$> read (.seed (κ, i, b)) else pure 0
      else pure (none, s)
    | none => pure (none, s)
  | .scores κ i φ, s => if s.1.dealt κ i ∧ (κ, i) ∉ s.2 then do
      let σ ← each G.Λ fun b => read (.seed (κ, i, b)); let c ← each G.Λ fun b => route (.coins (κ, i, b))
      let m ← read (.mask κ i)
      pure (some fun j => poly m j + φ fun b => (poly (σ b) j, (c b).share j), s.1, insert (κ, i) s.2)
    else pure (none, s)
abbrev Adversary (G : Setting) (X : Dealing G) := (Rho × Mat) × Keys G → Prog (Move G X) Move.Reply (Forgery G)
def game (𝒜 : Adversary G X) : Code G X (Ending G) := do
  let h (x : Bytes) : Code G X Out := read (.h x)
  let a ← sample (unif (Rho × Mat)); let k ← each G.N fun _ => G.Γ.keygen.via h; let pub := fun i => (k i).1
  let y ← (𝒜 (a, pub)).serve (host a fun i => (k i).2) (.empty, ∅)
  pure ⟨a, pub, y.1, ← (passes a pub y.1).via h, y.2.1⟩
def chance (𝒜 : Adversary G X) (E : Ending G → Prop) : ℝ := (lazy Point.law (E <$> game 𝒜) (fun _ => none) True).toReal

/-! ## The forger in the first game -/
/-- The bits that give the vector `x` at lot `a`, or all bits if none does. -/
abbrev Giving (X : Dealing G) (a : Lot G) (x : Pair) := {b : X.Bits // X.shape a b = x ∨ ∀ b', X.shape a b' ≠ x}
instance Giving.nonempty (a : Lot G) (x : Pair) : Nonempty (Giving X a x) :=
  if h : ∃ b, X.shape a b = x then ⟨h.choose, .inl h.choose_spec⟩ else ⟨Classical.arbitrary _, .inr (not_exists.1 h)⟩
/-- Its own oracles: `G_draw` away from shown seeds, the points at `E` of seeds and masks, and uniform bits for a given vector. -/
inductive Own (G : Setting) (X : Dealing G)
  | draw (e : Label G) (σ : Op) | seed (e : Label G) | mask (κ : Fin G.U) (i : Party G) | bits (e : Label G) (x : Pair)
abbrev Own.Ans : Own G X → Type
  | draw .. => X.Bits × Op | seed _ => Fin G.f → Op | mask .. => Fin G.f → Mask X | bits e x => Giving X e.2.2 x
def Own.law : (z : Own G X) → PMF z.Ans | draw .. => unif _ | seed _ => unif _ | mask .. => unif _ | bits .. => unif _
/-- The seeds shown, each with the answer of `G_draw` there. -/
abbrev Shown (G : Setting) (X : Dealing G) := Label G → Option (Op × X.Bits × Op)
/-- What it notes: the corrupt parties' points of each dealing, the deals echoed, the scores given and the seeds shown. -/
structure Notes (G : Setting) (X : Dealing G) where
  (points : Fin G.U → Party G → Option (Lot G → Party G → Dealt)) (deal : Fin G.U → Party G → Option (Deal G))
  (scored : Set (Fin G.U × Party G)) (shown : Shown G X)
def Notes.see (n : Notes G X) : (x : RangeKeys.Move G) → x.Reply → Notes G X
  | .ask κ l .deal, some y => { n with points := update n.points κ (update (n.points κ) l (some y.2)) }
  | .ask κ l (.echoDeal d), some _ => { n with deal := update n.deal κ (update (n.deal κ) l (some d)) }
  | _, _ => n
abbrev Lower (G : Setting) (X : Dealing G) := Prog (RangeKeys.Move G ⊕ Own G X) (Two RangeKeys.Move.Reply Own.Ans)
def own (z : Own G X) : Lower G X z.Ans := call (Sum.inr z)
def move (x : RangeKeys.Move G) : Lower G X x.Reply := call (Sum.inl x)
variable (E : Fin G.f ↪ Party G)
/-- The share of the seed of a spare lot with the vector and opening `y`. The seed is drawn when it is first shown, and
`G_draw` then answers there by bits that give the vector. -/
def seedShare (e : Label G) (l : Party G) (y : Pair × Op) : StateT (Shown G X) (Lower G X) Op := fun shown => do
  let σ ← (shown e).elim (sample (unif Op)) fun z => pure z.1
  let b ← own (.bits e y.1)
  pure (through E σ (← own (.seed e)) l, update shown e (some (σ, b.1, y.2)))
def plays : (x : Move G X) → Notes G X → Lower G X (x.Reply × Notes G X)
  | .base x, n => (fun y => (y, n.see x y)) <$> move x
  | .draw e σ, n => (·, n) <$> ((n.shown e).filter (·.1 = σ)).elim (own (.draw e σ)) fun z => pure z.2
  | .points κ i, n => if n.points κ i ≠ none then do
      let σ ← each G.Λ fun b => own (.seed (κ, i, b)); let m ← own (.mask κ i)
      pure (some fun j => if j ∈ G.C then (fun b => through E 0 (σ b) j, through E 0 m j) else 0, n)
    else pure (none, n)
  | .seeds κ l, n => do
    match ← move (.ask κ l .spares), n.deal κ l with
    | some v, some d => (fun y => (some y.1, { n with shown := y.2 })) <$> (each G.N fun i => each G.Λ fun b =>
        if i ∉ G.C ∧ d.Spare i b then seedShare E (κ, i, b) l (v i b).2 else pure 0).run n.shown
    | _, _ => pure (none, n)
  | .scores κ i φ, n => match n.points κ i with
    | some u => if (κ, i) ∉ n.scored then do
        let σ ← each G.Λ fun b => own (.seed (κ, i, b)); let m ← own (.mask κ i)
        let t ← sample (unif (Mask X × (Fin G.f → Mask X)))
        pure (some (through E t.1 fun k => if E k ∈ G.C then m k + φ fun b => (σ b k, u b (E k)) else t.2 k),
          { n with scored := insert (κ, i) n.scored })
      else pure (none, n)
    | none => pure (none, n)
/-- It passes the moves of the first game on. A score is uniform at 0 and at the honest parties of `E`. -/
def toBase (𝒜 : Adversary G X) : RangeKeys.Adversary G := fun i => aside Own.law
  (Prod.fst <$> (𝒜 i).serve (plays E) ⟨fun _ _ => none, fun _ _ => none, ∅, fun _ => none⟩)

/-! ## The claims -/
def Asks (𝒜 : Adversary G X) (n m : ℕ) : Prop := Sends Move.isHash 𝒜 n ∧ ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)
/-- The value `x` for the first game, with the gain from finding a seed before it is shown and from two lots with one seed. -/
def lift (G : Setting) (v : Rules) (x : ℝ) : ℝ :=
  (√(x + v.hideE 1 0 (1 / q ^ 17) + (G.U * G.N * G.Λ) ^ 2 / (2 * q ^ 17)) + v.hideX 1 0 (1 / q ^ 17)) ^ 2
/-- **Seeds and scores do not help.** The forger in the first game keeps the counts and the gains. -/
def Reduces : Prop := ∀ (G : Setting) (X : Dealing G) E w, G.Fit E w → X.Fit → ∀ (𝒜 : Adversary G X) n m (v : Rules), Asks 𝒜 n m →
  v.Bounds Move.isHash 𝒜 →
  chance 𝒜 Ending.Forged ≤ lift G v (RangeKeys.chance (toBase E 𝒜) Ending.Forged) ∧ RangeKeys.Asks (toBase E 𝒜) n m ∧
    (v.under (max · 1) 0).Bounds RangeKeys.Move.isHash (toBase E 𝒜)
/-- **Unforgeability** of the full game under the rules on oracles. -/
def Unforgeable : Prop := ∀ (G : Setting) (X : Dealing G) E w, G.Fit E w → X.Fit → ∀ W eS μ, G.signer.Fit W eS μ →
  ∀ (𝒜 : Adversary G X) n m (v : Rules), Asks 𝒜 n m → v.Bounds Move.isHash 𝒜 →
  chance 𝒜 Ending.Forged ≤ lift G v (bound E (toBase E 𝒜) W eS μ w n m v)
/-- **Classical adversaries** with at most `k` calls of the three hashes. -/
def Classically : Prop := ∀ (G : Setting) (X : Dealing G) E w, G.Fit E w → X.Fit → ∀ W eS μ, G.signer.Fit W eS μ →
  ∀ (𝒜 : Adversary G X) (k n m : ℕ), Asks 𝒜 n m → (∀ i, Law.Calls Move.isHash (𝒜 i) k) → let c : ℝ := 2 * k + G.extra w n m
  chance 𝒜 Ending.Forged ≤ outer (toBase E 𝒜) m + lattice E (toBase E 𝒜) W eS + c ^ 2 / 2 ^ 512
    + 2 * (c + (G.U * G.N * G.Λ) ^ 2) / q ^ 17 + G.U * G.L * (c + 4 * G.L + 8 * m + 4) * μ
/-- **Quantum adversaries** with `k` quantum calls of the three hashes in `d` layers and `h` classical calls. `Solvers` shows
that the reductions are quantum programs. -/
def Quantumly : Prop := ∀ (G : Setting) (X : Dealing G) E w, G.Fit E w → X.Fit → ∀ W eS μ, G.signer.Fit W eS μ →
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × Keys G) (Move G X) Move.Reply (Forgery G)) (k d h n m : ℕ),
  𝒜.Caps Move.isHash 1 k d h → Asks 𝒜.shadow n m →
  chance 𝒜.shadow Ending.Forged ≤ lift G (.quantum k d h) (bound E (toBase E 𝒜.shadow) W eS μ w n m (.quantum k d h))
/-- **The bound with numbers**, under the premises of `RangeKeys.AtRows`, on ideal channels and fresh coins. `stock` sums `U`
solvers. A guess of one 32-byte secret of the specification, which this game does not have, costs `c/2^256`. -/
def AtRows : Prop := ∀ (G : Setting) (X : Dealing G) E w, G.Fit E w → X.Fit → ∀ row, G.OnRow row → G.U ≤ 2 ^ 40 → G.Λ ≤ 2 ^ 13 →
  ∀ (𝒜 : Adversary G X) (k n m : ℕ), Asks 𝒜 n m → (∀ i, Law.Calls Move.isHash (𝒜 i) k) → 2 * k + G.extra w n m ≤ 2 ^ 130 →
  chance 𝒜 Ending.Forged ≤ outer (toBase E 𝒜) m + 1.004 * stock E (toBase E 𝒜) row.widths + 1 / 2 ^ 249
/-- The cells that `toBase` reads to answer a call of a hash, and its routine. -/
def IsDraw : Own G X → Prop | .draw .. => True | _ => False
def routine (u : Shown G X) : (x : Move G X) → Prog (RangeKeys.Move G ⊕ {z : Own G X // IsDraw z})
    (Two RangeKeys.Move.Reply (Solver.On IsDraw Own.Ans)) x.Reply
  | .base x => call (Sum.inl x)
  | .draw e σ => ((u e).filter (·.1 = σ)).elim (call (Sum.inr (Subtype.mk (Own.draw e σ) trivial))) fun z => pure z.2
  | .points .. | .seeds .. | .scores .. => pure none
/-- The game answers a call of a hash by that one call. Around a quantum adversary, `toBase` is a quantum program with the same
calls and layers, which keeps one uniform random function and adds no call of a hash. -/
def Solves : Prop := ∀ (G : Setting) (X : Dealing G) (E : Fin G.f ↪ Party G), Nonempty (Forgery G) →
  (∀ a sk, Law.Pointwise Move.isHash (fun _ => true) 1 (host (X := X) a sk)) ∧
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _) (data : σ → Shown G X),
    Hop.Reduction ⟨σ, _, Solver.On IsDraw Own.Ans, ν, first, host, last⟩ Move.isHash RangeKeys.Move.isHash (toBase E) data
      (fun _ => True) routine [X.Bits × Op] 1 0 1
section Composed
variable {Q Z I' α' T : Type} {R : Q → Type} {V : Z → Type}
/-- The routine of a reduction that runs `toBase`: the calls that `routine` passes on are answered by `ans`. -/
def after (ans : T → (x : RangeKeys.Move G) → Prog (Q ⊕ Z) (Two R V) x.Reply) (t : Shown G X × T) (x : Move G X) :
    Prog (Q ⊕ {z : Own G X // IsDraw z} ⊕ Z) (Two R (Two (Solver.On IsDraw Own.Ans) V)) x.Reply :=
  (routine t.1 x).via (Hop.readsBoth ans t.2)
/-- `Solver.Solves` for the reduction `F` after `toBase`. It keeps one more random function and the table of seeds shown, and it
may make twice the calls for a move. -/
def SolvesAfter (X : Dealing G) (o' : Q → Bool) (F : RangeKeys.Adversary G → I' → Prog Q R α') (fits : T → Prop)
    (ans : T → (x : RangeKeys.Move G) → Prog (Q ⊕ Z) (Two R V) x.Reply) (k n c : ℕ) : Prop :=
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _) (data : σ → Shown G X × T),
    Hop.Reduction ⟨σ, _, _, ν, first, host, last⟩ Move.isHash o' (fun 𝒜 : Adversary G X => F (toBase E 𝒜)) data
      (fun t => fits t.2) (after ans) ((X.Bits × Op) :: Solver.kinds G) k (2 * n) c
end Composed
open Solver in
/-- **Each reduction in the bound of the full game is a quantum program** around a quantum adversary of the full game, with the
calls for a call and for a slot of `Solver.Solvers`. The cuts change nothing. -/
def Solvers : Prop := ∀ (G : Setting) (X : Dealing G) E w, G.Fit E w → ∀ (W : Widths) (m : ℕ),
  (∀ (𝒜 : Adversary G X) n, Asks 𝒜 n m → Solver.cut m (toBase E 𝒜) = toBase E 𝒜 ∧
    ∀ τ, ShortLived.cut m (toOne E (toBase E 𝒜) τ) = toOne E (toBase E 𝒜) τ) ∧
  (Nonempty G.Γ.Sig → ∀ i : Party G,
    SolvesAfter E X Sum.isLeft (toEuf · i) (fun _ => True) (passing fun x => call (Sum.inl (Sum.inl x))) 1 (perMove G w) 1) ∧
  SolvesAfter E X (fun _ : Bytes => true) (fun 𝒜 => toMsis (Solver.cut m 𝒜)) (fun _ => True) (passing fun x => call (Sum.inl x))
    1 (perMove G w + 7 * m) 1 ∧
  ∀ τ, SolvesAfter E X (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut m (toOne E 𝒜 τ)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G w + 2 * (G.L + 7 * m + 2)) 3 ∧
    SolvesAfter E X (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut m (toOne E 𝒜 τ)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G w + 2 * (G.L + 3 * m + 2)) 3
/-- **The bound with numbers, against quantum adversaries**, under the premises of `Solver.AtRows` and with its limits: a loss
of `U` in `stock`, ideal channels and fresh coins. At `d = 2^64` the small terms are again about `2^-215` for `c = 2^96` and
`2^-119` for `c = 2^128`, and the search among challenges makes the bound void once `U d k` nears `2^225`. -/
def AtRowsQuantum : Prop := ∀ (G : Setting) (X : Dealing G) E w, G.Fit E w → X.Fit → ∀ row, G.OnRow row → G.U ≤ 2 ^ 40 →
  G.Λ ≤ 2 ^ 13 → ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × Keys G) (Move G X) Move.Reply (Forgery G)) (k d h n m c : ℕ),
  𝒜.Caps Move.isHash 1 k d h → Asks 𝒜.shadow n m → k + h + G.extra w n m ≤ c → d ≤ k → c ≤ 2 ^ 256 →
  chance 𝒜.shadow Ending.Forged ≤ 1.001 * outer (toBase E 𝒜.shadow) m + 1.007 * stock E (toBase E 𝒜.shadow) row.widths +
    (c ^ 3 / 2 ^ 503 + (d + 1) * c / 2 ^ 377 + 1 / 2 ^ 269)
/-- Some sampler of each row has the law of the first game and reads a fixed number of uniform bits. The specification's own
is `RangeKeys.Sampler.dealing`, with `Sampler.Fits`. -/
def Samplers : Prop := ∀ (G : Setting) row, G.OnRow row → ∀ n, ∃ X : Dealing G, X.repeats = n ∧ X.Fit
/-- Control: a mask serves once. Two scores under one mask give any chosen combination of a party's holding. -/
def MaskOnce : Prop := ∀ (G : Setting) (X : Dealing G), 0 < X.repeats → ∀ (ψ : (Lot G → Op × Dealt) →ₗ[Fq] Fq),
  ∃ (φ φ' : Weights G X) (k : Fin X.repeats), ∀ (m : Mask X) v, (m + φ v) k - (m + φ' v) k = ψ v
end RangeKeys.Full
