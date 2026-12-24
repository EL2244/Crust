import RangeKeys.Statement.Full
import RangeKeys.Statement.Root
/-! # The game with seeds and scores under a root key

The game of `RangeKeys.Statement.Full` is a scheme of short-lived keys in the sense of `NilasRoot.Statement`, as the first
game is in `RangeKeys.Statement.Root`. The hash `H` is shared with the root, and the commitment oracle and `G_draw` are the
scheme's own. Seeds, coefficients and masks are no oracle here: the challenger keeps them in its state. Cards, fields, the
approver's test and the verifier are those of `RangeKeys.Statement.Root`, and so are its limits: the root certifies the one
list of this game, and dates are left out. `Solvers` shows the reductions under a root to be quantum programs, when the
root's own oracles are uniform random functions, which the reductions keep as private ones. The claim fixes each
reduction's run and counts, and leaves the form of its routine open. The first game under a root has no such claim. -/
noncomputable section
namespace RangeKeys.FullRoot
open Common NilasRoot RangeKeys.Root Classical Finset Function
variable (G : Setting) (X : Full.Dealing G) {α : Type}

/-! ## Oracles and coins -/
/-- The scheme's own oracles: the commitment hash and `G_draw`, each at a label and an opening or a seed. -/
abbrev OwnAns : (Label G × Op) ⊕ (Label G × Op) → Type := Two (fun _ => Dig × Cover G) (fun _ => X.Bits × Op)
instance ownFin : ∀ z, Fintype (OwnAns G X z) | .inl _ => inferInstanceAs (Fintype (Dig × Cover G)) | .inr _ => inferInstanceAs (Fintype (X.Bits × Op))
instance ownNe : ∀ z, Nonempty (OwnAns G X z) | .inl _ => inferInstanceAs (Nonempty (Dig × Cover G)) | .inr _ => inferInstanceAs (Nonempty (X.Bits × Op))
abbrev owned : Oracles := ⟨(Label G × Op) ⊕ (Label G × Op), OwnAns G X, fun _ => unif _⟩
abbrev Open : Oracles := sharedH.sum (owned G X)
/-- The coins of honest dealers: seeds with their coefficients, the other coefficients, and masks. -/
inductive Coin | seed (e : Label G) | coef (e : Label G) | mask (κ : Fin G.U) (i : Party G)
variable {G X}
abbrev Coin.Ans (X : Full.Dealing G) : Coin G → Type
  | .seed _ => Op × (Fin G.f → Op) | .coef _ => Fin G.f → Dealt | .mask .. => Full.Mask X × (Fin G.f → Full.Mask X)
def Coin.law : (c : Coin G) → PMF (c.Ans X) | .seed _ => unif _ | .coef _ => unif _ | .mask .. => unif _
abbrev Drawn (G : Setting) (X : Full.Dealing G) := Tab (Coin.Ans (G := G) X)
/-- A point of the game, as a call of an oracle or a read of coins. -/
def place : (z : Full.Point G X) → Prog ((Open G X).Z ⊕ Coin G) (Two (Open G X).V (Coin.Ans X)) z.Ans
  | .h x => call (Sum.inl (Sum.inl x)) | .g e op => call (Sum.inl (Sum.inr (Sum.inl (e, op))))
  | .draw e σ => call (Sum.inl (Sum.inr (Sum.inr (e, σ))))
  | .seed e => call (Sum.inr (Coin.seed e)) | .coef e => call (Sum.inr (Coin.coef e)) | .mask κ i => call (Sum.inr (Coin.mask κ i))
/-- Code of the game, with the coins kept in a table. -/
def kept (p : Full.Code G X α) (T : Drawn G X) : (Open G X).Code (α × Drawn G X) :=
  (p.via place).serve (keeps Coin.law) T
def onH (p : P α) : (Open G X).Code α := p.via fun x => call (Sum.inl x)

/-! ## The game as a leaf -/
variable (G X)
/-- The seed and matrix, the identity keys, the state of the game and the coins. -/
abbrev Held := ((Rho × Mat) × (Party G → G.Γ.PK × G.Γ.SK)) × Full.State G × Drawn G X
/-- Signatures are unapproved as in `RangeKeys.Root.leaf`. -/
abbrev leaf : Leaf (Open G X) where
  I := (Rho × Mat) × Keys G
  Q := {x : Full.Move G X // ¬ x.isHash}
  σ := Held G X
  R x := x.1.Reply
  first := do
    let a ← sample (unif (Rho × Mat)); let k ← onH (each G.N fun _ => G.Γ.keygen)
    pure ((a, fun i => (k i).1), (a, k), (.empty, ∅), fun _ => none)
  host x g := (fun r => (r.1.1, g.1, r.1.2, r.2)) <$> kept (Full.host g.1.1 (fun i => (g.1.2 i).2) x.1 g.2.1) g.2.2
  Cert := Card G
  Fields := Root.Fields
  Signed := Root.Signed
  check c := onH (testCard c)
  passes f s g := onH (testSigned g.1.1 f s)
  unapproved c f s g := (∀ i, c.who i ∉ G.C → c.list (c.who i) = (g.1.2 (c.who i)).1) ∧ Faulty c f s (g.1, g.2.1.1, fun _ => none)
variable {G X}
/-- The same adversary, in the vocabulary of the game with seeds. -/
def asFull (B : (leaf G X).Adversary (Card G × Root.Signed)) : Full.Adversary G X := fun i =>
  (fun (c, s) => ⟨Fields.key ⟨c.rho, c.t1, c.terms⟩ i.1 s, c.terms, c.who, c.vouches, s.msg, s.sigs⟩) <$> (B i).via fun
    | .inl (.inl x) => call (R := Full.Move.Reply) (.base (.hash x))
    | .inl (.inr (.inl z)) => call (R := Full.Move.Reply) (.base (.commit z.1 z.2))
    | .inl (.inr (.inr z)) => call (R := Full.Move.Reply) (.draw z.1 z.2)
    | .inr x => call (R := Full.Move.Reply) x.1
variable (G X)
/-- The game with seeds under any root that shares `H` with it. -/
abbrev under (h : Dig) (Z₀ : Oracles) (root : Root (sharedH.sum Z₀)) (holds : root.I × (leaf G X).I → root.Q → Card G → Prop) :
    Join := .plain sharedH Z₀ (owned G X) root (leaf G X) holds rangeContext (Root.Fields.bytes h)
variable {G X} in
/-- The chance that a verifier is misled, as in `RangeKeys.Root.misled`. -/
def misled {h Z₀ root holds} (A : (under G X h Z₀ root holds).game.Adversary (Output (under G X h Z₀ root holds) × Card G)) : ℝ :=
  (under G X h Z₀ root holds).game.adv (fun o => accepted (fun o' s => ¬ Certified o' s ∨
    ∃ u ∈ s.1.passes, u.cert = o.2 ∧ u.For o' ∧ Faulty o.2 u.fields o'.signed (s.2.2.1, s.2.2.2.1.1, fun _ => none)) o.1) A
/-- A bound on the calls of the oracles in one step of the game with seeds. -/
def stepCalls (w : ℕ) : ℕ := 8 * G.N * G.Λ + G.N * w + 8

/-! ## The claims -/
/-- A forgery against the leaf is a forged signature or card in the game with seeds, whose steps make a bounded number of calls. -/
def FullLeaf : Prop := ∀ (G : Setting) (X : Full.Dealing G), (Encoded G → ∀ B, (leaf G X).forge B ≤ Full.chance (asFull B) Ending.Broken) ∧
  ∀ E w, G.Fit E w → (leaf G X).Works true (fun _ => true) (stepCalls G w)
/-- **The game with seeds under a root.** The claim of `RangeKeys.Root.UnderRoot`, with the bound of `Full.Unforgeable`. -/
def UnderRoot : Prop := ∀ (G : Setting) (X : Full.Dealing G) E w h Z₀ root holds, G.Fit E w → X.Fit → Encoded G →
  (∀ pk m s, NoDraw (G.Γ.verify pk m s)) → let Y := under G X h Z₀ root holds
  Y.Ok ∧ (∀ all own w₀, root.toChallenger.Works all (own || ·.isLeft) w₀ → Y.Costs all w₀ (stepCalls G w) (G.D * w) own) ∧
  ∀ A : Y.game.Adversary (Output Y × Card G), let B := asFull ((toLeaf Y Prod.fst fun o _ => o.2).run A)
    (OwnList holds → misled A ≤ Y.broken A) ∧ Y.broken A ≤ Y.rootTerm A + Full.chance B Ending.Broken ∧
    ∀ n m w₀, root.toChallenger.Works true Sum.isLeft w₀ →
      (∀ i, (A i).Calls Sum.isRight n ∧ Leaves (·.1.signed.sigs.length ≤ m) (A i)) → Full.Asks B n m ∧
      (∀ k, (∀ i, (A i).Calls Sum.isLeft k) → ∀ i, Law.Calls Full.Move.isHash (B i) (k + (w₀ + G.D * w) * (n + 1))) ∧
      ∀ v : Rules, v.Bounds Sum.isLeft A → let v' := v.under (max · 1) ((w₀ + G.D * w) * (n + 2))
        v'.Bounds Full.Move.isHash B ∧ ∀ W eS μ, G.signer.Fit W eS μ →
          Y.broken A ≤ Y.rootTerm A + Full.lift G v' (bound E (Full.toBase E B) W eS μ w n m v')

/-! ## Quantum programs -/
section Composed
variable {G X} {Q I' α' T : Type} {R : Q → Type}
/-- `Solver.Solves` for the reduction `F` of the game of range keys, run under a root: after `toLeaf` of `NilasRoot`, the
translation `asFull` and `Full.toBase`. It keeps the root's own oracles, the random function of `toBase` and the private
oracles of `F`, and its data hold those of `F`, which meet `fits`. -/
def SolvesUnder (E : Fin G.f ↪ Party G) (h : Dig) (Z₀ : Oracles) (root : Root (sharedH.sum Z₀))
    (holds : root.I × (leaf G X).I → root.Q → Card G → Prop) (o' : Q → Bool) (F : RangeKeys.Adversary G → I' → Prog Q R α')
    (fits : T → Prop) (kinds₀ : List Type) (k n c : ℕ) : Prop :=
  let Y := under G X h Z₀ root holds
  ∃ (L : Layer Y.game.I (Two Y.all.V Y.game.R) (Output Y × Card G) I' R α') (T' : Type) (data : L.σ → T') (proj : T' → T) (ans : _),
    Hop.Reduction L Sum.isLeft o' (fun A => F (Full.toBase E (asFull ((toLeaf Y Prod.fst fun o _ => o.2).run A)))) data
      (fun t => fits (proj t)) ans (kinds₀ ++ (X.Bits × Op) :: Solver.kinds G) k n c
end Composed
/-- **Each reduction in the bound under a root is a quantum program** around a quantum adversary of the composition, if the
root's own oracles are uniform on the types `kinds₀` and a step of the root makes at most `w₀` calls of oracles. A call costs the
calls of `Solver.Solvers`, and a move `w₀ + D w` calls for the root and the approvers, each times `k`, plus eight times the
calls of the reduction for a move. -/
def Solvers : Prop := ∀ (G : Setting) (X : Full.Dealing G) E w (h : Dig) (Z₀ : Oracles) (root : Root (sharedH.sum Z₀)) holds
  (kinds₀ : List Type) (w₀ : ℕ) (W : ShortLived.Widths) (m : ℕ), G.Fit E w → Hop.Uniform Z₀.ν kinds₀ →
  root.toChallenger.Works false (fun _ => true) w₀ →
  (Nonempty G.Γ.Sig → ∀ i : Party G, SolvesUnder (X := X) E h Z₀ root holds Sum.isLeft (toEuf · i) (fun _ : Unit => True) kinds₀
    1 ((w₀ + G.D * w) * 1 + 8 * Solver.perMove G w) 1) ∧
  SolvesUnder (X := X) E h Z₀ root holds (fun _ : Bytes => true) (fun 𝒜 => toMsis (Solver.cut m 𝒜)) (fun _ : Unit => True) kinds₀
    1 ((w₀ + G.D * w) * 1 + 8 * (Solver.perMove G w + 7 * m)) 1 ∧
  ∀ τ, SolvesUnder (X := X) E h Z₀ root holds (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => ShortLived.toKey W (ShortLived.cut m (toOne E 𝒜 τ)) i.1 i.2)
      (fun t : Solver.Tables G => {x | t.2 x ≠ none}.encard ≤ G.L) kinds₀ 2
      ((w₀ + G.D * w) * 2 + 8 * (Solver.perMove G w + 2 * (G.L + 7 * m + 2))) 3 ∧
    SolvesUnder (X := X) E h Z₀ root holds (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => ShortLived.toSis W (ShortLived.cut m (toOne E 𝒜 τ)) i.1 i.2)
      (fun t : Solver.Tables G => {x | t.2 x ≠ none}.encard ≤ G.L) kinds₀ 2
      ((w₀ + G.D * w) * 2 + 8 * (Solver.perMove G w + 2 * (G.L + 3 * m + 2))) 3
end RangeKeys.FullRoot
