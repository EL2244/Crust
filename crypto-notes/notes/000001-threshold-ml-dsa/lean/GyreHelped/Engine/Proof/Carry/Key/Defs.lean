import GyreHelped.Engine.Proof.Carry.KeyTheta
import GyreHelped.Engine.Statement.Hides
import GyreHelped.Engine.Statement.KeyMoves
/-! # The key generation's part of the link: what it reads of a cell

For a cell `π` and its planted run `r`, each honest helper's key generation is read as one plan on all five takes (`cellPlan`), with
what was named and delivered to it in the cell and the counts that key generation deals (`keyCount`). The bijection moves the
values of that plan: the forms of the keys and of one blind, the tapes and covers of batch 1 and of batch 2, and the masks of
setting B. A move of the two takes of a batch that the streams can carry is a `TapeMove`. Batch 2 hides on split views too
(`HidesProducts`): its one round keeps products, so each mask takes the lane of its show's change and each cover the rest, and
the check's half of Hides does the rest. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-! ## Moves of the two takes of a batch -/

/-- The places of a take that the dealings for `n` values fill. -/
def filled (g : Geometry) (n : ℕ) : ℕ := (g.M - g.h) * Deal.dealings g n
/-- The tapes and covers `y` are `x` moved as the streams of two takes with the counts `c₀` and `c₁` can move them: each tape by
polynomials of degree at most `D₀` that are zero on `C'`, each cover by a vector that is zero at the corrupt helpers and has zero
lanes, and nothing past the places that the takes fill. -/
structure TapeMove (g : Geometry) (Ch C' : Finset (Fin g.M)) (c₀ c₁ : Deal.Count) (x y : Hide.Tapes g.M) : Prop where
  tape₀ : ∀ u, ∃ P, Hide.LowMove g C' P ∧ ∀ j, y.1 j u = x.1 j u + P.eval (helperPt j)
  tape₁ : ∀ u, ∃ P, Hide.LowMove g C' P ∧ ∀ j, y.2.1 j u = x.2.1 j u + P.eval (helperPt j)
  cover : ∀ k u, Hide.CoverMove g Ch fun j => y.2.2 j k u - x.2.2 j k u
  past₀ : ∀ j u, filled g c₀.random ≤ u → y.1 j u = x.1 j u
  past₁ : ∀ j u, filled g c₁.random ≤ u → y.2.1 j u = x.2.1 j u
  coverPast₀ : ∀ j u, filled g c₀.cover ≤ u → y.2.2 j 0 u = x.2.2 j 0 u
  coverPast₁ : ∀ j u, filled g c₁.cover ≤ u → y.2.2 j 1 u = x.2.2 j 1 u
  coverRest : ∀ j k u, 2 ≤ k → y.2.2 j k u = x.2.2 j k u

/-! ## The counts of key generation -/

/-- The counts of a check on `n` pairs. -/
def checkCount (n : ℕ) : Deal.Count := ⟨(checkCounts 1 n).1, (checkCounts 1 n).2⟩
/-- The counts of key generation's dealing number `k`: the forms (none extracted), batch 1 and its check, batch 2 and its check. -/
def keyCount (N d : ℕ) : ℕ → Deal.Count
  | 1 => ⟨Key.tapeLen, Key.showLen⟩
  | 2 => checkCount Key.showLen
  | 3 => ⟨N * 256 * d, N * 256 * d⟩
  | 4 => checkCount (N * 256 * d * d)
  | _ => ⟨0, 0⟩

/-! ## Batch 2 -/

section Products
variable (sl : Key.Slots L)
/-- `Z_{C'}` at helper `j`. -/
def zAt (p : Setup) (j : Fin p.M) : Fq := zeroOn (p := p) p.C' (helperPt j)
/-- Batch 2 at helper `j`, on its points `K` of the keys and `B` of the values `Σ̂`. -/
def batchTwo (j : Fin p.M) (K : Fin p.N → Fin L.ℓ → Fin sl.d → Fq) (B : Fin 256 → Fin sl.d → Fq) (τ τ' : ℕ → Fq) :
    Plan 1 Fq (Fin p.N → Fin 256 → Fin sl.d → Fq) :=
  batch (Key.geo p.M p.h) (pubAt j) (p.N * 256 * sl.d) (p.N * 256 * sl.d) τ τ' (Key.products (pubAt j) sl p.N K B τ)
/-- The change of the product number `u` at a helper whose points `K` and `B` move by `z` times `ΔK` and `ΔB`. -/
def prodChange (z : Fq) (K ΔK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq) (B ΔB : Fin 256 → Fin sl.d → Fq) (u : ℕ) : Fq :=
  ((Key.prodShows sl p.N (K + z • ΔK) (B + z • ΔB)).getD u ⟨[], 0⟩).value - ((Key.prodShows sl p.N K B).getD u ⟨[], 0⟩).value
/-- The lane of the change of the product number `u`, over all helpers, with no change at the corrupt ones. -/
def prodGap (K : Fin p.M → Fin p.N → Fin L.ℓ → Fin sl.d → Fq) (ΔK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq)
    (B : Fin p.M → Fin 256 → Fin sl.d → Fq) (ΔB : Fin 256 → Fin sl.d → Fq) (u : ℕ) : Fq :=
  throughLanes 1 univ (fun j => if j ∈ p.Ch then 0 else prodChange sl (zAt p j) (K j) ΔK (B j) ΔB u) 0
end Products

/-- **Batch 2 hides, on split views too.** Let the helpers' points `K` of the keys and `B` of `Σ̂` move by `Z_{C'}` times `ΔK` and
`ΔB`. Take honest views `U` of batch 2 in which each echo binds the views before it, coins agree at one prefix, and each coin
follows an echo after the batch's second take. Then a one-to-one map of the tapes and covers of its two takes, which the streams
can carry, moves each mask by `Z_{C'}` times the lane of its product's change and keeps all that each honest helper sends at each
prefix of its view. -/
def HidesProducts : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (U : Fin p.M → List (Input 1))
    (K : Fin p.M → Fin p.N → Fin L.ℓ → Fin sl.d → Fq) (ΔK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq)
    (B : Fin p.M → Fin 256 → Fin sl.d → Fq) (ΔB : Fin 256 → Fin sl.d → Fq),
  p.Ok → Hide.EchoBound p.Ch U → Hide.CoinBound p.Ch U →
  (∀ j ∉ p.Ch, ∀ W c, W ++ [.coin c] <+: U j → ∃ W₀, W₀ ++ [.echoed] <+: W ∧ 2 ≤ takesIn W₀) →
  ∃ Ψ : Hide.Tapes p.M ≃ Hide.Tapes p.M,
    (∀ x, (Ψ x).1 = x.1 + fun j u => zAt p j * prodGap sl K ΔK B ΔB u) ∧
    (∀ x, TapeMove (Key.geo p.M p.h) p.Ch p.C' (keyCount p.N sl.d 3) (keyCount p.N sl.d 4) x (Ψ x)) ∧
    ∀ x, ∀ j ∉ p.Ch, ∀ W, W <+: U j →
      Hide.sends (batchTwo sl j (K j) (B j) (x.1 j) (x.2.1 j)) (x.2.2 j) W =
        Hide.sends (batchTwo sl j (K j + zAt p j • ΔK) (B j + zAt p j • ΔB) ((Ψ x).1 j) ((Ψ x).2.1 j)) ((Ψ x).2.2 j) W

/-! ## A helper's key generation in the cell -/

section Cell
variable (expandA : Rho → Mat) (sl : Key.Slots L)
/-- A view with all five takes of key generation. -/
def fiveTakes : List (Input 1) := List.replicate 5 .taken
/-- Helper `b`'s process in run `r`'s key generation as the cell holds it (a new one if it has none), with the counts that key
generation deals. -/
def cellProc (π : State p L) (r : Run p) (b : Fin p.M) : Proc p 1 :=
  { (π.keyProc (.inl b) r).getD (Proc.start (.inl b) r 0 (fun _ => 0, 0)) with counts := (List.range 5).map (keyCount p.N sl.d) }
/-- Its points of the dealings of keys and blinds on the table `ω`. -/
def cellForms (ω : Table p L) (π : State p L) (r : Run p) (b : Fin p.M) : Key.Forms Fq p.N p.M L.ℓ sl.d :=
  (cellProc sl π r b).forms sl ω fiveTakes
/-- Its random sharings of take `k`. -/
def cellTape (ω : Table p L) (π : State p L) (r : Run p) (b : Fin p.M) (k : ℕ) : ℕ → Fq :=
  ((cellProc sl π r b).held ω (.inr ()) fiveTakes k).1
/-- Its covers of take `k`. -/
def cellCover (ω : Table p L) (π : State p L) (r : Run p) (b : Fin p.M) (k : ℕ) : ℕ → Fq :=
  ((cellProc sl π r b).held ω (.inr ()) fiveTakes k).2
/-- Its plan on all five takes. -/
def cellPlan (ω : Table p L) (π : State p L) (r : Run p) (b : Fin p.M) : Plan 1 Fq (KeyOut p L sl) :=
  .deal 0 0 <| Key.plan sl p.N p.M p.h p.levels expandA (pubAt b) (cellForms sl ω π r b) (cellTape sl ω π r b 1)
    (cellTape sl ω π r b 2) (cellTape sl ω π r b 3) (cellTape sl ω π r b 4)
/-- The tapes and covers of the takes `k` and `k + 1` at the honest helpers, up to the places that the takes fill. -/
def cellPair (ω : Table p L) (π : State p L) (r : Run p) (k : ℕ) : Hide.Tapes p.M :=
  let g := Key.geo p.M p.h
  let c := keyCount p.N sl.d
  (fun b u => if b ∉ p.Ch ∧ u < filled g (c k).random then cellTape sl ω π r b k u else 0,
    fun b u => if b ∉ p.Ch ∧ u < filled g (c (k + 1)).random then cellTape sl ω π r b (k + 1) u else 0,
    fun b i u => if b ∉ p.Ch ∧ i < 2 ∧ u < filled g (c (k + i)).cover then cellCover sl ω π r b (k + i) u else 0)
/-- The gap that the planting adds, times `Z_{C'}`, to a helper's sealed list number `i` of run `r`: for the first, the given `ρ` less
the own value at 0; for the second, the given `t` less the own `A s₁ + s₂`. -/
def plantGap (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) (s : State p L) (r : Run p) (i : ℕ) : List Fq :=
  let own (f : Key.Out1 Fq → Fq) : Fq := through (p.J (p.h + 1)) 0 fun b => ((batch1Out ω s b r).map f).getD 0
  if i = 0 then List.ofFn fun i : Fin 32 => ((pk.1.1 i : ℕ) : Fq) - own (·.rho i)
  else List.ofFn fun i => pk.2 i - (pk.1.2.app (fun i => own (·.s1 i)) + fun i => own (·.s2 i)) i
/-- **What the honest parties of run `r`'s key generation send is the same on `ω₁` and, with the planting of the key `pk`, on
`ω₂`**, read on the cell's plans: at each prefix of a helper's view, the same values but at a sealed list, where they differ by the
planting's gap; the same dealings, whatever the adversary names; and the same last messages to the holders. -/
structure CellSends (pk : (Rho × Mat) × Vec 6 Fq) (π : State p L) (r : Run p) (ω₁ ω₂ : Table p L) : Prop where
  sends : ∀ b y W, b ∉ p.Ch → π.keyProc (.inl b) r = some y → W <+: y.view →
    (¬ ∃ v k, (cellPlan expandA sl ω₁ π r b).run W = .sealed v k) →
    Hide.sends (cellPlan expandA sl ω₁ π r b) (cellCover sl ω₁ π r b) W =
      Hide.sends (cellPlan expandA sl ω₂ π r b) (cellCover sl ω₂ π r b) W
  sealed : ∀ b y W v k v' k', b ∉ p.Ch → π.keyProc (.inl b) r = some y → W <+: y.view →
    (cellPlan expandA sl ω₁ π r b).run W = .sealed v k → (cellPlan expandA sl ω₂ π r b).run W = .sealed v' k' →
    v.map (·.1) = (v'.map (·.1)).zipWith (fun a g => a + zAt p b * g)
      (plantGap pk ω₂ π r (W.filter fun i => i matches .sealed _).length)
  forms : ∀ x : Proc p 1, x.run = r → ¬ x.party.Bad → formsSent sl ω₁ x = formsSent sl ω₂ x
  deals : ∀ (x : Proc p 1) j k, x.run = r → x.party = .inl j → j ∉ p.Ch → 1 ≤ k → k < 5 →
    Deal.sent (Key.geo p.M p.h) (keyCount p.N sl.d k) (x.streams ω₁ (.inr ()) k) j =
      Deal.sent (Key.geo p.M p.h) (keyCount p.N sl.d k) (x.streams ω₂ (.inr ()) k) j
  toHolders : ∀ b y W o o', p.settingA = false → b ∉ p.Ch → π.keyProc (.inl b) r = some y → W <+: y.view →
    (cellPlan expandA sl ω₁ π r b).run W = .echo (.pass o) → (cellPlan expandA sl ω₂ π r b).run W = .echo (.pass o') →
    ∀ x : Proc p 1, x.run = r → x.party = .inl b → x.toHolders sl ω₁ o = x.toHolders sl ω₂ o'
/-- Helper `b`'s batch 1 on the cell's takes 1 and 2. -/
def cellBatch1 (ω : Table p L) (π : State p L) (r : Run p) (b : Fin p.M) : Plan 1 Fq (Option (Key.Out1 Fq)) :=
  batch (Key.geo p.M p.h) (pubAt b) Key.tapeLen Key.showLen (cellTape sl ω π r b 1) (cellTape sl ω π r b 2)
    (Key.circuit (pubAt b) (cellTape sl ω π r b 1))
/-- Batch 1 with no values. -/
def batch1Skel (p : Setup) : Plan 1 PUnit (Option (Key.Out1 PUnit)) :=
  batch (Key.geo p.M p.h) 0 Key.tapeLen Key.showLen 0 0 (Key.circuit 0 0)
/-- **The common part of the honest helpers' views** of run `r`'s key generation in the cell. Batch 1 passes, live, on `U₁` and its
last echo; every honest helper's view goes on from there with the coin's list `pc` and the coin `δ` of the test of form; and every
honest helper that has accepted both sealed lists has accepted the test's list `pf` and the sealed lists `pr` and `pt`. -/
structure CellShape (π : State p L) (r : Run p) (U₁ : List (Input 1)) (pc : List Fq[X]) (δ : Ext Fq) (pf pr pt : List Fq[X]) :
    Prop where
  pass : ∃ o, (batch1Skel p).run (U₁ ++ [.echoed]) = .pass (some o)
  views : ∀ b, b ∉ p.Ch → ∃ y R, π.keyProc (.inl b) r = some y ∧
    y.view = .dealt :: .taken :: (U₁ ++ .echoed :: .listed pc :: .coin δ :: R)
  two : ∀ b y pf' pr' pt' R, b ∉ p.Ch → π.keyProc (.inl b) r = some y →
    y.view = .dealt :: .taken :: (U₁ ++ .echoed :: .listed pc :: .coin δ :: .echoed :: .listed pf' :: .sealed pr' ::
      .sealed pt' :: R) → pf' = pf ∧ pr' = pr ∧ pt' = pt
end Cell
end GyreHelped.Engine
