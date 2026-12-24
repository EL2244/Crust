import Moulin.Engine.Network
import MirroredPick.Statement.Carry
/-! # Multiply by carries: the party's steps and the network game

Steps 3 to 5 and the step on the reply are those of `proofs/engine-carries.md`, section 1, at the constants of
`specs/moulin-unaided-engine.md` (section 4.4), whose modulus `Q₁` is `Q` here. `rep` and `digit` are the functions of steps 4 and 5 there. A name that ends in `C`
stands for the definition of `Moulin.Engine` without this letter, and differs from it only where its comment says so. -/
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
open MirroredPick (rep digit)
variable {G : Setup} (D : Scene G) (j : Party G)

/-- The offset `of`: `⌊Q/2T⌋` at rank 0, and zero elsewhere. -/
def Scene.offset : ℤ := if ∀ i ∈ D.t.old, j ≤ i then (Q / (2 * D.T) : ℕ) else 0
/-- Step 4. The term `pf` of pair `p` is `y p`, plus the public part `dp` at rank 0. This is `X`, its representative modulo `Q`
with coefficients in `[-of, Q - of)`. -/
def Scene.term (y : Fin 192 → O) (p : Fin 192) : O :=
  onCo (rep Q (D.offset j)) (y p + if ∀ i ∈ D.t.old, j ≤ i then D.J0 p else 0)
/-- Step 5. The digits `cy = ⌊T (X + of)/Q⌋` of pair `p`. -/
def Scene.digits (X : Fin 192 → O) (p : Fin 192) : O := if p ∈ D.pairs then onCo (digit D.T Q (D.offset j)) (X p) else 0
/-- The message of Multiply, with both tests E2. For `y = (X, ps)` the party sends the digits of `X`, the slots `ps` at the
opened cells, and the projections. -/
def Scene.productsC (y : (Fin 192 → O) × (Fin 192 → Cell → Fp)) (pr : Fin 3 → Fin 256 → ℤ) : Steps G (Got G × Scene G) := do
  guard (E2 1 pr)
  let r ← D.exchange j 3 { body := { ring := fun | .x p => D.digits j y.1 p | _ => 0, pr := pr
                                     cells := fun p c => if D.L.Shown D.t p c then y.2 p c else 0 }
                           echo := if D.t.to.isSome then some .four else none }
  guard (E2 D.T r.1.body.pr)
  pure r
/-- The slot of `Q κ`, if the carry `κ` of the pair comes to party `j`. The part of the reply that is outside the digest holds the
coefficients of `κ`, and each value modulo `P` is accepted. -/
def Scene.carried (r : Got G) (x : Fin 192 × Cell) : Fp :=
  if x.1.val % D.T = #{i ∈ D.t.old | i < j} then cell ((Q : ℤ) • poly 1 (nth fun i => ((r.held x.1 i).val : ℤ))) x.2 else 0
/-- The step on the reply. The share of an opened cell is zero, and that of a hidden cell is `ps`, less the slot of `Q κ`. -/
def Scene.keeps (ps : Fin 192 → Cell → Fp) (r : Got G) (x : Fin 192 × Cell) : Fp :=
  if D.L.Shown D.t x.1 x.2 then 0 else ps x.1 x.2 - D.carried j r x
/-- The steps from Upload to the claims. The lines from `X` to the shares are new. The uniform values `u` serve only the numbers of pairs
that the layout does not have. No message reads them, and the outputs of a program may. -/
def Scene.frontC (x : FirstDraws G) (m : Field G → O) : Steps G (Front G) := do
  let sk := x.w .sk; let uk := x.w .uk; let ph := D.phase x
  let (r1, D) ← D.exchange j 1 { body.ring := m }
  let os (_ : Fin 1) := sk * sk; let on (r : Fin 1) := x.e1 r * sk + x.e0 r * uk
  let ga : Fin 2 → Fin 1 → O ← family fun _ => family fun _ => elt 1 (draw (G := G) (.wide 13 28143753123))
  let w : Part G → O | .lk r => ga 0 r - os r | y => x.w y
  let σ : Var → Fp := Sum.elim (fun y => cell (ph y.1) y.2) 0
  let (r2, D) ← D.exchange j 2 { body.ring := fun | .line (.ko r) => cut 41 (D.plain w (.ko r) + ga 1 r - on r + padOf r1.held) | _ => 0
                                 echo := some .one, dealing := D.dealing j σ x.loose, coin := some (← toss) }
  guard D.E1
  let D := { D with c1 := r2.coin.1 }
  let u ← (Coin.unif (Fin 192 → Cell → Fp) : PartyProg G _)
  let pm : Fin 192 → O ← family fun _ => elt 1 (draw (G := G) (.wide 45 0))
  let ow (p : Fin 192) := D.dot p ph ph
  let v : Slot G → O | .ph k => ph k | .sk => sk | .uk => uk | .e0 r => x.e0 r | .e1 r => x.e1 r
                     | .rk i e => w (.rk i e) | .e2 i e => x.e (.ua i e) | .e3 g => x.e (.ub g)
  let X := D.term j fun p => D.J sk (fun r => w (.lk r)) p - ow p + pm p
  let ps (p : Fin 192) := if p ∈ D.pairs then cell (X p - pm p + ow p) else u p
  let (r3, D) ← D.productsC j (X, ps) (x.ym + D.proj v)
  let (kept, D) ← D.middle j (Sum.elim (σ ∘ .inl) (D.keeps j ps r3)) r2.given x.loose r3
  pure ⟨D, kept, w, v, os, on, ow, r3.body.pr⟩
/-- A party that runs the engine. -/
def Scene.partyC (x : FirstDraws G) : Steps G (Kept G) := do
  let F ← D.frontC j x (D.first x)
  let (mw, me) ← secrets j (.wide 3 0)
  F.back j x (D.first x) mw me toss

variable {F : Face G} (ρ : Rules G) (s : Crs G) (μ : Mode F)
/-- How the game answers a move. Only the start of a run changes, where each honest party of the computing set but `i₀`
now runs `partyC`. The mode gives the code of `i₀`. -/
def answerC : (x : Move F) → World G → Mid F (x.Reply × World G)
  | .start j t, w => let c := w.runs.length; let h := (honest t.old).head? = some j
    if t.Ok ∧ j ∈ (t.old ∪ t.new) \ G.C ∧ c < ρ.nb ∧
        (h ∧ t.to.isSome → w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R) then do
      let .inl x ← advance (decide h && μ.exact c) (drawn j) | pure (none, w)
      let a : Run G := ⟨j, (t, []), x, 0, none, 0, none, none⟩
      World.settle μ { w with runs := w.runs ++ [a] } c a (if h then μ.code c (scene ρ s t) j x
        else if j ∈ t.old then (scene ρ s t).partyC j x else newcomer j (t.to.getD 0))
    else pure (none, w)
  | x, w => answer ρ s μ x w
/-- The protocol's own steps. -/
def realC : Mode F := ⟨fun _ D => D.partyC, fun _ => false, fun _ _ _ => none, fun _ _ => False, fun _ _ => 0,
  fun w _ a v => (w.entry ρ s a).elim (pure none) fun e => Coin.call (Top.enter v e)⟩
end Moulin.Engine
