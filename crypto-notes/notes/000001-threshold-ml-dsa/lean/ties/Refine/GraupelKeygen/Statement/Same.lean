import Refine.GraupelKeygen.Statement.Late
import Refine.GraupelKeygen.Statement.Met
import Refine.GraupelKeygen.Statement.Table
import Graupel.Keygen.Program.Statement.Gives
/-! # The crate's program is the program of Graupel.Keygen.Program

The two texts give the same pairs, opened squares, forms of each round, tests and rows, and they number the rows alike. The
layout for which Fits is proved is that of the crate's scenes, and the rounds of the reading Program.run follow those of the layout on
replies of the right length. The weights of the final check, the dealt cells and the flag for announced sums are not compared. So Lemma 1 of
proofs/graupel-keygen.md speaks of the program that the crate follows. The layout cuts a
reply that is too long, and the crate refuses it earlier. No claim joins the crate's run to the engine's game. -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical _root_.Moulin Refine.MoulinUnaided
open _root_.MoulinUnaided (el)
open Graupel.Keygen.Program (Out)

/-- A row from the outputs x at the places y. -/
def rowOf {n : ℕ} (x : Out → Fp) (y : Graupel.Keygen.Program.RowOut n → Out) : _root_.MoulinUnaided.Held (Fin n) :=
  (coords.symm fun l => x (y (.inl l)), fun k => el (x (y (.inr (.inl k)))), fun k => coords.symm fun l => x (y (.inr (.inr (k, l)))))
def Same : Prop := Layout.pairs = Graupel.Keygen.Layout.pairs ∧ Layout.shown = Graupel.Keygen.Layout.shown ∧
  Met.formOf = Graupel.Keygen.Program.form ∧ ∀ V,
  (∀ n, Program.forms V (Program.rounds n) = Graupel.Keygen.Program.forms V (Graupel.Keygen.Program.rounds n)) ∧
  (Program.Squares V ↔ Graupel.Keygen.Program.Squares V) ∧ (∀ n, Program.test V n = .ok () ↔ Graupel.Keygen.Program.Passes V n) ∧
  ∀ (σ : ℕ → Fp) (first : Bool), σ Layout.one = first.toNat → let x (o : Out) := Graupel.Keygen.Program.kept V o σ
    (Program.kept V σ).1.held first 0 = rowOf x .inl ∧ ∀ r, (Program.kept V σ).2.held first r = rowOf x fun o => .inr (r, o)
/-- The share of a form at the holder of σ. The cells of the 95 ciphertexts come first, and then those of the pairs. -/
def shareOf (σ : ℕ → Fp) (f : Moulin.Engine.Form) : Fp :=
  f.on (σ ∘ Sum.elim (fun x => 16384 * x.1.val + x.2.val) fun x => 16384 * (95 + x.1.val) + x.2.val) + f.2 * σ Layout.one
/-- The steps of the holder of σ follow the rounds of a layout: they send the shares of its forms, go on alike on replies of the
right length, and end alike. -/
def Follows {G : Moulin.Engine.Setup} {ω : Type} (σ : ℕ → Fp) : Wire.Steps (Kept × ω) → Moulin.Engine.Rounds G (Option Moulin.Engine.Results) → Prop
  | .done (.ok b), .done (some out) => ∃ V, b.1 = Program.kept V σ ∧
      out = ⟨[], Graupel.Keygen.Program.listed (Met.formOf ∘ Graupel.Keygen.Program.kept V)⟩
  | .done (.error _), .done none => True
  | .round x k, .step toss _ v k' => toss = false ∧ x = v.map (shareOf σ) ∧ ∀ h, h.v.length = v.length → Follows σ (k h.v) (k' h)
  | _, _ => False
def Laid : Prop := ∀ (G : Moulin.Engine.Setup) (t : Moulin.Engine.Task G), let L := Graupel.Keygen.Program.layout t
  (L.cts = 95 ∧ L.pairs = Layout.pairs.map (fun p => (.ofNat 176 p.1, .ofNat 176 p.2)) ∧
    ∀ p c, L.shown p c ↔ 16384 * (95 + p.val) + c.val ∈ Layout.shown) ∧
  ∀ (ω : Type) (read : List (Program.Val × Fp) → ω) mine cells g, Follows (Program.shares mine) (Program.run read mine
    (Layout.shown.map fun a => cells (.ofNat 192 (a / 16384 - 95)) (.ofNat 16384 a))) (L.run cells g)
open Graupel.Keygen.Whole (Cell) in
/-- The values of the long row have the crate's places, the claims and their digits come in the crate's order, and value i of
coin k is value i mod 3 of small row (12 k + i) / 3, as in Late.coinShare. -/
def Numbered : Prop :=
  (∀ a k, Cell.no (.secret (.sk a k)) = 15360 * a + k ∧ Cell.no (.secret (.square a k)) = At.sk2 + 15360 * a + k) ∧
  (∀ k, Cell.no (.secret (.ok k)) = At.ok + k) ∧ (∀ j n, Cell.no (.secret (.lock j n)) = At.g + 960 * j + n) ∧
  (∀ j k, Cell.no (.secret (.product j k)) = At.gok + 15360 * j + k) ∧ (∀ i, Cell.no (.secret (.s1 i)) = At.s + i) ∧
  (∀ i, Cell.no (.secret (.s2 i)) = At.s + 1280 + i) ∧ (∀ k, Cell.no (.secret (.auto k)) = At.a + k) ∧
  (∀ b, Cell.no (.bit b) = At.bits + b) ∧ (∀ i, Cell.no (.bare (.mask i)) = At.m + i) ∧
  (∀ r, Cell.no (.bare (.second r)) = At.m2 + r ∧ Cell.no (.bare (.third r)) = At.m3 + r) ∧
  (∀ k, Cell.no (.bare (.gamma k)) = At.gamma + k) ∧ (∀ x k r a, let i := 3 * r.val + a.val
    (Graupel.Keygen.Program.held x).2.2.1 k r a = x (.inr (.ofNat 16 ((12 * k + i) / 3), .inr (.inl (.ofNat 3 i))))) ∧
  (∀ (s : Late) V σ, s.rows = Program.kept V σ → ∀ (k r : Fin 4) (a : Fin 3), (s.coinShare k).getD (3 * r + a) 0 =
    (Graupel.Keygen.Program.held fun o => Graupel.Keygen.Program.kept V o σ).2.2.1 k r a) ∧ ∀ t : Graupel.Keygen.Whole.Target,
    target t.no = (match t with | .rows l _ => .rows l | .key _ => .key | .shares l _ => .shares l) ∧
    ∀ j, Cell.no (.bare (.digit ⟨t, j⟩)) = At.n + firstDigit t.no + j
end Refine.GraupelKeygen
