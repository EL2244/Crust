import Block.Engine.Witness.Run
import MoulinUnaided.Proof.EngineWitness.Plan
open _root_.Common MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export MoulinUnaided.Engine (Witness.reach)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup}

structure Tape.Sized (τ : Tape G) (j : Party G) : Prop where
  w : ∀ p, In p.stride (τ.x.w p) ∧ Moulin.Engine.size (τ.x.w p) ≤ 48
  e : ∀ l, In l.stride (τ.x.e l) ∧ Moulin.Engine.size (τ.x.e l) ≤ 48
  mw : ∀ p, In p.stride (τ.mw p) ∧ Moulin.Engine.size (τ.mw p) ≤ 7440
  me : ∀ l, In l.stride (τ.me l) ∧ Moulin.Engine.size (τ.me l) ≤ 7440
  apart : ∀ i ≠ j, ∀ n, τ.x.w (.rk i n) = 0 ∧ τ.x.e (.ua i n) = 0 ∧ τ.mw (.rk i n) = 0 ∧ τ.me (.ua i n) = 0
  claims : ∀ c, τ.me (.cl c) = 0
  nz : ∀ k, Moulin.Engine.size (τ.x.nz k) ≤ reach 16 9062201101803
  keys : ∀ r, Moulin.Engine.size (τ.x.e0 r) ≤ 48 ∧ Moulin.Engine.size (τ.x.e1 r) ≤ 48
  gm : ∀ c, In 128 (τ.x.gm c) ∧ (c.val < 12 → co (τ.x.gm c) 0 = 0)
  ln : ∀ l : Fin 3, (∀ d < 8, |co (nth τ.x.gm (12 + 8 * l + d)) 0| ≤ 145 * 2 ^ 148) ∧
    ((∑ d ∈ range 8, 45 ^ d * co (nth τ.x.gm (12 + 8 * l + d)) 0 : ℤ) : Moulin.Engine.Fq) = 0
  ga : ∀ i r, Moulin.Engine.size (τ.ga i r) ≤ reach 13 28143753123
  pm : ∀ p, Moulin.Engine.size (τ.pm p) ≤ reach 45 10561089071334944582554298238593092402
  gb : ∀ i r, Moulin.Engine.size (τ.gb i r) ≤ reach 15 881438214802
structure Tape.Ranged (τ : Tape G) (j : Party G) : Prop extends τ.Sized j where
  pad : τ.pad = 0
instance {τ : Tape G} {j : Party G} : Coe (τ.Ranged j) (τ.Sized j) := ⟨Tape.Ranged.toSized⟩
theorem Tape.Sized.padded {τ : Tape G} {j : Party G} (h : τ.Sized j) (p : O) : ({ τ with pad := p } : Tape G).Sized j :=
  ⟨h.w, h.e, h.mw, h.me, h.apart, h.claims, h.nz, h.keys, h.gm, h.ln, h.ga, h.pm, h.gb⟩
def RangedOf : Prop := ∀ (G : Setup) j b (τ : Tape G), τ ∈ (lawD false (taped j b)).support → τ.Ranged j
def OwnR : Prop := ∀ (G : Setup) (D : Scene G) j (τ : Tape G) (c : Coin3), G.Ok → D.t.Ok → D.s.Rings → j ∈ D.t.old →
  τ.Sized j → let γ := challenge c; let m := τ.sent D j γ; let k : Keys := ⟨τ.w .sk, τ.w .uk, fun e => τ.w (.rk j e)⟩
  Shaped j m ∧ Item1 D j m k ∧ Item2 D m k ∧ Item3 D j m k ∧ Item4 D m k ∧
    (∀ i ∈ D.cts, read D j m k (.ph i) = D.phase τ.x i) ∧ (∀ p ∈ D.pairs, cell (hm D j m k p) = cell (τ.hm D p)) ∧
    (τ.E4 γ → D.Binds {j} 1 γ m (τ.z γ) → Lines D j m γ (τ.pr D)) ∧ ∀ r, lk D m k r = τ.w (.lk r)
def plainTape (b : ℤ) (lo : Inputs) : Tape G :=
  ⟨⟨fun | .sk => b | _ => 0, 0, 0, 0, 0, 0, 0, 0, lo⟩, 0, 0, 0, 0, 0, 0, 0, 0⟩
def Nulls : Prop := ∀ (G : Setup) (j : Party G) blk (lo : Inputs), lo.2.2 = 0 → ∀ b ∈ ({0, 1} : Set ℤ),
  plainTape b lo ∈ (lawD false (taped j blk)).support ∧ (plainTape b lo).x ∈ (lawD false (drawn j blk)).support

structure Crew (G : Setup) where (τ : Party G → Tape G) (c : Party G → Fin 3 → Coins G) (g : Coin)
namespace Crew
variable (X : Crew G) (D : Scene G)
def fresh : Spot → Moulin.Engine.Fq := Witness.fresh D fun j => (X.τ j).x
def val : Var → Moulin.Engine.Fq := D.L.exact (X.fresh D)
def given : Party G → Dealt := handed D fun j => (X.τ j).x
def coins : Coins G := (D.t.old.sort (· ≤ ·)).head?.elim (0, 0, 1, 0) fun j => ((X.c j 0).1, (X.c j 1).2.1, (X.c j 2).2.2)
def shown (p : Fin 728) (c : Cell) : Moulin.Engine.Fq := if D.L.Shown D.t p c then X.val D (.inr (p, c)) else 0
def g0 : Coin := if D.t.to.isSome then X.g else 0
def ran : Option Results × Heard G × List (Form × Moulin.Engine.Fq) := Witness.ran D X.g (X.coins D).1.2 fun j => (X.τ j).x
theorem tossed_eq : tossed D X.c = (X.coins D).1.2 := by
  unfold tossed coins; cases (D.t.old.sort (· ≤ ·)).head? <;> rfl
def after (γ : O) (n : ℕ) : Scene G :=
  { D with V := fun f => if f.step = n then ∑ j ∈ D.t.old, (X.τ j).sent D j γ f else D.V f }
def late : Scene G :=
  let c := X.coins D
  let lane (l : Fin 3) : Form × Moulin.Engine.Fq :=
    ∑ x : Fin 728 × Cell with D.L.Shown D.t x.1 x.2, c.2.1.2 l (.inl x) • (one (.inr x), X.shown D x.1 x.2) +
      ∑ i : Fin 8388608, c.2.1.2 l (.inr i) • (X.ran D).2.2.getD i 0
  X.after { X.after { X.after (X.after D 0 1) 0 2 with c1 := c.1 } 0 3 with c2 := c.2.1, lane := lane } 0 6
end Crew
def Calm : Prop := ∀ (G : Setup) (D : Scene G) (X : Crew G), Start D → (∀ j ∈ D.t.old, (X.τ j).Ranged j) →
  ∀ out ∈ (X.ran D).1,
  (∀ j ∈ D.t.old, (X.τ j).Goes (X.late D) j (challenge (X.coins D).2.2)) → ∃ a : Party G → Kept G,
    let k (j : Party G) := if j ∈ D.t.old ∪ D.t.new then some (a j) else none
    honestRun D X.g (fun j => (X.τ j).replay D j ∅ (X.c j)) = .pure k ∧ Settled D k ∧
    (∀ v, InRun D.L v → (∀ p c, v = .inr (p, c) → ¬ D.L.Shown D.t p c) → ∑ j ∈ D.t.old, (a j).σ v = X.val D v) ∧
    (∀ j ∈ D.t.old ∪ D.t.new, (a j).given = X.given D j) ∧
    ∀ j ∈ D.t.old, (a j).out = some out ∧ (a j).h = (X.ran D).2.1 ∧ (a j).cells = X.shown D ∧ (a j).seen = (X.ran D).2.2 ∧
      (a j).lo = (X.τ j).x.loose
def Lifts : Prop := ∀ (G : Setup) (D : Scene G) g, honestRun D g (fun j => do D.party j (← drawn j D.L.block)) =
  (lawD false (family (taped · D.L.block))).bind fun τ => (PMF.uniformOfFintype (Party G → Fin 3 → Coins G)).bind fun c =>
    honestRun D g fun j => (τ j).replay D j ∅ (c j)
def DeclinesAt : Prop := ∀ (G : Setup) (s : Crs G) (t : Task G) L j (sc : Tape G → Coins G → Scene G), G.Ok → t.Ok →
  L.Fits t → j ∈ t.old → (∀ τ c, (sc τ c).s = s ∧ (sc τ c).t = t ∧ (sc τ c).L = L ∧ (sc τ c).c1 = c.1 ∧
    ∀ cu gm, (sc { τ with x.cu := cu, x.gm := gm } c).lane = (sc τ c).lane) →
  mean (lawD false (taped j L.block)) (fun τ => mean (PMF.uniformOfFintype (Coins G)) fun c =>
    if τ.Goes (sc τ c) j (challenge c.2.2) then 0 else 1) ≤ 4099 / 10000000 + long false s

def Reaches : Prop := ∀ (G : Setup) (t : Task G) L n g (fresh : Spot → Moulin.Engine.Fq) (signs : Signs), G.Ok → t.Ok → L.Fits t → Plain t L n →
  ∃ s ∈ (Shared.Circuit.Stock.lawH 0 (crs (G := G))).support, ∃ τ c, let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩; let X : Crew G := ⟨τ, c, g⟩
    Start D ∧ (∀ j, τ j ∈ (lawD false (taped j L.block)).support) ∧ X.fresh D = fresh ∧ (X.coins D).1.2 = signs ∧
      ∀ j ∈ t.old, (τ j).Goes (X.late D) j (challenge (X.coins D).2.2)
end MoulinBlock.Engine.Witness
