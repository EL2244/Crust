import MoulinUnaided.Carries.Witness.EngineRun
import MoulinUnaided.Proof.EngineWitness.Plan
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup}

def OwnRC : Prop := ∀ (G : Setup) (D : Scene G) j (τ : Tape G) (c : Coin3), G.Ok → D.t.Ok → D.s.Rings → j ∈ D.t.old →
  τ.Sized j → let γ := challenge c; let m := τ.sentC D j γ; let k : Keys := ⟨τ.w .sk, τ.w .uk, fun e => τ.w (.rk j e)⟩
  Shaped j m ∧ Item1 D j m k ∧ Item2 D m k ∧ True ∧ Item4 D m k ∧
    (∀ i ∈ D.cts, read D j m k (.ph i) = D.phase τ.x i) ∧ True ∧
    (τ.E4 γ → D.Binds {j} 1 γ m (τ.z γ) → Lines D j m γ (τ.pr D)) ∧ ∀ r, lk D m k r = τ.w (.lk r)

namespace Crew
variable (X : Crew G) (D : Scene G)
def afterC (γ : O) (n : ℕ) : Scene G :=
  { D with V := fun f => if f.step = n then ∑ j ∈ D.t.old, (X.τ j).sentC D j γ f else D.V f }
def lateC : Scene G :=
  let c := X.coins D
  let lane (l : Fin 3) : Form × Moulin.Engine.Fq :=
    ∑ x : Fin 192 × Cell with D.L.Shown D.t x.1 x.2, c.2.1.2 l (.inl x) • (one (.inr x), X.shown D x.1 x.2) +
      ∑ i : Fin 2097152, c.2.1.2 l (.inr i) • (X.ran D).2.2.getD i 0
  X.afterC { X.afterC { X.afterC (X.afterC D 0 1) 0 2 with c1 := c.1 } 0 3 with c2 := c.2.1, lane := lane } 0 6
end Crew
def CalmC : Prop := ∀ (G : Setup) (D : Scene G) (X : Crew G), Start D → (∀ j ∈ D.t.old, (X.τ j).Ranged j) →
  ∀ out ∈ (X.ran D).1,
  (∀ j ∈ D.t.old, (X.τ j).GoesC (X.lateC D) j (challenge (X.coins D).2.2)) → ∃ a : Party G → Kept G,
    let k (j : Party G) := if j ∈ D.t.old ∪ D.t.new then some (a j) else none
    honestRunC D X.g (fun j => (X.τ j).replayC D j ∅ (X.c j)) = .pure k ∧ Settled D k ∧
    (∀ v, InRun D.L v → (∀ p c, v = .inr (p, c) → ¬ D.L.Shown D.t p c) → ∑ j ∈ D.t.old, (a j).σ v = X.val D v) ∧
    (∀ j ∈ D.t.old ∪ D.t.new, (a j).given = X.given D j) ∧
    ∀ j ∈ D.t.old, (a j).out = some out ∧ (a j).h = (X.ran D).2.1 ∧ (a j).cells = X.shown D ∧ (a j).seen = (X.ran D).2.2 ∧
      (a j).lo = (X.τ j).x.loose
def LiftsC : Prop := ∀ (G : Setup) (D : Scene G) g, honestRunC D g (fun j => do D.partyC j (← drawn j)) =
  (lawD false (family taped)).bind fun τ => (PMF.uniformOfFintype (Party G → Fin 3 → Coins G)).bind fun c =>
    honestRunC D g fun j => (τ j).replayC D j ∅ (c j)
def DeclinesAtC : Prop := ∀ (G : Setup) (s : Crs G) (t : Moulin.Engine.Task G) L j (sc : Tape G → Coins G → Scene G), G.Ok → t.Ok →
  L.Fits t → j ∈ t.old → (∀ τ c, (sc τ c).s = s ∧ (sc τ c).t = t ∧ (sc τ c).L = L ∧ (sc τ c).c1 = c.1 ∧
    ∀ cu gm, (sc { τ with x.cu := cu, x.gm := gm } c).lane = (sc τ c).lane) →
  mean (lawD false (taped j)) (fun τ => mean (PMF.uniformOfFintype (Coins G)) fun c =>
    if τ.GoesC (sc τ c) j (challenge c.2.2) then 0 else 1) ≤ 1963 / 10000000 + long false s

def ReachesC : Prop := ∀ (G : Setup) (t : Moulin.Engine.Task G) L n g (fresh : Spot → Moulin.Engine.Fq), G.Ok → t.Ok → L.Fits t → Plain t L n →
  ∃ s ∈ (Shared.Circuit.Stock.lawH 0 (crs (G := G))).support, ∃ τ c, let D : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩; let X : Crew G := ⟨τ, c, g⟩
    Start D ∧ (∀ j, τ j ∈ (lawD false (taped j)).support) ∧ X.fresh D = fresh ∧
      ∀ j ∈ t.old, (τ j).GoesC (X.lateC D) j (challenge (X.coins D).2.2)
end MoulinUnaided.Engine.Witness
