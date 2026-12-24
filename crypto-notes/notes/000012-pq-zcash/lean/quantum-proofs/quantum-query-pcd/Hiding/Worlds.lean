import Hiding.Game
import CompressedOracle.Reprogram
import LowDegreePcd.RealVersusSimulator
/-! The honest and the simulated world of Theorem 16. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
instance (priority := high) optEq {W : Type} : DecidableEq (Option W) := fun a b => Classical.propDecidable (a = b)
/-- A layout L and provers that meet (H4) over the oracle π. A prover works in stages 0, …, l: st k is the number of rounds before
position k, and J r t holds the points off the hash that it has asked by stage t. ht k is the height of k in its tree. -/
structure Zk (K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type) (m : ℕ) [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y]
    [Module K Y] [Fintype Y] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] (ζ0 ζ1 η : ℝ) where
  L : Lay Φ Y W D Dig Non Co m
  π : Pic (Φ →ₗ[K] Y) Cu Y C Pt
  bits : W ↪ Cu
  ev : Pt → Φ
  r_eq : ∀ f w, π.r f (bits w) = f (L.e w)
  van_iff : ∀ J g, g ∈ π.van J ↔ ∀ z ∈ J, g (ev z) = 0
  types : ∀ k, L.rep k = k
  prover : X × Θ → Prov K Φ Y D Co Zt Ω1 Ω2 Ω0 m
  zp : Zt → Pt
  S0 : X → (Fin m → Co) → Zt → Y → Ω0 → Fin m → D
  same : ∀ r, (prover r).ev = (fun z => ev (zp z)) ∧ (prover r).S0 = S0 r.1
  /-- the trace is good under f; the view is simulated only then -/
  good : X × Θ → (Φ →ₗ[K] Y) → Prop
  h4 : ∀ r f, OracleHyp L (prover r) f (if good r f then ζ0 else 1) ζ1 η
  digest : ∀ σ r, P (fun y => L.kap y = r ∧ L.τ y = σ) ≤ η * P (fun y => L.kap y = r)
  nonce : ∀ σ, P (fun n => L.nn n = σ) ≤ η
  chain : ∀ k, L.cell k → (∀ d σ n, L.nv (L.pnt k d σ n) = L.nn n) ∨
    ∃ sel : D → Fin m, ∀ d, L.cell (sel d) ∧ L.ch k (sel d) ∧ ∀ σ n, L.nv (L.pnt k d σ n) = σ (sel d)
  l : ℕ
  st : Fin m → Fin (l + 1)
  st_cell : ∀ k, L.cell k → (st k).1 < l
  st_ch : ∀ k j, L.ch k j → st j ≤ st k ∧ (L.cell j → st j < st k)
  height : ℕ
  ht : Fin m → ℕ
  ht_ch : ∀ k j, ¬ L.cell k → L.ch k j → ht j < ht k
  ht_lt : ∀ ρ k, L.hid ρ k → ht k < height
  q : ℕ
  J : X × Θ → Fin (l + 1) → (Fin m → Co) → Ω1 → Finset Pt
  J_card : ∀ r t ρ a, #(J r t ρ a) ≤ q
  J_mono : ∀ r t t' ρ a, t ≤ t' → J r t ρ a ⊆ J r t' ρ a
  J_early : ∀ r t ρ ρ' a, (∀ j, L.cell j → st j < t → ρ j = ρ' j) → J r t ρ a = J r t ρ' a
  dat_early : ∀ r k ρ ρ' a b f g, (∀ j, L.cell j → st j < st k → ρ j = ρ' j) → (∀ z ∈ J r (st k) ρ a, f (ev z) = g (ev z)) →
    (prover r).dat k ρ a b f = (prover r).dat k ρ' a b g
  Z_mem : ∀ r ρ a, zp ((prover r).Z ρ a) ∈ J r (Fin.last l) ρ a
/-- the branch z of the spare registers -/
def slice {ι M Z : Type} {cl : Cu → ι} (z : Z) (v : Ix C cl Y (M × Z) → ℂ) : Ix C cl Y M → ℂ := fun x => v (x.1, x.2.1, x.2.2, z)
/-- the amplitude of a uniform draw -/
def amp (α : Type) [Fintype α] : ℂ := ((√(Fintype.card α))⁻¹ : ℝ)
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M : Type} [Fintype M]
/-- Each cube point is a cell. -/
abbrev St (C Cu Y M : Type) := Ix C (some : Cu → Option Cu) Y M → ℂ
abbrev Sp (Cu Y : Type) := DB (some : Cu → Option Cu) Y
/-- the branch of classical calls on which Q holds -/
def calls (Q : (Φ →ₗ[K] Y) → Prop) (u : St C Cu Y M) : St C Cu Y M := S.π.hat (Pic.dg fun _ => Q) *ᵥ u
/-- the answers at J -/
def tb (J : Finset Pt) (f : Φ →ₗ[K] Y) : Pt → Option Y := fun z => if z ∈ J then some (f (S.ev z)) else none
def rep (J : Finset Pt) (h : Pt → Option Y) : Φ →ₗ[K] Y := if e : ∃ f, S.tb J f = h then e.choose else 0
/-- the point at position k, for data w, hash values v and a nonce, and the value of f there that gives v k -/
def pt (w : Fin m → D) (v : Fin m → Y) (n : Non) (k : Fin m) : Cu := S.bits (S.L.pnt k (w k) (S.L.τ ∘ v) n)
def raw (w : Fin m → D) (v : Fin m → Y) (n : Non) (k : Fin m) : Y := v k - S.L.o (S.L.pnt k (w k) (S.L.τ ∘ v) n)
def cells (w : Fin m → D) (v : Fin m → Y) (n : Non) (P : Fin m → Prop) : Finset (Option Cu) := (univ.filter P).image fun k => some (S.pt w v n k)
/-- uniform spare registers, found to hold the values v at the positions P -/
def spare (w : Fin m → D) (v : Fin m → Y) (n : Non) (P : Fin m → Prop) : Sp Cu Y → ℂ :=
  cut (fun z => ∀ k, P k → tab z (S.pt w v n k) = S.raw w v n k) unif
def prog (w : Fin m → D) (v : Fin m → Y) (n : Non) (P : Fin m → Prop) (u : St C Cu Y M) : St C Cu Y (M × Sp Cu Y) :=
  act (fun _ _ => exch (S.cells w v n P)) (ten u fun _ => S.spare w v n P)
/-- f has the values v at the positions P -/
def has (w : Fin m → D) (v : Fin m → Y) (n : Non) (P : Fin m → Prop) (f : Φ →ₗ[K] Y) : Prop := ∀ k, P k → S.π.r f (S.pt w v n k) = S.raw w v n k
/-- the prover's coins, its hash values and the answers of each stage -/
abbrev Rec := Non × Ω1 × Ω2 × (Fin m → Y) × (Fin (S.l + 1) → Pt → Option Y)
def dat (r : X × Θ) (g : S.Rec) (k : Fin m) : D :=
  (S.prover r).dat k (S.L.rho g.2.2.2.1) g.2.1 g.2.2.1 (S.rep (S.J r (S.st k) (S.L.rho g.2.2.2.1) g.2.1) (g.2.2.2.2 (S.st k)))
def view (r : X × Θ) (g : S.Rec) (k : Fin m) : D := if S.L.hid (S.L.rho g.2.2.2.1) k then S.L.d0 else S.dat r g k
def told (r : X × Θ) (a : Ω1) (v : Fin m → Y) (h : Fin (S.l + 1) → Pt → Option Y) (T : Fin (S.l + 1) → Prop) (f : Φ →ₗ[K] Y) : Prop :=
  ∀ t, T t → S.tb (S.J r t (S.L.rho v) a) f = h t
/-- The honest world: the prover draws its coins and makes its calls. -/
def real : World C (some : Cu → Option Cu) Y (X × Θ) (Pf Y D Dig Non m) where
  G := S.Rec
  pf r g := S.L.pf (S.view r g) g.1 g.2.2.2.1
  op r g u := amp (Non × Ω1 × Ω2) • S.calls (fun f => S.told r g.2.1 g.2.2.2.1 g.2.2.2.2 (fun _ => True) f ∧
    S.has (S.dat r g) g.2.2.2.1 g.1 (fun _ => True) f) u
def vis (v : Fin m → Y) (k : Fin m) : Prop := ¬ S.L.cell k ∧ ¬ S.L.hid (S.L.rho v) k
/-- calls on which Q holds, the calls for the visible parts of the trees, and then the programming of the round cells; the values at
hidden positions are drawn -/
def show' (w : Fin m → D) (v : Fin m → Y) (n : Non) (z : Sp Cu Y) (Q : (Φ →ₗ[K] Y) → Prop) (u : St C Cu Y M) : St C Cu Y M :=
  amp ({k // S.L.hid (S.L.rho v) k} → Y) • slice z (S.prog w v n S.L.cell (S.calls (fun f => Q f ∧ S.has w v n (S.vis v) f) u))
/-- The simulated world: draw the nonce, Z and the coins of S0, call f at Z, and show the view that S0 gives for x. -/
def sim : World C (some : Cu → Option Cu) Y (X × Θ) (Pf Y D Dig Non m) where
  G := Non × Zt × Ω0 × (Fin m → Y) × Y × Sp Cu Y
  pf r := fun (n, z, s, v, y, _) => S.L.pf (S.S0 r.1 (S.L.rho v) z y s) n v
  op r := fun (n, z, s, v, y, e) u =>
    amp (Non × Zt × Ω0) • S.show' (S.S0 r.1 (S.L.rho v) z y s) v n e (fun f => f (S.ev (S.zp z)) = y) u
/-- the uniform oracle, with the memory at m0 -/
def start (m0 : M) : St C Cu Y M := S.π.plain fun x => if x.2 = m0 then ((√(Fintype.card (Φ →ₗ[K] Y)))⁻¹ : ℝ) else 0
/-- the weight that a request counts in n -/
def w : ℕ := 2 * (S.π.iota * S.q) + m
end Zk
end QueryPcd
