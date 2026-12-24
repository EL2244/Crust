import Extraction.BinaryFields
import MainLines.Order
/-! From the six-round protocol to the node and leaf conditions: a type that runs the six rounds has bad sets, Ω_c and Dec. -/
open Finset Polynomial Classical AllButCoins
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.CompiledLine
open Car Sys NodeRounds.Sys
/-- c(ρ) is uniform. -/
def Unif {α β : Type} [Fintype α] [Fintype β] (μ : Law α) (c : α → β) : Prop :=
  ∀ P : β → Prop, μ.P (fun ρ => ¬ P (c ρ)) = #{b | ¬ P b} / Fintype.card β
theorem Unif.small {α β : Type} [Fintype α] [Fintype β] {μ : Law α} {c : α → β} (u : Unif μ c) {e ε : ℝ} (e0 : 0 ≤ e)
    (le : e ≤ ε) (L : β → Prop) : μ.P (fun ρ => AllBut e L ∧ ¬ L (c ρ)) ≤ ε := by
  by_cases h : AllBut e L
  · exact (μ.P_mono fun _ a => a.2).trans ((u L).trans_le ((div_le_of_le_mul₀ (Nat.cast_nonneg _) e0 h).trans le))
  · exact (μ.P_mono fun _ a => h a.1).trans (μ.P_false.trans_le (e0.trans le))

section
variable (S : Car) (F B K' J I1 I2 A1 A2 T2 E σ Q : Type) [Field F] [Field B] [Field K'] [Algebra F B]
  [Algebra F S.K] [Algebra B K'] [Fintype K'] [Fintype J] [Fintype I1] [Fintype I2] [Nonempty I1] [Nonempty I2] [Fintype A1]
  [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ] [Fintype Q]
/-- A type runs the six rounds: how challenges, messages, columns and clear parts are read. -/
structure Six where
  N : S.Hd → TapeTheorems.NodeRounds.Sys F B S.K J (I1 × I2) A1 A2 T2 E σ Q
  sl : ∀ hd, S.Sl → Fin (N hd).cb
  ix : ∀ hd, (N hd).Dom → ℕ
  col : S.Sym → I1 × I2 → B
  c1 : ∀ hd, S.Chal → Fin ((N hd).r + 1) → (I1 → K') × (I2 → K')
  c2 : S.Chal → (σ → S.K) × (A1 → S.K) × (T2 → S.K)
  c3 : S.Chal → S.K × S.K
  c4 : S.Chal → S.K
  c5 : ∀ hd, S.Chal → (N hd).Th × S.K × S.K
  c6 : ∀ hd, S.Chal → ∀ q, (N hd).St q
  m2 : S.Msg → K'[X]
  (mP mP' m4 mJ : S.Msg → S.Sl → S.K[X])
  mv : ∀ hd, S.Msg → Fin (N hd).cb → Fin (N hd).k → S.K
  m6 : S.Msg → B[X]
  ev : S.Cl → S.Sl → S.K
  /-- the gate weights, from the content (node) or the statement (leaf), and ⟨U_0, y⟩ -/
  Γ : ∀ hd, S.Sl → List S.Rec → (N hd).Gam
  y : S.Hd → S.Sl → S.Port → E → S.K
namespace Six
variable {S F B K' J I1 I2 A1 A2 T2 E σ Q} (Z : Six S F B K' J I1 I2 A1 A2 T2 E σ Q)
def orc (hd : S.Hd) (f : ℕ → S.Sym) (i : I1 × I2) (p : (Z.N hd).Dom) : B := Z.col (f (Z.ix hd p)) i
/-- The correct native value. -/
noncomputable def nat (r : S.Rec) (c : S.Sl) (R : List S.Rec) : S.K := ((Z.N r.hd).Gh ((Z.N r.hd).G2 (Z.Γ r.hd c R)
  (Z.c2 (r.st 1).ρ).1 (Z.c3 (r.st 2).ρ).1 (Z.c4 (r.st 3).ρ))).eval (Z.c5 r.hd (r.st 4).ρ).2.2
def Acc (r : S.Rec) (b : S.Body) (f : ℕ → S.Sym) (c : S.Sl) (nv : S.K) (ρ : S.Chal) : Prop :=
  (Z.N r.hd).Accept (Z.sl r.hd c) (Z.y r.hd c b.y) nv (Z.orc r.hd f) (psi (Z.c1 r.hd (r.st 0).ρ)) (Z.m2 (b.m 1))
    (Z.c2 (r.st 1).ρ) (Z.mP (b.m 2) c) (Z.mP' (b.m 2) c) (Z.ev (r.st 2).cl c) (Z.c3 (r.st 2).ρ) (Z.m4 (b.m 3) c)
    (Z.c4 (r.st 3).ρ) (Z.mv r.hd (b.m 4)) (Z.mJ (b.m 4) c) (Z.c5 r.hd (r.st 4).ρ) (Z.m6 (b.m 5)) (Z.c6 r.hd ρ)
noncomputable def e1 (hd : S.Hd) : ℝ := let N := Z.N hd
  (2 / Fintype.card K') ^ (N.r + 1) * (#N.Dom).choose (N.k + 2 * N.r + 1) / (N.Θ - N.r).choose (N.k + N.r)
section levels
variable (hd : S.Hd) (f : ℕ → S.Sym) (c : S.Sl) (R : List S.Rec) (y : S.Port)
def Named (ψ : I1 × I2 → K'[X]) (g : K'[X]) (W : (Z.N hd).Rows) : Prop :=
  let N := Z.N hd
  (∀ c Γ y, N.Sound (Z.orc hd f) ψ g W c Γ y) ∧ (g.degree < (N.k + N.r : ℕ) → N.Θ < #{p | N.Fit (Z.orc hd f) ψ g p} →
    ∃ D fh, W = N.rowsOf D fh ∧ D ≠ 0 ∧ D.natDegree ≤ N.r ∧ ∀ i, (fh i).degree < (N.k + N.r : ℕ) ∧
      ∀ p, N.Fit (Z.orc hd f) ψ g p → D.eval p.1 * Z.orc hd f i p = (fh i).eval p.1)
variable (ρ1 : S.Chal) (m : S.Msg)
/-- The rows fixed by (f, ρ_1, g). -/
noncomputable def rows : (Z.N hd).Rows := Classical.epsilon (Z.Named hd f (psi (Z.c1 hd ρ1)) (Z.m2 m))
variable (ρ2 : (σ → S.K) × (A1 → S.K) × (T2 → S.K)) (P1 P' : S.K[X]) (ω : S.K) (ρ3 : S.K × S.K) (P2 : S.K[X]) (ξ2 : S.K)
  (v : Fin (Z.N hd).cb → Fin (Z.N hd).k → S.K) (Jp : S.K[X]) (ρ5 : (Z.N hd).Th × S.K × S.K) (g' : B[X])
def L6 (ρ6 : ∀ q, (Z.N hd).St q) : Prop :=
  (Z.N hd).Accept (Z.sl hd c) (Z.y hd c y) (((Z.N hd).Gh ((Z.N hd).G2 (Z.Γ hd c R) ρ2.1 ρ3.1 ξ2)).eval ρ5.2.2) (Z.orc hd f)
    (psi (Z.c1 hd ρ1)) (Z.m2 m) ρ2 P1 P' ω ρ3 P2 ξ2 v Jp ρ5 g' ρ6 →
  (Z.N hd).Eqs (Z.rows hd f ρ1 m) (Z.sl hd c) (Z.Γ hd c R) (Z.y hd c y) ∧
    ω = ∑ a, ∑ t, ρ2.2.1 a * (Z.N hd).word (Z.rows hd f ρ1 m) (Z.sl hd c) a t * ρ2.2.2 t
def L5 : Prop := ∀ g', AllBut (Z.N hd).e6 (Z.L6 hd f c R y ρ1 m ρ2 P1 P' ω ρ3 P2 ξ2 v Jp ρ5 g')
def L4 : Prop := ∀ v Jp, AllBut (Z.N hd).e5 (Z.L5 hd f c R y ρ1 m ρ2 P1 P' ω ρ3 P2 ξ2 v Jp)
def L3 : Prop := ∀ P2, AllBut (Z.N hd).e4 (Z.L4 hd f c R y ρ1 m ρ2 P1 P' ω ρ3 P2)
def L2 : Prop := ∀ P1 P' ω, AllBut (Z.N hd).e3 (Z.L3 hd f c R y ρ1 m ρ2 P1 P' ω)
end levels
def off {β : Type} [Fintype β] (e : ℝ) (L : β → Prop) (b : β) : Prop := AllBut e L ∧ ¬ L b
/-- The bad sets. -/
def bad (hd : S.Hd) (f : ℕ → S.Sym) (cl : S.Cl) (c : S.Sl) (R : List S.Rec) : S.T → List S.Step → S.Chal → Prop
  | .first _ _, [] => fun ρ => off (Z.e1 hd) (fun x => (Z.N hd).Pinned (Z.orc hd f) (psi x)) (Z.c1 hd ρ)
  | .next (.first y _) m1, [e0] => fun ρ => off ((3 : ℕ) / Fintype.card S.K) (Z.L2 hd f c R y e0.ρ m1) (Z.c2 ρ)
  | .next (.next (.first y _) m1) m2, [e1, e0] => fun ρ => off (Z.N hd).e3 (Z.L3 hd f c R y e0.ρ m1 (Z.c2 e1.ρ)
      (Z.mP m2 c) (Z.mP' m2 c) (Z.ev cl c)) (Z.c3 ρ)
  | .next (.next (.next (.first y _) m1) m2) m3, [e2, e1, e0] => fun ρ => off (Z.N hd).e4 (Z.L4 hd f c R y e0.ρ m1
      (Z.c2 e1.ρ) (Z.mP m2 c) (Z.mP' m2 c) (Z.ev e2.cl c) (Z.c3 e2.ρ) (Z.m4 m3 c)) (Z.c4 ρ)
  | .next (.next (.next (.next (.first y _) m1) m2) m3) m4, [e3, e2, e1, e0] => fun ρ => off (Z.N hd).e5
      (Z.L5 hd f c R y e0.ρ m1 (Z.c2 e1.ρ) (Z.mP m2 c) (Z.mP' m2 c) (Z.ev e2.cl c) (Z.c3 e2.ρ) (Z.m4 m3 c) (Z.c4 e3.ρ)
        (Z.mv hd m4) (Z.mJ m4 c)) (Z.c5 hd ρ)
  | .next (.next (.next (.next (.next (.first y _) m1) m2) m3) m4) m5, [e4, e3, e2, e1, e0] => fun ρ => off (Z.N hd).e6
      (Z.L6 hd f c R y e0.ρ m1 (Z.c2 e1.ρ) (Z.mP m2 c) (Z.mP' m2 c) (Z.ev e2.cl c) (Z.c3 e2.ρ) (Z.m4 m3 c) (Z.c4 e3.ρ)
        (Z.mv hd m4) (Z.mJ m4 c) (Z.c5 hd e4.ρ) (Z.m6 m5)) (Z.c6 hd ρ)
  | _, _ => fun _ => False
/-- Ω_c as a matrix. -/
noncomputable def Om (hd : S.Hd) (f : ℕ → S.Sym) (c : S.Sl) : S.T → List S.Step → A1 → T2 → S.K
  | .next _ m1, [e0] => (Z.N hd).word (Z.rows hd f e0.ρ m1) (Z.sl hd c)
  | _, _ => 0
noncomputable def look (ps : List (ℕ × S.Sym)) (n : ℕ) : S.Sym := if h : ∃ s, (n, s) ∈ ps then h.choose else default
/-- Dec: any solution of the raised system on the pairs, then the rows of its fractions. -/
noncomputable def dec (hd : S.Hd) (e : ℕ) (ps : List (ℕ × S.Sym)) : (Z.N hd).Rows :=
  let z := Classical.epsilon fun z : B[X] × (I1 × I2 → B[X]) => NodeRounds.Sol (Z.N hd).k ((Z.N hd).r + e) Subtype.val
    (Z.orc hd (look ps)) {p | Z.ix hd p ∈ ps.map (·.1)} z.1 z.2
  (Z.N hd).rowsOf z.1 z.2
end Six
end
namespace Six
variable {S : Sys} {F B K' J I1 I2 A1 A2 T2 E σ Q : Type} [Field F] [Field B] [Field K'] [Algebra F B]
  [Algebra F S.K] [Algebra B K'] [Fintype K'] [Fintype J] [Fintype I1] [Fintype I2] [Nonempty I1] [Nonempty I2] [Fintype A1]
  [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ] [Fintype Q] (Z : Six S.toCar F B K' J I1 I2 A1 A2 T2 E σ Q) (id : S.Ty)
/-- Type id has six rounds, the coins and errors of the six-round protocol, and the bad sets above. -/
structure OK : Prop where
  ok : ∀ hd, (Z.N hd).OK ∧ 1 ≤ (Z.N hd).r
  last : S.last id = 5
  unif : ∀ hd, Unif (S.law id 0) (Z.c1 hd) ∧ Unif (S.law id 1) Z.c2 ∧ Unif (S.law id 2) Z.c3 ∧ Unif (S.law id 3) Z.c4 ∧
    Unif (S.law id 4) (Z.c5 hd) ∧ Unif (S.law id 5) (Z.c6 hd)
  eps : ∀ hd, let N := Z.N hd; Z.e1 hd ≤ S.ε id 0 ∧
    (3 : ℕ) / Fintype.card S.K ≤ S.ε id 1 ∧ N.e3 ≤ S.ε id 2 ∧ N.e4 ≤ S.ε id 3 ∧ N.e5 ≤ S.ε id 4 ∧ N.e6 ≤ S.ε id 5
  ε0 : ∀ i, 0 ≤ S.ε id i
  bad : ∀ (p : S.Pre) c R, p.id = id → S.B p c R = Z.bad p.hd p.f p.cl c R p.τ p.past
/-- A node type. dn reads native values, wd words. EQ is the sound half of the passage from a hash-linear test to the equations of a slot. -/
structure Node (dn : S.NV → S.K) (wd : S.Hd → S.Sl → (A1 → T2 → S.K) → S.Word) : Prop where
  io : S.io id = 1
  ev : S.ev = Z.ev
  V : ∀ r b f c, r.id = id → c ∈ S.slots id → S.Accepts r b f → Z.Acc r b f c (dn (r.nv c)) (r.st 5).ρ
  nat : ∀ (r : S.Rec) c R, dn (S.Nat id r.hd c R (r.past 6)) = Z.nat r c R
  Ω : ∀ (p : S.Pre) c R, p.id = id → S.Ω p c R = wd p.hd c (Z.Om p.hd p.f c p.τ p.past)
  eval : ∀ hd c w ρ, S.eval id hd c (wd hd c w) ρ = ∑ a, ∑ t, (Z.c2 ρ).2.1 a * w a t * (Z.c2 ρ).2.2 t
  EQ : ∀ hd c R y W, c ∈ S.slots id → R.map (·.id) = S.types id hd c →
    (Z.N hd).Eqs W (Z.sl hd c) (Z.Γ hd c R) (Z.y hd c y) → S.Valid id hd c R y (wd hd c ((Z.N hd).word W (Z.sl hd c)))
/-- A leaf type: the verifier computes the native value, and bit solutions give witnesses. -/
structure Leaf (wit : ∀ hd, (Z.N hd).Rows → S.Wit) : Prop where
  V : ∀ (r : S.Rec) (b : S.Body) f c nv ρ, r.id = id → c ∈ S.slots id → S.V (r.pre (b.τ 5) f 5) nv ρ →
    Z.Acc r b f c (Z.nat r c []) ρ
  ix : ∀ hd, Function.Injective (Z.ix hd)
  pos : ∀ hd ρ, S.pos id ρ = univ.image fun q => Z.ix hd (Z.c6 hd ρ q)
  v : ∀ hd, S.v id = (Z.N hd).Θ + 1 ∧ (Z.N hd).k + 2 * (Z.N hd).r + 2 * S.e id ≤ S.v id
  Dec : ∀ hd τ l cl ps, S.Dec id hd τ l cl ps = wit hd (Z.dec hd (S.e id) ps)
  EQ : ∀ hd c y W, c ∈ S.slots id → (Z.N hd).Eqs W (Z.sl hd c) (Z.Γ hd c []) (Z.y hd c y) → S.Rel id hd y (wit hd W)
variable {Z id} (h : Z.OK id)
include h
theorem bad_small (hd f cl c R τ l) : (S.law id l.length).P (Z.bad hd f cl c R τ l) ≤ S.ε id l.length := by
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := h.unif hd
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h.eps hd
  unfold bad; split
  exacts [u1.small (by unfold Six.e1; positivity) e1 _, u2.small (by positivity) e2 _, u3.small (by unfold NodeRounds.Sys.e3; positivity) e3 _,
    u4.small (by unfold NodeRounds.Sys.e4; positivity) e4 _, u5.small (by unfold NodeRounds.Sys.e5; positivity) e5 _, u6.small e6_nn e6 _,
    (Law.P_false _).trans_le (h.ε0 _)]
/-- No bad challenge in rounds 1 to 5. -/
theorem chain {r : S.Rec} {b : S.Body} {f c R} (nb : ∀ i < 5, ¬ Z.bad r.hd f (r.st i).cl c R (b.τ i) (r.past i) (r.st i).ρ) :
    Z.Named r.hd f (psi (Z.c1 r.hd (r.st 0).ρ)) (Z.m2 (b.m 1)) (Z.rows r.hd f (r.st 0).ρ (b.m 1)) ∧
    AllBut (Z.N r.hd).e6 (Z.L6 r.hd f c R b.y (r.st 0).ρ (b.m 1) (Z.c2 (r.st 1).ρ) (Z.mP (b.m 2) c) (Z.mP' (b.m 2) c)
      (Z.ev (r.st 2).cl c) (Z.c3 (r.st 2).ρ) (Z.m4 (b.m 3) c) (Z.c4 (r.st 3).ρ) (Z.mv r.hd (b.m 4)) (Z.mJ (b.m 4) c)
      (Z.c5 r.hd (r.st 4).ρ) (Z.m6 (b.m 5))) := by
  have k : ∀ {β : Type} [Fintype β] {e : ℝ} {L : β → Prop} {x}, ¬ off e L x → AllBut e L → L x :=
    fun n a => not_not.mp fun l => n ⟨a, l⟩
  have n0 := nb 0 (by omega); have n1 := nb 1 (by omega); have n2 := nb 2 (by omega)
  have n3 := nb 3 (by omega); have n4 := nb 4 (by omega)
  simp only [Body.τ, Rec.past, bad] at n0 n1 n2 n3 n4
  have pin := k n0 (pinned (h.ok _).1 (h.ok _).2 _)
  have n : Z.Named r.hd f (psi (Z.c1 r.hd (r.st 0).ρ)) (Z.m2 (b.m 1)) (Z.rows r.hd f (r.st 0).ρ (b.m 1)) :=
    Classical.epsilon_spec (p := Z.Named r.hd f (psi (Z.c1 r.hd (r.st 0).ρ)) (Z.m2 (b.m 1))) (sound (h.ok _).1 pin _)
  have a2 : AllBut ((3 : ℕ) / Fintype.card S.K) (Z.L2 r.hd f c R b.y (r.st 0).ρ (b.m 1)) :=
    n.1 (Z.sl r.hd c) (Z.Γ r.hd c R) (Z.y r.hd c b.y)
  exact ⟨n, k n4 (k n3 (k n2 (k n1 a2 _ _ _) _) _ _) _⟩
/-- The node condition, given that bit solutions have valid words. -/
theorem node {r : S.Rec} {b : S.Body} {f c R} (acc : Z.Acc r b f c (Z.nat r c R) (r.st 5).ρ)
    (nb : ∀ i < 6, ¬ Z.bad r.hd f (r.st i).cl c R (b.τ i) (r.past i) (r.st i).ρ) :
    let W := Z.rows r.hd f (r.st 0).ρ (b.m 1)
    (Z.N r.hd).Eqs W (Z.sl r.hd c) (Z.Γ r.hd c R) (Z.y r.hd c b.y) ∧ Z.ev (r.st 2).cl c =
      ∑ a, ∑ t, (Z.c2 (r.st 1).ρ).2.1 a * (Z.N r.hd).word W (Z.sl r.hd c) a t * (Z.c2 (r.st 1).ρ).2.2 t := by
  have n5 := nb 5 (by omega)
  simp only [Body.τ, Rec.past, bad] at n5
  exact not_not.mp (fun l => n5 ⟨(chain h fun i hi => nb i (by omega)).2, l⟩) acc
theorem small (p : S.Pre) (c R) (e : p.id = id) : (S.law p.id p.past.length).P (S.B p c R) ≤ S.ε p.id p.past.length := by
  rw [h.bad p c R e, e]; exact bad_small h _ _ _ _ _ _ _
/-- The node condition with i° = 2. -/
theorem hasN {dn wd} (n : Z.Node id dn wd) (r : S.Rec) (b f c R) (e : r.id = id) (hc : c ∈ S.slots r.id)
    (ad : R.map (·.id) = S.types r.id r.hd c) (acc : S.Accepts r b f)
    (nv : r.nv c = S.Nat r.id r.hd c R (r.past (S.last r.id + 1))) (nb : S.NoBad r b f c R (S.last r.id + 1)) :
    let Ω := S.Ω (r.pre (b.τ (S.io r.id)) f (S.io r.id)) c R
    S.Valid r.id r.hd c R b.y Ω ∧ S.ev (r.st (S.io r.id + 1)).cl c = S.eval r.id r.hd c Ω (r.st (S.io r.id)).ρ := by
  subst e
  have a := n.V r b f c rfl hc acc
  rw [h.last] at nv nb
  rw [nv, n.nat] at a
  have := node h a fun i hi z => nb i hi ((h.bad (r.pre (b.τ i) f i) c R rfl).symm ▸ z)
  simp only [n.io, n.Ω (r.pre (b.τ 1) f 1) c R rfl, n.ev]
  exact ⟨n.EQ _ _ _ _ _ hc ad this.1, this.2.trans (n.eval _ _ _ _).symm⟩
theorem cov {wit} (l : Z.Leaf id wit) (hd : S.Hd) (A : Finset ℕ) (hA : #A < S.v id) :
    (S.law id (S.last id)).P (fun ρ => S.pos id ρ ⊆ A) ≤ S.ε id (S.last id) := by
  rw [h.last]
  refine (Law.P_mono _ fun ρ s => ?_).trans ((h.unif hd).2.2.2.2.2.small e6_nn (h.eps hd).2.2.2.2.2
    fun x => ¬ ∀ q, (x q).1 ∈ ({p | Z.ix hd p ∈ A} : Finset _))
  refine ⟨AllButCoins.small _ (h.ok hd).1.disj _ ((card_le_card_of_injOn _ (fun p hp => (mem_filter.mp hp).2) (l.ix hd).injOn).trans
    (by have := (l.v hd).1; omega)), not_not.mpr fun q => mem_filter.mpr ⟨mem_univ _, s ?_⟩⟩
  rw [l.pos hd]; exact mem_image_of_mem _ (mem_univ q)
/-- The leaf condition. -/
theorem hasL {wit} (l : Z.Leaf id wit) (r : S.Rec) (b f c) (e : r.id = id) (hc : c ∈ S.slots r.id)
    (nb : S.NoBad r b f c [] (S.last r.id)) (big : S.ε r.id (S.last r.id) <
      (S.law r.id (S.last r.id)).P (fun ρ => ∃ nv, S.V (r.pre (b.τ (S.last r.id)) f (S.last r.id)) nv ρ))
    (ps : List (ℕ × S.Sym)) (nd : (ps.map (·.1)).Nodup) (len : ps.length = S.v r.id)
    (few : ps.countP (fun x => ¬ S.Clean (r.pre (b.τ (S.last r.id)) f (S.last r.id)) x) ≤ S.e r.id) :
    S.Rel r.id r.hd b.y (S.Dec r.id r.hd (b.τ (S.last r.id)) (r.past (S.last r.id)) (r.st (S.last r.id)).cl ps) := by
  subst e
  rw [h.last] at nb big few
  obtain ⟨nm, a6⟩ := chain h fun i hi z => nb i hi ((h.bad (r.pre (b.τ i) f i) c [] rfl).symm ▸ z)
  have ex : ∀ L, AllBut (Z.N r.hd).e6 L → ∃ ρ, Z.Acc r b f c (Z.nat r c []) ρ ∧ L (Z.c6 r.hd ρ) := fun L a => by
    by_contra no
    exact absurd ((Law.P_mono _ fun ρ ⟨nv, v⟩ => ⟨a, fun k => no ⟨ρ, l.V r b f c nv ρ rfl hc v, k⟩⟩).trans
      ((h.unif r.hd).2.2.2.2.2.small e6_nn (h.eps r.hd).2.2.2.2.2 L)) (not_le.mpr big)
  obtain ⟨ρ, acc, k⟩ := ex _ a6
  obtain ⟨D, fh, eW, D0, Dd, hf⟩ := nm.2 acc.dg (not_le.mp fun le => by
    obtain ⟨ρ, acc, k⟩ := ex _ (AllButCoins.small _ (h.ok _).1.disj _ le)
    exact k fun q => mem_filter.mpr ⟨mem_univ _, (acc.c6 q).1⟩)
  let G : Finset (Z.N r.hd).Dom := {p | (Z.ix r.hd p, f (Z.ix r.hd p)) ∈ ps ∧
    (Z.N r.hd).Fit (Z.orc r.hd f) (psi (Z.c1 r.hd (r.st 0).ρ)) (Z.m2 (b.m 1)) p}
  have sub : G ⊆ ({p | Z.ix r.hd p ∈ ps.map (·.1)} : Finset _) := fun p hp =>
    mem_filter.mpr ⟨mem_univ _, List.mem_map_of_mem (f := (·.1)) (mem_filter.mp hp).2.1⟩
  have c1 : #{p | Z.ix r.hd p ∈ ps.map (·.1)} ≤ ps.length := (card_le_card_of_injOn _ (fun p hp => List.mem_toFinset.mpr
    (mem_filter.mp hp).2) (l.ix _).injOn).trans ((List.toFinset_card_le _).trans_eq (List.length_map _))
  have c2 : ps.countP (S.Clean (r.pre (b.τ 5) f 5)) ≤ #G := by
    rw [List.countP_eq_length_filter, ← List.length_map (·.1), ← List.toFinset_card_of_nodup
      (nd.sublist (List.filter_sublist.map _))]
    refine (card_le_card fun n hn => ?_).trans (card_image_le (f := Z.ix r.hd))
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    obtain ⟨e, nv, ρ, v, m⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
    obtain ⟨q, -, hq⟩ := mem_image.mp ((l.pos r.hd ρ).le m)
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, by rw [hq]; exact (Prod.ext rfl e : x = (x.1, f x.1)) ▸
      (List.mem_filter.mp hx).1, ((l.V r b f c nv ρ rfl hc v).c6 q).1⟩, hq⟩
  have c3 := List.length_eq_countP_add_countP (l := ps) fun x => S.Clean (r.pre (b.τ 5) f 5) x
  simp only [decide_eq_true_eq] at c3
  have := l.v r.hd; have := (h.ok r.hd).1.k1
  obtain ⟨⟨D', P', s'⟩, un⟩ := NodeRounds.locator (e := S.e r.id) (u := Z.orc r.hd (look ps)) Subtype.val_injective ⟨D0, Dd, fun i =>
    ⟨Nat.lt_of_le_sub_one (by omega) (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => coeff_eq_zero_of_degree_lt
      ((hf i).1.trans_le (Nat.cast_le.mpr (by omega)))), fun p hp => by
        have ex : ∃ s, (Z.ix r.hd p, s) ∈ ps := ⟨_, (mem_filter.mp hp).2.1⟩
        rw [← (hf i).2 p (mem_filter.mp hp).2.2, orc, orc, look, dif_pos ex, (Prod.mk.inj (List.inj_on_of_nodup_map nd
          ex.choose_spec (mem_filter.mp hp).2.1 rfl)).2]⟩⟩ sub (by omega) (k := (Z.N r.hd).k) (by omega)
  have sp := Classical.epsilon_spec (p := fun z : B[X] × (I1 × I2 → B[X]) => NodeRounds.Sol (Z.N r.hd).k ((Z.N r.hd).r + S.e r.id)
    Subtype.val (Z.orc r.hd (look ps)) {p | Z.ix r.hd p ∈ ps.map (·.1)} z.1 z.2) ⟨(D', P'), s'⟩
  rw [l.Dec, show Z.dec r.hd (S.e r.id) ps = Z.rows r.hd f (r.st 0).ρ (b.m 1) from eW ▸ funext fun x => funext fun n => by
    simp only [dec, rowsOf, div_eq D0 sp.1 (un _ _ sp x.1)]]
  exact l.EQ _ _ _ _ hc (k acc).1
end Six
end TapeTheorems.CompiledLine
