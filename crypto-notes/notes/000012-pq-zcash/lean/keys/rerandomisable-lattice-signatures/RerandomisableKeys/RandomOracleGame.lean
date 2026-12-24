import RerandomisableKeys.DeviceSpec
import ProbabilityFramework.RandomOracleFramework
/-! The trial game in the classical random-oracle model with true coins: definitions. Hc is sampled lazily; adversaries are decision trees
    (their coins and all other oracles are fixed, then averaged). Owner tags in the table are ghost data. -/
namespace EitherOrderSigning
open DecisionTreeGames Classical
/-- outcome of a trial: a rejection, or a reply with its point -/
inductive Oc (Rj Rz Wc : Type) | rej (r : Rj) | ok (z : Rz) (w : Wc)
/-- what a trial shows of c~ -/
def Oc.vis {Rj Rz Wc Ct : Type} (hide : Ct → Ct) (c : Ct) : Oc Rj Rz Wc → Ct | rej _ => hide c | ok .. => c
/-- On top of Lin. Kl: what a request fixes (class, build, shift); Nn: a trial's coins; Ct: c~;
    Sk: key coins; wp: the hashed part of w (all of it, or w1 when w = (w1, z0)). -/
structure Sig extends Lin where
  (Mu Kl Nn Ct Sk Rj Rz Wp : Type)
  [fN : Fintype Nn] [nN : Nonempty Nn] [fC : Fintype Ct] [nC : Nonempty Ct] [fS : Fintype Sk] [nS : Nonempty Sk]
  [fR : Fintype Rj] [fY : Fintype Y]
  sk : Sk → X
  skS : ∀ k, S (sk k)
  wp : Wc → Wp
  sib : Ct → Wc → Option C
  pt : Kl → Y → Nn → Wp
  trial : Kl → Sk → Ct → Nn → Oc Rj Rz Wp
  hide : Ct → Ct
  sim : Kl → Y → Ct → Nn → Oc Rj Rz Wp × Ct
  γ : ℝ
  γ1 : 1 ≤ γ
  g1 : ∀ l k (F : Oc Rj Rz Wp × Ct → ℝ), (∀ o, 0 ≤ F o) → avg (fun c => avg fun y => F (trial l k c y, (trial l k c y).vis hide c)) ≤
    γ * avg fun c => avg fun y => F (sim l (f (sk k)) c y)
  g1pt : ∀ l k c y z w, trial l k c y = .ok z w → w = pt l (f (sk k)) y
  p : ℝ
  p0 : 0 ≤ p
  g2 : ∀ l t w, Pr (fun y => pt l t y = w) ≤ p
attribute [instance] Sig.fN Sig.nN Sig.fC Sig.nC Sig.fS Sig.nS Sig.fR Sig.fY
variable (Sg : Sig) {n : ℕ}
abbrev Sig.Pt := Sg.Mu × Sg.Wp
abbrev Sig.O := Oc Sg.Rj Sg.Rz Sg.Wp × Sg.Ct
def Sig.run (l : Sg.Kl) (k : Sg.Sk) (c : Sg.Ct) (y : Sg.Nn) : Sg.O := (Sg.trial l k c y, (Sg.trial l k c y).vis Sg.hide c)
/-- one lazily sampled query; mk stores a fresh answer -/
noncomputable def look {P T C : Type} [DecidableEq P] [Fintype C] (τ : P → Option T) (x : P) (mk : C → T) (k : T → (P → Option T) → ℝ) : ℝ :=
  match τ x with
  | some v => k v τ
  | none => avg fun c => k (mk c) (Function.update τ x (some (mk c)))

/-- adversary of the trial game against n keys. Open returns the key and the coins of all its earlier trials. -/
inductive Adv (n : ℕ)
  | hash (x : Sg.Pt) (k : Sg.Ct → Adv n)
  | trial (i : Fin n) (l : Sg.Kl) (mu : Sg.Mu) (k : Sg.O → Adv n)
  | opn (i : Fin n) (k : Sg.Sk → List Sg.Nn → Adv n)
  | fin (i : Fin n) (mu : Sg.Mu) (w : Sg.Wc) (v : Sg.X)
variable {Sg}
/-- at most Q queries, R trials, q openings on every path -/
def Adv.Le : Adv Sg n → ℕ → ℕ → ℕ → Prop
  | hash _ k, Q, R, q => 0 < Q ∧ ∀ c, (k c).Le (Q - 1) R q
  | trial _ _ _ k, Q, R, q => 0 < R ∧ ∀ o, (k o).Le Q (R - 1) q
  | opn _ k, Q, R, q => 0 < q ∧ ∀ s l, (k s l).Le Q R (q - 1)
  | fin .., _, _, _ => True
structure St (Sg : Sig) (n : ℕ) where
  τ : Sg.Pt → Option (Sg.Ct × Option (Fin n))
  past : Fin n → List Sg.Nn
  called : List (Fin n × Sg.Mu)
  opened : List (Fin n)
def Sol (t : Sg.Y) (w : Sg.Wc) (v : Sg.X) (c : Sg.Ct) : Prop :=
  ∃ h, Sg.sib c w = some h ∧ Sg.f v - Sg.cY h t = Sg.rep w ∧ ∀ s, Sg.S s → Sg.Gam (v - Sg.cX h s)
/-- value of the game; ψ weighs a win (ψ = 1: the chance of a win) -/
noncomputable def real (s : Fin n → Sg.Sk) (ψ : Fin n → Option (Fin n) → List (Fin n) → ℝ) : Adv Sg n → St Sg n → ℝ
  | .hash x k, σ => look σ.τ x (·, none) fun v τ => real s ψ (k v.1) { σ with τ }
  | .trial i l mu k, σ => avg fun y => look σ.τ (mu, Sg.pt l (Sg.f (Sg.sk (s i))) y) (·, some i) fun v τ => real s ψ (k (Sg.run l (s i) v.1 y))
      { σ with τ, past := Function.update σ.past i (y :: σ.past i), called := (i, mu) :: σ.called }
  | .opn i k, σ => real s ψ (k (s i) (σ.past i)) { σ with opened := i :: σ.opened }
  | .fin i mu w v, σ => look σ.τ (mu, Sg.wp w) (·, none) fun c _ =>
      ind (i ∉ σ.opened ∧ (i, mu) ∉ σ.called ∧ Sol (Sg.f (Sg.sk (s i))) w v c.1) * ψ i c.2 σ.opened
def St.init : St Sg n := ⟨fun _ => none, fun _ => [], [], []⟩
noncomputable def gameT (A : (Fin n → Sg.Y) → Adv Sg n) : ℝ :=
  avg fun s : Fin n → Sg.Sk => real s (fun _ _ _ => 1) (A fun i => Sg.f (Sg.sk (s i))) .init

/-- programs with one random oracle and coins; out names the point at which the output is judged -/
inductive Prog (Sg : Sig) (α : Type)
  | ask (x : Sg.Pt) (k : Sg.Ct → Prog Sg α) | coin (k : Sg.Nn → Sg.Ct → Prog Sg α) | out (x : Sg.Pt) (a : α) | stop
noncomputable def Prog.val {α} (φ : Sg.Pt → α → Sg.Ct → Prop) : Prog Sg α → (Sg.Pt → Option Sg.Ct) → ℝ
  | ask x k, τ => look τ x id fun c τ => (k c).val φ τ
  | coin k, τ => avg fun c => avg fun y => (k y c).val φ τ
  | out x a, τ => look τ x id fun c _ => ind (φ x a c)
  | stop, _ => 0
def Prog.Le {α} : Prog Sg α → ℕ → Prop
  | ask _ k, M => 0 < M ∧ ∀ c, (k c).Le (M - 1)
  | coin k, M => ∀ y c, (k y c).Le M
  | out .., M => 0 < M
  | stop, _ => True
def ST (t0 : Sg.Y) (x : Sg.Pt) (a : Sg.Wc × Sg.X) (c : Sg.Ct) : Prop :=
  Sg.wp a.1 = x.2 ∧ ∃ h, Sg.sib c a.1 = some h ∧ Sg.f a.2 - Sg.cY h t0 = Sg.rep a.1 ∧ Sg.Gam a.2
/-- the self-target game for a uniform t0 -/
noncomputable def gameST (B : Sg.Y → Prog Sg (Sg.Wc × Sg.X)) : ℝ := avg fun t0 => (B t0).val (ST t0) fun _ => none
/-- signed advantage of a test D on a key against uniform -/
noncomputable def advKey (D : Sg.Y → ℝ) : ℝ := avg (fun a => D (Sg.f (Sg.sk a))) - avg D

/-! The reduction. Marks are μ i = 0; π is the programmed table. -/
def read {α} (π : Sg.Pt → Option Sg.Ct) (x : Sg.Pt) (k : Sg.Ct → Prog Sg α) : Prog Sg α := match π x with
  | some c => k c | none => .ask x k
noncomputable def prog (π : Sg.Pt → Option Sg.Ct) (mu : Sg.Mu) : Sg.O → Sg.Pt → Option Sg.Ct
  | (.ok _ w, c) => Function.update π (mu, w) (some c) | (.rej _, _) => π
noncomputable def red {α q} (μ : Fin n → Fin (q + 2)) (t : Fin n → Sg.Y) (s : Fin n → Sg.Sk) (e : Fin n → Sg.Mu → Sg.Wc → Sg.X → Prog Sg α) :
    Adv Sg n → (Sg.Pt → Option Sg.Ct) → (Fin n → List Sg.Nn) → Prog Sg α
  | .hash x k, π, u => read π x fun c => red μ t s e (k c) π u
  | .trial i l mu k, π, u => .coin fun y c => if μ i = 0 then
        red μ t s e (k (Sg.sim l (t i) c y)) (prog π mu (Sg.sim l (t i) c y)) u
      else read π (mu, Sg.pt l (t i) y) fun c => red μ t s e (k (Sg.run l (s i) c y)) π (Function.update u i (y :: u i))
  | .opn i k, π, u => if μ i = 0 then .stop else red μ t s e (k (s i) (u i)) π u
  | .fin i mu w v, π, _ => if μ i = 0 ∧ π (mu, Sg.wp w) = none then e i mu w v else .stop
variable (A : (Fin n → Sg.Y) → Adv Sg n) (q : ℕ)
/-- the reduction's own coins: marks, keys of unmarked slots, offsets of marked ones -/
abbrev Tape (Sg : Sig) (n q : ℕ) := (Fin n → Fin (q + 2)) × (Fin n → Sg.Sk) × (Fin n → Sg.Sk)
/-- public keys of hybrid k: marked slots below k are t0 + f(a_i) -/
def keys {q} (k : ℕ) (ω : Tape Sg n q) (t0 : Sg.Y) (i : Fin n) : Sg.Y :=
  if ω.1 i = 0 then (if i.val < k then t0 else 0) + Sg.f (Sg.sk (ω.2.2 i)) else Sg.f (Sg.sk (ω.2.1 i))
/-- the simulated game on public keys t; it reads secrets of unmarked slots only -/
noncomputable def hyb {q} (μ : Fin n → Fin (q + 2)) (s : Fin n → Sg.Sk) (t : Fin n → Sg.Y) : ℝ :=
  (red μ t s (fun i mu w v => .out (mu, Sg.wp w) (i, w, v)) (A t) (fun _ => none) fun _ => []).val
    (fun _ a c => Sol (t a.1) a.2.1 a.2.2 c) fun _ => none
/-- the tests of the key hops: slot k is marked and holds u (b false) or t0 + u (b true) -/
noncomputable def test (k : Fin n) (b : Bool) (u : Sg.Y) : ℝ := avg fun ω : Tape Sg n q => avg fun t0 =>
  hyb A (Function.update ω.1 k 0) ω.2.1 (Function.update (keys k ω t0) k (if b then t0 + u else u))
/-- the self-target solver: it outputs x - c a_i -/
noncomputable def solver (ω : Tape Sg n q) (t0 : Sg.Y) : Prog Sg (Sg.Wc × Sg.X) :=
  red ω.1 (keys n ω t0) ω.2.1 (fun i mu w v => .ask (mu, Sg.wp w) fun c =>
      .out (mu, Sg.wp w) (w, v - ((Sg.sib c w).map (Sg.cX · (Sg.sk (ω.2.2 i)))).getD 0))
    (A (keys n ω t0)) (fun _ => none) fun _ => []
/-- classical, true coins, for a fixed f (every term is linear, so it averages over f) -/
def TBound : Prop := ∀ (Sg : Sig) (n Q R q : ℕ) (A : (Fin n → Sg.Y) → Adv Sg n), (∀ t, (A t).Le Q R q) →
  (∀ ω t0, (solver A q ω t0).Le (Q + R + 2)) ∧ (∀ k b u, 0 ≤ test A q k b u ∧ test A q k b u ≤ 1) ∧
  1 / (q + 2) * (1 - 1 / (q + 2)) ^ (q + 1) * gameT A ≤ Sg.γ ^ R * (avg (fun ω => gameST (solver A q ω)) +
    (1 + Fintype.card Sg.Rj) * R * (Q + R + 1) * Sg.p + 1 / (q + 2) * ∑ k, (advKey (test A q k false) - advKey (test A q k true)))
end EitherOrderSigning
