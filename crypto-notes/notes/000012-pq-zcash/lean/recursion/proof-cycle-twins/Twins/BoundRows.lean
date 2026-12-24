import Twins.TwinDefinitions
/-! # The rows of the bound κ(Q). Definitions only. -/
open Classical
noncomputable section
namespace LazyTwins.Sys
variable {T : Ty} (S : Sys T) {J : Type}
/-- Densities and window counts. fam sorts proof domains into formats (nodes, history, service). -/
structure RareRows [Fintype T.V] (fam : T.PD → J) (p : ℝ) (ε : J → ℝ) (t : J → ℕ) (εf : ℝ) (a : ℕ) : Prop where
  dg : ∀ g, dens (fun v => S.dg v = g) ≤ p
  ok : ∀ x, dens (S.ok x) ≤ p
  trap : ∀ c, dens (S.trap c) ≤ p ^ 2
  trapc : ∀ c v, S.trap c v → S.cls c = .app
  bad : ∀ d t m x, dens (S.bad d t m x) ≤ ε (fam d)
  fbad : ∀ d t m x, dens (S.fbad d t m x) ≤ εf
  root : ∀ k d ps c, S.enc k (.root d ps) = some c → ps.length ≤ 2 * t (fam d)
  kn : ∀ d n m' m, (S.kn d n m' m).length ≤ a
  pos : (∀ j, 0 ≤ ε j ∧ 2 ≤ t j) ∧ 0 ≤ εf ∧ 1 ≤ a
/-- κ(Q) less δ_K: proof formats, fold, headers, records, ledger; each term at all Q -/
def kapRows [Fintype J] (p : ℝ) (ε : J → ℝ) (t : J → ℕ) (εf : ℝ) (a Q : ℕ) : ℝ :=
  (∑ j, (Q * ε j + (t j + 1) / 4 * Q ^ 2 * p)) + (Q * εf + (a + 1) / 4 * Q ^ 2 * p) + Q ^ 2 / 2 * p +
    (Q ^ 2 / 2 * p + Q * p) + (Q ^ 2 / 2 * p + Q * (p + p ^ 2))
/-- the older entry q bars the value g for the class k: its digest, or a name -/
def Bar (D : L T) (k : Cls T) (q : T.C × T.V) (g : T.G) : Prop :=
  (k ≠ .free ∧ S.cls q.1 = k ∧ S.dg q.2 = g) ∨ ∃ e ∈ S.parse q.1, S.Arm (S.find D) e (k, g)
def Fold (c : T.C) : Prop := ∃ d n, S.cls c = .step (.inr d) n
def InFam (fam : T.PD → J) (j : J) : Cls T → Prop
  | .step (.inl d) _ => fam d = j | .root d => fam d = j | .node d _ => fam d = j | _ => False
/-- the event X happens at steps only, with the density of the step's row -/
structure StepEv [Fintype T.V] (fam : T.PD → J) (ε : J → ℝ) (εf : ℝ) (X : L T → T.C → T.V → Prop) : Prop where
  step : ∀ D c v, X D c v → ∃ d n, S.cls c = .step d n
  prf : ∀ D c d n, S.cls c = .step (.inl d) n → dens (X D c) ≤ ε (fam d)
  fld : ∀ D c, S.Fold c → dens (X D c) ≤ εf
variable (X : L T → T.C → T.V → Prop) (D : L T) (c : T.C) (v : T.V)
/-- the row's events at steps and trees of one format -/
def RowN (fam : T.PD → J) (j : J) (D : L T) (c : T.C) (v : T.V) : Prop :=
  InFam fam j (S.cls c) ∧ ((∃ q ∈ D, ¬ S.Fold q.1 ∧ S.Bar D (S.cls c) q (S.dg v)) ∨ X D c v)
/-- at fold steps, fc, fp; names of last steps -/
def RowF : Prop := (∃ q ∈ D, (S.Fold q.1 ∨ S.Fold c ∨ S.cls c = .fc ∨ S.cls c = .fp) ∧ S.Bar D (S.cls c) q (S.dg v)) ∨
  (S.Fold c ∧ X D c v)
def RowH : Prop := S.cls c = .hdr ∧ ∃ q ∈ D, S.Bar D (S.cls c) q (S.dg v)
def RowR : Prop := (S.cls c = .rcd ∧ ∃ q ∈ D, S.Bar D (S.cls c) q (S.dg v)) ∨ S.LatePair D c v
def RowL : Prop := S.cls c = .app ∧ ((∃ q ∈ D, S.Bar D (S.cls c) q (S.dg v)) ∨ S.dg v = S.zero ∨ S.trap c v)
/-- the event ev shows while the log has at most Q entries in classes -/
def Hits (ev : L T → T.C → T.V → Prop) (Q : ℕ) (E : L T) : Prop := ∃ D, D <:+ E ∧ S.size D ≤ Q ∧ ¬ Free ev D
end LazyTwins.Sys
