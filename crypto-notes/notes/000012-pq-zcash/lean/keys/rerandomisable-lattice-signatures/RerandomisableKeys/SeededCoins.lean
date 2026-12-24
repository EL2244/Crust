import RerandomisableKeys.RandomOracleGame
/-! The trial game with keys and coins derived from seeds through layers of a random oracle F: definitions.
    A name u reads the hidden part of its parent's value; the root reads the seed. An F answer holds every part. -/
namespace EitherOrderSigning
open DecisionTreeGames Classical Function
structure Lay where
  (Sd Hd Pb Pnt U : Type)
  [fSd : Fintype Sd] [nSd : Nonempty Sd] [fHd : Fintype Hd] [nHd : Nonempty Hd] [fPb : Fintype Pb] [nPb : Nonempty Pb]
  [fP : Fintype Pnt] [fU : Fintype U]
  (root key : U)
  up : U → U
  r0 : Sd → Pnt
  r1 : U → Hd → Pnt
  dp : U → ℕ
  h : ℕ
  lt : ∀ u, u ≠ root → dp (up u) < dp u
  le : ∀ u, dp u ≤ h
  kr : key ≠ root ∧ up key = root
  sep : ∀ u u' s, u ≠ root → u' ≠ root → up u = up u' → r1 u s = r1 u' s → u = u'
  (ms mz : ℝ)
  hs : ∀ x, Pr (fun s => r0 s = x) ≤ ms
  hz : ∀ u x, Pr (fun s => r1 u s = x) ≤ mz
attribute [instance] Lay.fSd Lay.nSd Lay.fHd Lay.nHd Lay.fPb Lay.nPb Lay.fP Lay.fU
variable (Sg : Sig) (Λ : Lay) {n : ℕ}
/-- hidden strings, the exported word (kap0), key coins, trial coins -/
abbrev Val := Λ.Hd × Λ.Pb × Sg.Sk × Sg.Nn
/-- a trial names the leaf u whose value gives its coins; Open returns the seed -/
inductive AdvD (n : ℕ)
  | hash (x : Sg.Pt) (k : Sg.Ct → AdvD n)
  | orc (x : Λ.Pnt) (k : Val Sg Λ → AdvD n)
  | trial (i : Fin n) (l : Sg.Kl) (mu : Sg.Mu) (u : Λ.U) (k : Sg.O → AdvD n)
  | opn (i : Fin n) (k : Λ.Sd → AdvD n)
  | fin (i : Fin n) (mu : Sg.Mu) (w : Sg.Wc) (v : Sg.X)
variable {Sg Λ}
noncomputable def vl (F : Λ.Pnt → Val Sg Λ) (sd : Λ.Sd) (u : Λ.U) : Val Sg Λ :=
  if h : u = Λ.root then F (Λ.r0 sd) else have := Λ.lt u h; F (Λ.r1 u (vl F sd (Λ.up u)).1)
termination_by Λ.dp u
/-- u and its ancestors below the root -/
noncomputable def anc (i : Fin n) (u : Λ.U) : List (Fin n × Λ.U) :=
  if h : u = Λ.root then [] else have := Λ.lt u h; (i, u) :: anc i (Λ.up u)
termination_by Λ.dp u
noncomputable def realD (F : Λ.Pnt → Val Sg Λ) (sd : Fin n → Λ.Sd) : AdvD Sg Λ n → St Sg n → ℝ
  | .hash x k, σ => look σ.τ x (·, none) fun v τ => realD F sd (k v.1) { σ with τ }
  | .orc x k, σ => realD F sd (k (F x)) σ
  | .trial i l mu u k, σ => let s := (vl F (sd i) Λ.key).2.2.1; let y := (vl F (sd i) u).2.2.2
      look σ.τ (mu, Sg.pt l (Sg.f (Sg.sk s)) y) (·, some i) fun v τ => realD F sd (k (Sg.run l s v.1 y))
        { σ with τ, past := update σ.past i (y :: σ.past i), called := (i, mu) :: σ.called }
  | .opn i k, σ => realD F sd (k (sd i)) { σ with opened := i :: σ.opened }
  | .fin i mu w v, σ => real (fun i => (vl F (sd i) Λ.key).2.2.1) (fun _ _ _ => 1) (.fin i mu w v) σ
/-- the trial game, derived coins: A holds every (t, kap0) -/
noncomputable def gameD (A : (Fin n → Sg.Y × Λ.Pb) → AdvD Sg Λ n) : ℝ := avg fun sd : Fin n → Λ.Sd => avg fun F =>
  realD F sd (A fun i => (Sg.f (Sg.sk (vl F (sd i) Λ.key).2.2.1), (vl F (sd i) Λ.root).2.1)) .init
/-- Q queries to Hc and F together, R trials, q openings; no leaf twice (a repeat returns the same bytes), no call on an opened key
    (A runs it). D = names derived so far, O = opened slots. -/
def AdvD.Le : AdvD Sg Λ n → ℕ → ℕ → ℕ → List (Fin n × Λ.U) → List (Fin n) → Prop
  | hash _ k, Q, R, q, D, O => 0 < Q ∧ ∀ c, (k c).Le (Q - 1) R q D O
  | orc _ k, Q, R, q, D, O => 0 < Q ∧ ∀ c, (k c).Le (Q - 1) R q D O
  | trial i _ _ u k, Q, R, q, D, O => 0 < R ∧ (i, u) ∉ D ∧ i ∉ O ∧ ∀ o, (k o).Le Q (R - 1) q (anc i u ++ D) O
  | opn i k, Q, R, q, D, O => 0 < q ∧ i ∉ O ∧ ∀ s, (k s).Le Q R (q - 1) D (i :: O)
  | fin .., _, _, _, _, _ => True
def D0 (Λ : Lay) (n : ℕ) : List (Fin n × Λ.U) := (List.finRange n).map (·, Λ.key) ++ (List.finRange n).map (·, Λ.root)

/-! The reduction to true coins: own seeds, a private table T, planted into F when a slot is opened. -/
noncomputable def loc (sd : Fin n → Λ.Sd) (T : Fin n × Λ.U → Val Sg Λ) (a : Fin n × Λ.U) : Λ.Pnt :=
  if a.2 = Λ.root then Λ.r0 (sd a.1) else Λ.r1 a.2 (T (a.1, Λ.up a.2)).1
noncomputable def ans (F : Λ.Pnt → Val Sg Λ) (sd : Fin n → Λ.Sd) (T : Fin n × Λ.U → Val Sg Λ) (D : List (Fin n × Λ.U)) (O : List (Fin n))
    (x : Λ.Pnt) : Val Sg Λ := ((D.find? fun a => a.1 ∈ O ∧ loc sd T a = x).map T).getD (F x)
noncomputable def setN {α} (T : α → Val Sg Λ) (a : α) (y : Sg.Nn) : α → Val Sg Λ := update T a ((T a).1, (T a).2.1, (T a).2.2.1, y)
noncomputable def plant (T : Λ.U → Val Sg Λ) (s : Sg.Sk) : List Λ.U → List Sg.Nn → Λ.U → Val Sg Λ
  | u :: us, y :: ys => setN (plant T s us ys) u y
  | _, _ => update T Λ.key ((T Λ.key).1, (T Λ.key).2.1, s, (T Λ.key).2.2.2)
noncomputable def unfold (F : Λ.Pnt → Val Sg Λ) (sd : Fin n → Λ.Sd) :
    AdvD Sg Λ n → (Fin n → Λ.U → Val Sg Λ) → List (Fin n × Λ.U) → List (Fin n) → (Fin n → List Λ.U) → Adv Sg n
  | .hash x k, T, D, O, us => .hash x fun c => unfold F sd (k c) T D O us
  | .orc x k, T, D, O, us => unfold F sd (k (ans F sd (uncurry T) D O x)) T D O us
  | .trial i l mu u k, T, D, O, us => .trial i l mu fun o => unfold F sd (k o) T (anc i u ++ D) O (update us i (u :: us i))
  | .opn i k, T, D, O, us => .opn i fun s ys => unfold F sd (k (sd i)) (update T i (plant (T i) s (us i) ys)) D (i :: O) us
  | .fin i mu w v, _, _, _, _ => .fin i mu w v
abbrev Coins (Sg : Sig) (Λ : Lay) (n : ℕ) := (Fin n → Λ.Sd) × (Λ.Pnt → Val Sg Λ) × (Fin n × Λ.U → Val Sg Λ)
noncomputable def toT (A : (Fin n → Sg.Y × Λ.Pb) → AdvD Sg Λ n) (ω : Coins Sg Λ n) (t : Fin n → Sg.Y) : Adv Sg n :=
  unfold ω.2.1 ω.1 (A fun i => (t i, (ω.2.2 (i, Λ.root)).2.1)) (curry ω.2.2) (D0 Λ n) [] fun _ => []
/-- all coin hops at once, before the marks: no factor on the seed term -/
def DBound : Prop := ∀ (Sg : Sig) (Λ : Lay) (n Q R q : ℕ) (A : (Fin n → Sg.Y × Λ.Pb) → AdvD Sg Λ n), (∀ t, (A t).Le Q R q (D0 Λ n) []) →
  (∀ ω t, (toT A ω t).Le Q R q) ∧ gameD A ≤ avg (fun ω => gameT (toT A ω)) +
    ((Q + n) * n * Λ.ms + 2 * (n + Λ.h * R) * (Q + n + Λ.h * R) * Λ.mz)
end EitherOrderSigning
