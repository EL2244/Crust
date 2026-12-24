import Graupel.Keygen.Quantum.Proof.Tosses.Tools
import Graupel.Keygen.Quantum.Proof.Tosses.SetMass
import Common.Tools.Law
/-! # The box and the ideal form on fixed tables -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted.Settle
open Common Common.Hop Classical Function Finset
open scoped ENNReal

/-- A simulation that pays δ for each call that c marks, and in which the left host loses at a bad state. -/
theorem counted {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} {c : Q → Bool} {δ : ℝ≥0∞} (Rel : ℕ → σ → τ → Prop) (Bad : σ → Prop)
    (one : ∀ r, φ r ≤ 1) (stay : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (lost : ∀ a s, Bad s → φ (a, s) = 0)
    (last : ∀ n a s t, Rel n s t → φ (a, s) ≤ φ' (a, t))
    (step : ∀ n x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), (c x).toNat ≤ n → Rel n s t → (∀ r, F r ≤ 1) →
      (∀ r, Bad r.2 → F r = 0) → (∀ r s' t', Rel (n - (c x).toNat) s' t' → F (r, s') ≤ F' (r, t')) →
      mean (h x s) F ≤ mean (h' x t) F' + (c x).toNat * δ)
    {p : Prog Q R α} {n : ℕ} (hp : Law.Calls c p n) {s t} (e : Rel n s t) :
    mean (lawWith h p s) φ ≤ mean (lawWith h' p t) φ' + n * δ := by
  have zero (p : Prog Q R α) : ∀ s, Bad s → mean (lawWith h p s) φ = 0 := by
    induction p with
    | ret a => exact fun s b => (mean_pure ..).trans (lost a s b)
    | draw q k ih => exact fun s b => (mean_bind ..).trans (le_antisymm (mean_le _ fun y _ => (ih y s b).le) zero_le)
    | ask x k ih => exact fun s b => (mean_bind ..).trans (le_antisymm (mean_le _ fun r hr => (ih r.1 r.2 (stay x s b r hr)).le) zero_le)
  induction p generalizing n s t with
  | ret a => exact ((mean_pure ..).trans_le ((last n a s t e).trans (mean_pure (a, t) φ').ge)).trans le_self_add
  | draw q k ih =>
    simp only [lawWith, mean_bind]
    exact (mean_mono _ fun b hb => ih b (hp b hb) e).trans (mean_add_const ..).le
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine (step n x s t _ (fun r => mean (lawWith h' (k r.1) r.2) φ' + (n - (c x).toNat : ℕ) * δ) hp.1 e
      (fun r => mean_le_one _ one) (fun r b => zero _ _ b) fun r s' t' e' => ih r (hp.2 r) e').trans_eq ?_
    rw [mean_add_const, add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hp.1]

variable {P : Plan} (Φ : Strings P)
abbrev Tables := (z : Fac P ⊕ Spot P) → Two (Fac.Ans P) (Strs Φ) z
abbrev Box := ℕ × (Spot P → Option Φ.Y)
def boxHost (m : ℕ) (ε : ℝ) : (y : Redraw.Call (Spot P) P.W) → Box Φ → Prog (Spot P) (Strs Φ) (y.Reply Φ.Y × Box Φ)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Φ.Y)) fun y => .ret (some z, s.1 + 1, Redraw.write s.2 z.1 y)
    else .ret (none, s)
theorem game_eq (m ε) : Redraw.game Φ.Y true m ε = box (fun _ => unif Φ.Y) (0, fun _ => none) (boxHost Φ m ε) fun _ => True := by
  unfold Redraw.game
  congr 1
  funext y s; cases y <;> rfl
variable {Φ} (g : Tables Φ)
def inBox (m : ℕ) := onFixed g (Hop.under (Fac.Ans P) (boxHost Φ m (1 / Fintype.card P.M)))
def cells : (c : Cell P) → c.Ans
  | .print s j r => g (.inl (.inl ((s, j), r)))
  | .pad s j f => g (.inl (.inr ((s, j), f)))
  | .toss s m => Φ.a (g (.inr (.inl (s, m))))
  | .crs m => Φ.b (g (.inr (.inr m)))
def onCells (c : Cell P) (u : Unit) : PMF (c.Ans × Unit) := .pure (cells g c, u)
def vals (z : State P) : (x : Hash P) → x.Ans
  | .commit s j r => (z.com (s, j, r)).getD (cells g (.print s j r), cells g (.pad s j (cells g (.print s j r))))
  | .toss s m => (z.toss (s, m)).getD (cells g (.toss s m))
  | .crs m => (z.crs m).getD (cells g (.crs m))
theorem gives_right (z : State P) : Gives (onCells g) () (look z) (vals g z) := fun x => by
  rcases x with ⟨s, j, r⟩ | ⟨s, m⟩ | m <;> simp only [look, vals]
  · cases z.com (s, j, r) <;> simp [lawWith, onCells]
  · cases z.toss (s, m) <;> simp [lawWith_call, onCells]
  · cases z.crs m <;> simp [lawWith_call, onCells]
variable {m : ℕ} {t : Box Φ}
theorem inBox_side (y : Fac P) : inBox g m (.inr y) t = .pure (g (.inl y), t) := rfl
theorem inBox_ask (x : Spot P) : inBox g m (.inl (.ask x)) t = .pure ((t.2 x).getD (g (.inr x)), t) := by
  show fixed g (second (boxHost Φ m _ (.ask x) t)) = _
  rw [boxHost]
  cases t.2 x <;> rfl
theorem inBox_set {p : PMF (List (Spot P) × P.W)} (l : t.1 < m) (small : ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal (1 / Fintype.card P.M)) :
    inBox g m (.inl (.set p)) t = p.bind fun z => (unif (Fin z.1.length → Φ.Y)).bind fun y =>
      .pure (some z, t.1 + 1, Redraw.write t.2 z.1 y) := by
  show fixed g (second (boxHost Φ m _ (.set p) t)) = _
  rw [boxHost, if_pos (And.intro l small)]
  rfl
theorem gives_left {z z' : State P} (com : z.com = z'.com) (toss : ∀ s m, z'.toss (s, m) = (t.2 (.inl (s, m))).map Φ.a)
    (crs : ∀ m, z'.crs m = (t.2 (.inr m)).map Φ.b) : Gives (inBox g m) t ((setting Φ).look z) (vals g z') := fun x => by
  rcases x with ⟨s, j, r⟩ | ⟨s, m⟩ | m <;> simp only [Ops.look, vals, setting, ← com]
  · cases z.com (s, j, r) <;> simp [lawWith, inBox_side, cells]
  · rw [lawWith_map, toss]
    cases e : t.2 (.inl (s, m)) <;> simp [lawWith, inBox_ask, cells, e, PMF.pure_map]
  · rw [lawWith_map, crs]
    cases e : t.2 (.inr m) <;> simp [lawWith, inBox_ask, cells, e, PMF.pure_map]
/-- A list of routines that each give a value and keep the state. -/
theorem law_mapM {Q τ ι β : Type} {R : Q → Type} {h : (y : Q) → τ → PMF (R y × τ)} {t : τ} {f : ι → Prog Q R β} {v : ι → β} :
    ∀ l : List ι, (∀ i ∈ l, lawWith h (f i) t = .pure (v i, t)) → lawWith h (l.mapM f) t = .pure (l.map v, t)
  | [], _ => rfl
  | i :: l, e => by
    rw [List.mapM_cons, lawWith_seq, e i (by simp), PMF.pure_bind, lawWith_seq, law_mapM l fun j hj => e j (by simp [hj]), PMF.pure_bind]
    rfl
theorem mean_write_one {X Y : Type} [Fintype Y] [Nonempty Y] {l : List X} {x : X} (e : l = [x]) (T : X → Option Y) (G : (X → Option Y) → ℝ≥0∞) :
    mean (unif (Fin l.length → Y)) (fun y => G (Redraw.write T l y)) = mean (unif Y) fun a => G (update T x (some a)) := by
  subst e
  exact mean_unif_congr (Equiv.funUnique (Fin 1) Y) fun a => G (update T x (some a))
theorem mean_write_two {X Y : Type} [Fintype Y] [Nonempty Y] {l : List X} {x x' : X} (e : l = [x, x']) (T : X → Option Y)
    (G : (X → Option Y) → ℝ≥0∞) : mean (unif (Fin l.length → Y)) (fun y => G (Redraw.write T l y)) =
      mean (unif Y) fun a => mean (unif Y) fun b => G (update (update T x (some a)) x' (some b)) := by
  subst e
  exact (mean_unif_congr (finTwoArrowEquiv Y) fun a => G (update (update T x (some a.1)) x' (some a.2))).trans (mean_unif_prod _)
end MoulinUnaided.EngineWire.Tosses.Lifted.Settle
