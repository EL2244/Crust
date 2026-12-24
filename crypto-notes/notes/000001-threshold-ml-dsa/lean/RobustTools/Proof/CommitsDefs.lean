import RobustTools.Proof.CommitsEager
/-! The state of the steps as a public part and the hidden draws. The commitments of honest senders lie over the table of all other
calls. -/
noncomputable section
namespace RobustTools.Proof.Commit
open Finset Function Classical Common Committing
open scoped ENNReal
variable {H : Type} [Fintype H] {S : Committing H}

/-- The public part of a seat, with what it has shown. `risky` marks the lists of commitments under its root that it may not pass on. -/
structure Chair (S : Committing H) where
  (frame : S.Frame) (h : S.Dg) (root : Option (S.Dg × S.Entry × S.Salt)) (given : Option S.Entry) (listed gone full : Prop)
  (risky : (H → Option S.Dg) → Prop)
/-- The seats, the last sender under each key with its goal, and the sums that have shown. -/
structure Pub (S : Committing H) where
  (seat : S.Key → H → Option (Chair S)) (tight : S.Key → Prop) (freed : S.Blind → Prop) (fin : S.Key → Option H) (goal : S.Key → S.Goal)
  (sums : Sums S)

namespace Pub
variable (p : Pub S) (T : Tb S) (w : Draws S) (κ : S.Key)
def put (j : H) (x : Chair S) : Pub S := { p with seat := update p.seat κ (update (p.seat κ) j (some x)) }
/-- The entry of `j`. -/
def val (j : H) (a : S.Frame) : S.Entry :=
  (p.goal κ).entry a.rings (p.fin κ = some j) (∑ l ∈ (a.P \ S.corrupt).erase j, (w (κ, l)).1) (w (κ, j)).1
def fill (j : H) (x : Chair S) : S.Seat := ⟨x.frame, p.val w κ j x.frame, (w (κ, j)).2, x.root.map (·.1), x.listed, x.gone, x.full⟩
def state : S.State := ⟨fun κ j => (p.seat κ j).map (p.fill w κ j), p.tight, p.freed⟩
/-- The table with the commitments of seats at the points that `own` marks. -/
def laid (own : S.Key → H → Chair S → S.Entry × S.Salt → Prop) : Tb S
  | .commit κ j m σ => if ∃ x, p.seat κ j = some x ∧ own κ j x (m, σ) then (p.seat κ j).map (·.h) else T (.commit κ j m σ)
  | z => T z
def table : Tb S := p.laid T fun κ j x d => (p.val w κ j x.frame, (w (κ, j)).2) = d
def look : Tb S := p.laid T fun _ _ x d => ∃ ρ, x.root = some (ρ, d)
def total : S.Entry := ∑ l, ((p.seat κ l).map fun x => p.val w κ l x.frame).getD 0
/-- The draws give all that has shown. -/
def Knows : Prop := ∀ κ, (∀ j x, p.seat κ j = some x → (∀ ρ d, x.root = some (ρ, d) → (p.val w κ j x.frame, (w (κ, j)).2) = d) ∧
  ∀ m, x.given = some m → p.val w κ j x.frame = m) ∧ ∀ m, p.sums κ = some m → p.total w κ = m
def Shut (j : H) : Prop := ∀ x, p.seat κ j = some x → x.root = none
/-- A call holds a salt that has not shown. -/
def Hit : Prop := ∃ κ j m, T (.commit κ j m (w (κ, j)).2) ≠ none ∧ p.Shut κ j
def Stands (l : H) (o : Option S.Dg) (v : S.Entry) : Prop :=
  (∃ x, p.seat κ l = some x ∧ o = some x.h ∧ v = p.val w κ l x.frame) ∨ ∃ σ g, T (.commit κ l v σ) = some g ∧ o = some g
/-- The entries under the root `ρ` of `v` sum to zero, on a list that it may not pass on. -/
def ZeroAt (v : H) (x : Chair S) (ρ : S.Dg) : Prop := ∃ hs, T (.root κ hs) = some ρ ∧ x.risky hs ∧ hs v = some x.h ∧
  ∃ m : H → S.Entry, (∀ l ∈ x.frame.P, p.Stands T w κ l (hs l) (m l)) ∧ ∀ c ∈ x.frame.rings, ∑ l ∈ x.frame.P, m l c = 0
def Zero : Prop := ∃ κ v x ρ d, p.seat κ v = some x ∧ x.root = some (ρ, d) ∧ p.ZeroAt T w κ v x ρ
/-- The digests that calls gave or hold, the commitments and the roots. -/
def Seen : Set S.Dg := {g | (∃ z, T z = some g) ∨ (∃ κ hs l, T (.root κ hs) ≠ none ∧ hs l = some g) ∨
  ∃ κ j x, p.seat κ j = some x ∧ (x.h = g ∨ ∃ d, x.root = some (g, d))}
def Clean : Prop := (∀ z z' g, T z = some g → T z' = some g → z = z') ∧ ∀ z κ j x, p.seat κ j = some x → T z ≠ some x.h
def Full (P : Finset H) : Prop := ∀ l ∈ P \ S.corrupt, p.seat κ l ≠ none
/-- The order of acts. -/
structure Inv : Prop where
  frame : ∀ κ j x, p.seat κ j = some x → j ∈ x.frame.P \ S.corrupt ∧ x.frame.rings.Nonempty ∧ ∀ l y, p.seat κ l = some y → y.frame = x.frame
  fin : ∀ κ z, p.fin κ = some z → ∃ x, p.seat κ z = some x ∧ p.Full κ x.frame.P ∧ (p.goal κ).Ok ∧
    (p.tight κ ↔ (p.goal κ).Tight x.frame.rings)
  full : ∀ κ j x, p.seat κ j = some x → p.Full κ x.frame.P → p.fin κ ≠ none
  given : ∀ κ j x, p.seat κ j = some x → x.given ≠ none → x.gone ∧ p.freed x.frame.blind
  sums : ∀ κ, p.sums κ ≠ none → ∃ j x, p.seat κ j = some x ∧ p.Full κ x.frame.P ∧ p.freed x.frame.blind
  risky : ∀ κ v x, p.seat κ v = some x → x.root ≠ none → ∀ hs, ¬ x.risky hs → x.full ∧ p.Full κ x.frame.P ∧ (p.freed x.frame.blind ∨
    (p.tight κ ∧ ∀ l ∈ x.frame.P \ S.corrupt, ∀ y, p.seat κ l = some y → y.root = none → hs l = some y.h))
/-- The table has grown from `T₀`, stays clean, and gave no digest that was seen before. -/
def Tidy (T₀ T : Tb S) : Prop := (∀ z g, T₀ z = some g → T z = some g) ∧ p.Clean T ∧ ∀ z g, T₀ z = none → T z = some g → g ∉ p.Seen T₀
/-- The host of the hash on the public table. -/
def pub (z : S.Hash) (T : Tb S) : PMF (S.Dg × Tb S) := match p.look T z with
  | some g => .pure (g, T)
  | none => (unif S.Dg).map fun g => (g, update T z (some g))
/-- On the draws that pass `X`, the mean of `g` is at most `c` times the mass of the draws that give what has shown. -/
def Small (X : Draws S → Prop) (g : Draws S → ℝ≥0∞) (c : ℝ≥0∞) : Prop :=
  mean (unif (Draws S)) (fun w => ind (p.Knows w ∧ X w) * g w) ≤ c * mean (unif (Draws S)) fun w => ind (p.Knows w)

variable {p T w κ}
omit [Fintype H] in
theorem put_seat (κ' : S.Key) (j j' : H) (x : Chair S) : (p.put κ j x).seat κ' j' = if (κ', j') = (κ, j) then some x else p.seat κ' j' := by
  by_cases a : κ' = κ
  · subst a
    by_cases b : j' = j
    · subst b; simp [put]
    · simp [put, b]
  · simp [put, a]

omit [Fintype H] in
theorem laid_update {own} {z : S.Hash} (g : S.Dg) (h : p.laid T own z = none) :
    update (p.laid T own) z (some g) = p.laid (update T z (some g)) own := funext fun z' => by
  by_cases e : z' = z
  · subst e
    cases z' with
    | root => simp [laid]
    | commit κ j m σ =>
      simp only [laid, update_self] at h ⊢
      split_ifs at h ⊢ with c
      · obtain ⟨x, hx, -⟩ := c; simp [hx] at h
      · rfl
  · rw [update_of_ne e]
    cases z' <;> simp only [laid, update_of_ne e]

omit [Fintype H] in
theorem laid_none {own} {z : S.Hash} (h : p.laid T own z = none) : T z = none := by
  cases z with
  | root => exact h
  | commit κ j m σ =>
    simp only [laid] at h
    split_ifs at h with c
    · obtain ⟨x, hx, -⟩ := c; simp [hx] at h
    · exact h

/-- Where the draws give what has shown, the table is public, but at a point with a hidden salt. -/
theorem table_eq (k : p.Knows w) (z : S.Hash) (no : ∀ κ j m, z = .commit κ j m (w (κ, j)).2 → ¬ p.Shut κ j) :
    p.table T w z = p.look T z := by
  cases z with
  | root => rfl
  | commit κ j m σ =>
    simp only [table, look, laid]
    refine if_congr (exists_congr fun x => and_congr_right fun hx => ⟨fun e => ?_, fun ⟨ρ, e⟩ => ((k κ).1 j x hx).1 ρ _ e⟩) rfl rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rcases r : x.root with _ | ⟨ρ, d⟩
    · exact absurd (fun y hy => by rw [hx] at hy; cases hy; exact r) (no κ j _ rfl)
    · exact ⟨ρ, by rw [((k κ).1 j x hx).1 ρ d r]⟩

theorem Small.mono {X X' : Draws S → Prop} {g g' : Draws S → ℝ≥0∞} {c c' : ℝ≥0∞} (h : p.Small X g c) (hc : c ≤ c')
    (e : ∀ w, p.Knows w → X' w → X w ∧ g' w ≤ g w) : p.Small X' g' c' := by
  refine le_trans (mean_mono _ fun w _ => ?_) (h.trans (by gcongr))
  by_cases a : p.Knows w ∧ X' w
  · rw [ind_pos a, ind_pos ⟨a.1, (e w a.1 a.2).1⟩]; exact mul_le_mul_right (e w a.1 a.2).2 _
  · simp [ind_neg a]

theorem small_one {X : Draws S → Prop} {g : Draws S → ℝ≥0∞} (hg : ∀ w, g w ≤ 1) : p.Small X g 1 := by
  rw [Small, one_mul]
  exact mean_mono _ fun w _ => (mul_le_mul' (ind_mono And.left) (hg w)).trans (mul_one _).le

/-- An event of small chance may be cut away. -/
theorem Small.cut {X E : Draws S → Prop} {g : Draws S → ℝ≥0∞} {c ε : ℝ≥0∞} (hg : ∀ w, g w ≤ 1) (h : p.Small (fun w => X w ∧ ¬ E w) g c)
    (hE : mean (unif (Draws S)) (fun w => ind (p.Knows w ∧ E w)) ≤ ε * mean (unif (Draws S)) fun w => ind (p.Knows w)) :
    p.Small X g (c + ε) := by
  rw [Small, add_mul]
  refine le_trans ?_ (add_le_add h hE)
  rw [← mean_add]
  refine mean_mono _ fun w _ => ?_
  by_cases e : E w
  · exact (mul_le_mul' (ind_mono fun a => ⟨a.1, e⟩) (hg w)).trans ((mul_one _).le.trans le_add_self)
  · exact (mul_le_mul_left (ind_mono fun a => ⟨a.1, a.2, e⟩) _).trans le_self_add

/-- A public draw with a rare bad value. -/
theorem Small.draw {β : Type} (q : PMF β) {X : Draws S → Prop} {g : β → Draws S → ℝ≥0∞} {Bad : β → Prop} {c ε : ℝ≥0∞}
    (hg : ∀ b w, g b w ≤ 1) (h : ∀ b ∈ q.support, ¬ Bad b → p.Small X (g b) c) (hB : mean q (fun b => ind (Bad b)) ≤ ε) :
    p.Small X (fun w => mean q fun b => g b w) (c + ε) := by
  simp only [Small, ← mean_mul q]
  rw [mean_comm]
  refine (mean_mono q (g' := fun b => (c + ind (Bad b)) * mean (unif (Draws S)) fun w => ind (p.Knows w)) fun b hb => ?_).trans ?_
  · by_cases e : Bad b
    · exact (small_one (hg b)).trans (by rw [ind_pos e]; gcongr; exact le_add_self)
    · exact (h b hb e).trans (by gcongr; exact le_self_add)
  · rw [mean_mul_const, mean_add, mean_const]; gcongr
end Pub
end RobustTools.Proof.Commit
