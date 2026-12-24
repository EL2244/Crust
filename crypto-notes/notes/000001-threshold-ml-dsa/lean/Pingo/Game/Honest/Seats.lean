import Pingo.Game.Honest.Can
import Pingo.Seeds.Main

/-! # Pingo, an honest run: seats, trees and the toss -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common
variable {Γ : Family} {Q σ M : Type} {R : Q → Type}

/-! ## Seats and turns -/
theorem turns_le (j : Place Γ) : 0 < Γ.turns ∧ Γ.turns ≤ Γ.row.T := by
  have := j.pos; unfold Family.turns; split_ifs <;> omega
theorem seat_inj (h : Γ.row.active ≤ Γ.row.T) (j : Place Γ) (n : ℕ) : Injective (Γ.seat j n) := fun a a' e => by
  have e : (n % Γ.turns + a) % Γ.row.T = (n % Γ.turns + a') % Γ.row.T := congrArg Fin.val e
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ e) (a.2.trans_le h) (a'.2.trans_le h))
theorem turnOf_val (j : Place Γ) (b : Serial) : (turnOf j b).val = b % Γ.turns :=
  Nat.mod_eq_of_lt ((Nat.mod_lt _ (turns_le j).1).trans_le (turns_le j).2)
theorem seat_turnOf (i j : Place Γ) (b : Serial) : Γ.seat i (turnOf j b) = Γ.seat i b := by
  funext a; simp only [Family.seat, turnOf_val, Nat.mod_mod]
theorem active_turnOf (i j : Place Γ) (b : Serial) : Γ.Active (turnOf j b) i ↔ Γ.Active b i := by
  simp only [Family.Active, seat_turnOf]
theorem team_turnOf (L : Layout Γ) (j : Place Γ) (b : Serial) : L.team (turnOf j b) = L.team b := by
  simp only [Layout.team, Family.actives, active_turnOf]
theorem uses_turnOf (L : Layout Γ) (j : Place Γ) {b : Serial} (h : b < L.blocks) : L.Uses (turnOf j b) := by
  rw [Layout.Uses, turnOf_val]; exact ⟨Nat.mod_lt _ (turns_le j).1, (Nat.mod_le _ _).trans_lt h⟩
theorem active_seat (j : Place Γ) (n : ℕ) (a : Slot Γ) : Γ.Active n (Γ.seat j n a) := ⟨a, rfl⟩
theorem mem_actives {n : ℕ} {j : Place Γ} : j ∈ Γ.actives n ↔ Γ.Active n j := by simp [Family.actives]
theorem actives_eq (j : Place Γ) (n : ℕ) : Γ.actives n = univ.image (Γ.seat j n) := by
  ext i; simp only [mem_actives, mem_image, mem_univ, true_and]; rfl
theorem sum_actives [AddCommMonoid M] (h : Γ.row.active ≤ Γ.row.T) (j : Place Γ) (n : ℕ) (f : Place Γ → M) :
    ∑ i ∈ Γ.actives n, f i = ∑ a, f (Γ.seat j n a) := by
  rw [actives_eq j, sum_image fun _ _ _ _ e => seat_inj h j n e]
theorem keepers_seat (h : Γ.row.active ≤ Γ.row.T) (j : Place Γ) (n : ℕ) (a : Slot Γ) : Γ.seat j n a ∈ Γ.keepers n ↔ Keeps a := by
  simp only [Family.keepers, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨a', k, e⟩ => seat_inj h j n e ▸ k, fun k => ⟨a, k, rfl⟩⟩
theorem mem_group (L : Layout Γ) (j : Place Γ) (U : Sets Γ.row.T Γ.row.f) : L.S j ∈ L.group U ↔ j ∉ U.1 := by
  simp [Layout.group, Seeds.group]

/-! ## Pieces that a signer holds -/
section Pieces
variable {T f : ℕ} {X Y : Type}
/-- The two lists agree at the sets without `j`. -/
def Agree (j : Fin T) (r r' : Sets T f → X) : Prop := ∀ U, j ∉ U.1 → r U = r' U
variable {j : Fin T} {r r' : Sets T f → X}
theorem Agree.map (h : Agree j r r') (φ : X → Y) : Agree j (fun U => φ (r U)) fun U => φ (r' U) := fun U e => congrArg φ (h U e)
theorem Agree.without [Zero X] (h : Agree j r r') : without j r = without j r' := funext fun U => by
  unfold Pingo.without; split_ifs with e; exacts [rfl, h U e]
theorem Agree.other [Zero X] (h : Agree j r r') (i : Fin T) : Agree j (Pingo.without i r) (Pingo.without i r') := fun U e => by
  unfold Pingo.without; rw [h U e]
theorem Agree.point {K : Type} [Field K] {r r' : Sets T f → K} (h : Agree j r r') (π : Places T K) : π.point r j = π.point r' j :=
  sum_congr rfl fun U e => by rw [h U (mem_filter.1 e).2]
theorem pads_across {G : Type} [AddCommGroup G] (A : Finset (Place Γ)) (j : Place Γ) (m : Place Γ → Place Γ → G)
    (s : ∀ l l', m l l' = m l' l) : Seeds.pads A (across j (m j)) j = Seeds.pads A m j :=
  sum_congr rfl fun l _ => by
    split_ifs with e e'
    · simp [across]
    · rw [across, if_neg e'.ne, s]
    · rfl
theorem sum_pads {G : Type} [AddCommGroup G] (A : Finset (Fin T)) (m : Fin T → Fin T → G) : ∑ j ∈ A, Seeds.pads A m j = 0 := by
  have e : ∀ j l : Fin T, (if j < l then m j l else if l < j then -m l j else 0) =
      (if j < l then m j l else 0) - (if l < j then m l j else 0) := fun j l => by
    split_ifs with a b
    · exact absurd b a.not_gt
    all_goals simp
  simp only [Seeds.pads, e, sum_sub_distrib]
  rw [sum_comm (s := A) (t := A) (f := fun j l => if l < j then m l j else 0), sub_self]
end Pieces

/-! ## The toss -/
theorem coefficients_pass (h : Γ.row.f + 1 ≤ Γ.row.T) (p : Sets Γ.row.T Γ.row.f → F) (j : Place Γ) :
    Seeds.Passes Γ.places (coefficients (Γ.places.point p)) j (Γ.places.point p j) := by
  obtain ⟨d, -, e, -⟩ := Seeds.onePolynomial _ _ F Γ.places p
  have c : #{j : Place Γ | j.val ≤ Γ.row.f} = Γ.row.f + 1 := by
    rw [← card_map Fin.valEmbedding, ← card_range (Γ.row.f + 1)]
    congr 1; ext n; simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨a, x, y⟩ => by omega, fun x => ⟨⟨n, by omega⟩, by simp; omega, rfl⟩⟩
  have k : Seeds.poly Γ.places p = Lagrange.interpolate {j : Place Γ | j.val ≤ Γ.row.f} Γ.places.x (Γ.places.point p) :=
    Lagrange.eq_interpolate_of_eval_eq _ Γ.places.inj.injOn
      (by rw [c]; exact d.trans_lt (by exact_mod_cast Nat.lt_succ_self _)) fun i _ => e i
  have : coefficients (Γ.places.point p) = Seeds.coeffs Γ.places p := funext fun k' => by rw [coefficients, ← k]; rfl
  rw [this]; exact (Seeds.fixes _ _ F Γ.places p).1 j

/-! ## Trees -/
section Trees
variable (node : ℕ → Dig → Dig → Dig) (leaf : ℕ → Dig)
def treeOf : (d p : ℕ) → Dig
  | 0, p => leaf p
  | d + 1, p => node p (treeOf d (2 * p)) (treeOf d (2 * p + 1))
def pathOf : (n d p : ℕ) → List Dig
  | 0, _, _ => []
  | n + 1, d, p => treeOf node leaf d (p ^^^ 1) :: pathOf n (d + 1) (p / 2)
def climbOf : (p : ℕ) → Dig → List Dig → Dig
  | _, x, [] => x
  | p, x, y :: l => climbOf (p / 2) (if p % 2 = 0 then node (p / 2) x y else node (p / 2) y x) l
theorem length_pathOf (n d p : ℕ) : (pathOf node leaf n d p).length = n := by
  induction n generalizing d p with
  | zero => rfl
  | succ n ih => simp [pathOf, ih]
theorem climb_path (n d p : ℕ) : climbOf node p (treeOf node leaf d p) (pathOf node leaf n d p) = treeOf node leaf (d + n) (p / 2 ^ n) := by
  induction n generalizing d p with
  | zero => simp [pathOf, climbOf]
  | succ n ih =>
    have e : (if p % 2 = 0 then node (p / 2) (treeOf node leaf d p) (treeOf node leaf d (p ^^^ 1))
        else node (p / 2) (treeOf node leaf d (p ^^^ 1)) (treeOf node leaf d p)) = treeOf node leaf (d + 1) (p / 2) := by
      rw [treeOf]; split_ifs with h
      · rw [Nat.xor_one_of_even (Nat.even_iff.2 h), show 2 * (p / 2) = p by omega]
      · rw [Nat.xor_one_of_odd (Nat.odd_iff.2 (by omega)), show 2 * (p / 2) + 1 = p by omega, show 2 * (p / 2) = p - 1 by omega]
    rw [pathOf, climbOf, e, ih, Nat.div_div_eq_div_mul, pow_succ', Nat.add_right_comm, Nat.add_assoc]
variable {node} {H : Rel Q R σ} {s : σ} {call : ℕ → Dig → Dig → Prog Q R Dig} (h : ∀ p x y, Gives H (call p x y) s (node p x y))
include h
theorem gives_tree (d p : ℕ) : Gives H (tree call leaf d p) s (treeOf node leaf d p) := by
  induction d generalizing p with
  | zero => exact .pure _
  | succ d ih => exact (ih _).bind ((ih _).bind (h _ _ _))
theorem gives_path (n d p : ℕ) : Gives H (path call leaf n d p) s (pathOf node leaf n d p) := by
  induction n generalizing d p with
  | zero => exact .pure _
  | succ n ih => exact (gives_tree leaf h _ _).bind ((ih _ _).bind (.pure _))
theorem gives_climb (p : ℕ) (x : Dig) (l : List Dig) : Gives H (climb call p x l) s (climbOf node p x l) := by
  induction l generalizing p x with
  | nil => exact .pure _
  | cons y l ih =>
    rw [climb, climbOf]; split_ifs
    · exact (h _ _ _).bind (ih _ _)
    · exact (h _ _ _).bind (ih _ _)
end Trees
/-- The path of leaf `k` leads to the root. -/
theorem climb_root (node : ℕ → Dig → Dig → Dig) (L : Layout Γ) (y : Serial → Dig) {k : Serial} (h : k < L.size) :
    climbOf node (2 ^ L.depth + k) (y k) (pathOf node (placed L y) L.depth 0 (2 ^ L.depth + k)) = treeOf node (placed L y) L.depth 1 := by
  have e : y k = treeOf node (placed L y) 0 (2 ^ L.depth + k) := by
    rw [treeOf, placed, dif_pos (by simpa using h)]; simp
  have k' : k.val < 2 ^ L.depth := (show k.val < L.size.val from h).trans_le (Nat.le_pow_clog one_lt_two _)
  rw [e, climb_path, Nat.zero_add, show (2 ^ L.depth + k.val) / 2 ^ L.depth = 1 by
    rw [Nat.add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt k']]
end Pingo.Honest
