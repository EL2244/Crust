import Ml87.Glaze.Centred.Proof.Plants.NamesReads
-- A copy of `Glaze.Centred.Proof.Plants.NamesPairs` at the constants of ML-DSA-87.
/-! # The name of a key: the points of the pair keys under a new name -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)}
variable {σ : Type} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {H : (x : Ext D R) → σ → PMF (x.Ans × σ)} {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n₀ : Numbers}
  {Qr Q n : ℕ} {X : Fin R → Full Γ} {κ : Fin R → PairKeys Γ.ρ} {m m' : Mach π D R} {b b' : Notes π Γ.ρ} {TL TR TL' TR' : Table π Γ R₀}
variable {o : σ} {W : Safe π Γ R₀ × σ → ℝ≥0∞} {sid kid : Dig} {root : Party Γ.ρ × Party Γ.ρ → Dig} {T : Table π Γ R₀} {x x' : Party Γ.ρ × Party Γ.ρ}

variable (C sid kid root) in
/-- The point of the key of a pair. -/
def spot (x : Party Γ.ρ × Party Γ.ρ) : Low π Γ R₀ :=
  if x.1 ∈ C ∨ x.2 ∈ C then .pub (.pair kid {x.1, x.2} (root (if x.1 ∈ C then x.swap else x))) else .cell sid (.pair kid {x.1, x.2})
variable (C) in
def Valid (x : Party Γ.ρ × Party Γ.ρ) : Prop := x.1 ≤ x.2 ∧ ¬ (x.1 ∈ C ∧ x.2 ∈ C)
def asPair : (y : Low π Γ R₀) → B32 → Option y.Ans | .pub (.pair ..), v => some v | .cell _ (.pair ..), v => some v | _, _ => none
variable (C sid kid root) in
/-- The table that holds `f` at these points. -/
def tab (T : Table π Γ R₀) (f : Party Γ.ρ × Party Γ.ρ → Option B32) : Table π Γ R₀ := fun y =>
  (anyOf fun x => Valid C x ∧ spot C sid kid root x = y).elim (T y) fun x => (f x).bind (asPair y)
theorem spot_inj (a : Valid C x) (a' : Valid C x') (e : spot (π := π) (R₀ := R₀) C sid kid root x = spot C sid kid root x') : x = x' := by
  have g : ({x.1, x.2} : Finset _) = {x'.1, x'.2} := by
    let grp : Low π Γ R₀ → Finset (Party Γ.ρ) := fun | .pub (.pair _ G _) | .cell _ (.pair _ G) => G | _ => ∅
    have g (x) : grp (spot C sid kid root x) = {x.1, x.2} := by unfold spot; split <;> rfl
    rw [← g, e, g]
  have m (c) : c = x.1 ∨ c = x.2 ↔ c = x'.1 ∨ c = x'.2 := by simpa using Finset.ext_iff.1 g c
  have := (m x.1).1 (.inl rfl); have := (m x.2).1 (.inr rfl); have := (m x'.1).2 (.inl rfl); have := (m x'.2).2 (.inr rfl)
  have := a.1; have := a'.1
  simp only [Prod.ext_iff, Fin.ext_iff, Fin.le_def] at *; omega
theorem tab_spot (a : Valid C x) (f) : tab C sid kid root T f (spot C sid kid root x) = (f x).bind (asPair _) := by
  rw [tab, Keys.anyOf_eq (a := x) ⟨a, rfl⟩ fun _ c => spot_inj c.1 a c.2]; rfl
theorem tab_at {y} (a : Valid C x ∧ spot C sid kid root x = y) (f) : tab C sid kid root T f y = (f x).bind (asPair y) := a.2 ▸ tab_spot a.1 f
theorem tab_off {y} (h : ∀ x, Valid C x → spot C sid kid root x ≠ y) (f) : tab C sid kid root T f y = T y := by
  rw [tab, Keys.anyOf_none.2 fun x c => h x c.1 c.2]; rfl
theorem spot_forms (x) : (∃ G w, spot (π := π) (R₀ := R₀) C sid kid root x = .pub (.pair kid G w)) ∨ ∃ G, spot (π := π) (R₀ := R₀) C sid kid root x = .cell sid (.pair kid G) := by
  unfold spot; split
  exacts [.inl ⟨_, _, rfl⟩, .inr ⟨_, rfl⟩]
/-- Level 4 may read these points early. -/
theorem fill_pairs (blind : Blind W) (free : ∀ x, T (spot C sid kid root x) = none) :
    W ((b, T), o) = mean (Common.unif (PairKeys Γ.ρ)) fun K => W ((b, tab C sid kid root T fun x => some (K x.1 x.2)), o) := by
  have := fill (fun T => W ((b, T), o)) (tab C sid kid root T) fun f x e => by
    by_cases a : Valid C x
    · have up (v) : tab C sid kid root T (update f x (some v)) = update (tab C sid kid root T f) (spot C sid kid root x) (asPair _ v) := funext fun y => by
        by_cases c : y = spot C sid kid root x
        · subst c; rw [update_self, tab_spot a, update_self]; rfl
        · rw [update_of_ne c, tab, tab]
          rcases g : anyOf fun x => Valid C x ∧ spot C sid kid root x = y with _ | x'
          · rfl
          · exact congrArg (Option.bind · _) (update_of_ne (fun d => c (by rw [← (Keys.anyOf_spec g).2, d])) ..)
      have none : tab C sid kid root T f (spot C sid kid root x) = none := by rw [tab_spot a, e]; rfl
      simp only [up]
      generalize tab C sid kid root T f = T' at none ⊢
      obtain ⟨G, w, c⟩ | ⟨G, c⟩ := spot_forms (π := π) (R₀ := R₀) (C := C) (sid := sid) (kid := kid) (root := root) x <;> rw [c] at none ⊢
      · rw [blind (.pub (.pair kid G w)) (by simp), ro_none _ none, mean_map]; rfl
      · rw [blind (.cell sid (.pair kid G)) (by simp), ro_none _ none, mean_map]; rfl
    · refine (mean_const ..).symm.trans (congrArg _ (funext fun v => congrArg (fun T => W ((b, T), o)) (funext fun y => ?_)))
      rw [tab, tab]
      rcases g : anyOf fun x => Valid C x ∧ spot C sid kid root x = y with _ | x'
      · rfl
      · exact congrArg (Option.bind · _) (update_of_ne (fun d => a (by rw [← d]; exact (Keys.anyOf_spec g).1)) ..).symm
  rw [show tab C sid kid root T (fun _ => none) = T from funext fun y => by
    rw [tab]
    rcases g : anyOf fun x => Valid C x ∧ spot C sid kid root x = y with _ | x'
    exacts [rfl, ((Keys.anyOf_spec g).2 ▸ free x').symm]] at this
  exact this.trans (mean_unif_congr (Equiv.curry ..) fun K : PairKeys Γ.ρ => W ((b, tab C sid kid root T fun x => some (K x.1 x.2)), o))
theorem spot_mixed {i l} (hi : i ∉ C) (hl : l ∈ C) : Valid C (min i l, max i l) ∧
    spot (π := π) (R₀ := R₀) C sid kid root (min i l, max i l) = .pub (.pair kid {i, l} (root (i, l))) := by
  rcases le_total i l with h | h <;> simp [spot, Valid, h, hi, hl, pair_comm]
theorem spot_hidden {i l} (hi : i ∉ C) (hl : l ∉ C) : Valid C (min i l, max i l) ∧
    spot (π := π) (R₀ := R₀) C sid kid root (min i l, max i l) = .cell sid (.pair kid {i, l}) := by
  rcases le_total i l with h | h <;> simp [spot, Valid, h, hi, hl, pair_comm]
variable {K : PairKeys Γ.ρ} {k : Fin R}
theorem shows_pair (sub : C ⊆ U.1) {l} (hl : l ∈ C) (i) : ((shows C U (rekey X fun _ => K) k).2.2 l).map (·.2 i) = some (K (min i l) (max i l)) := by
  simp only [shows, early, if_pos (sub hl), if_pos hl, Option.map_some]; rw [min_comm, max_comm]; rfl
theorem paired_some (sub : C ⊆ U.1) {G w v} (h : paired (π := π) C kid (shows C U (rekey X fun _ => K) k) root (.pair kid G w) = some v) :
    ∃ i ∉ C, ∃ l ∈ C, G = {i, l} ∧ w = root (i, l) ∧ v = K (min i l) (max i l) := by
  obtain ⟨p, c, d⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨-, c₁, c₂, c₃, c₄⟩ := Keys.anyOf_spec c
  exact ⟨p.1, c₁, p.2, c₂, c₃, c₄, Option.some.inj (d.symm.trans (shows_pair sub c₂ p.1))⟩
theorem paired_mixed (sub : C ⊆ U.1) {i l} (hi : i ∉ C) (hl : l ∈ C) :
    paired (π := π) C kid (shows C U (rekey X fun _ => K) k) root (.pair kid {i, l} (root (i, l))) = some (K (min i l) (max i l)) := by
  simp only [paired]
  rw [Keys.anyOf_eq (a := (i, l)) ⟨trivial, hi, hl, rfl, rfl⟩ fun p c => ?_]
  · exact shows_pair sub hl i
  · have m (a) : a = i ∨ a = l ↔ a = p.1 ∨ a = p.2 := by simpa using Finset.ext_iff.1 c.2.2.2.1 a
    exact Prod.ext (((m p.1).2 (.inl rfl)).resolve_right fun d => c.2.1 (d ▸ hl)) (((m p.2).2 (.inr rfl)).resolve_left fun d => hi (d ▸ c.2.2.1))
theorem paired_off {e : Early Γ.ρ} {y : Ora₅ π Γ.ρ} (h : paired C kid e root y ≠ none) : ∃ p : Party Γ.ρ × Party Γ.ρ, y = .pair kid {p.1, p.2} (root p) := by
  cases y <;> try exact (h rfl).elim
  obtain ⟨v, h⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨p, c, -⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rfl, -, -, rfl, rfl⟩ := Keys.anyOf_spec c
  exact ⟨p, rfl⟩
theorem paired_open {e : Early Γ.ρ} : b.Open C R₀ (.put (Γ.ρ.N ^ 2) (paired C kid e root)) := by
  refine ⟨(Set.encard_le_encard (t := (fun p : Party Γ.ρ × Party Γ.ρ => Ora₅.pair kid {p.1, p.2} (root p)) '' Set.univ) fun y h => ?_).trans
    ((Set.encard_image_le ..).trans (by simp [sq])), fun y h => ?_⟩ <;> obtain ⟨p, rfl⟩ := paired_off h
  exacts [⟨p, trivial, rfl⟩, rfl]
/-- The early reads of level 4 beside the values that level 5 writes. -/
theorem twin_paired (sub : C ⊆ U.1) (tw : Twin TL TR) :
    Twin (tab C sid kid root TL fun x => some (K x.1 x.2)) (written (paired C kid (shows C U (rekey X fun _ => K) k) root) TR) := fun y hy => by
  by_cases c : ∃ x, Valid C x ∧ spot C sid kid root x = y
  · obtain ⟨⟨i, l⟩, a, rfl⟩ := c
    rw [tab_spot a]
    have e : min i l = i ∧ max i l = l := ⟨min_eq_left a.1, max_eq_right a.1⟩
    by_cases hi : i ∈ C <;> by_cases hl : l ∈ C
    · exact (a.2 ⟨hi, hl⟩).elim
    · have := (spot_mixed (π := π) (R₀ := R₀) (sid := sid) (kid := kid) (root := root) hl hi).2
      rw [min_comm, max_comm, e.1, e.2] at this
      rw [this, written, paired_mixed sub hl hi, min_comm, max_comm, e.1, e.2]; rfl
    · have := (spot_mixed (π := π) (R₀ := R₀) (sid := sid) (kid := kid) (root := root) hi hl).2
      rw [e.1, e.2] at this
      rw [this, written, paired_mixed sub hi hl, e.1, e.2]; rfl
    · exact (hy (by simp [spot, hi, hl, Apart])).elim
  · rw [tab_off fun x a d => c ⟨x, a, d⟩, tw y hy]
    rcases y with y | _ | _ | _
    any_goals rfl
    rw [written, show paired C kid _ root y = none from by_contra fun d => ?_, Option.none_or]
    obtain ⟨p, rfl⟩ := paired_off d
    obtain ⟨v, d⟩ := Option.ne_none_iff_exists'.1 d
    obtain ⟨i, hi, l, hl, g, w, -⟩ := paired_some sub d
    exact c ⟨_, (spot_mixed (π := π) (R₀ := R₀) (sid := sid) (kid := kid) (root := root) hi hl).1, (spot_mixed hi hl).2.trans (by rw [g, w])⟩

end Glaze.Game.Generated.Plants.Naming
