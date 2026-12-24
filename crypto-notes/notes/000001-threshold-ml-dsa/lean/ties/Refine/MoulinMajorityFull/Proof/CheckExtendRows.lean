import Refine.MoulinMajorityFull.Proof.CheckField
import Rust.MoulinMajorityFull.Funs.EngineCheck
open Moulin
open moulin_majority_full.ring.integer
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)

def Mid {α β : Type} (R S : α → β → Prop) (c : ℕ) (l : List α) (n : ℕ) (f g : ℕ → β) : Prop :=
  Tab (fun x (i : ℕ) => if i < c then R x (f i) else S x (g i)) l n id
section
variable {α β : Type} {R S : α → β → Prop} {l : List α} {n c : ℕ} {f g : ℕ → β}
theorem Mid.start (h : Tab S l n g) : Mid R S 0 l n f g := ⟨h.1, fun i hi => by simpa using h.2 i hi⟩
theorem Mid.stop (h : Mid R S n l n f g) : Tab R l n f :=
  ⟨h.1, fun i hi => by have := h.2 i hi; simpa [show i < n from h.1 ▸ hi] using this⟩
theorem Mid.now (h : Mid R S c l n f g) (hc : c < l.length) : S l[c] (g c) := by simpa using h.2 c hc
theorem Mid.next (h : Mid R S c l n f g) {x : α} (hx : R x (f c)) : Mid R S (c + 1) (l.set c x) n f g := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  have hj' : j < l.length := by simpa using hj
  have := h.2 j hj'
  rw [List.getElem_set]
  by_cases e : c = j
  · subst e; simpa using hx
  · rw [if_neg e]
    by_cases d : j < c
    · simpa [d, show j < c + 1 by omega] using this
    · simpa [d, show ¬ j < c + 1 by omega] using this
end
variable [X : MoulinMajority.Rust.Ext] {L : Usize} {k : ℕ} {root : ring.integer.Held} {ρ : Fp}

theorem twist_spec (laws : ring.HeldLaws X) {a : check.Row L} {f : ℕ → Fp} (ha : RowIs k a f) (hr : Near 1 root ρ)
    (hk : k ≤ 32) : check.twist a root ⦃ r => RowIs 1 r fun c => f c * ρ ⦄ := by
  unfold check.twist check.twist_loop
  refine span_loop _ (fun c (r : check.Row L) => Mid (Near 1) (Near k) c r.held.val L.val (fun c => f c * ρ) f) _ _ _ _
    (by simp) (Mid.start ha) ?_ ?_
  · intro i it it' s _ hi e h
    simp only [check.twist_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have hx : Near k x (f i.val) := ex ▸ h.now _
    step as ⟨t, ht⟩
    step as ⟨a1, e1⟩
    exact ⟨_, rfl, by simpa [e1] using h.next ht⟩
  · intro it it' s e h
    simp only [check.twist_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h.stop⟩

theorem split_spec (laws : ring.HeldLaws X) {a b : check.Row L} {f g : ℕ → Fp} (ha : RowIs k a f) (hb : RowIs k b g)
    (hr : Near 1 root ρ) (hk : k ≤ 32) : check.split a b root ⦃ r =>
      RowIs (k + 1) r.1 (fun c => f c + g c * ρ) ∧ RowIs (k + 1) r.2 fun c => f c - g c * ρ ⦄ := by
  unfold check.split check.split_loop
  refine span_loop _ (fun c (r : check.Row L × check.Row L) =>
    Mid (Near (k + 1)) (Near k) c r.1.held.val L.val (fun c => f c + g c * ρ) f ∧
    Mid (Near (k + 1)) (Near k) c r.2.held.val L.val (fun c => f c - g c * ρ) g) _ _ _ _
    (by simp) ⟨Mid.start ha, Mid.start hb⟩ ?_ ?_
  · rintro i it it' ⟨p, q⟩ _ hi e ⟨h1, h2⟩
    simp only [check.split_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have hx : Near k x (f i.val) := ex ▸ h1.now _
    step as ⟨y, ey⟩
    have hy : Near k y (g i.val) := ey ▸ h2.now _
    step with held_times laws hy hr hk as ⟨t, ht⟩
    step with held_add hx ht as ⟨u, hu⟩
    step as ⟨a1, e1⟩
    step with held_sub hx ht as ⟨v, hv⟩
    step as ⟨a2, e2⟩
    exact ⟨_, rfl, by simpa [e1] using h1.next hu, by simpa [e2] using h2.next hv⟩
  · rintro it it' ⟨p, q⟩ e ⟨h1, h2⟩
    simp only [check.split_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1.stop, h2.stop⟩

theorem loop0_spec (laws : ring.HeldLaws X) {low high : Slice (check.Row L)} (half : Usize) {a b : ℕ → ℕ → Fp}
    (ha : Tab (RowIs k) low.val half.val a) (hb : Tab (RowIs k) high.val half.val b) (hr : Near 1 root ρ) (hk : k ≤ 32) :
    check.Extension.extend_loop0 ⟨0#usize, half⟩ low high root ⦃ r =>
      Tab (RowIs (k + 1)) r.1.val half.val (fun j c => a j c + b j c * ρ) ∧
      Tab (RowIs (k + 1)) r.2.val half.val fun j c => a j c - b j c * ρ ⦄ := by
  unfold check.Extension.extend_loop0
  refine span_loop _ (fun j (r : Slice (check.Row L) × Slice (check.Row L)) =>
    Mid (RowIs (k + 1)) (RowIs k) j r.1.val half.val (fun j c => a j c + b j c * ρ) a ∧
    Mid (RowIs (k + 1)) (RowIs k) j r.2.val half.val (fun j c => a j c - b j c * ρ) b) _ _ _ _
    (by simp) ⟨Mid.start ha, Mid.start hb⟩ ?_ ?_
  · rintro i it it' ⟨p, q⟩ _ hi e ⟨h1, h2⟩
    have l1 := h1.1; have l2 := h2.1
    simp only [check.Extension.extend_loop0.body, e, bind_tc_ok]
    step as ⟨x, bx, ex, ebx⟩
    have hx : RowIs k x (a i.val) := ex ▸ h1.now _
    step as ⟨y, by', ey, eby⟩
    have hy : RowIs k y (b i.val) := ey ▸ h2.now _
    step with split_spec laws hx hy hr hk as ⟨u, v, hu, hv⟩
    exact ⟨_, rfl, by simpa [ebx] using h1.next hu, by simpa [eby] using h2.next hv⟩
  · rintro it it' ⟨p, q⟩ e ⟨h1, h2⟩
    simp only [check.Extension.extend_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1.stop, h2.stop⟩

theorem loop1_spec (laws : ring.HeldLaws X) {low high : Slice (check.Row L)} {roots : Slice ring.integer.Held} (half : Usize)
    {a b : ℕ → ℕ → Fp} {w : ℕ → Fp} (ha : Tab (RowIs k) low.val half.val a) (hb : Tab (RowIs k) high.val half.val b)
    (hr : Tab (Near 1) roots.val half.val w) (hk : k ≤ 32) :
    check.Extension.extend_loop1 ⟨0#usize, half⟩ low high roots ⦃ r =>
      Tab (RowIs (k + 1)) r.1.val half.val (fun j c => a j c + b j c * w j) ∧
      Tab (RowIs (k + 1)) r.2.val half.val fun j c => a j c - b j c * w j ⦄ := by
  unfold check.Extension.extend_loop1
  refine span_loop _ (fun j (r : Slice (check.Row L) × Slice (check.Row L)) =>
    Mid (RowIs (k + 1)) (RowIs k) j r.1.val half.val (fun j c => a j c + b j c * w j) a ∧
    Mid (RowIs (k + 1)) (RowIs k) j r.2.val half.val (fun j c => a j c - b j c * w j) b) _ _ _ _
    (by simp) ⟨Mid.start ha, Mid.start hb⟩ ?_ ?_
  · rintro i it it' ⟨p, q⟩ _ hi e ⟨h1, h2⟩
    have l1 := h1.1; have l2 := h2.1
    simp only [check.Extension.extend_loop1.body, e, bind_tc_ok]
    step as ⟨x, bx, ex, ebx⟩
    have hx : RowIs k x (a i.val) := ex ▸ h1.now _
    step as ⟨y, by', ey, eby⟩
    have hy : RowIs k y (b i.val) := ey ▸ h2.now _
    step with tab_slice roots i hr hi as ⟨z, hz⟩
    step with split_spec laws hx hy hz hk as ⟨u, v, hu, hv⟩
    exact ⟨_, rfl, by simpa [ebx] using h1.next hu, by simpa [eby] using h2.next hv⟩
  · rintro it it' ⟨p, q⟩ e ⟨h1, h2⟩
    simp only [check.Extension.extend_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1.stop, h2.stop⟩
end Refine.MoulinMajorityFull.Check
