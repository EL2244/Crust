import MoulinCores.Proof.Late.Steps

/-! # The relation between the two forms of the code on cells -/
noncomputable section
namespace MoulinCores.Late
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {N : Counts} (key : Key)

/-- The cells that both forms read alike. -/
def Cell.Shared : Cell p → Prop
  | .x _ | .coin _ | .core .. | .noi .. => True
  | _ => False

/-- The table `T` of the first form against the table `T'` of the late form. -/
structure Swapped (s : Pub p) (T T' : Cells p) : Prop where
  same : ∀ z : Cell p, z.Shared → T z = T' z
  xs : ∀ n, s.seen.covers n ≠ none → T (.x n) ≠ none
  cores : ∀ b, s.seen.births b ≠ none → T (s.blockCell b) ≠ none
  late : ∀ a ∈ s.seen.begun, (∀ b, T (s.coreCell a b) ≠ none) ∧
    ∃ v v', T (.dit a) = some v ∧ T' (.arc a) = some v' ∧ v'.w = v.w + s.gap a (s.held T a)
  early : ∀ a, a ∉ s.seen.begun → T' (.arc a) = none ∧ T (.dit a) = T' (.dit a) ∧ (a ∉ s.seen.bared → T (.dit a) = none)
  hid : ∀ a κ c D, s.seen.masks a = some (κ, c, D) → ∃ x v, T (s.xCell a) = some x ∧ T (.hid κ) = some v ∧
    D = s.stat key a x.x c + (∑ U, s.known κ U + v.f)
  fresh : ∀ κ, κ ∉ s.seen.spentKits → T (.hid κ) = none
  agreed : ∀ a v, s.seen.agreed a = some v → s.seen.masks a = some (v.kit, v.chal, v.mask)

variable {key} {s : Pub p} {T T' : Cells p}
theorem update_keep {z y : Cell p} {v : Val p} (hz : T z = none) (hy : T y ≠ none) : update T z (some v) y = T y :=
  update_of_ne (fun e => hy (by rw [e]; exact hz)) _ _
theorem held_update {z : Cell p} {v : Val p} {a : Name} (hz : T z = none) (h : ∀ b, T (s.coreCell a b) ≠ none) :
    s.held (update T z (some v)) a = s.held T a := funext fun b => by simp only [Pub.held, update_keep hz (h b)]
theorem held_off {z : Cell p} {v : Val p} {a : Name} (hz : ¬ z.Shared) : s.held (update T z (some v)) a = s.held T a :=
  funext fun b => by
    have : s.coreCell a b ≠ z := fun e => hz (e ▸ trivial)
    simp only [Pub.held, update_of_ne this]

namespace Swapped
variable (h : Swapped key s T T')
include h
theorem held_eq (a : Name) : s.held T' a = s.held T a := funext fun b => by
  simp only [Pub.held]; rw [h.same (s.coreCell a b) trivial]
/-- A new shared cell. -/
theorem update_shared {z : Cell p} (hz : z.Shared) (h0 : T z = none) (v : Val p) :
    Swapped key s (update T z (some v)) (update T' z (some v)) := by
  have ne {y : Cell p} (hy : ¬ y.Shared) : y ≠ z := fun e => hy (e ▸ hz)
  refine { h with same := fun y hy => ?_, xs := fun n t => update_ne_none (h.xs n t), cores := fun b t => update_ne_none (h.cores b t)
                  late := fun a t => ?_, early := fun a t => ?_, hid := fun a κ c D e => ?_, fresh := fun κ t => ?_ }
  · by_cases e : y = z
    · subst e; simp
    · rw [update_of_ne e, update_of_ne e, h.same y hy]
  · obtain ⟨h1, u, u', h2, h3, h4⟩ := h.late a t
    refine ⟨fun b => update_ne_none (h1 b), u, u', ?_, ?_, ?_⟩
    · rwa [update_of_ne (ne (by simp [Cell.Shared]))]
    · rwa [update_of_ne (ne (by simp [Cell.Shared]))]
    · rwa [held_update h0 h1]
  · simpa only [update_of_ne (ne (y := .arc a) (by simp [Cell.Shared])), update_of_ne (ne (y := .dit a) (by simp [Cell.Shared]))]
      using h.early a t
  · obtain ⟨x, u, h1, h2, h3⟩ := h.hid a κ c D e
    exact ⟨x, u, by rwa [update_keep h0 (by simp [h1])], by rwa [update_keep h0 (by simp [h2])], h3⟩
  · rw [update_of_ne (ne (by simp [Cell.Shared]))]; exact h.fresh κ t
/-- Both forms read a shared cell. -/
theorem read {z : Cell p} (hz : z.Shared) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Swapped key s r.2 r'.2 ∧ r.2 z ≠ none ∧ ∀ y, T y ≠ none → r.2 y = T y) 1 0
      (lawWith (ro (Cell.law key)) (cell z) T) (lawWith (ro (Cell.law key)) (cell z) T') := by
  rcases e : T z with _ | v
  · rw [cell_none key e, cell_none key (h.same z hz ▸ e)]
    exact coupled_maps _ fun v _ => ⟨rfl, h.update_shared hz e v, by simp, fun y hy => update_keep e hy⟩
  · rw [cell_some key e, cell_some key (h.same z hz ▸ e)]
    exact Coupled.pure ⟨rfl, h, by simp [e], fun _ _ => rfl⟩
theorem touch {z : Cell p} (hz : z.Shared) :
    Coupled (fun r r' => Swapped key s r.2 r'.2 ∧ r.2 z ≠ none ∧ ∀ y, T y ≠ none → r.2 y = T y) 1 0
      (lawWith (ro (Cell.law key)) (Late.touch z) T) (lawWith (ro (Cell.law key)) (Late.touch z) T') := by
  simp only [Late.touch, lawWith_map]
  exact ((h.read hz).mono (fun _ _ r => r.2) le_rfl le_rfl).map
end Swapped

/-- The record once a call after the message has come. -/
def Pub.begin (s : Pub p) (a : Name) : Pub p := { s with seen := { s.seen with begun := insert a s.seen.begun } }

/-- The first call after the message draws the dither in one form and the arc in the other. -/
theorem Swapped.begin (h : Swapped key s T T') (sound : s.Sound) {a : Name} (r : s.seen.Ready a) :
    Coupled (fun t t' => Swapped key (s.begin a) t.2 t'.2) 1 0
      (lawWith (ro (Cell.law key)) (Late.touch (.dit a)) T) (lawWith (ro (Cell.law key)) (Late.touch (.arc a)) T') := by
  by_cases hb : a ∈ s.seen.begun
  · obtain ⟨-, v, v', h2, h3, -⟩ := h.late a hb
    rw [touch_some key (by simp [h2]), touch_some key (by simp [h3])]
    refine Coupled.pure { h with late := ?_, early := fun b t => h.early b fun e => t (.inr e) }
    rintro b (rfl | t)
    · exact h.late _ hb
    · exact h.late b t
  · obtain ⟨h1, -, h3⟩ := h.early a hb
    have drawn (b) : T (s.coreCell a b) ≠ none := h.cores _ ((sound.planned a (sound.plan_of_turn r.1)).2.1 b)
    rw [touch_none key (h3 r.2), touch_none key h1]
    simp only [Cell.law, PMF.map_comp]
    refine ((coupled_unif (Equiv.addRight (s.gap a (s.held T a)))).mono ?_ le_rfl le_rfl).map
    rintro U _ rfl
    have n1 {y : Cell p} (hy : y.Shared) : y ≠ .dit a := fun e => by subst e; exact hy
    have n2 {y : Cell p} (hy : y.Shared) : y ≠ .arc a := fun e => by subst e; exact hy
    refine { same := fun y hy => ?_, xs := fun n t => update_ne_none (h.xs n t), cores := fun b t => update_ne_none (h.cores b t)
             late := ?_, early := fun b t => ?_, hid := fun b κ c D e => ?_, fresh := fun κ t => ?_, agreed := h.agreed }
    · simp only [comp, update_of_ne (n1 hy), update_of_ne (n2 hy), h.same y hy]
    · rintro b (rfl | t)
      · refine ⟨fun l => update_ne_none (drawn l), { w := U }, { w := U + s.gap b (s.held T b) }, by simp, by simp, ?_⟩
        exact congrArg (fun c => U + s.gap b c) (held_off (s := s) (T := T) (z := .dit b) (by simp [Cell.Shared])).symm
      · obtain ⟨h1, u, u', h2, h3, h4⟩ := h.late b t
        have ne : b ≠ a := fun e => hb (e ▸ t)
        refine ⟨fun l => update_ne_none (h1 l), u, u', ?_, ?_, ?_⟩
        · simpa [ne] using h2
        · simpa [ne] using h3
        · exact h4.trans (congrArg (fun c => u.w + s.gap b c) (held_off (s := s) (T := T) (z := .dit a) (by simp [Cell.Shared])).symm)
    · have ne : b ≠ a := fun e => t (.inl e)
      simpa [ne, Pub.begin] using h.early b fun e => t (.inr e)
    · obtain ⟨x, u, h1, h2, h3⟩ := h.hid b κ c D e
      exact ⟨x, u, (update_of_ne (n1 (y := s.xCell b) trivial) _ _).trans h1, by simpa using h2, h3⟩
    · simpa using h.fresh κ t

/-! ## Reads of cells that stand -/
section Reads
variable (h : Swapped key s T T') {a : Name} (hb : a ∈ s.seen.begun)
include h hb
theorem Swapped.cores_left : lawWith (ro (Cell.law key)) (s.cores a univ) T = .pure (s.held T a, T) := cores_drawn key (h.late a hb).1
theorem Swapped.cores_right : lawWith (ro (Cell.law key)) (s.cores a univ) T' = .pure (s.held T a, T') := by
  rw [cores_drawn key fun b => h.same (s.coreCell a b) trivial ▸ (h.late a hb).1 b, h.held_eq]
theorem Swapped.arc : ∃ w, lawWith (ro (Cell.law key)) (s.arc a false) T = .pure (w, T) ∧
    lawWith (ro (Cell.law key)) (s.arc a true) T' = .pure (w, T') := by
  obtain ⟨-, v, v', h2, h3, h4⟩ := h.late a hb
  refine ⟨v'.w, ?_, ?_⟩
  · rw [Pub.arc, lawWith_seq, h.cores_left hb, PMF.pure_bind, lawWith_map, cell_some key h2, PMF.pure_map, h4]
  · rw [Pub.arc, lawWith_map, cell_some key h3, PMF.pure_map]
theorem Swapped.dither : ∃ U, lawWith (ro (Cell.law key)) (s.dither a (s.held T a) false) T = .pure (U, T) ∧
    lawWith (ro (Cell.law key)) (s.dither a (s.held T a) true) T' = .pure (U, T') := by
  obtain ⟨-, v, v', h2, h3, h4⟩ := h.late a hb
  refine ⟨v.w, ?_, ?_⟩
  · rw [Pub.dither, lawWith_map, cell_some key h2, PMF.pure_map]
  · rw [Pub.dither, lawWith_map, cell_some key h3, PMF.pure_map, h4, add_sub_cancel_right]
theorem Swapped.some_cores (S : Finset p.Slot) : ∃ cs, lawWith (ro (Cell.law key)) (s.cores a S) T = .pure (cs, T) ∧
    lawWith (ro (Cell.law key)) (s.cores a S) T' = .pure (cs, T') := by
  refine ⟨_, readAll_drawn _ _ _ _ _ fun b _ => (h.late a hb).1 b, ?_⟩
  refine (readAll_drawn _ _ _ _ _ fun b _ => h.same (s.coreCell a b) trivial ▸ (h.late a hb).1 b).trans ?_
  refine congrArg PMF.pure (Prod.ext (funext fun b => ?_) rfl)
  by_cases e : b ∈ S <;> simp [e, h.same (s.coreCell a b) trivial]
end Reads
theorem Swapped.masked (h : Swapped key s T T') {a : Name} {v : View} {D : Fp} (e : s.seen.masks a = some (v.kit, v.chal, D)) :
    lawWith (ro (Cell.law key)) (s.masked key a v) T = .pure (D, T) := by
  obtain ⟨x, u, h1, h2, h3⟩ := h.hid _ _ _ _ e
  rw [Pub.masked, lawWith_seq, cell_some key h1, PMF.pure_bind, lawWith_seq, cell_some key h2, PMF.pure_bind, h3]; rfl

end MoulinCores.Late
