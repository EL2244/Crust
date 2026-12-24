import Ogive.Proof.Terms.Basic
/-! # Terms: how the tables of the host that keeps values and of the kernel are linked while no call has hit -/
noncomputable section
namespace Ogive.Terms
open Classical Function Common Common.Hop
open scoped ENNReal
variable {𝒯 : Terms} {late : Bool} {a a' : 𝒯.Vals} {s : 𝒯.State} {T : Tab 𝒯.V} {G G' K K' : Tab 𝒯.W} {h : 𝒯.H} {z : 𝒯.Z}

/-- The table holds the value v at z. -/
def At (G : Tab 𝒯.W) (z : 𝒯.Z) {X : Type} (v : X) : Prop := ∃ y, G z = some y ∧ HEq y v
theorem At.eq {X : Type} {v : X} (h : At G z v) (h' : At K z v) : G z = K z := by
  obtain ⟨y, e, k⟩ := h; obtain ⟨y', e', k'⟩ := h'
  rw [e, e', eq_of_heq (k.trans k'.symm)]
theorem At.of_eq {X : Type} {v : X} (h : At G z v) (e : K z = G z) : At K z v := h.imp fun _ k => ⟨e.trans k.1, k.2⟩
theorem write_off_link {l : List 𝒯.H} (h : ∀ d ∈ l, 𝒯.point d a ≠ z) : write a G l z = G z := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [write, List.foldr_cons] at ih ⊢
    rw [update_of_ne (h d (List.mem_cons_self ..)).symm, ih fun e he => h e (List.mem_cons_of_mem _ he)]
theorem write_on {l : List 𝒯.H} (m : h ∈ l) (u : ∀ d ∈ l, 𝒯.point h a = 𝒯.point d a → h = d) : At (write a G l) (𝒯.point h a) (a h) := by
  induction l with
  | nil => cases m
  | cons d l ih =>
    by_cases e : h = d
    · subst e; exact ⟨cast (𝒯.same h a).symm (a h), by simp only [write, List.foldr_cons, update_self], cast_heq ..⟩
    · refine (ih ((List.mem_cons.1 m).resolve_left e) fun d hd => u d (List.mem_cons_of_mem _ hd)).of_eq ?_
      exact update_of_ne (fun k => e (u d (List.mem_cons_self ..) k)) ..
theorem write_some {l : List 𝒯.H} (h : (write a G l z).isSome) : (G z).isSome ∨ ∃ d ∈ l, 𝒯.point d a = z := by
  by_contra n; push_neg at n
  rw [write_off_link n.2] at h; exact n.1 h
theorem fill_update_link (v : 𝒯.V h) : fill (update T h (some v)) h = v := by simp [fill]
theorem fill_update_ne {d : 𝒯.H} (v : 𝒯.V h) (e : d ≠ h) : fill (update T h (some v)) d = fill T d := by simp [fill, update_of_ne e]
/-- A new value moves no point of a handle that is made. -/
theorem point_update_link (k : s.Sane) (m : h ∉ s.made) (v : 𝒯.V h) {d : 𝒯.H} (hd : d ∈ h :: s.made) :
    𝒯.point d (fill (update T h (some v))) = 𝒯.point d (fill T) := 𝒯.point_local _ _ _ fun e he => fill_update_ne v fun k' => by
  subst k'
  rcases List.mem_cons.1 hd with rfl | hd
  · exact not_mem_needs _ he
  · exact m (k.needs d hd _ he)
/-- What a public call reads first. -/
def front (late : Bool) (s : 𝒯.State) : Tab 𝒯.W := if late then s.written else fun _ => none
theorem front_none (e : s.written z = none) : front late s z = none := by unfold front; split_ifs <;> simp [e]

/-- G is the table of the host that keeps values, and K that of the kernel. -/
structure Link (late : Bool) (s : 𝒯.State) (a : 𝒯.Vals) (G K : Tab 𝒯.W) : Prop where
  view : ∀ z, (∀ h ∈ s.shut, 𝒯.point h a ≠ z) → (front late s z <|> G z) = K z
  held : ∀ h ∈ s.shut, ¬ (late ∧ 𝒯.own h) → At G (𝒯.point h a) (a h)
  apart : ∀ h ∈ s.shut, ∀ d ∈ s.made, 𝒯.point h a = 𝒯.point d a → h = d
  wrote : ∀ z, (s.written z).isSome → ∃ h ∈ s.made, h ∉ s.shut ∧ 𝒯.own h ∧ 𝒯.point h a = z
  known : ∀ z, (G z).isSome → z ∈ s.asked ∨ ∃ h ∈ s.made, 𝒯.point h a = z
theorem Link.start : Link late (State.start : 𝒯.State) a (fun _ => none) fun _ => none :=
  ⟨fun _ _ => by rw [front_none rfl]; rfl, by simp [State.start], by simp [State.start], by simp [State.start], by simp⟩
namespace Link
variable (l : Link late s a G K)
include l
/-- Steps that keep the handles and the tables. -/
theorem same {s' : 𝒯.State} (e₁ : s'.made = s.made) (e₂ : s'.shut = s.shut) (e₃ : s'.written = s.written) (e₄ : ∀ z ∈ s.asked, z ∈ s'.asked) :
    Link late s' a G K := by
  refine ⟨?_, ?_, ?_, ?_, fun z k => (l.known z k).imp (e₄ z) ?_⟩ <;> simp only [front, e₁, e₂, e₃]
  exacts [l.view, l.held, l.apart, l.wrote, id]
/-- A new value at a point that no shut handle has and that nothing was written at. -/
theorem drawn (y : 𝒯.W z) (n : ∀ h ∈ s.shut, 𝒯.point h a ≠ z) (w : front late s z = none) (m : z ∈ s.asked ∨ ∃ h ∈ s.made, 𝒯.point h a = z) :
    Link late s a (update G z (some y)) (update K z (some y)) := by
  refine ⟨fun x k => ?_, fun h hh o => (l.held h hh o).of_eq (update_of_ne (n h hh) ..), l.apart, l.wrote, fun x k => ?_⟩
  · by_cases e : x = z
    · subst e; simp [w]
    · rw [update_of_ne e, update_of_ne e]; exact l.view x k
  · by_cases e : x = z
    · exact e ▸ m
    · rw [update_of_ne e] at k; exact l.known x k
/-- New values that move no point. -/
theorem move (k : s.Sane) (p : ∀ d ∈ s.made, 𝒯.point d a' = 𝒯.point d a) (v : ∀ d ∈ s.made, a' d = a d) : Link late s a' G K := by
  refine ⟨fun z n => l.view z fun h m => p h (k.shut h m) ▸ n h m, fun h m o => ?_, fun h m d m' e => l.apart h m d m' ?_,
    fun z w => (l.wrote z w).imp fun h e => ⟨e.1, e.2.1, e.2.2.1, (p h e.1).trans e.2.2.2⟩,
    fun z w => (l.known z w).imp_right (·.imp fun h e => ⟨e.1, (p h e.1).trans e.2⟩)⟩
  · rw [p h (k.shut h m), v h (k.shut h m)]; exact l.held h m o
  · rw [← p h (k.shut h m), ← p d m']; exact e
/-- A new shut handle at a new point. -/
theorem made (k : s.Sane) (m : h ∉ s.made) (n : ∀ d ∈ s.made, 𝒯.point h a ≠ 𝒯.point d a) (off : ∀ z, z ≠ 𝒯.point h a → G' z = G z)
    (new : ¬ (late ∧ 𝒯.own h) → At G' (𝒯.point h a) (a h)) {s' : 𝒯.State} (e₁ : s'.made = h :: s.made) (e₂ : s'.shut = h :: s.shut)
    (e₃ : s'.written = s.written) (e₄ : s'.asked = s.asked) : Link late s' a G' K := by
  refine ⟨fun z u => ?_, fun d hd o => ?_, fun d hd e he x => ?_, fun z w => ?_, fun z w => ?_⟩
  · rw [e₂] at u
    rw [off z (u h (List.mem_cons_self ..)).symm, front, e₃]
    exact l.view z fun d hd => u d (List.mem_cons_of_mem _ hd)
  · rcases List.mem_cons.1 (e₂ ▸ hd) with rfl | hd
    · exact new o
    · exact (l.held d hd o).of_eq (off _ (n d (k.shut d hd)).symm)
  · rcases List.mem_cons.1 (e₂ ▸ hd) with rfl | hd <;> rcases List.mem_cons.1 (e₁ ▸ he) with rfl | he
    · rfl
    · exact (n e he x).elim
    · exact (n d (k.shut d hd) x.symm).elim
    · exact l.apart d hd e he x
  · obtain ⟨d, h₁, h₂, h₃⟩ := l.wrote z (e₃ ▸ w)
    exact ⟨d, e₁ ▸ List.mem_cons_of_mem _ h₁, e₂ ▸ fun x => (List.mem_cons.1 x).elim (fun x => m (x ▸ h₁)) h₂, h₃⟩
  · rw [e₁, e₄]
    by_cases e : z = 𝒯.point h a
    · exact .inr ⟨h, List.mem_cons_self .., e.symm⟩
    · exact (l.known z (off z e ▸ w)).imp_right (·.imp fun d x => ⟨List.mem_cons_of_mem _ x.1, x.2⟩)
/-- A new handle that is not shut, at a point that no shut handle has. -/
theorem bound (n : ∀ d ∈ s.shut, 𝒯.point h a ≠ 𝒯.point d a) {s' : 𝒯.State} (e₁ : s'.made = h :: s.made) (e₂ : s'.shut = s.shut)
    (e₃ : s'.written = s.written) (e₄ : s'.asked = s.asked) : Link late s' a G K := by
  refine ⟨?_, ?_, fun d hd e he x => ?_, fun z w => ?_, fun z w => ?_⟩
  · simp only [front, e₂, e₃]; exact l.view
  · simp only [e₂]; exact l.held
  · rcases List.mem_cons.1 (e₁ ▸ he) with rfl | he
    · exact (n d (e₂ ▸ hd) x.symm).elim
    · exact l.apart d (e₂ ▸ hd) e he x
  · exact (l.wrote z (e₃ ▸ w)).imp fun d x => ⟨e₁ ▸ List.mem_cons_of_mem _ x.1, e₂ ▸ x.2.1, x.2.2⟩
  · rw [e₁, e₄]; exact (l.known z w).imp_right (·.imp fun d x => ⟨List.mem_cons_of_mem _ x.1, x.2⟩)
theorem unwritten (m : h ∈ s.shut) : s.written (𝒯.point h a) = none := by
  by_contra n
  obtain ⟨d, h₁, h₂, -, h₃⟩ := l.wrote _ (Option.isSome_iff_ne_none.2 n)
  exact h₂ (l.apart h m d h₁ h₃.symm ▸ m)
/-- Handles are unlocked. -/
theorem unlocked (k : s.Sane) (P : 𝒯.H → Prop) {s' : 𝒯.State} (e₁ : s'.made = s.made) (e₂ : s'.shut = s.shut.filter (¬ P ·))
    (e₃ : s'.written = write a s.written (s.shut.filter fun h => P h ∧ 𝒯.own h)) (e₄ : s'.asked = s.asked) :
    Link late s' a G (write a K (s.shut.filter P)) := by
  have u (p : 𝒯.H → Bool) {h} (m : h ∈ s.shut) : ∀ d ∈ s.shut.filter p, 𝒯.point h a = 𝒯.point d a → h = d :=
    fun d hd => l.apart h m d (k.shut d (List.mem_filter.1 hd).1)
  refine ⟨fun z n => ?_, fun d hd => l.held d (List.mem_filter.1 (e₂ ▸ hd)).1, fun d hd e he => l.apart d (List.mem_filter.1 (e₂ ▸ hd)).1 e (e₁ ▸ he),
    fun z w => ?_, by rw [e₁, e₄]; exact l.known⟩
  · by_cases x : ∃ h ∈ s.shut, 𝒯.point h a = z
    · obtain ⟨h, m, rfl⟩ := x
      have p : P h := by_contra fun p => n h (e₂ ▸ List.mem_filter.2 ⟨m, by simpa using p⟩) rfl
      have r : At (write a K (s.shut.filter P)) (𝒯.point h a) (a h) := write_on (List.mem_filter.2 ⟨m, by simpa using p⟩) (u _ m)
      by_cases o : late ∧ 𝒯.own h
      · have r' : At s'.written (𝒯.point h a) (a h) := e₃ ▸ write_on (List.mem_filter.2 ⟨m, by simp [p, o.2]⟩) (u _ m)
        rw [← r'.eq r]
        obtain ⟨y, e, -⟩ := r'
        simp [front, o.1, e]
      · have : front late s' (𝒯.point h a) = none := by
          unfold front; split_ifs with c
          · rw [e₃, write_off_link fun d hd e => ?_, l.unwritten m]
            have := u _ m d hd e.symm
            subst this
            have := (List.mem_filter.1 hd).2
            simp only [decide_eq_true_eq] at this
            exact o ⟨c, this.2⟩
          · rfl
        rw [this, ← (l.held h m o).eq r]; rfl
    · push_neg at x
      rw [write_off_link fun d hd => x d (List.mem_filter.1 hd).1, ← l.view z x]
      congr 1
      unfold front; split_ifs
      · rw [e₃, write_off_link fun d hd => x d (List.mem_filter.1 hd).1]
      · rfl
  · rw [e₃] at w
    rcases write_some w with w | ⟨d, hd, e⟩
    · exact (l.wrote z w).imp fun d x => ⟨e₁ ▸ x.1, fun y => x.2.1 (List.mem_filter.1 (e₂ ▸ y)).1, x.2.2⟩
    · have := List.mem_filter.1 hd
      simp only [decide_eq_true_eq] at this
      refine ⟨d, e₁ ▸ k.shut d this.1, fun y => ?_, this.2.2, e⟩
      have y := (List.mem_filter.1 (e₂ ▸ y)).2
      simp only [decide_eq_true_eq] at y
      exact y this.2.1
end Link
end Ogive.Terms
