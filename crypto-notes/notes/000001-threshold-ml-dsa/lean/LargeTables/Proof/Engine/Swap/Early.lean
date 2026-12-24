import LargeTables.Proof.Engine.Swap.Words

/-! The base change is a fixed point of the recursion, and it meets Base. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {Pr : G.Program} {y y' : G.H → G.Pts} {e : G.H → Givens G} {δ : G.H → G.Priv} {h : G.Vals} {v : Option G.Seen}

theorem roots_exist (d : Data C C' Pr e δ h v) {ρ} {l : G.Lift ρ} (hl : Pr.liftRound l ≠ 0) (π) : ∃ p, Roots C' Pr y ρ l π p :=
  roots_exist' d.ok d.good d.card hl π
theorem early_fix (d : Data C C' Pr e δ h v) : next C C' Pr y e δ h (early C C' Pr y e δ h) = early C C' Pr y e δ h := early_fix' d.good d.sub
/-- Y stays on the view v. -/
theorem base_open (d : Data C C' Pr e δ h v) {w} (hw : v = some w) {ρ} (hρ : ρ ∈ Pr.rings) (j : G.H) (a : G.Pts) :
    (Pr.final ρ (a + Pr.moved (base C C' Pr y e δ h v j) (e j)) w).Y 0 = (Pr.final ρ a w).Y 0 := base_open' d hw hρ j a
theorem base_rest (j : G.H) (ρ : G.Rg) : (∀ t, (base C C' Pr y e δ h v j).1 ρ (.x₀ t) = 0) ∧ (∀ t, (base C C' Pr y e δ h v j).1 ρ (.blind t) = 0) ∧
    ∀ t, (base C C' Pr y e δ h v j).1 ρ (.last t) = 0 := by
  simp only [base, early, iterate_succ_apply', next, implies_true, and_self]
theorem early_zero {j} (hj : j ∈ C') : early C C' Pr y e δ h j = 0 := by rw [early, iterate_succ_apply']; exact next_zero hj
theorem base_zero (d : Data C C' Pr e δ h v) {j} (hj : j ∈ C') : base C C' Pr y e δ h v j = 0 := by
  refine Prod.ext (funext₂ fun ρ x => ?_) (by simp only [base, early_zero hj])
  cases x <;> simp only [base, early_zero hj, (d.zero j hj).2, moved_zero, sub_self, smul_zero, unjoin_zero, ite_self] <;> cases v <;> rfl
theorem moved_mem (d : Data C C' Pr e δ h v) {j} (hj : j ∈ C') : Pr.moved (base C C' Pr y e δ h v j) (e j) = 0 := by
  rw [base_zero d hj, (d.zero j hj).2, moved_zero]
theorem y₀_fits (d : Data C C' Pr e δ h v) (ρ : G.Rg) (t) : (G.kind ρ).Fits univ G.f' fun j => (base C C' Pr y e δ h v j).1 ρ (.y₀ t) := by
  simp only [base]
  rcases v with _ | w
  · exact (Ring.Has.zero _ _ _).fits
  simp only [Option.map_some, Option.getD_some]
  split_ifs with hρ
  · obtain ⟨m, fit⟩ := next_fit (y := y) (B := early C C' Pr y e δ h) d
    rw [early_fix d] at fit
    exact (unjoin_has ((((folded_has d.good hρ (fit.mono fun _ _ _ => trivial) w le_rfl).2.1 0).sub (.const ..)).smul _) t).fits
  · exact (Ring.Has.zero _ _ _).fits
theorem base_words (d : Data C C' Pr e δ h v) : Pr.Words (base C C' Pr y e δ h v) δ := by
  have w := next_words (y := y) (B := early C C' Pr y e δ h) d
  rw [early_fix d] at w
  refine fun ρ => ⟨fun x hx => ?_, (w ρ).2⟩
  cases x with
  | y₀ t =>
    refine ⟨y₀_fits d ρ t, fun s hs => absurd (mem_univ s) hs, fun i => ?_⟩
    simp [Setting.Program.held, Ring.guarded]
  | _ => exact (w ρ).1 _ hx
theorem form_base {ρ} (φ : G.Form ρ) (j : G.H) :
    Form.at φ (y j + Pr.moved (base C C' Pr y e δ h v j) (e j)) = Form.at φ (after Pr y e (early C C' Pr y e δ h) j) :=
  Form.at_congr (U := fun _ x => ∀ t, x ≠ .y₀ t) (fun t _ => by cases t; exacts [fun _ _ => nofun, ⟨nofun, nofun, nofun⟩])
    fun ρ x hx => by simp only [after, Pi.add_apply, moved_base j hx]
/-- The parts of the base change, by the fixed point. -/
theorem base_parts (d : Data C C' Pr e δ h v) (j : G.H) (ρ : G.Rg) : let E := early C C' Pr y e δ h; let B := base C C' Pr y e δ h v j
    (∀ x, B.1 ρ (.prog x) = (next C C' Pr y e δ h E j).1 ρ (.prog x)) ∧ (∀ l, B.1 ρ (.seed l) = seed C' Pr y e h E ρ l j) ∧
    (∀ t, B.2.1 ρ (.prog t) = cover C' Pr y e E ρ t j) ∧ (∀ l, B.2.1 ρ (.square l) = square C' Pr y e h E ρ l j) ∧ ∀ l, B.2.2 ρ l = bits C' Pr y e E ρ l j := by
  have f := congrFun (early_fix (y := y) d).symm j
  exact ⟨fun x => congrArg (·.1 ρ (.prog x)) f, fun l => congrArg (·.1 ρ (.seed l)) f, fun t => congrArg (·.2.1 ρ (.prog t)) f,
    fun l => congrArg (·.2.1 ρ (.square l)) f, fun l => congrArg (·.2.2 ρ l) f⟩
theorem base_lifted (d : Data C C' Pr e δ h v) {j} (hj : j ∉ C') (r : ℕ) :
    Pr.lifted (base C C' Pr y e δ h v j) (y j + Pr.moved (base C C' Pr y e δ h v j) (e j)) r = Pr.lifted 0 (y j) r := by
  funext ρ l
  obtain ⟨-, sd, -, sq, bt⟩ := base_parts (y := y) d j ρ
  simp only [lifted]
  rcases c : Pr.lift ρ l with _ | u
  · rfl
  simp only [Option.map_some, Option.getD_some]
  split_ifs
  swap; · rfl
  refine Prod.ext ?_ ?_
  · rcases c' : u.form with _ | φ
    · rfl
    · simp only [Option.map_some, Option.getD_some, bt, bits, if_neg hj, c, Option.bind_some, c', form_base]
      simp
  · obtain ⟨p, a, b⟩ := seed_roots (y := y) (B := early C C' Pr y e δ h) d (l := l) (by have := d.good.liftRound c; omega)
    have z := laned_shift (C' := C') 0 (fun s => (G.kind ρ).out (slotsOf ρ (squared C' y ρ l (laned C' ρ p)) s)) (Pr.gap l) j
    simp only [(a _ _).2.2, Pi.zero_apply, add_zero] at z
    have z' := left_eq_add.1 z
    simp only [Pi.add_apply, moved, sd, sq, square, b, smul_sub, z', sub_zero, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, smul_zero]
    rw [← smul_sub, squared, if_neg hj]; congr 1; ring
theorem sum_map_sub {ι R : Type} [AddCommGroup R] (l : List ι) (f g : ι → R) : (l.map fun t => f t - g t).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; abel
theorem base_valued (d : Data C C' Pr e δ h v) : ∑ j ∈ Cᶜ, valueGap Pr y e (base C C' Pr y e δ h v) j = 0 := by
  funext ρ a
  simp only [Finset.sum_apply, valueGap, Pi.zero_apply]
  rcases c : Pr.value ρ a with _ | u
  · simp
  simp only [Option.map_some, Option.getD_some, valued, c, Option.bind_some]
  cases c' : u.how with
  | elements l => simp
  | values l =>
    have m := value_moves (y := y) (B := early C C' Pr y e δ h) d c
    rw [rise, c', slotsOf, Ring.extend, ← sum_subset (subset_univ Cᶜ) fun j _ hj => by
      rw [next_zero (d.sub (by simpa using hj))]; simp] at m
    simp only [map_sum, Finset.sum_apply] at m
    rw [← sub_eq_zero.2 m.symm, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [if_true, Option.getD_some, form_base, (base_parts (y := y) d j ρ).1, mul_sub, map_sub, Pi.sub_apply, sum_map_sub, Setting.weight]
    simp
    ring
theorem base_base (d : Data C C' Pr e δ h v) : Ground C C' Pr y (base C C' Pr y e δ h v) e δ where
  zero j hj := ⟨base_zero d hj, d.zero j hj⟩
  words := base_words d
  clean j ρ := by simp only [base, early, iterate_succ_apply', next, implies_true, and_self]
  given := d.given
  veiled j _ r := by
    by_cases hj : j ∈ C'
    · rw [moved_mem d hj, base_zero d hj, add_zero]
    funext ρ t
    simp only [veiled, (base_parts (y := y) d j ρ).2.2.1, cover, if_neg hj, form_base]
    rcases Pr.cover ρ t with _ | c <;> simp
  lifted j _ r := by
    by_cases hj : j ∈ C'
    exacts [by rw [moved_mem d hj, base_zero d hj, add_zero], base_lifted d hj r]
  valued := base_valued d
end LargeTables.Engine.Swap
