import OracleKit.LinkPrice
import OracleKit.Compressed
/-! (F*) in K4d: the link cells form one class. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]
variable [Inhabited M] [Inhabited C]

theorem walks_in_run (P : Prog X Y M C n T) (H' : X → Y) {Dg ι : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p)
    (R : C → Finset ι) {ρ L m D : ℕ} (few : ∀ a, #(R a) ≤ ρ) (nxt : C → ι → List X → Option (Dg × Finset X)) {Link : X → Prop}
    (bd : ∀ a r, (Walk.mk dig (nxt a r)).Bounded Link L m) (g : C → ι → List X → Prop) (Bad : C → DB X Y → Prop)
    (hB : ∀ a Γ, Bad a Γ ↔ Collide dig (fun x x' => Link x ∧ Link x') Γ ∨
      ∃ r ∈ R a, ∃ l, (Walk.mk dig (nxt a r)).Finds Γ l ∧ nxt a r l = none ∧ g a r l)
    (start : ¬ Bad default fun _ => none) (depth : P.Depth D) :
    √(P.cpr H' fun a _ Γ => Bad a Γ)
      ≤ √(min D T * T * (12 * T * p + ρ * (6 * (1 + √(6 * L * m * T * p)) ^ 2 * m * p))) + √(P.eta H' Bad) := by
  refine (k4d P H' Bad (ι := Unit) (h := 1) (fun _ => ()) (fun _ => 0) (fun a _ => Bad a) (fun _ _ => by simp)
    (fun _ _ Γ Γ' k => (funext fun x => k x rfl : Γ = Γ') ▸ id) (fun _ _ => _) (fun _ _ => by positivity) (by positivity)
    (fun _ => (Fin.sum_univ_one _).le) (fun a _ _ A χ _ => ?_) start depth).2
  by_cases le : #A ≤ T
  swap; · exact (lk_zero fun _ _ _ q => absurd ((Nat.le_add_left _ _).trans q.2) le).le (Real.sqrt_nonneg _)
  refine (Lk.union (insertNone (R a)) (Pi := fun i Γ => i.elim (Collide dig (fun x x' => Link x ∧ Link x') Γ) fun r =>
      (∃ l, (Walk.mk dig (nxt a r)).Finds Γ l ∧ nxt a r l = none ∧ g a r l) ∧ ¬ Collide dig (fun x x' => Link x ∧ Link x') Γ)
    (a := fun i => i.elim (#A * (12 * T * p)) fun _ => 6 * (1 + √(6 * L * m * T * p)) ^ 2 * m * #A * p)
    (fun i _ => by cases i <;> simp only [Option.elim] <;> positivity) (fun Γ _ _ _ b => ?_) fun i hi => ?_).le
    (Real.sqrt_le_sqrt ?_)
  · by_cases c : Collide dig (fun x x' => Link x ∧ Link x') Γ
    · exact ⟨none, by simp, c⟩
    · obtain ⟨r, m, b⟩ := ((hB a Γ).1 b).resolve_left c
      exact ⟨some r, by simpa using m, b, c⟩
  · cases i with
    | none => exact (collisions χ flat p0 _ T).mono (fun _ _ _ _ a => a) fun Γ b => ⟨fun c => b.1 ((hB a Γ).2 (Or.inl c)), b.2⟩
    | some r =>
      exact ((walks χ (Walk.mk dig (nxt a r)) flat p0 (bd a r) (g a r) (fun _ => Iff.rfl) (fun _ => Iff.rfl) rfl).mono
        (fun _ _ _ _ a => a) fun Γ b => ⟨fun c => b.1 ((hB a Γ).2 (Or.inr ⟨r, by simpa using hi, c⟩)),
          fun c => b.1 ((hB a Γ).2 (Or.inl c))⟩).le (Real.le_sqrt_of_sq_le (walk_square p0 le))
  · rw [sum_insertNone]
    simp only [Option.elim, sum_const, nsmul_eq_mul]
    have : (#(R a) : ℝ) ≤ ρ := by exact_mod_cast few a
    nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ 6 * (1 + √(6 * L * m * T * p)) ^ 2 * m * #A * p by positivity)]

omit [Inhabited M] [Inhabited C] [Fintype X] [Fintype Y] [AddCommGroup Y] in
theorem Walk.Finds.congr {Dg : Type} {k : Walk X Y Dg} {Link : X → Prop} {L m : ℕ} (bd : k.Bounded Link L m) {Γ Γ' : DB X Y}
    (e : ∀ x, Link x → Γ x = Γ' x) {l} (h : k.Finds Γ l) : k.Finds Γ' l := by
  induction h with
  | nil => exact .nil
  | cons _ a b c ih => exact .cons ih a b (e _ (bd.link _ _ _ a _ b) ▸ c)
omit [Inhabited M] [Inhabited C] [Fintype X] [Fintype Y] [AddCommGroup Y] in
theorem Walk.complete_uniq {Dg : Type} {k : Walk X Y Dg} {Link : X → Prop} {L m : ℕ} (bd : k.Bounded Link L m) {Γ : DB X Y}
    (n : ¬ Collide k.dig (fun x x' => Link x ∧ Link x') Γ) {l l'} (f : k.Finds Γ l) (c : k.nxt l = none)
    (f' : k.Finds Γ l') (c' : k.nxt l' = none) : l = l' := by
  have d : k.Det Γ := fun l v El x x' _ a b b' ⟨y, e, d⟩ ⟨y', e', d'⟩ => by_contra fun ne =>
    n ⟨x, x', y, y', ne, ⟨bd.link _ _ _ a _ b, bd.link _ _ _ a _ b'⟩, e, e', d.trans d'.symm⟩
  have key : ∀ {l l'}, k.Finds Γ l → k.nxt l = none → k.Finds Γ l' → ¬ l.length < l'.length := fun f c f' lt => by
    obtain ⟨i, ρ, e, s⟩ := exists_suffix _ lt
    obtain ⟨g, v, El, a, -⟩ := Walk.finds_cons.1 (f'.suffix s)
    rw [d.uniq g f e, c] at a
    exact nomatch a
  exact d.uniq f f' (le_antisymm (not_lt.1 (key f' c' f)) (not_lt.1 (key f c f')))

theorem walks_from_cells (P : Prog X Y M C n T) (H' : X → Y) {Dg : Type} {dig : Y → Dg} {p ε : ℝ} (flat : Flat dig p)
    (p0 : 0 ≤ p) (ε0 : 0 ≤ ε) {L m D : ℕ} (nxt : C → X → List X → Option (Dg × Finset X)) {Link : X → Prop}
    (bd : ∀ a z, (Walk.mk dig (nxt a z)).Bounded Link L m) (J : C → X → List X → Y → Prop) (thin : ∀ a z l, Thin (J a z l) ε)
    (Bad : C → DB X Y → Prop) (hB : ∀ a Γ, Bad a Γ ↔ Collide dig (fun x x' => Link x ∧ Link x') Γ ∨
      ∃ z, ¬ Link z ∧ ∃ l, (Walk.mk dig (nxt a z)).Finds Γ l ∧ nxt a z l = none ∧ In (J a z l) (Γ z)) (depth : P.Depth D) :
    √(P.cpr H' fun a _ Γ => Bad a Γ)
      ≤ √(min D T * T * (12 * T * p + 6 * (1 + √(6 * L * m * T * p)) ^ 2 * m * T * p + 6 * ε)) + √(P.eta H' Bad) := by
  refine (k4d P H' Bad (ι := Unit) (h := 2) (fun _ => ()) (fun x => if Link x then 0 else 1) (fun a _ => Bad a) (fun _ _ => by simp)
    (fun _ _ Γ Γ' k => (funext fun x => k x rfl : Γ = Γ') ▸ id)
    (fun _ => ![12 * T * p + 6 * 0 + 6 * (1 + √(6 * L * m * T * p)) ^ 2 * m * T * p, 6 * ε])
    (fun _ j => by fin_cases j <;> simp <;> positivity) (by positivity) (fun _ => by simp)
    (fun a _ j A χ cl => ?_) (fun b => ((hB _ _).1 b).elim (fun ⟨_, _, _, _, _, _, e, _⟩ => nomatch e)
      fun ⟨_, _, _, _, _, _, e, _⟩ => nomatch e) depth).2
  rw [show Bad a = _ from funext fun Γ => propext (hB a Γ)]
  by_cases le : #A ≤ T
  swap; · exact (lk_zero fun _ _ _ q => absurd ((Nat.le_add_left _ _).trans q.2) le).le (Real.sqrt_nonneg _)
  fin_cases j
  · have cl : ∀ x ∈ A, Link x := fun x m => by_contra fun k => by simpa [k] using (cl x m).2
    refine class_price flat p0 le_rfl (by positivity) _ _ (fun z Γ ⟨_, _, _, _, _, e, _⟩ => by simp [e]) χ T
      (fun Γ₀ z hz => ⟨fun _ => False, by simp [Thin], fun Γ _ _ => ⟨fun b => (b.1 (cl z hz)).elim, fun ⟨_, _, f⟩ => f.elim⟩⟩)
      fun Γ₀ z hz => ?_
    refine ((walks χ (Walk.mk dig (nxt a z)) flat p0 (bd a z) (fun l => ¬ Link z ∧ In (J a z l) (Γ₀ z)) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) rfl).mono (fun Γ Γ' k q ⟨⟨n, l, f, c, i⟩, b⟩ => ⟨⟨l, f, c, n, ?_⟩, b⟩)
      fun Γ q => ⟨fun ⟨l, f, c, n, i⟩ => q.1.1 ⟨n, l, f, c, q.2 z hz ▸ i⟩, q.1.2⟩).le (Real.le_sqrt_of_sq_le (walk_square p0 le))
    rwa [← q.2 z hz, ← bat_off k z hz]
  have cl : ∀ x ∈ A, ¬ Link x := fun x m k => by simpa [k] using (cl x m).2
  refine lk_off (Real.sqrt_nonneg _) fun Γ₀ => ?_
  by_cases n : Collide dig (fun x x' => Link x ∧ Link x') Γ₀
  · refine (lk_zero fun _ Γ _ q => (q.1.1 (.inl ?_)).elim).le (Real.sqrt_nonneg _)
    obtain ⟨x, x', y, y', ne, r, e, e', d⟩ := n
    exact ⟨x, x', y, y', ne, r, (q.2 x fun m => cl x m r.1).trans e, (q.2 x' fun m => cl x' m r.2).trans e', d⟩
  let J' : X → Y → Prop := fun z y => ∃ l, (Walk.mk dig (nxt a z)).Finds Γ₀ l ∧ nxt a z l = none ∧ J a z l y
  have t : ∀ z, Thin (J' z) ε := fun z => by
    by_cases k : ∃ l, (Walk.mk dig (nxt a z)).Finds Γ₀ l ∧ nxt a z l = none
    · obtain ⟨l, f, c⟩ := k
      exact (thin a z l).mono fun y ⟨l', f', c', b⟩ => Walk.complete_uniq (bd a z) n f' c' f c ▸ b
    · exact (thin a z []).mono fun y ⟨l, f, c, _⟩ => (k ⟨l, f, c⟩).elim
  refine (Lk.union A (Pi := fun z Γ => In (J' z) (Γ z)) (a := fun _ => 6 * ε) (fun _ _ => by positivity) (fun Γ Γ' k q b => ?_)
    fun z hz => (one_cell χ hz (t z)).mono (fun _ _ _ _ a => a) fun Γ q i => ?_).le (by simp)
  swap
  · obtain ⟨y, e, l, f, c, b⟩ := i
    exact q.1.1 (.inr ⟨z, cl z hz, l, f.congr (bd a z) fun x k => (q.2 x fun m => cl x m k).symm, c, y, e, b⟩)
  have o : ∀ x, Link x → Γ x = Γ' x := fun x l => bat_off k x fun m => cl x m l
  rcases b with ⟨x, x', y, y', ne, r, e, e', d⟩ | ⟨z, nz, l, f, c, y, e, b⟩
  · exact (q.1.1 (.inl ⟨x, x', y, y', ne, r, o x r.1 ▸ e, o x' r.2 ▸ e', d⟩)).elim
  by_cases hz : z ∈ A
  · exact ⟨z, hz, y, e, l, f.congr (bd a z) fun x k => (o x k).trans (q.2 x fun m => cl x m k), c, b⟩
  · exact (q.1.1 (.inr ⟨z, nz, l, f.congr (bd a z) o, c, y, bat_off k z hz ▸ e, b⟩)).elim

end OracleKit
