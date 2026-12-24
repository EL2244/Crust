import LargeTables.Proof.Engine.Swap.Run

/-! Rows keep their values, and the functionality computes the real values. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {Pr : G.Program} {y y' : G.H → G.Pts} {e : G.H → Givens G} {δ : G.H → G.Priv} {h : G.Vals} {v : Option G.Seen}
variable {D : G.H → G.Drafts}

theorem rows_keep (d : Data C C' Pr e δ h v) (side : Beside C' Pr e (base C C' Pr y e δ h v) D) (fits : Fit Pr.Checked Cᶜ y (through Cᶜ y)) {ρ}
    (hρ : ρ ∈ Pr.rings) (z : G.Row ρ) (nf : ∀ e, z ≠ .further e) : Pr.rowValue (through Cᶜ y + slid Pr e D) z = Pr.rowValue (through Cᶜ y) z := by
  have _ := hρ
  cases z with
  | value x =>
    cases hu : Pr.value ρ x with
    | none => rw [rowValue_idle, rowValue_idle] <;> intro a <;> simp [LargeTables.Setting.Program.row, hu]
    | some u =>
      have a := rise_phi d side fits hu
      have b := out_slid d side hu
      rw [row_value hu, row_value hu]
      simp only [Pi.add_apply, map_add]
      linear_combination -a - b
  | guard x i =>
    by_cases hx : Pr.slice x = 0
    · rw [rowValue_idle, rowValue_idle] <;> intro a <;> simp [LargeTables.Setting.Program.row, hx]
    · rw [rowValue_guard _ _ hx, rowValue_guard _ _ hx]
      refine Eq.trans ?_ ((congrArg (_ + ·) (slid_guard d side hx i)).trans (add_zero _))
      simp only [Ring.guarded, ← sum_add_distrib, ← map_add, ← mul_add]
      exact sum_congr rfl fun s _ => by split_ifs <;> simp
  | square l a =>
    by_cases hl : Pr.liftRound l = 0
    · rw [rowValue_idle, rowValue_idle] <;> intro a <;> simp [LargeTables.Setting.Program.row, hl]
    · obtain ⟨p, r, m, -⟩ := slid_seed d side hl
      have c : Pr.Checked ρ (.seed l) := (d.good.rowsIn.seed ρ l (.inl hl)).1
      have g := slots_gap d side fits (F := fun a => a ρ (.seed l) ^ 2 + a ρ (.seed l)) (q := squared C' y ρ l (laned C' ρ p))
        (fun f => by simpa only [sq, two_mul] using ((f ρ _ c).mul (f ρ _ c)).add ((f ρ _ c).mono (Nat.le_add_right _ _)))
        (fun j => by simp only [squared, Pi.add_apply, m]) a.1
      have z := (r a.1 a.2).2.2
      rw [g] at z
      rw [rowValue_square _ _ hl, rowValue_square _ _ hl, ← sub_eq_zero, ← mul_sub, ← Pi.sub_apply, ← map_sub, ← neg_eq_zero, ← z, ← mul_neg,
        ← Pi.neg_apply, ← map_neg]
      refine congrArg (fun q => Pr.gap l * (G.kind ρ).out q a.2) ?_
      simp only [Pi.add_apply, slid_root side]; ring
  | inverse l a =>
    by_cases hl : Pr.liftRound l = 0
    · rw [rowValue_idle, rowValue_idle] <;> intro a <;> simp [LargeTables.Setting.Program.row, hl]
    · simp only [rowValue_inverse _ _ hl, Pi.add_apply, slid_root side, slid_iota side, add_zero]
  | bits ρ' l hb a =>
    cases hb
    cases hu : Pr.lift ρ' l with
    | none => rw [rowValue_idle, rowValue_idle] <;> intro a <;> simp [LargeTables.Setting.Program.row, bitsRow, hu]
    | some u =>
      rw [rowValue_bits _ _ hu, rowValue_bits _ _ hu]
      cases hf : u.form with
      | none => simp only [Pi.add_apply, slid_root side, add_zero]
      | some φ =>
        have lr := d.good.liftRound hu
        obtain ⟨p, r, -, m⟩ := slid_seed d side (l := l) (by omega)
        have g := form_gap d side fits (φ := φ) (fun t ht => checked_of d.good ((d.good.lifts _ l u hu).2.2.2.2.2.2 φ hf t ht) lr.2.2) a.1
        have π := (r a.1 ((G.down ρ' l).lane.symm a.2)).2.1
        have b : slotsOf G.bit (bits C' Pr y e (early C C' Pr y e δ h) ρ' l) a.1 =
            -(Form.at φ ((through Cᶜ y + slid Pr e D) a.1) - Form.at φ (through Cᶜ y a.1)) := by
          rw [← g, slotsOf, slotsOf, ← Ring.extend_neg]
          exact Ring.extend_congr (fun j _ => by simp only [bits, hu, hf, Option.bind_some, Option.map_some, Option.getD_some]; split_ifs <;> simp) _
        rw [parity, if_pos (show Pr.Formed l by simp [LargeTables.Setting.Program.Formed, hu, hf])] at π
        simp only [Equiv.apply_symm_apply, b, map_neg, map_sub, Pi.neg_apply,
          Pi.sub_apply] at π
        simp only [Pi.add_apply, slid_root side, add_zero, m, map_add, (G.down ρ' l).inn, Ring.out_inn] at π ⊢
        linear_combination π
  | further e => exact absurd rfl (nf e)
/-- a holds the new points. -/
theorem run_values (d : Data C C' Pr e δ h v) (side : Beside C' Pr e (base C C' Pr y e δ h v) D) (fits : Fit Pr.Checked Cᶜ y (through Cᶜ y))
    (rows : Pr.RowsHold (through Cᶜ y)) (built : ∀ j ∉ C, Built Pr j (y j)) {a : G.H → G.Pts} (ha : ∀ j ∉ C, Pr.Same (a j) (y j + Pr.moved (D j) (e j)))
    {given : G.Vectors} (hg : ∀ ρ x, (∃ l, Pr.role ρ x = .stored l) ∨ (∃ ρ' g x' m, Pr.role ρ x = .carried ρ' g x' m) →
      (G.kind ρ).Fits univ ((Pr.shape ρ x).deg G.f) (given ρ x) ∧ ∀ j ∉ C, given ρ x j = y j ρ (.prog x))
    {priv : G.H → G.Priv} (hp : ∀ j ∉ C', δ j = -priv j) :
    Pr.Within (named C Pr a) ∧ ∀ ρ x, Pr.output ρ x → ∀ s ∈ (Pr.shape ρ x).used,
      (Pr.run (Pr.start C' given priv h (named C Pr a)) Pr.depth).1 ρ x s = through Cᶜ y s ρ (.prog x) := by
  have rows' : Pr.RowsHold (through Cᶜ y + slid Pr e D) := fun ρ hρ => d.good.hold fun z nf => (rows_keep d side fits hρ z nf).trans (rows ρ hρ z)
  have n₁ (ρ) (x : G.Wire ρ) : (named C Pr a).1 ρ x = fun s => if s ∈ (Pr.shape ρ x).used then (through Cᶜ y + slid Pr e D) s ρ (.prog x) else 0 :=
    funext fun s => by rw [← through_new d side fits ha s (x := .prog x) ⟨d.good.round_le x, nofun⟩]; rfl
  have lt := d.lt
  have wide : G.f' < #(univ : Finset G.H) := lt.trans_le (card_le_univ _)
  refine ⟨fun ρ x hx => n₁ ρ x ▸ mem_of_rows rows' ((d.good.wires ρ x).2.1 fun c => by simp [Program.slice, c] at hx) hx, fun ρ x out => ?_⟩
  refine (run_up d.ok d.good rows (fun ρ x ni nk np s hs => ?_) (fun ρ x r hr s hs => ?_) (fun ρ l hl nf => ?_) (fun x ρ' l hr s => ?_) Pr.depth).1 ρ x
    (fun c => by have := (d.good.wires ρ x).2.2; rw [c] at this; exact this out) (d.good.round_le x)
  · have old (c : (∃ l, Pr.role ρ x = .stored l) ∨ ∃ ρ' g x' m, Pr.role ρ x = .carried ρ' g x' m) :
        (Pr.shape ρ x).values univ (given ρ x) s = through Cᶜ y s ρ (.prog x) := by
      have le : (Pr.shape ρ x).deg G.f ≤ G.f' := Ring.Shape.deg_le ..
      rw [Ring.Shape.values_on _ _ _ hs, ← ((hg ρ x c).1.has (le.trans_lt wide)).extend (subset_univ Cᶜ) (le.trans_lt lt)]
      exact Ring.extend_congr (fun j hj => (hg ρ x c).2 j (mem_compl.1 hj)) _
    cases hr : Pr.role ρ x with
    | idle => exact absurd hr ni
    | kept r => exact absurd hr (nk r)
    | parity ρ' l h => exact absurd hr (np _ _ _)
    | stored l => simpa only [LargeTables.Setting.Program.start, hr] using old (.inl ⟨l, hr⟩)
    | carried ρ' g x' m => simpa only [LargeTables.Setting.Program.start, hr] using old (.inr ⟨_, _, _, _, hr⟩)
    | known m =>
      simp only [LargeTables.Setting.Program.start, hr]
      refine ((((G.kind ρ).has_known m Cᶜ).congr (fun j hj => ?_) fun _ => rfl).extend subset_rfl (by unfold f' at lt; omega) s).symm
      have := built j (mem_compl.1 hj) ρ x
      simp only [hr] at this; exact this.symm
    | drawn =>
      simp only [LargeTables.Setting.Program.start, hr, n₁, Pi.add_apply, hs, if_true, slid_prog d side (x := x) (by simp [Program.slice, hr]) hs, slots, Pi.neg_apply]; ring
    | chosen feed =>
      have z : ∑ p, feed p (δ p) = -∑ p ∈ univ \ C', feed p (priv p) := by
        rw [← sum_neg_distrib, ← sum_subset (subset_univ (univ \ C')) fun p _ c => by rw [(d.zero p (by simpa using c)).1, map_zero]]
        exact sum_congr rfl fun p c => by rw [hp p (mem_sdiff.1 c).2, map_neg]
      simp only [LargeTables.Setting.Program.start, hr, n₁, Pi.add_apply, hs, if_true, slid_prog d side (x := x) (by simp [Program.slice, hr]) hs, slots, z, Pi.neg_apply]; ring
  · have two := (d.good.wires ρ x).2.2
    rw [hr] at two
    have z : ∑ v, ((Pr.value ρ v).map fun u => if u.wire = x then ((G.kind ρ).out (through Cᶜ y u.pos.1 ρ (.prog u.wire)) u.pos.2 -
        (G.kind ρ).out ((Pr.start C' given priv h (named C Pr a)).1 ρ x u.pos.1) u.pos.2) • u.unit else 0).getD 0 =
        -∑ v, ((Pr.value ρ v).map fun u => if u.wire = x then (rise C C' Pr y e (early C C' Pr y e δ h) ρ u +
          (G.kind ρ).out (h.1 ρ x u.pos.1) u.pos.2) • u.unit else 0).getD 0 := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      cases hu : Pr.value ρ v with
      | none => simp
      | some u =>
        simp only [Option.map_some, Option.getD_some]; split_ifs with c
        · subst c
          rw [← neg_smul, ← out_slid d side hu]
          simp only [LargeTables.Setting.Program.start, hr, n₁, Pi.add_apply, (d.good.values ρ v u hu).2.1, if_true, map_add]
          congr 1; ring
        · simp
    rw [z]
    simp only [LargeTables.Setting.Program.start, hr, n₁, Pi.add_apply, hs, if_true, slid_prog d side (x := x) (by simp only [Program.slice, hr]; omega) hs, slots, Pi.neg_apply]; ring
  · obtain ⟨p, r, -, m⟩ := slid_seed d side hl
    have c := d.good.rowsIn.seed ρ l (.inl hl)
    funext s b
    have π := (r s ((G.down ρ l).lane.symm b)).2.1
    have n₂ : (named C Pr a).2 ρ l s = par (through Cᶜ y + slid Pr e D) ρ l s := by
      simp only [named, par, Ring.Down.extend, Ring.extend_add, ← through_new d side fits ha s c.1, ← through_new d side fits ha s c.2.1]; rfl
    simp only [parity, nf, if_false, Equiv.apply_symm_apply, Pi.neg_apply] at π
    simp only [LargeTables.Setting.Program.start, Pi.add_apply, n₂, par, m, slid_root side, add_zero, map_add, (G.down ρ l).inn, Ring.out_inn]
    linear_combination π
  · simp only [through, ← Ring.extend_add, ← Ring.Down.extend]
    refine Ring.extend_congr (fun j hj => ?_) _
    have := built j (mem_compl.1 hj) G.bit x
    simp only [hr] at this; exact this
end LargeTables.Engine.Swap
