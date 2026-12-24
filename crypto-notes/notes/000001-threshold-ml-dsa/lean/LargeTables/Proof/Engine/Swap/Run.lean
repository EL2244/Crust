import LargeTables.Proof.Engine.Swap.Keep

/-! The run on values gives values on which all rows hold. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {Pr : G.Program} {y y' : G.H → G.Pts} {e : G.H → Givens G} {δ : G.H → G.Priv} {h : G.Vals} {v : Option G.Seen}
variable {ρ : G.Rg} {w : G.Slotted}

theorem lift_arith {N N' n : ℕ} [NeZero N] (hN : N = 2 ^ n) (hn : 1 ≤ n) (hN' : N' = 2) {g a r i : ZMod N} (sq : g * ((r - a) * (r + a + 1)) = 0)
    (inv : g * (i * (1 + 2 * r) + 1) = 0) : g * (i * (a - r)) = g * (((a + r).val : ZMod N').val : ZMod N) := by
  subst hN'
  have unit (k : ZMod N) : IsUnit (2 * k + 1) := IsNilpotent.isUnit_add_one ⟨n, by
    rw [mul_pow, show (2 : ZMod N) ^ n = ((2 ^ n : ℕ) : ZMod N) by push_cast; rfl, ← hN, ZMod.natCast_self, zero_mul]⟩
  have _ := hn
  have e : a + r = 2 * (((a + r).val / 2 : ℕ) : ZMod N) + (((a + r).val % 2 : ℕ) : ZMod N) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (a + r), ← Nat.div_add_mod (a + r).val 2]
    push_cast; rfl
  rw [ZMod.val_natCast]
  generalize (((a + r).val / 2 : ℕ) : ZMod N) = k at e
  rcases Nat.mod_two_eq_zero_or_one (a + r).val with c | c <;> rw [c] at e ⊢
  · have : g * (r - a) = 0 := (unit k).mul_left_eq_zero.1 (by push_cast at e; linear_combination sq - g * (r - a) * e)
    push_cast; linear_combination -i * this
  · have : g * (r + a + 1) = 0 := (unit (k - a)).mul_left_eq_zero.1 (by push_cast at e; linear_combination sq - g * (r + a + 1) * e)
    push_cast; linear_combination i * this - inv
theorem two_zero {N : ℕ} (hN : N = 2) (a : ZMod N) : a + a = 0 := by subst hN; revert a; decide
theorem mem_of_rows (rows : Pr.RowsHold w) (hρ : ρ ∈ Pr.rings) {x : G.Held ρ} (hx : Pr.slice x ≠ 0) :
    (fun s => if s ∈ (Pr.held x).used then w s ρ x else 0) ∈ (Pr.held x).domain :=
  ⟨fun _ hs => if_neg hs, fun i => (rowValue_guard Pr w hx i).symm.trans (rows ρ hρ _)⟩
theorem laned_of_rows (ok : G.Ok) (rows : Pr.RowsHold w) (hρ : ρ ∈ Pr.rings) {x : G.Held ρ} (hx : Pr.slice x ≠ 0) (hl : Pr.held x = G.laned ρ) (s : G.σ) :
    ∃ a, w s ρ x = (G.kind ρ).inn a := by
  have m := mem_of_rows rows hρ hx
  rw [hl] at m
  simpa [(ok.shapes ρ).1.1] using ((ok.shapes ρ).1.2 _).1 m s
/-- The parity bits of a lift. -/
def par (w : G.Slotted) (ρ : G.Rg) (l : G.Lift ρ) (s : G.σ) : (G.kind G.bit).Lane → G.V G.bit :=
  (G.kind G.bit).out ((G.down ρ l).red (w s ρ (.seed l) + w s ρ (.root l)))
/-- The run has the values of w through round r. -/
def Up (Pr : G.Program) (w : G.Slotted) (R : G.Vals) (r : ℕ) : Prop :=
  (∀ ρ x, Pr.role ρ x ≠ .idle → Pr.round x ≤ r → ∀ s ∈ (Pr.shape ρ x).used, R.1 ρ x s = w s ρ (.prog x)) ∧
  ∀ ρ l, Pr.liftRound l ≠ 0 → Pr.liftRound l ≤ r → R.2 ρ l = par w ρ l
variable (ok : G.Ok) (g : Pr.Good) (rows : Pr.RowsHold w)
include ok g rows
theorem lanes_of_rows {l : G.Lift ρ} (hl : Pr.liftRound l ≠ 0) (s : G.σ) : ρ ∈ Pr.rings ∧ ∃ a r i, w s ρ (.seed l) = (G.kind ρ).inn a ∧
    w s ρ (.root l) = (G.kind ρ).inn r ∧ w s ρ (.iota l) = (G.kind ρ).inn i := by
  have some := isSome_of_liftRound hl
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 some
  have hρ := (g.lifts ρ l u hu).1
  obtain ⟨a, ha⟩ := laned_of_rows ok rows hρ (x := .seed l) (by simp [Program.slice, some]) rfl s
  obtain ⟨r, hr⟩ := laned_of_rows ok rows hρ (x := .root l) hl rfl s
  obtain ⟨i, hi⟩ := laned_of_rows ok rows hρ (x := .iota l) hl rfl s
  exact ⟨hρ, a, r, i, ha, hr, hi⟩
theorem inn_par {l : G.Lift ρ} (hl : Pr.liftRound l ≠ 0) (s : G.σ) :
    (G.kind G.bit).inn (par w ρ l s) = (G.down ρ l).red (w s ρ (.seed l) + w s ρ (.root l)) := by
  obtain ⟨-, a, r, i, ha, hr, -⟩ := lanes_of_rows ok g rows hl s
  rw [par, ha, hr, ← map_add, (G.down ρ l).inn, Ring.out_inn]
theorem term_value {R : G.Vals} {r : ℕ} (up : Up Pr w R r) {S} {t : G.Term ρ} (rd : Pr.Reads (r + 1) S t) {s} (hs : s ∈ S) (b) :
    t.value R (s, b) = (G.kind ρ).out (Form.at [t] (w s)) b := by
  rw [form_one]
  cases t with
  | prod x x' =>
    have line (a : G.Line ρ) (sub : ∀ t ∈ a.terms, t ∈ x.terms ++ x'.terms) : a.at (R.1 ρ · s) = a.at (w s ρ <| .prog ·) := by
      simp only [Line.at]
      rw [List.map_congr_left fun t ht => by
        rw [up.1 ρ t.2 (rd t (sub t ht)).1 (Nat.le_of_lt_succ (rd t (sub t ht)).2.1) s ((rd t (sub t ht)).2.2 hs)]]
    simp only [Term.value, Term.factors, line x fun t ht => List.mem_append_left _ ht,
      line x' fun t ht => List.mem_append_right _ ht]
  | lifted l c =>
    obtain ⟨hl, le, k, rfl⟩ := rd
    obtain ⟨hρ, a, o, i, ha, ho, hi⟩ := lanes_of_rows ok g rows hl s
    have sq := (rowValue_square Pr w hl (s, b)).symm.trans (rows ρ hρ _)
    have inv := (rowValue_inverse Pr w hl (s, b)).symm.trans (rows ρ hρ _)
    have two : (1 + 2 * (G.kind ρ).inn o) = (G.kind ρ).inn (1 + o + o) := by rw [map_add, map_add, (G.kind ρ).inn_one]; ring
    simp only [ho, two] at inv
    simp only [ha, ho, hi, ← (G.kind ρ).inn_one, ← map_add, ← map_sub, (G.kind ρ).out_mul,
      Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply] at sq inv
    have key := lift_arith (G.down ρ l).size.1 (G.down ρ l).size.2.1 (G.down ρ l).size.2.2 (g := Pr.gap l) (a := a b) (r := o b) (i := i b)
      sq (by linear_combination inv)
    simp only [Term.value, Term.factors, up.2 ρ l hl (Nat.le_of_lt_succ le), par, ha, ho, hi, ← map_add, ← map_sub, (G.down ρ l).out, Ring.out_inn,
      smul_mul_assoc, map_smul, (G.kind ρ).out_mul, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    linear_combination -k * key
theorem aim_eq {R : G.Vals} {r : ℕ} (up : Up Pr w R r) {x : G.Value ρ} {u} (hu : Pr.value ρ x = some u) (hr : Pr.round u.wire = r + 1) :
    Pr.aim R u = (G.kind ρ).out (w u.pos.1 ρ (.prog u.wire)) u.pos.2 := by
  obtain ⟨a, -, -, -, rd, -⟩ := g.values ρ x u hu
  have z := (row_value hu).symm.trans (rows ρ ((g.wires ρ _).2.1 (by rw [a]; nofun)) _)
  rw [← sub_eq_zero.1 z, aim, phi]
  exact congrArg _ (List.map_congr_left fun t ht => congrArg _ (term_value ok g rows up (hr ▸ rd t ht) (mem_singleton_self _) t.2.1.2))
omit ok g rows in
theorem run_start (start : G.Vals) {x : G.Wire ρ} (k : ∀ r, Pr.role ρ x ≠ .kept r) (p : ∀ ρ' l h, Pr.role ρ x ≠ .parity ρ' l h) (r : ℕ) :
    (Pr.run start r).1 ρ x = start.1 ρ x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [LargeTables.Setting.Program.run]; split_ifs
    all_goals exact ih
/-- The run reaches the values of w. -/
theorem run_up {start : G.Vals}
    (h₁ : ∀ ρ x, Pr.role ρ x ≠ .idle → (∀ r, Pr.role ρ x ≠ .kept r) → (∀ ρ' l h, Pr.role ρ x ≠ .parity ρ' l h) → ∀ s ∈ (Pr.shape ρ x).used,
      start.1 ρ x s = w s ρ (.prog x))
    (h₂ : ∀ ρ x r, Pr.role ρ x = .kept r → ∀ s ∈ (Pr.shape ρ x).used, (start.1 ρ x + ∑ v, ((Pr.value ρ v).map fun u => if u.wire = x then
      ((G.kind ρ).out (w u.pos.1 ρ (.prog u.wire)) u.pos.2 - (G.kind ρ).out (start.1 ρ x u.pos.1) u.pos.2) • u.unit else 0).getD 0) s = w s ρ (.prog x))
    (h₃ : ∀ ρ l, Pr.liftRound l ≠ 0 → ¬ Pr.Formed l → start.2 ρ l = par w ρ l)
    (h₄ : ∀ x ρ' l, Pr.role G.bit x = .parity ρ' l rfl → ∀ s, w s G.bit (.prog x) = (G.down ρ' l).red (w s ρ' (.seed l) + w s ρ' (.root l)))
    (r : ℕ) : Up Pr w (Pr.run start r) r := by
  induction r with
  | zero =>
    refine ⟨fun ρ x a le => h₁ ρ x a (fun r c => ?_) fun ρ' l h c => ?_, fun _ _ a b => by omega⟩
    all_goals have := (g.wires ρ x).2.2; simp only [LargeTables.Setting.Program.round, c] at le this; omega
  | succ r ih =>
    have bits (ρ : G.Rg) (l : G.Lift ρ) (hl : Pr.liftRound l ≠ 0) (le : Pr.liftRound l ≤ r + 1) : (Pr.run start (r + 1)).2 ρ l = par w ρ l := by
      simp only [LargeTables.Setting.Program.run]; split_ifs with c
      swap
      · exact ih.2 ρ l hl (by omega)
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (isSome_of_liftRound hl)
      cases hf : u.form with
      | none => simpa [hu, hf] using h₃ ρ l hl (by simp [LargeTables.Setting.Program.Formed, hu, hf])
      | some φ =>
        simp only [hu, hf, Option.bind_some, Option.map_some, Option.getD_some]
        funext s b
        have L := g.lifts ρ l u hu
        have z := (rowValue_bits Pr w hu (s, b)).symm.trans (rows _ L.2.1 _)
        have e := out_form φ (w s) 1 b
        simp only [hf, map_add _ _ (Form.at φ _), Pi.add_apply, one_mul] at z e
        rw [List.map_congr_left fun t ht => term_value ok g rows ih ((c ▸ (g.liftRound hu).1) ▸ L.2.2.2.2.2.2 φ hf t ht) (mem_univ s) b, e]
        change par w ρ l s b + _ = 0 at z
        linear_combination z - two_zero (G.down ρ l).size.2.2 (par w ρ l s b)
    refine ⟨fun ρ x a le s hs => ?_, bits⟩
    by_cases c : Pr.round x = r + 1
    swap
    · simp only [LargeTables.Setting.Program.run, c, if_false]; exact ih.1 ρ x a (by omega) s hs
    cases hr : Pr.role ρ x with
    | kept k =>
      simp only [LargeTables.Setting.Program.run, c, if_true, hr]
      rw [← h₂ ρ x k hr s hs, settle]
      refine congrArg (fun a : G.σ → G.P ρ => (start.1 ρ x + a) s) (sum_congr rfl fun v _ => ?_)
      cases hu : Pr.value ρ v with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Option.getD_some]; split_ifs with e
        · rw [aim_eq ok g rows ih hu (e ▸ c)]
        · rfl
    | parity ρ' l hb =>
      cases hb
      have hl := (g.wires _ x).2.2
      simp only [hr] at hl
      have b := bits ρ' l hl.2 (by simpa [LargeTables.Setting.Program.round, hr] using le)
      simp only [LargeTables.Setting.Program.run] at b
      simp only [LargeTables.Setting.Program.run, c, if_true, hr, b]
      rw [inn_par ok g rows hl.2, h₄ x ρ' l hr]
    | _ => rw [run_start start (by simp [hr]) (by simp [hr])]; exact h₁ ρ x a (by simp [hr]) (by simp [hr]) s hs
end LargeTables.Engine.Swap
