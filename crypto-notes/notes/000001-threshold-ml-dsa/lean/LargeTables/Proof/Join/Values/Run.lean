import LargeTables.Proof.Join.Values.Defs

/-! # The last values solve the equations of the program -/
noncomputable section
namespace LargeTables.Setting.Program
open Common Finset Function Classical SeedEngine
variable {G : Setting} {P : G.Program} {w : G.Vals} {ρ : G.Rg}

theorem run_wire_of_ne (r : ℕ) {x : G.Wire ρ} (h : P.round x ≠ r + 1) : (P.run w (r + 1)).1 ρ x = (P.run w r).1 ρ x := by
  simp only [run, if_neg h]
theorem run_lift_of_ne (r : ℕ) {l : G.Lift ρ} (h : P.liftRound l ≠ r + 1) : (P.run w (r + 1)).2 ρ l = (P.run w r).2 ρ l := by
  simp only [run, if_neg h]
theorem run_wire_stable {x : G.Wire ρ} {r r' : ℕ} (h : P.round x ≤ r) (h' : r ≤ r') : (P.run w r').1 ρ x = (P.run w r).1 ρ x := by
  induction h' with
  | refl => rfl
  | step l ih => rw [run_wire_of_ne _ (by have := Nat.le.intro (Nat.add_sub_cancel' l); omega), ih]
theorem run_lift_stable {l : G.Lift ρ} {r r' : ℕ} (h : P.liftRound l ≤ r) (h' : r ≤ r') : (P.run w r').2 ρ l = (P.run w r).2 ρ l := by
  induction h' with
  | refl => rfl
  | step l ih => rw [run_lift_of_ne _ (by have := Nat.le.intro (Nat.add_sub_cancel' l); omega), ih]
theorem run_wire_before {x : G.Wire ρ} {r : ℕ} (h : r < P.round x) : (P.run w r).1 ρ x = w.1 ρ x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [run_wire_of_ne _ (by omega), ih (by omega)]
theorem run_source {x : G.Wire ρ} (h : ∀ r, P.role ρ x ≠ .kept r) (h' : ∀ ρ' l e, P.role ρ x ≠ .parity ρ' l e) (r : ℕ) : (P.run w r).1 ρ x = w.1 ρ x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← ih]; simp only [run]; split_ifs <;> rfl
theorem line_congr (x : G.Line ρ) {y y' : G.Wire ρ → G.P ρ} (h : ∀ t ∈ x.terms, y t.2 = y' t.2) : x.at y = x.at y' := by
  simp only [Line.at]; rw [List.map_congr_left fun t ht => by rw [h t ht]]
/-- A term reads earlier rounds only. -/
theorem value_stable {r r' : ℕ} {S} {t : G.Term ρ} (h : P.Reads (r + 1) S t) (h' : r ≤ r') (a) : t.value (P.run w r') a = t.value (P.run w r) a := by
  cases t with
  | prod x y =>
    simp only [Term.value]
    rw [line_congr x (y' := fun z => (P.run w r).1 ρ z a.1) fun t ht => by rw [run_wire_stable (Nat.lt_succ_iff.1 (h t (by simp [ht])).2.1) h'],
      line_congr y (y' := fun z => (P.run w r).1 ρ z a.1) fun t ht => by rw [run_wire_stable (Nat.lt_succ_iff.1 (h t (by simp [ht])).2.1) h']]
  | lifted l c => simp only [Term.value]; rw [run_lift_stable (Nat.lt_succ_iff.1 h.2.1) h']

theorem round_kept {x : G.Wire ρ} {r} (h : P.role ρ x = .kept r) : P.round x = r := by simp only [round, h]
/-- A kept wire holds what its values should hold, on the last values. -/
theorem last_kept (hP : P.Sane) {x : G.Wire ρ} {r} (h : P.role ρ x = .kept r) : (P.last w).1 ρ x = P.settle (P.last w) x (w.1 ρ x) := by
  have ok := (hP.wires ρ x).2.2; rw [h] at ok
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [run_wire_stable (round_kept h).le ok.2]
  simp only [run, if_pos (round_kept h), h, settle]
  congr 1; refine sum_congr rfl fun v _ => ?_
  rcases hv : P.value ρ v with _ | u
  · rfl
  · simp only [Option.map_some, Option.getD_some]; split_ifs with e
    · have := (hP.values ρ v u hv).2.2.2.2.1
      rw [e, round_kept h] at this
      congr 2; simp only [aim]
      exact congrArg _ (List.map_congr_left fun t ht => by rw [last, value_stable (r' := P.depth) (this t ht) (by have := ok.2; omega)])
    · rfl
theorem last_lift (hP : P.Sane) {l : G.Lift ρ} {u} (h : P.lift ρ l = some u) : (P.last w).2 ρ l =
    (u.form.map fun φ s b => (φ.map fun t => t.value (P.last w) (s, b)).sum).getD (w.2 ρ l) := by
  have ok := hP.lifts ρ l u h
  have e : P.liftRound l = u.round := by simp [liftRound, h]
  obtain ⟨r, hr⟩ : ∃ r', u.round = r' + 1 := ⟨u.round - 1, by omega⟩
  rw [run_lift_stable (r := r + 1) (by omega) (by omega)]
  simp only [run, if_pos (e.trans hr), h, Option.bind_some]
  rcases hf : u.form with _ | φ
  · rfl
  · simp only [Option.map_some, Option.getD_some]; funext s b
    exact congrArg _ (List.map_congr_left fun t ht => (value_stable (hr ▸ ok.2.2.2.2.2.2 φ hf t ht) (by omega) _).symm)
theorem last_parity (hP : P.Sane) {x : G.Wire G.bit} {l : G.Lift ρ} (h : P.role G.bit x = .parity ρ l rfl) :
    (P.last w).1 G.bit x = fun s => (G.kind G.bit).inn ((P.last w).2 ρ l s) := by
  have ok := (hP.wires _ x).2.2; rw [h] at ok
  have e : P.round x = P.liftRound l := by simp only [round, h]
  obtain ⟨u, hu⟩ : ∃ u, P.lift ρ l = some u := by
    rcases hu : P.lift ρ l with _ | u
    · exact absurd (by simp [liftRound, hu]) ok.2
    · exact ⟨u, rfl⟩
  have e' : P.liftRound l = u.round := by simp [liftRound, hu]
  have := hP.lifts ρ l u hu
  obtain ⟨r, hr⟩ : ∃ r', u.round = r' + 1 := ⟨u.round - 1, by omega⟩
  rw [run_wire_stable (r := r + 1) (by omega) (by omega), run_lift_stable (r := r + 1) (by omega) (by omega)]
  simp only [run, if_pos (e.trans (e'.trans hr)), h]

theorem settle_mem (hP : P.Sane) (v : G.Vals) {x : G.Wire ρ} {m} (hm : m ∈ (P.shape ρ x).domain) : P.settle v x m ∈ (P.shape ρ x).domain := by
  refine add_mem hm (sum_mem fun a _ => ?_)
  rcases ha : P.value ρ a with _ | u
  · exact zero_mem _
  · simp only [Option.map_some, Option.getD_some]; split_ifs with e
    · exact Ring.Shape.smul_mem _ (e ▸ (hP.values ρ a u ha).2.2.1)
    · exact zero_mem _
theorem settle_out (hP : P.Sane) (v : G.Vals) {a u} (ha : P.value ρ a = some u) (m) :
    (G.kind ρ).out (P.settle v u.wire m u.pos.1) u.pos.2 = P.aim v u := by
  simp only [settle, Pi.add_apply, map_add, Finset.sum_apply, map_sum]
  rw [sum_eq_single a]
  · have := (hP.values ρ a u ha).2.2.2.1 a u ha rfl
    simp [ha, this]
  · intro b _ hb
    rcases hv : P.value ρ b with _ | u'
    · simp
    · simp only [Option.map_some, Option.getD_some]; split_ifs with e
      · have := (hP.values ρ b u' hv).2.2.2.1 a u ha e.symm
        simp [this, hb.symm]
      · simp
  · simp
/-- A place that no unit moves keeps its value. -/
theorem settle_other (v : G.Vals) {x : G.Wire ρ} (m) {a : G.Pos ρ} (h : ∀ b u, P.value ρ b = some u → u.wire = x → (G.kind ρ).out (u.unit a.1) a.2 = 0) :
    (G.kind ρ).out (P.settle v x m a.1) a.2 = (G.kind ρ).out (m a.1) a.2 := by
  simp only [settle, Pi.add_apply, map_add, Finset.sum_apply, map_sum]
  rw [sum_eq_zero, add_zero]
  intro b _
  rcases hv : P.value ρ b with _ | u
  · simp
  · simp only [Option.map_some, Option.getD_some]; split_ifs with e
    · simp [h b u hv e]
    · simp
theorem last_mem' (hP : P.Sane) (hw : P.Begins w) {x : G.Wire ρ} (h : P.slice (.prog x) ≠ 0) : (P.last w).1 ρ x ∈ (P.shape ρ x).domain := by
  by_cases k : ∃ r, P.role ρ x = .kept r
  · obtain ⟨r, k⟩ := k; rw [last_kept hP k]; exact settle_mem hP _ (hw.1 ρ x h)
  · rw [last, run_source (fun r e => k ⟨r, e⟩) fun ρ' l e e' => h (by simp only [slice, e'])]; exact hw.1 ρ x h
theorem begins_start' (hP : P.Sane) (C' : Finset G.H) (given priv) {piece shift : G.Vals}
    (hp : piece ∈ P.pieces.support) (hs : P.Within shift) : P.Begins (P.start C' given priv piece shift) := by
  have hp' : ∀ ρ x, piece.1 ρ x ∈ (P.shape ρ x).domain := by
    simp only [pieces, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
    obtain ⟨m, -, b, -, rfl⟩ := hp; exact fun ρ x => (m ρ x).2
  refine ⟨fun ρ x h => ?_, fun ρ x y h => by simp only [start, h]⟩
  have ok := (hP.wires ρ x).2.2; have s := hs ρ x h
  simp only [slice] at h; simp only [start]
  revert ok h; cases P.role ρ x <;> intro h ok
  case drawn => exact add_mem (hp' ρ x) s
  case chosen => exact add_mem (sum_mem fun j _ => ok j _) s
  case kept => exact add_mem (hp' ρ x) s
  all_goals exact absurd rfl h

end LargeTables.Setting.Program
