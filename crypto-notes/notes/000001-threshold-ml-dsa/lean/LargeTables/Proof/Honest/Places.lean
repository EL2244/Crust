import LargeTables.Proof.Honest.Places.Lifts

/-! # An honest batch: the rounds of the program -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
namespace Setting.Fixed
open Program
variable {G : Setting} {F : G.Fixed}
theorem lift_none {ρ : G.Rg} (ok : F.Ok) {l : G.Lift ρ} (h : F.P.liftRound l ≤ 1) : F.P.lift ρ l = none := by
  rcases e : F.P.lift ρ l with _ | u
  exacts [rfl, by have := ok.good.liftRound e; omega]
/-- Rows up to round r read wires that stand after round r. -/
theorem rowValue_congr (ok : F.Ok) {r : ℕ} {w w' : G.Slotted} (h : ∀ s ρ x, F.P.Stands r ρ x → w s ρ x = w' s ρ x) {ρ : G.Rg} (z : G.Row ρ)
    (hz : F.rowRound z ≤ r) (hg : ∀ x i, z ≠ .guard x i) : F.P.rowValue w z = F.P.rowValue w' z := by
  have lift {ρ : G.Rg} {l : G.Lift ρ} (a : F.P.liftRound l ≠ 0) (b : F.P.liftRound l ≤ r) (s) : w s ρ (.seed l) = w' s ρ (.seed l) ∧
      w s ρ (.root l) = w' s ρ (.root l) ∧ w s ρ (.iota l) = w' s ρ (.iota l) :=
    ⟨h s ρ _ (by simp only [Stands, Program.slice, isSome_of_liftRound a, if_true]; omega), h s ρ _ ⟨a, b⟩, h s ρ _ ⟨a, b⟩⟩
  cases z with
  | value v =>
    rcases e : F.P.value ρ v with _ | u
    · simp [Program.rowValue, Program.row, e]
    · simp only [rowRound, e, Option.map_some, Option.getD_some] at hz
      have reads := (ok.good.values ρ v u e).2.2.2.2.1
      rw [F.P.rowValue_value _ e, F.P.rowValue_value _ e, h _ ρ (.prog u.wire) hz, List.map_congr_left fun a ha => by
        rw [(Low.left ((reads a ha).in' (hz.trans (Nat.le_succ _)))).congr (h _), (Low.right ((reads a ha).in' (hz.trans (Nat.le_succ _)))).congr (h _)]]
  | guard x i => exact absurd rfl (hg x i)
  | square l a =>
    by_cases c : F.P.liftRound l = 0
    · simp [Program.rowValue, Program.row, c]
    · rw [F.P.rowValue_square _ c, F.P.rowValue_square _ c, (lift c hz _).1, (lift c hz _).2.1]
  | inverse l a =>
    by_cases c : F.P.liftRound l = 0
    · simp [Program.rowValue, Program.row, c]
    · rw [F.P.rowValue_inverse _ c, F.P.rowValue_inverse _ c, (lift c hz _).2.1, (lift c hz _).2.2]
  | bits ρ' l b a =>
    cases b
    rcases e : F.P.lift ρ' l with _ | u
    · simp [Program.rowValue, Program.row, bitsRow, e]
    · have k := ok.good.liftRound e
      have c := lift (l := l) (by omega) hz a.1
      rw [F.P.rowValue_bits _ e, F.P.rowValue_bits _ e, c.1, c.2.1]
      cases f : u.form with
      | none => rfl
      | some φ =>
        simp only [rowRound] at hz ⊢
        rw [Form.at_congr (fun t ht => ((ok.good.lifts ρ' l u e).2.2.2.2.2.2 φ f t ht).in' (r' := r) (by omega)) (h _)]
  | further e =>
    have rd := (ok.good.further ρ e).1
    refine sum_congr rfl fun s _ => ?_
    simp only [Program.row]
    rw [List.map_congr_left (l := F.P.further ρ e) fun t ht => by
      rw [show t.2.2.factors (w s) = t.2.2.factors (w' s) from Prod.ext ((Low.left ((rd t ht).in' (Nat.succ_le_succ hz))).congr (h s))
        ((Low.right ((rd t ht).in' (Nat.succ_le_succ hz))).congr (h s))]]
theorem round_le (ok : F.Ok) {ρ : G.Rg} (z : G.Row ρ) : F.rowRound z ≤ F.P.depth := by
  cases z with
  | value v => simp only [rowRound]; cases F.P.value ρ v; exacts [Nat.zero_le _, ok.good.round_le _]
  | guard x _ => exact ok.good.slice_le x
  | further _ => exact le_rfl
  | _ => exact ok.good.liftRound_le _
theorem alg_zero (ok : F.Ok) (sl : G.H → G.Pts) : F.Alg 0 sl := by
  have sh : F.Shaped 0 sl := fun _ _ a b => absurd (Nat.le_zero.1 b) a
  refine ⟨sh.fits ok, sh, fun ρ z hz => ?_, fun _ _ _ _ h => by omega⟩
  cases z with
  | value v =>
    rcases e : F.P.value ρ v with _ | u
    · simp [Program.rowValue, Program.row, e]
    · have w := (ok.good.wires ρ u.wire).2.2
      rw [(ok.good.values ρ v u e).1] at w
      simp only [rowRound, e, Option.map_some, Option.getD_some] at hz w; omega
  | guard x i => exact sh.guard x i hz
  | square l a => simp [Program.rowValue, Program.row, show F.P.liftRound l = 0 from Nat.le_zero.1 hz]
  | inverse l a => simp [Program.rowValue, Program.row, show F.P.liftRound l = 0 from Nat.le_zero.1 hz]
  | bits ρ' l b a => cases b; simp [Program.rowValue, Program.row, bitsRow, lift_none ok (hz.trans zero_le_one)]
  | further e => have := ok.good.depth; simp only [rowRound] at hz; omega
theorem alg_next (ok : F.Ok) {M : G.Moving} (h : F.Alg M.taken M.slices) (hr : M.taken < F.P.depth) : F.Alg (M.taken + 1) (F.next M) := by
  have sh := shaped_next ok h.shaped
  have basic (ρ) (z : G.Row ρ) (nf : ∀ e, z ≠ .further e) (hz : F.rowRound z ≤ M.taken + 1) : F.P.rowValue (through univ (F.pts (F.next M))) z = 0 := by
    by_cases g : ∃ x i, z = .guard x i
    · obtain ⟨x, i, rfl⟩ := g; exact sh.guard x i hz
    by_cases old : F.rowRound z ≤ M.taken
    · exact (rowValue_congr ok (through_next ok) z old fun x i e => g ⟨x, i, e⟩).trans (h.rows ρ z old)
    have new : F.rowRound z = M.taken + 1 := by omega
    have some {ρ : G.Rg} {l : G.Lift ρ} (e : F.P.liftRound l = M.taken + 1) := Option.isSome_iff_exists.1 (isSome_of_liftRound (P := F.P) (l := l) (by omega))
    cases z with
    | value v =>
      rcases e : F.P.value ρ v with _ | u
      · simp [Program.rowValue, Program.row, e]
      · exact value_next ok h e (by simpa only [rowRound, e, Option.map_some, Option.getD_some] using new)
    | guard x i => exact absurd ⟨x, i, rfl⟩ g
    | square l a => exact let ⟨_, e⟩ := some new; square_next ok h e new a
    | inverse l a => exact inverse_next ok new a
    | bits ρ' l b a => cases b; exact let ⟨_, e⟩ := some new; bits_next ok h e new a
    | further e => exact absurd rfl (nf e)
  refine ⟨sh.fits ok, sh, fun ρ z hz => ?_, fun ρ l j a _ => ?_⟩
  · cases z
    case further e => exact ok.good.hold (fun z nf => basic ρ z nf ((round_le ok z).trans hz)) _
    all_goals exact basic ρ _ nofun hz
  · have one : F.P.slice (.seed l) = 1 := by simp only [Program.slice] at a ⊢; split_ifs at a ⊢ <;> simp_all
    unfold next
    split_ifs with c
    exacts [rfl, h.seeds ρ l j a (by omega)]
end Setting.Fixed
end LargeTables
