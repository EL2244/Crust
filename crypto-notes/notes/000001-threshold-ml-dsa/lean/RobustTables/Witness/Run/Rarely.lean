import RobustTables.Witness.Run.Played
import Common.Tools.Calls

/-! # The bound on broken runs fails without the tally, and without `K` in the chain

The claims on the run bound the chance of a broken run. The scripts of the controls make few calls and break the run with chance 1 once the rule is dropped. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open MoulinCores (bits)
namespace Run
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type} {o : Y.Calls C → Bool} {b : Name}

/-! ## Counts of calls -/
theorem calls_turn (x : Y.Turn C) : Prog.Calls o (turn x) 1 := .call_one _
theorem calls_mv (x : X.Move) : Prog.Calls o (mv (Y := Y) (C := C) x) 1 := .call_one _
theorem calls_gather {f : p.Party → Y.Player C β} {k} (h : ∀ j, Prog.Calls o (f j) k) (L m) : Prog.Calls o (gather f L m) (L.length * k) := by
  induction L generalizing m with
  | nil => exact .pure _ _
  | cons j L ih => exact (h j).bind_le (fun _ => ih _) (by simp [add_mul, add_comm])
theorem calls_set {f : p.Party → Y.Player C β} {k} (h : ∀ j, Prog.Calls o (f j) k) (S : Finset p.Party) (m) : Prog.Calls o (gather f S.toList m) (p.N * k) :=
  (calls_gather h _ _).mono (Nat.mul_le_mul_right _ (by simpa using card_le_univ S))
theorem calls_stock (l : List Item) : Prog.Calls o (stock (Y := Y) (C := C) l) (2 * l.length) := by
  induction l with
  | nil => exact .pure _ _
  | cons y l ih => exact (calls_mv _).bind_le (fun _ => (calls_mv _).bind fun _ => ih) (by simp; omega)
theorem calls_prepare : Prog.Calls o (prepare (Y := Y) (C := C) b) (2 * (X.items b).length + 2 * p.N + 4) :=
  (calls_mv _).bind_le (b := 1 + (2 * (X.items b).length + (p.N * 2 + (1 + 1)))) (fun _ => (calls_mv _).bind fun _ => (calls_stock _).bind fun _ =>
    (calls_set (k := 2) (fun j => (calls_mv _).bind_le (fun _ => calls_mv (.ready j b)) le_rfl) _ _).bind fun _ =>
      (calls_turn (.fix _)).bind fun _ => calls_turn (.offer b _)) (by omega)
theorem calls_all {f : p.Party → Y.Player C (Option β)} (h : ∀ j, Prog.Calls o (f j) 1) : Prog.Calls o (all b f) p.N := (calls_set h _ _).mono (mul_one _).le
theorem calls_rounds {K K₀} (k n g m) : Prog.Calls o (rounds (Y := Y) (C := C) b K K₀ k n g m) ((k + 3) * (p.N + 1)) := by
  have one (n g m) : Prog.Calls o (round (Y := Y) (C := C) b K K₀ n g m) (1 + (p.N + 0)) :=
    (calls_turn _).bind fun _ => (calls_all fun _ => calls_turn _).bind fun _ => .pure _ _
  induction k generalizing n g m with
  | zero => exact (one ..).bind_le (fun _ => (calls_turn _).bind fun _ => (calls_all fun _ => calls_turn _).bind fun _ =>
      (calls_all fun _ => calls_turn _).bind fun _ => .pure _ 0) (by omega)
  | succ k ih => exact (one ..).bind_le (fun _ => .ite (ih ..) (.pure _ _)) (by ring_nf; omega)
theorem calls_play {K K₀} : Prog.Calls o (play (Y := Y) (C := C) b K K₀) (2 * (X.items b).length + (Sight.rounds Y b + 6) * (p.N + 4)) :=
  calls_prepare.bind_le (fun _ => (calls_turn _).bind fun _ => (calls_all fun _ => calls_turn _).bind fun _ => calls_rounds ..) (by
    have : (Sight.rounds Y b - 1 + 3) * (p.N + 1) ≤ (Sight.rounds Y b + 3) * (p.N + 4) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith)
theorem calls_rush {j l} : Prog.Calls o (rush (Y := Y) (C := C) j l b) (2 * (X.items b).length + 2 * p.N + 8) :=
  calls_prepare.bind_le (fun _ => (calls_turn _).bind fun _ => (calls_turn _).bind fun _ => (calls_turn _).bind fun _ => (calls_turn _).bind fun _ => .pure _ 0) (by omega)
theorem few_calls {P : Y.Player C α} {n} (h : ∀ o, Prog.Calls o P n) (hn : n ≤ 2 ^ 120) : Course.Player.Calls P (2 ^ 120) (2 ^ 128) (2 ^ 120) :=
  ⟨((h _).mono hn).law, ((h _).mono (hn.trans (by norm_num))).law, ((h _).mono hn).law⟩

/-- What holds at each end under all fixed oracles has chance 1 in the game, for each function in place of `H`. -/
theorem sure {x : X.Whole α} {T : α → Prop} (h : ∀ G : Controls.Fix X, ∀ y ∈ (fixed G.all x).support, T y) (ν : Shares → PMF Pair) (H : Bytes → Out) :
    (Env.fixed H : Firm.Hashing).Pr (T <$> closed ν x) = 1 := by
  rw [Env.Pr, Env.law_fixed, fixed_map, (PMF.apply_eq_one_iff _ _).2, ENNReal.toReal_one]
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun t ht => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
  obtain ⟨g₁, hy⟩ := of_aside hy
  obtain ⟨g₂, hy⟩ := of_aside hy
  obtain ⟨g₃, hy⟩ := of_aside hy
  have e : joined (joined (joined H g₁) g₂) g₃ = Controls.Fix.all ⟨H, g₁, g₂, g₃⟩ := funext fun | .inl (.inl (.inl _)) | .inl (.inl (.inr _)) | .inl (.inr _) | .inr _ => rfl
  exact eq_true (h _ y (e ▸ hy))
end Run
open Run

/-- Under the rules `r` a run is broken with a chance of `2^-123` at most, at the sizes and counts of the claim in numbers. -/
def Rarely (r : Rules) : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ε : ℝ)
  (ν : Shares → PMF Pair) (key : Key) (α : Type) (P : Y.Player C α) (E : Firm.Hashing) (h : ℕ), X.Fine C U.1 ε → Y.Ok → p.N ≤ 25 → 2 ^ 256 ≤ Y.least →
  2 ^ 512 ≤ Fintype.card Y.Dg → P.Calls h (2 ^ 128) (2 ^ 120) → E.Pr ((·.2.2.2) <$> closed ν (ranBy r U Q key P)) ≤ bits 123
/-- **Under all rules this bound follows from the claims on the run.** -/
theorem rarely_of (step : RunStep) (numbers : RunNumbers) : Rarely {} := by
  intro p X Y _ _ C U Q ε ν key α P E h fine ok hN least dg calls
  have zero {β : Type} (x : Common.P β) : E.Pr (x >>= fun _ => pure False) = 0 := by
    rw [bind_pure_comp, Env.Pr, Env.law_map, show (fun _ : β => False) = const β False from rfl, PMF.map_const]; simp
  have left {β : Type} (x : Common.P β) (T : β → Prop) : T <$> x = x >>= fun r => (pure False : Common.P Prop) >>= fun t => pure (t ∨ T r) := by
    simp only [pure_bind, false_or]; exact (bind_pure_comp ..).symm
  have pos : 0 < Y.least := (Nat.two_pow_pos 256).trans_le least
  have price := numbers.2 p X Y C hN least dg
  generalize 2 ^ 128 = h' at calls price
  generalize 2 ^ 120 = m at calls price
  rw [ranBy_all, left]
  exact (step p X Y C U Q ε ν key α P (fun _ _ _ => pure False) E h h' m fine ok pos calls).1.trans (by rwa [zero, zero_add])
theorem Run.bits_lt : bits 123 < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
/-- **The bound fails if the chain leaves out the set `K`.** Among 4 holders a script with few calls breaks the run with chance 1. -/
theorem not_rarely_chain : ¬ Rarely { chain := False } := fun bound => by
  obtain ⟨p, d, X, _, _, Y, U, key, b, a, j, l, hN, hf, h, hY, fine, -, hk, n, ha, hj, hl, ne⟩ := four_met 4 (.inr rfl)
  have flat : Y.blocks b = none := by rw [hY.folds, if_neg (by omega)]
  have fine' : X.Fine ∅ U.1 (bits 256) := ⟨fine.ok, empty_subset _, fine.card⟩
  let K (i : p.Party) : Finset Name := if i = j then {a} else ∅
  have := bound p X Y ∅ U 0 _ (fun _ => pure 0) key _ (play b K ∅) (.fixed fun _ => 0) _ fine' hY.ok (by omega) hY.least.1.ge hY.digests.ge
    (few_calls (fun _ => calls_play) (by simp [h.laid.items, Sight.rounds, flat, hN]))
  rw [sure fun G y hy => (chain_needed fine' hY.ok hk (by simp) (fun i => by dsimp only [K]; split_ifs <;> simp [ha]) (mem_sdiff.1 hj).1 (mem_sdiff.1 hl).1
    (by simp [K, ne.symm]) 0 G y hy).resolve_right fun c => c.1 flat] at this
  exact this.not_gt bits_lt
/-- **The bound fails if parties pass with no tally.** Among 4 holders a script with few calls breaks the run with chance 1. -/
theorem not_rarely_tally : ¬ Rarely { tally := False } := fun bound => by
  obtain ⟨p, d, X, _, _, Y, U, key, b, a, j, l, hN, hf, h, hY, fine, -, hk, n, ha, hj, hl, ne⟩ := four_met 4 (.inr rfl)
  have flat : Y.blocks b = none := by rw [hY.folds, if_neg (by omega)]
  have := bound p X Y U.1 U 0 _ (fun _ => pure 0) key _ (rush j l b) (.fixed fun _ => 0) _ fine hY.ok (by omega) hY.least.1.ge hY.digests.ge
    (few_calls (fun _ => calls_rush) (by simp [h.laid.items, hN]))
  rw [sure fun G => (tally_needed fine.ok U 0 hk flat ha hj hl ne G).1] at this
  exact this.not_gt bits_lt

end RobustTables.Witness
