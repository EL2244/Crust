import NunatakCores.Proof.Plan
import Common.Regularity.Main
import Common.Tools.Calls
/-! # The late signer opens attempts on fresh points, and makes few calls -/
noncomputable section
namespace NunatakCores
open Classical Function Finset Common Common.KeyOnly Common.Regularity
open scoped ENNReal BigOperators
variable {p : Profile}

theorem program_calls (settle : Settle p) (k : Public) (x : Ask p) (s : Seen p) (O : Name → Outcome) :
    (program settle k x s O).Calls (fun _ => true) 1 := by
  cases x with
  | key | block | release => trivial
  | settle => exact fun _ => ⟨le_rfl, fun _ _ => trivial⟩
  | _ => exact fun _ => trivial
theorem program_leaves (settle : Settle p) (k : Public) (x : Ask p) (s : Seen p) (O : Name → Outcome) :
    Leaves (·.1.2.length ≤ 1) (program settle k x s O) := by
  cases x with
  | key | block | release => exact Nat.zero_le _
  | settle => exact fun _ _ _ => le_rfl
  | _ => exact fun _ => Nat.zero_le _
theorem leaves_map {Z α β : Type} {V : Z → Type} {P : β → Prop} {f : α → β} {c : Prog Z V α} (h : Leaves (fun a => P (f a)) c) :
    Leaves P (f <$> c) := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_mono {Z α : Type} {V : Z → Type} {P P' : α → Prop} (i : ∀ a, P a → P' a) {c : Prog Z V α} (h : Leaves P c) :
    Leaves P' c := by
  induction c with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem sim_calls (Q : ℕ) (settle : Public → Settle p) (k : Public) (x : Ask p) (s) :
    ((programmed Q settle).sim k x s).Calls (fun _ => true) 1 ∧ Leaves (·.1.2.length ≤ 1) ((programmed Q settle).sim k x s) := by
  dsimp only
  split
  · exact ⟨(program_calls ..).map, leaves_map (program_leaves ..)⟩
  · exact ⟨trivial, Nat.zero_le _⟩

theorem late_light (Q : ℕ) : Light (late p Q) 2 where
  step k x s := by
    have plain (x : Ask p) := ((Prog.Calls.via (o' := fun _ => true) (k := 1)
      (g := fun ct => call (R := Ask.Ans (S := Draw p)) (KeyOnly.Ask.ball ct)) (fun _ => Prog.Calls.call _)
      (program_calls (trueSettle k) k.pub x s.1 s.2)).mono one_le_two)
    show (lateStep Q k x s).Calls _ 2
    unfold lateStep
    split
    · cases x with
      | settle a msg ρ =>
        refine ⟨one_le_two, ?_⟩
        rintro (_ | ⟨o, x⟩)
        · trivial
        · exact ⟨le_rfl, fun _ => trivial⟩
      | _ => exact (plain _).map
    · trivial
  sim k x s := ⟨(sim_calls Q simSettle k x s).1.mono one_le_two, leaves_mono (fun _ h => h.trans one_le_two) (sim_calls Q simSettle k x s).2⟩

theorem only_balls {S α β : Type} (C : Caps) (f : α → β) (c : Prog Seed (fun _ => Out) α) :
    Only C.Fit (f <$> c.via fun ct => call (R := Ask.Ans (S := S)) (KeyOnly.Ask.ball ct)) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, ih⟩
theorem late_fresh (hf : FreshPoints) (ok : p.Ok) (Q : ℕ) : Fresh (late p Q) (lateCaps Q) fun k => Q = 0 ∨ fine k.1.2 ≤ 1 := by
  intro k x s good
  show Only _ (lateStep Q k x s)
  unfold lateStep
  split
  · rename_i h
    cases x with
    | settle a msg ρ =>
      refine ⟨fun n hn => ⟨hn, fun z hz => ?_, fun w => ?_⟩, ?_⟩
      · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
        exact ⟨List.nodup_singleton _, le_rfl⟩
      · have f := good.resolve_left fun e => Nat.not_lt_zero n (e ▸ hn)
        have := hf p (s.1.tries a).setting k.1.2 ((s.1.tries a).own.getD 0) ρ w ok h.2.2.2
        rw [← mean_ind_eq, mean_map] at this
        rw [← mean_ind_true, mean_map, PMF.monad_map_eq_map, mean_map]
        simp only [List.mem_singleton, eq_comm (a := w)]
        refine this.trans (ENNReal.ofReal_le_ofReal ?_)
        show (1 + fine k.1.2) / 2 ^ (4604 + 1) ≤ 1 / 2 ^ 4604
        rw [pow_succ]
        have : (0 : ℝ) < 2 ^ 4604 := pow_pos two_pos _
        generalize (2 : ℝ) ^ 4604 = e at *
        rw [div_le_div_iff₀ (by positivity) this]
        nlinarith
      · rintro (_ | ⟨o, x⟩)
        · trivial
        · exact ⟨trivial, fun _ => trivial⟩
    | _ => exact only_balls _ _ _
  · trivial

theorem mean_over {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    mean (unif α) (fun a => ind ¬ f a ≤ 1) ≤ .ofReal (𝔼 a, f a) := by
  refine (mean_mono _ (g' := fun a => .ofReal (f a)) fun a _ => ?_).trans_eq ?_
  · by_cases e : f a ≤ 1
    · rw [ind_neg (not_not.2 e)]; exact zero_le
    · rw [ind_pos e]; exact ENNReal.one_le_ofReal.2 (not_le.1 e).le
  · rw [mean_unif, expect_eq_sum_div_card, card_univ, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun a _ => h a]
theorem late_spoilt (Q : ℕ) : spoilt (late p Q) (fun k => Q = 0 ∨ fine k.1.2 ≤ 1) ≤ Q / 2 ^ 395 := by
  have pos : (0 : ℝ) < 2 ^ 395 := pow_pos two_pos _
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (Nat.cast_nonneg _) pos.le) ?_
  rw [← mean_ind]
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · exact mean_le _ fun _ _ => by rw [ind_neg (not_not.2 (.inl rfl))]; exact zero_le
  · simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const, mean_unif_prod, hQ.ne', false_or]
    refine (mean_over Main.meanFine.1).trans (ENNReal.ofReal_le_ofReal (Main.meanFine.2.trans ?_))
    exact div_le_div_of_nonneg_right (by exact_mod_cast hQ) pos.le

theorem stepFresh (hf : FreshPoints) : StepFresh := fun _ Q ok => ⟨late_light Q, _, late_fresh hf ok Q, late_spoilt Q⟩
end NunatakCores
