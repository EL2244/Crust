import RimeCapped.Levers.Earned.Proof.Rows.All
import RimeCapped.Levers.Proof.Share.Main
import RimeCapped.Levers.Earned.Witness.Claims
import RimeCapped.Levers.Earned.Witness.Peak
import RimeCapped.Levers.Earned.Witness.Squares
import RimeCapped.Levers.Witness.Rows
import RimeCapped.Levers.Witness.Wins
import RimeEarned.Witness.Credits
import RimeEarned.Proof.Until
/-! # Rows 1 and 2 are live and admit a pair, a known piece loses, and the count is passed at half the price -/
noncomputable section
namespace RimeCapped.Levers.Earned.Wit
open Classical Finset Function Relation Real Common Levers.Row
open Levers.Wit (flat expo)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem halved : Halved := fun r hr => by
  have h : ∀ r ∈ rows, 1 ≤ r.D / 2 ∧ r.K + r.D / 2 ≤ r.C + 1 ∧ 2 ^ 44 / r.K * r.K ≤ 2 ^ 44 ∧ 2 ^ 44 / r.D < 2 ^ 44 / r.K * r.K / (r.D / 2) := by decide
  obtain ⟨h1, h2, h3, h4⟩ := h r hr
  obtain ⟨w, a, b, c, d⟩ := RimeEarned.Wit.reached.1 r.K ⟨r.D / 2, r.C, 4⟩ h1 h2 (2 ^ 44 / r.K)
  exact ⟨w, a, b ▸ h3, c, d ▸ h4⟩
/-- Some list of distinct sets of ranks has the length of the row. -/
theorem programs_nonempty : ∀ r ∈ rows, Nonempty (Programs r) := fun r hr => by
  have h : ∀ r ∈ rows, r.nl ≤ 2 ^ 16 := by decide
  obtain ⟨e⟩ : Nonempty (Fin r.nl ↪ Finset (Fin 16)) := Embedding.nonempty_of_card_le (by simpa using h r hr)
  exact ⟨⟨0, 0, e, fun _ => False, fun _ _ => False, fun _ _ => False⟩⟩
theorem fits_widest {r : Ints} (t : Programs r) (c : Challenge) :
    (r.row (widest t)).Fits c ↔ (∀ i, (r.row t).fixed i ≠ 0 → c i = (r.row t).fixed i) ∧ c ∈ Ball :=
  and_congr_right fun _ => by show c - _ + _ ∈ Ball ↔ _; rw [sub_add_cancel]
theorem share_widest {r : Ints} (t : Programs r) : 0.013 ≤ fitShare (r.row (widest t)) := by
  refine (Share.fitShare (1, 0.013) List.mem_cons_self (r.row t).fixed (fun i => by dsimp only; split_ifs <;> simp) ?_).trans ?_
  · exact card_eq_one.2 ⟨0, Finset.ext fun i => by simp⟩
  · refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc => ?_)) (Nat.cast_nonneg _)
    obtain ⟨b, a, -⟩ := mem_filter.1 hc
    exact mem_filter.2 ⟨b, (fits_widest t c).2 ⟨a, b⟩⟩
theorem widest_sound {r : Ints} (t : Programs r) : (widest t).Sound :=
  ⟨fun c h => ((fits_widest t c).1 h).2, le_trans (by norm_num) (share_widest t), fun _ _ h => h, fun _ _ h => ⟨h.1, fun z hz => by
    have := h.2 z hz
    convert this using 3
    exact Iff.rfl⟩⟩
theorem real_zero : real (0 : Pair) = 0 := by ext <;> simp [real]
theorem widest_check {r : Ints} (t : Programs r) (y) : (widest t).check 0 fun _ => some y := by
  refine ⟨?_, fun z _ => le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ h => ?_))) (Nat.zero_le _)⟩
  · rw [real_zero]; simp [Row.excess, energy]; positivity
  · have := (h _ rfl).2
    rw [real_zero] at this
    simp [nu, Row.inner, Row.shift, turn, scale_zero] at this
    exact absurd this (not_lt.2 (by positivity))
theorem flat_fits {r : Ints} (t : Programs r) : (r.row (widest t)).Fits (flat + (r.row (widest t)).fixed) :=
  (fits_widest t _).2 ⟨fun i h => by
    obtain rfl : i = 0 := by simpa using h
    exact (show flat 0 + 1 = 1 by decide +kernel), Levers.Wit.flat_ball⟩
theorem first_set {r} (hr : r ∈ rows) (t : Programs r) : ∃ I : (r.row t).Places, ∀ p, p ∈ I.1 ↔ p.divNat ≠ 0 ∧ p.modNat.val < r.m := by
  obtain ⟨-, -, hm, hA, hW⟩ := (Rows.plain r hr).1
  obtain ⟨I, -, k⟩ := Levers.Wit.places_first (ρ := r.row t) hm (o := 0) (x := 0) (keys := fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num)⟩)
    (fun _ => rfl) (by simp [Ints.edge]) fun p => by
    rw [Pi.zero_apply, Pi.zero_apply, ZMod.val_zero, zero_add, zero_add,
      Nat.div_eq_of_lt (Nat.div_lt_self (dA_pos (divides ((Dvd.intro _ rfl).trans hA) hW) p) one_lt_two), Nat.cast_zero]
  exact ⟨I, fun p => (k p).trans (by simp [Scored])⟩
theorem rowsLive : RowsLive := fun r hr => ⟨programs_nonempty r hr, fun t => by
  obtain ⟨D, n, hp⟩ := Levers.Wit.samplers (r.row (widest t)) (r.choice (1 / 2 ^ 60) 0) (by simp [Ints.choice]; positivity) (by simp [Ints.choice])
    (by simp [Ints.choice]) (by simp [Ints.choice])
  obtain ⟨I, -⟩ := first_set hr (widest t)
  have F := (Rows.rowsFit r hr _ (widest_sound t)).1 0 0
  have s1 := F.pieces.1
  have s2 := F.pieces.2.1
  refine ⟨widest_sound t, share_widest t, by norm_num, D, n, hp 0 ?_ _
    (fun _ => ⟨(I, flat), Option.mem_def.2 rfl, mem_filter.2 ⟨Levers.Wit.flat_ball, flat_fits t⟩⟩) (widest_check t _)⟩
  simp only [Row.piece, gauss₂, Bool.false_eq_true, if_false, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, RimeCapped.Wit.mem_each fun _ => Gauss.mem_support_gauss (by positivity) _ _, 0,
    RimeCapped.Wit.mem_each fun _ => Gauss.mem_support_gauss (by positivity) _ _, rfl⟩⟩
theorem rowsAdmit : RowsAdmit := fun r hr t => by
  obtain ⟨I, k⟩ := first_set hr (widest t)
  have pk : r.pk = 55296 := (by decide : ∀ r ∈ rows, r.pk = 55296) r hr
  have sq : r.sq = 1152 := (by decide : ∀ r ∈ rows, r.sq = 1152) r hr
  refine ⟨flat_fits t, ⟨fun v => ?_, by rw [sq]; exact_mod_cast flat_sq⟩, I, k, ?_⟩
  · have := flat_narrow 1 v
    rw [times_mulVec, ← energy_eq_dot] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by rw [pk]; norm_num) (energy_nonneg v))
  have key (a : r.m ≤ 34 ∧ 0 < r.fm ∧ r.fm ≤ 2 ^ 16 ∧ 16 ≤ r.fe) := fun pos L1 L2 sum => Levers.Wit.admissible_of flat_narrow (ρ := r.row t) rfl rfl (I := I)
    (fun p hp => ((k p).1 hp).2.trans_le a.1) (v1 := r.R1 / 2 ^ 20) (v2 := r.R2 / 2 ^ 20)
    (δ := r.chi * (1 - 0) ^ 2 / (2 ^ 40 / r.bB) - r.chi * (1 - 0) ^ 2 / (2 ^ 40 / r.bA))
    rfl rfl rfl rfl (add_sub_cancel _ _) rfl pos L1 L2 (le_trans sum (sub_le_sub_left (RimeCapped.Wit.log_le a.2.1 a.2.2.1 a.2.2.2) (r.nr / 2 ^ 16)))
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact key (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num [expo])

theorem wins : Wins := fun ρ pr D U u i cp w x msg => by
  refine (Levers.Wit.wins ρ D i w x msg).1.trans (RimeEarned.pr_aside_le _ (.right _ fun a => .right _ fun o => ?_))
  rcases o with _ | ⟨y, l⟩
  · exact .refl _
  have d {Q α : Type} {R : Q → Type} (p : Prog Q R α) : discard p = p >>= fun _ => pure () := rfl
  simp only [Option.elim, Levers.Wit.guess, Levers.Wit.hash, digest, challengeOf, d, via_bind, via_call, via_pure, serve_seq, serve_call, serve_pure, party,
    turned, step, answer, after, start, bind_assoc, pure_bind, map_pure, bind_map_left, Option.isSome_none, Bool.false_eq_true, if_false]
  refine .right _ fun _ => .right _ fun _ => .right _ fun _ => .right _ fun _ => ?_
  simpa using Prog.Below.map _ (A := id) fun _ h => ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, h⟩
end RimeCapped.Levers.Earned.Wit
