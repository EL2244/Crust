import Moulin.Proof.Chain.MoveLift
import Moulin.Proof.Lines.Chain.MoveStep
import Moulin.Proof.Lines.Chain.MoveTable
import Moulin.Proof.Lines.Rows.Games
open Common.Hop Common.Hop.Moment Moulin.Proof.Lines.Chain
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Move.Mix
export Moulin.Proof.Lines.Rows (step signs reply ideal single core Tests Moves Plants Guards Dithers Tilts Sets Swaps number kind)
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box Shared.Gauss.Core
open Shared.Gauss (times conj)
open scoped ENNReal
variable (C : Caps) (a : ℝ) (g : (z : Ora) → z.Ans)

def mixed (x : Step) (k : KeyState) : X (Option (x.Value × KeyState)) :=
  if Passes k.cls.row k.s then ideal C .tested x k else ideal C .moved x k
variable {C a g}

theorem kept (m : Form) (x : Step) (k : KeyState) : Leaves (Kept C k) (ideal C m x k) := by
  have all {β γ : Type} {P : γ → Prop} (p : X β) {f : β → X γ} (h : ∀ b, Leaves P (f b)) : Leaves P (p >>= f) :=
    leaves_bind (leaves_true p) fun b _ => h b
  cases x with
  | publish =>
    simp only [ideal]; split
    · exact all _ fun _ => all _ fun _ => kept_some _ ⟨rfl, rfl, id⟩
    · exact kept_none k
  | use u =>
    simp only [ideal, step]; split
    · exact leaves_map _ fun | none => kept_none k | some _ => kept_some _ ⟨rfl, rfl, id⟩
    · exact kept_none k
  | mask j rid =>
    simp only [ideal, step, moves]; split_ifs with _ h h
    · exact leaves_map _ fun _ => kept_some _ ⟨rfl, rfl, fine_add _ h.1 h.2.1⟩
    · exact kept_none k
    · exact all _ fun _ => kept_some _ ⟨rfl, rfl, fine_add _ h.1 h.2.1⟩
    · exact kept_none k
  | seed j =>
    simp only [ideal, step, moves]; split_ifs <;> split
    all_goals first | exact kept_none k | exact leaves_map _ fun _ => kept_some _ ⟨rfl, rfl, fine_put _ _⟩
  | sums j =>
    simp only [ideal, step, moves]; split_ifs <;> split
    · exact leaves_map _ fun _ => kept_some _ ⟨rfl, rfl, fine_put _ _⟩
    · exact kept_none k
    · exact all _ fun _ => all _ fun _ => kept_some _ ⟨rfl, rfl, fine_put _ _⟩
    · exact kept_none k
end Moulin.Proof.Lines.Chain.Move.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.Chain.Move.Mix
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box Shared.Gauss.Core
open scoped ENNReal
variable {C : Caps} {a : ℝ} {g : (z : Ora) → z.Ans} {k : KeyState}

theorem moment_move1 (ha : 1 < a) (p : Passes k.cls.row k.s) (j : ℕ) (rid : Dig) :
    moment a (fixed g (step C (.mask j rid) k)) (fixed g (moves C none (.mask j rid) k)) (weight a g k) ≤ 1 := by
  simp only [step, moves]; split_ifs
  · let f (D : Vec 5 ℤ) : Option (Vec 5 ℤ × KeyState) := some (D, { k with runs := k.runs ++ [(j, ⟨rid, D, none, none⟩)] })
    have := moment_pays (g := g) (k := k) ha f (moment_sub ha k.s.1) fun D => by
      simp only [f, Option.elim, charge, p, if_true, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, cost, norm2]; ring
    rw [PMF.map_comp] at this
    exact this
  · exact moment_none ha
theorem moment_omega (ha : 1 < a) (hb : a ≤ 2 ^ 16) (hg : Fair a g) (p : Passes k.cls.row k.s) (h : Fine C k) (j : ℕ) :
    moment a (fixed g (step C (.seed j) k)) (fixed g (moves C none (.seed j) k)) (weight a g k) ≤ 1 := by
  cases l : k.runs.lookup j with
  | none => simp only [step, moves, l]; exact moment_none ha
  | some x =>
    obtain ⟨rid, D, _ | ω, Xi⟩ := x
    · simp only [step, moves, l, ite_self, Option.elim]
      rw [moment_self ha, fixed_map, avg_map]
      simp only [Function.comp_def, weight, Option.elim, charge_put p h _ l]
      rw [show fixed g (sample (unif Omega) : X Omega) = unif Omega from PMF.bind_pure _]
      cases Xi with
      | none => exact omega_mean ha hb hg rid (norm2_le p) (Real.exp_log (by linarith [one_le_psibar ha hb]))
      | some Xi => simp only [cost, sub_self, xp_zero, avg_const, le_refl]
    · simp only [step, moves, l]; exact moment_none ha
theorem moment_move2 (ha : 1 < a) (p : Passes k.cls.row k.s) (h : Fine C k) (j : ℕ) :
    moment a (fixed g (step C (.sums j) k)) (fixed g (moves C none (.sums j) k)) (weight a g k) ≤ 1 := by
  cases l : k.runs.lookup j with
  | none => simp only [step, moves, l]; exact moment_none ha
  | some x =>
    obtain ⟨rid, D, _ | ω, _ | Xi⟩ := x <;> simp only [step, moves, l]
    any_goals exact moment_none ha
    let f (Xi : Fin 21 → ℤ) : Option ((Fin 21 → ℤ) × KeyState) := some (Xi, k.put j ⟨rid, D, some ω, some Xi⟩)
    have := moment_pays (g := g) (k := k) ha f (moment_add ha (weigh (g (.tie rid ω)) k.s.1)) fun Xi => by
      simp only [f, Option.elim, charge_put p h _ l, cost, rows]; ring
    rw [PMF.map_comp] at this
    exact this
theorem moment_step (ha : 1 < a) (hb : a ≤ 2 ^ 16) (hg : Fair a g) (x : Step) (h : Fine C k) :
    moment a (fixed g (mixed C x k)) (fixed g (ideal C .moved x k)) (weight a g k) ≤ 1 := by
  unfold mixed; split_ifs with p
  · cases x with
    | mask j rid => simp only [ideal, reduceCtorEq, if_false, if_true]; exact moment_move1 ha p j rid
    | seed j => simp only [ideal, reduceCtorEq, if_false, if_true]; exact moment_omega ha hb hg p h j
    | sums j => simp only [ideal, reduceCtorEq, if_false, if_true]; exact moment_move2 ha p h j
    | publish =>
      refine moment_same ha ?_
      simp only [ideal]; split
      · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
      · rfl
    | use u =>
      refine moment_same ha ?_
      simp only [ideal, step]; split
      · exact leaves_map _ fun | none => rfl | some _ => rfl
      · rfl
  · rw [moment_self ha]
    refine (avg_le_avg fun r hr => ?_).trans (avg_const _ 1).le
    have := support_leaves g (kept .moved x k) r hr
    cases r with
    | none => simp [weight, xp_zero]
    | some y => simp [weight, charge, p, (this y rfl).1, (this y rfl).2.1, xp_zero]
end Moulin.Proof.Lines.Chain.Move.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.Chain.Move.Mix
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box Shared.Gauss.Core
open Common.Hop (val)
open scoped ENNReal
variable (C : Caps) (g : (z : Ora) → z.Ans)

def between : Host := fun x l => answer (one C) (if l.length ≤ 1 then mixed C else ideal C .tested) x l
variable {C g}
theorem after (m : Form) (x : Call) {l : List KeyState} (h : l.length ≤ 1) :
    Leaves (fun r => After C l r.2) (answer (one C) (ideal C m) x l) := by
  cases x with
  | ora z => exact leaves_map _ fun _ => .inl rfl
  | key cls =>
    simp only [answer]; split_ifs with c
    · obtain rfl : l = [] := List.length_eq_zero_iff.1 (Nat.lt_one_iff.1 c)
      exact leaves_map _ fun s => .inr (.inl ⟨rfl, cls, s, rfl⟩)
    · exact .inl rfl
  | under κ y =>
    simp only [answer]
    cases e : l[κ]? with
    | none => exact .inl rfl
    | some k =>
      obtain ⟨rfl, rfl⟩ := only h e
      exact leaves_bind (kept m y k) fun
        | none, _ => .inl rfl
        | some r, p => .inr (.inr ⟨k, r.2, rfl, rfl, p r rfl⟩)
theorem worth_between (B : Box.Caller) : worth g (answer (one C) (ideal C .tested)) B ≤ worth g (between C) B := by
  refine val_until (fun l => ∃ k, l = [k] ∧ ¬ Passes k.cls.row k.s) ?_ ?_ ?_ (fun _ _ _ => le_rfl) _ _
  · rintro x _ ⟨k, rfl, p⟩ r hr
    rcases support_leaves g (after .tested x (le_refl 1)) r hr with e | ⟨e, -⟩ | ⟨k₁, k', e, e', c, s, -⟩
    · exact ⟨k, e, p⟩
    · simp at e
    · obtain rfl := List.singleton_injective e
      exact ⟨k', e', by rwa [c, s]⟩
  · intro x l r n _
    refine le_of_eq (congrArg (fun p => fixed g p r) (answer_congr (fun k hk y => ?_) x))
    split_ifs with c
    · obtain ⟨i, e⟩ := List.getElem?_of_mem hk
      exact (if_pos (not_not.1 fun p => n ⟨k, (only c e).1, p⟩)).symm
    · rfl
  · rintro o _ ⟨k, rfl, p⟩
    have e : passing [k] = [{ k with live := none }] := by simp [passing, p]
    rw [e]
    exact not_not.1 fun z => nomatch support_leaves g (verdict_dead o rfl) true z
variable {a : ℝ}
theorem worth_moved (T : Tools) (ha : 1 < a) (hb : a ≤ 2 ^ 16) (hg : Fair a g) (B : Box.Caller) :
    worth g (between C) B ≤ xp ((1 + C.resharings) * Real.log (psibar a) / a) *
      worth g (answer (one C) (ideal C .moved)) B ^ (1 - 1 / a) := by
  refine ((T.renyi a ha).2.2.2.2 _ _ _ _ _ _ (fun l => (l.map (charge a g)).sum)
    (fun l => l.length ≤ 1 ∧ ∀ k ∈ l, Fine C k) ?_ ?_ _ _ [] (fun _ _ => PMF.coe_le_one _ _) (by simp)).2 _ ?_
  · intro x l i r hr
    rcases support_leaves g (after .moved x i.1) r hr with e | ⟨-, cls, s, e⟩ | ⟨k, k', rfl, e, -, -, f⟩ <;> rw [e]
    · exact i
    · simp [Fine]
    · simpa using f (i.2 k (by simp))
  · intro x l i
    simp only [between, i.1, if_true]
    cases x with
    | ora z => exact moment_flat ha (leaves_map _ fun _ => rfl)
    | key cls =>
      refine moment_flat ha ?_
      simp only [answer]; split_ifs
      · exact leaves_map _ fun _ => by simp [charge]
      · rfl
    | under κ y =>
      simp only [answer]
      cases e : l[κ]? with
      | none => exact moment_flat ha rfl
      | some k =>
        obtain ⟨rfl, rfl⟩ := only i.1 e
        simp only [fixed_map]
        refine (moment_map ha ..).trans (le_trans (moment_mono _ _ _ fun r => ?_) (moment_step ha hb hg y (i.2 k (by simp))))
        cases r <;> simp [weight]
  · rintro (_ | ⟨k, _ | _⟩) i
    · have := Real.log_nonneg (one_le_psibar ha hb)
      simp only [List.map_nil, List.sum_nil, sub_self]; positivity
    · simpa using charge_le ha hb (i.2 k (by simp))
    · simp at i
end Moulin.Proof.Lines.Chain.Move.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.Rows
export Moulin.Proof.Lines.Chain.Move.Mix (worth_moved worth_between between)
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box Shared.Gauss.Core Moulin.Proof.Lines.Chain.Move
open Common.Hop (Tools)
open scoped ENNReal

theorem moves_step (T : Tools) : Moves := fun C B a ha hb => by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have t0 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one (by linarith)]; exact ha
  have t1 : 1 - 1 / a < 1 := sub_lt_self _ (by positivity)
  have p0 : 0 < psibar a := by linarith [one_le_psibar ha hb]
  let run (m : Form) := play (pure ((), [])) (answer (one C) (ideal C m)) (fun o l => verdict o (passing l)) B
  have key := Chain.Move.lazy_power Ora.law (run .tested) (run .moved) (xp ((1 + C.resharings) * Real.log (psibar a) / a)) t0 t1 pairs
    (fun k ω => Ora.tie k.1 ω) (fun k _ _ e => by injection e) (fun k _ => point a k.2) (against a) fun g => by
      by_cases f : Fair a g
      · rw [fixed_single, fixed_single]
        exact ((worth_between B).trans (worth_moved T ha hb f B)).trans le_add_self
      · exact ((PMF.coe_le_one _ _).trans (unfair_cover f)).trans le_self_add
  replace key := key.trans (add_le_add_left (unfair_mean ha hb) _)
  have e0 : 0 ≤ eTable := (Real.exp_pos _).le
  rw [single, single, chance_on, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (key.trans_eq ?_)
  rw [ENNReal.ofReal_add e0 (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg t0.le, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    Real.rpow_def_of_pos p0, ← mul_div_assoc, mul_comm (Real.log _)]
end Moulin.Proof.Lines.Rows
end
