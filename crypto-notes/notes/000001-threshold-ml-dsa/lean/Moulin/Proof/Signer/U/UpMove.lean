import Moulin.Proof.Chain.MoveLift
import Moulin.Proof.Chain.MoveStep
import Moulin.Proof.Chain.MoveTable
import Moulin.Proof.Chain.OneTest
import Moulin.Proof.Signer.U.Plan
import Moulin.Proof.Signer.U.UpBase
open Common.Hop Common.Hop.Moment Moulin.Proof.OneKey
noncomputable section
namespace Moulin.Proof.Firm.Above
open Classical Function Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.OneKey
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key)
open scoped ENNReal
open Moulin.Proof.Chain.Move (between After after only answer_congr Fair Fine charge moment_flat moment_step weight one_le_psibar charge_le pairs against unfair_cover unfair_mean support_leaves)
open Shared.Gauss.Core (xp)
variable {C : Caps} {g : (z : Ora) → z.Ans} {α : Type} {fin : α → List KeyState → ℝ≥0∞} {a : ℝ}

theorem val_between (dead : ∀ o k, ¬ Passes k.cls.row k.s → fin o [k] = 0) (p : Prog Call Call.Reply α) :
    val (fun x l => fixed g (answer (one C) (ideal C .tested) x l)) fin p [] ≤ val (fun x l => fixed g (between C x l)) fin p [] := by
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
    exact dead o k p
theorem val_moved (T : Tools) (ha : 1 < a) (hb : a ≤ 2 ^ 16) (hg : Fair a g) (le : ∀ o l, fin o l ≤ 1)
    (p : Prog Call Call.Reply α) : val (fun x l => fixed g (between C x l)) fin p [] ≤
      xp ((1 + C.resharings) * Real.log (psibar a) / a) *
        val (fun x l => fixed g (answer (one C) (ideal C .moved) x l)) fin p [] ^ (1 - 1 / a) := by
  refine ((T.renyi a ha).2.2.2.2 _ _ _ _ _ _ (fun l => (l.map (charge a g)).sum)
    (fun l => l.length ≤ 1 ∧ ∀ k ∈ l, Fine C k) ?_ ?_ _ _ [] le (by simp)).2 _ ?_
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
        cases r <;> simp [Move.weight]
  · rintro (_ | ⟨k, _ | _⟩) i
    · have := Real.log_nonneg (one_le_psibar ha hb)
      simp only [List.map_nil, List.sum_nil, sub_self]; positivity
    · simpa using charge_le ha hb (i.2 k (by simp))
    · simp at i
theorem test_last (o : Plea) (b : ℕ → Log) (l l' : List KeyState) (h : OneKey.Alike l l') :
    fixed g (verdict o l b) true ≤ fixed g (verdict o (passing l') b) true := by
  rcases h with ⟨rfl, rfl⟩ | ⟨k, _, rfl, rfl, sh, rfl, -, -, hp⟩
  · exact le_rfl
  by_cases hl : k.live = none
  · rw [verdict_dead g o b hl]; exact zero_le
  · simp only [passing, List.map_cons, List.map_nil, if_pos (hp hl)]
    exact le_of_eq (congrArg (fixed g · true) (verdict_shown o b k sh).symm)
theorem _root_.Moulin.Proof.Firm.tests (_ : Tools) : Tests := by
  intro C B
  rw [firm, single, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_cover Ora.law fun g => ?_)
  refine (fixed_listed _ _ id B).trans_le (le_of_le_of_eq ?_ (fixed_listed _ _ passing B).symm)
  refine val_le_lost OneKey.Alike Lost (lost_stays C _) ?_ (fun a : Plea × (ℕ → Log) => test_last a.1 a.2) (test_step C _) _ _ _ (.inl ⟨rfl, rfl⟩)
  rintro o _ ⟨k, rfl, -, hl⟩
  exact verdict_dead _ o.1 o.2 hl
theorem _root_.Moulin.Proof.Firm.moves (T : Tools) : Moves := fun C B a ha hb => by
  have t0 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one (by linarith)]; exact ha
  have t1 : 1 - 1 / a < 1 := sub_lt_self _ (by positivity)
  have p0 : 0 < psibar a := by linarith [one_le_psibar ha hb]
  let run (m : Form) := play (pure ((), [], fun _ => [])) (listing (answer (one C) (ideal C m)) fun x v _ => logged x v)
    (fun o s => verdict o (passing s.1) s.2) B
  have key := Move.lazy_power Ora.law (run .tested) (run .moved) (xp ((1 + C.resharings) * Real.log (psibar a) / a)) t0 t1 pairs
    (fun k ω => Ora.tie k.1 ω) (fun k _ _ e => by injection e) (fun k _ => Move.point a k.2) (against a) fun g => by
      by_cases f : Fair a g
      · rw [fixed_listed, fixed_listed]
        refine ((val_between (fun o k p => ?_) _).trans (val_moved T ha hb f (fun _ _ => PMF.coe_le_one _ _) _)).trans le_add_self
        rw [show passing [k] = [{ k with live := none }] by simp [passing, p]]
        exact verdict_dead g o.1 o.2 rfl
      · exact ((PMF.coe_le_one _ _).trans (unfair_cover f)).trans le_self_add
  replace key := key.trans (add_le_add_left (unfair_mean ha hb) _)
  have e0 : 0 ≤ eTable := (Real.exp_pos _).le
  rw [single, single, chance_on, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (key.trans_eq ?_)
  rw [ENNReal.ofReal_add e0 (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg t0.le, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    Real.rpow_def_of_pos p0, ← mul_div_assoc, mul_comm (Real.log _)]
end Moulin.Proof.Firm.Above
