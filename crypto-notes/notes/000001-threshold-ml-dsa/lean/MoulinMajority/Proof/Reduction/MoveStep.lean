import Moulin.Proof.Chain.MoveStep
import MoulinMajority.Proof.Reduction.MoveMoment
open Common.Hop Common.Hop.Moment
noncomputable section
namespace MoulinMajority.Reduction.Move
open Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Chain.Move MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Finset Function Shared.Games Common Shared.Gauss.Core
open Common.Hop (val)
open scoped ENNReal
variable (C : Caps) (g : (z : Ora) → z.Ans)

abbrev Host := (x : Call) → List KeyState → X (x.Reply × List KeyState)
def worth (h : Host) (B : IdealSigner.Caller) : ℝ≥0∞ :=
  Hop.val (fun x l => fixed g (h x l)) (fun o l => fixed g (verdict o (passing l)) true) (B ()) []
theorem fixed_single (h : Host) (B : IdealSigner.Caller) :
    fixed g (play (pure ((), [])) h (fun o l => verdict o (passing l)) B) true = worth g h B := by
  rw [play, fixed_bind, fixed_pure, PMF.pure_bind]; exact fixed_run g h (fun o l => verdict o (passing l)) (B ()) []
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
theorem answer_congr {c c' : (x : Step) → KeyState → X (Option (x.Value × KeyState))} {l : List KeyState}
    (h : ∀ k ∈ l, ∀ y, c y k = c' y k) (x : Call) : answer C c x l = answer C c' x l := by
  cases x with
  | ora z => rfl
  | key cls => rfl
  | under κ y =>
    simp only [answer]
    cases e : l[κ]? with
    | none => rfl
    | some k => simp only [h k (List.mem_of_getElem? e)]
theorem worth_between (B : IdealSigner.Caller) : worth g (answer (one C) (ideal C .tested)) B ≤ worth g (between C) B := by
  refine val_until (fun l => ∃ k, l = [k] ∧ ¬ Moulin.Proof.Passes k.cls.row k.s) ?_ ?_ ?_ (fun _ _ _ => le_rfl) _ _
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
theorem worth_moved (T : Tools) (ha : 1 < a) (hb : a ≤ 2 ^ 16) (hg : Fair a g) (B : IdealSigner.Caller) :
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
        cases r <;> simp [Move.weight]
  · rintro (_ | ⟨k, _ | _⟩) i
    · have := Real.log_nonneg (one_le_psibar ha hb)
      simp only [List.map_nil, List.sum_nil, sub_self]; positivity
    · simpa using charge_le ha hb (i.2 k (by simp))
    · simp at i
end MoulinMajority.Reduction.Move
