import RobustTables.Proof.Ahead.Plan
import MoulinTables.Proof.Wire.Locks.Rare.Tools

/-! # The chance that a guess at a key or a salt is true

A key or salt that is shut has not been drawn, so each logged guess is true with a chance of at most `ε`. -/
noncomputable section
namespace RobustTables.Ahead
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores.Wire.Locks (Reads lazy_or)
open MoulinTables.Wire.Locks (reads_off reads_each test_stays)
open scoped ENNReal
namespace Guessing
variable {p : Profile} {X : Firm p} (ν : Shares → PMF Pair) (C : Finset p.Party)

/-- The side after an operation. -/
def after : Op X → Side X → Side X
  | .keys a, S => { S with opened := insert a S.opened }
  | .salt j a, S => { S with sent := insert (j, a) S.sent }
  | .ask z, S => (place z).elim S fun γ => if S.Shut C γ.1 then { S with log := γ :: S.log } else S
  | _, S => S
/-- The cell holds no key or salt that is shut. -/
def Free (S : Side X) (c : Cell X) : Prop := ∀ s : Secret p, c.2 = s.spot X → ¬ S.Shut C s
/-- Keys and salts that are shut have not been drawn. -/
def Shut (t : Side X × Tab fun c : Cell X => c.1.Val) : Prop := ∀ s : Secret p, t.1.Shut C s → t.2 (s.kind X, s.spot X) = none
/-- The chance that a guess in the log is true. -/
def risk (t : Side X × Tab fun c : Cell X => c.1.Val) : ℝ≥0∞ := lazy (fun c : Cell X => c.1.law ν) (anyTrue t.1.log) t.2 True

theorem leaves_seq {Q α β : Type} {R : Q → Type} {P : β → Prop} (q : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (q >>= f) := by
  induction q with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {Q α β : Type} {R : Q → Type} {P : β → Prop} (f : α → β) (q : Prog Q R α) (h : ∀ a, P (f a)) : Leaves P (f <$> q) :=
  leaves_seq q h
theorem side_after (x : Op X) (S : Side X) : Leaves (fun r => r.2 = after C x S) (onCells ν C false false x S) := by
  cases x with
  | ask z =>
    simp only [onCells, after]
    cases place z with
    | none => exact leaves_map _ _ fun _ => rfl
    | some γ =>
      simp only [Option.elim]
      split_ifs
      · exact leaves_map _ _ fun _ => rfl
      · exact leaves_seq _ fun _ => leaves_map _ _ fun _ => rfl
  | _ => exact leaves_map _ _ fun _ => rfl
theorem shut_after {x : Op X} {S : Side X} {s : Secret p} (h : (after C x S).Shut C s) : S.Shut C s := by
  cases x with
  | keys a => cases s; exacts [⟨h.1, fun e => h.2 (.inr e)⟩, h]
  | salt j a => cases s; exacts [h, fun e => h (.inr e)]
  | ask z =>
    simp only [after] at h
    cases e : place z with
    | none => rw [e] at h; exact h
    | some γ => rw [e] at h; simp only [Option.elim] at h; split_ifs at h <;> cases s <;> exact h
  | _ => exact h
theorem log_after (x : Op X) (S : Side X) : (after C x S).log = S.log ∨
    placed x = true ∧ ∃ γ, (after C x S).Shut C γ.1 ∧ (after C x S).log = γ :: S.log := by
  cases x with
  | ask z =>
    simp only [after, placed]
    cases place z with
    | none => exact .inl rfl
    | some γ =>
      simp only [Option.elim]
      split_ifs with a
      · refine .inr ⟨rfl, γ, ?_, rfl⟩
        obtain ⟨s, v⟩ := γ; cases s <;> exact a
      · exact .inl rfl
  | _ => exact .inl rfl

theorem reads_cell {A : Cell X → Prop} {k : Kind X} {i : Spot X} (h : A (k, i)) : Reads A (cell k i) := ⟨h, fun _ => trivial⟩
theorem reads_every {Q O β : Type} {R : Q → Type} [Fintype O] {A : Q → Prop} {f : O → Prog Q R β} (h : ∀ o, Reads A (f o)) : Reads A (every f) :=
  (reads_each fun _ => h _).map _
theorem free_table (S : Side X) (z : X.Early) : Reads (Free C S) (table z) := (reads_cell fun s e => by cases s <;> cases e).map _
theorem free_home (S : Side X) (z : X.Early) : Reads (Free C S) (home z) := (reads_cell fun s e => by cases z <;> cases s <;> cases e).map _
theorem spot_inj {s s' : Secret p} (e : s.spot X = s'.spot X) : s = s' := by cases s <;> cases s' <;> cases e <;> rfl
theorem reads_free (x : Op X) (S : Side X) : Reads (Free C (after C x S)) (onCells ν C false false x S) := by
  cases x with
  | known a =>
    refine (reads_every fun o => ?_).map _
    split_ifs with k
    · exact reads_cell fun s e => by cases spot_inj (s := .key a o) e; exact fun h => h.1 k
    · trivial
  | keys a => exact (reads_every fun o => reads_cell fun s e => by cases spot_inj (s := .key a o) e; exact fun h => h.2 (.inl rfl)).map _
  | salt j a => exact (reads_cell fun s e => by cases spot_inj (s := .salt j a) e; exact fun h => h (.inl rfl)).map _
  | ask z =>
    simp only [onCells, after]
    cases place z with
    | none => exact (free_table C _ z).map _
    | some γ =>
      simp only [Option.elim]
      split_ifs with a
      · exact (free_table C _ z).map _
      · refine Reads.bind (reads_cell fun s e => by cases spot_inj e; exact a) fun v => Reads.map _ ?_
        split_ifs; exacts [free_home C _ z, free_table C _ z]
  | draw j a c => exact fun _ => trivial
  | fresh j a m => exact fun _ => trivial
  | _ => exact (reads_cell fun s e => by cases s <;> cases e).map _

variable {C} {C' : Finset p.Party} {ε : ℝ}
theorem guess_le (F : X.Fine C C' ε) (γ : Guess X) {T : Tab fun c : Cell X => c.1.Val} (n : T (γ.1.kind X, γ.1.spot X) = none) :
    lazy (fun c : Cell X => c.1.law ν) ((· = γ.2) <$> secret γ.1) T True ≤ .ofReal ε := by
  have (W : Type) [Fintype W] [Nonempty W] (y : W) (h : 1 / (Fintype.card W : ℝ) ≤ ε) : mean (unif W) (fun x => ind (x = y)) ≤ .ofReal ε := by
    rw [mean_ind_eq, unif_apply]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
  rw [MoulinCores.Blur.lazy_ro, lawWith_map, secret, cell, lawWith_call, ro_none _ n, ← mean_ind_true, mean_map, mean_map, mean_map]
  obtain ⟨c, y⟩ := γ
  cases c
  · exact this _ y F.ok.rings.large.1
  · refine this Salt y (le_trans (le_of_eq ?_) F.ok.salts)
    rw [MoulinCores.bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Real.rpow_neg (by norm_num), one_div]
    norm_num

theorem step_le (F : X.Fine C C' ε) (x : Op X) (t : Side X × Tab fun c : Cell X => c.1.Val) (h : Shut C t) :
    (∀ r ∈ (under (ro fun c : Cell X => c.1.law ν) (onCells ν C false false) x t).support, Shut C r.2) ∧
    mean (under (ro fun c : Cell X => c.1.law ν) (onCells ν C false false) x t) (fun r => risk ν r.2) ≤ risk ν t + (placed x).toNat * .ofReal ε := by
  obtain ⟨S, T⟩ := t
  have key : ∀ r ∈ (lawWith (ro fun c : Cell X => c.1.law ν) (onCells ν C false false x S) T).support,
      r.1.2 = after C x S ∧ Shut C (r.1.2, r.2) := fun r hr => by
    have e := lawWith_leaves (side_after ν C x S) _ r hr
    refine ⟨e, fun s hs => ?_⟩
    rw [e] at hs
    exact (reads_off (reads_free ν C x S) hr fun a => a s rfl hs).trans (h s (shut_after C hs))
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (key y hy).2
  rw [under, mean_map, show risk ν (S, T) = _ from (test_stays (onCells ν C false false x S) (anyTrue S.log) T).symm, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨e, sh⟩ := key r hr
  rcases log_after C x S with l | ⟨c, γ, n, l⟩
  · simp only [risk, e, l]; exact le_self_add
  · simp only [risk, e, l, c, Bool.toNat_true, Nat.cast_one, one_mul]
    exact (lazy_or _ _ _).trans ((add_le_add (guess_le ν F γ (sh γ.1 (e ▸ n))) le_rfl).trans_eq (add_comm _ _))
end Guessing

open Guessing in
theorem rare : Rare := fun p X ν C C' ε D n F calls => by
  have e : lose ν C D = mean (lawWith (under (ro fun c : Cell X => c.1.law ν) (onCells ν C false false)) D ({}, fun _ => none)) fun r => risk ν r.2 := by
    rw [lose, second, drawn, MoulinCores.Blur.lazy_seq, mean_bind, mean_lawWith_serve]
    refine congrArg _ (funext fun r => ?_)
    rw [risk, ← mean_ind_true, MoulinCores.Blur.lazy_seq, MoulinCores.Blur.lazy_ro, mean_bind, mean_map]
    refine congrArg _ (funext fun y => ?_)
    rw [lazy_pure, mean_pure]
  rw [e]
  have := mean_lawWith_le_calls (h := under (ro fun c : Cell X => c.1.law ν) (onCells ν C false false)) (Ψ := risk ν) (Inv := fun _ => Shut C)
    (c := fun _ => false) (fun x t _ _ i => (step_le ν F x t i).1) (fun x t _ _ i => (step_le ν F x t i).2) calls (Prog.Calls.none D 0).law
    (s := ({}, fun _ => none)) fun _ _ => rfl
  refine this.trans_eq ?_
  rw [show risk ν (({} : Side X), fun _ => none) = 0 by simp [risk, anyTrue, lazy_pure], zero_add]

end RobustTables.Ahead
