import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Carries.Run
import Graupel.Adaptive.Keygen.Proof.Plays.Sum
import Graupel.Adaptive.Keygen.Proof.Plays.Store
/-! # In the cell of h, the offset in the message of h may be carried by the pads -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Gather
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Padded Halves Public Stream Message honest lead)
open Graupel.Keygen.Whole.Order (take_range)
open Graupel.Adaptive.Keygen.Plays (step_none step_some mem_honest note_round send_round)
namespace Carry
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {U : Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded}

/-! ## The host below -/
theorem below_left (x) (l : Low U) : low U (.inl x) l = (U.answer x l.2).map fun r => (r.1, l.1, r.2) := by
  simp only [low, under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem calm_left {x} (n : ∀ i, x ≠ .inl (.inl (.corrupt i))) {l : Low U} {r}
    (hr : r ∈ (lawWith (low U) (call (Sum.inl x)) l).support) : U.fallen r.2.2 = U.fallen l.2 := by
  rw [lawWith_call, below_left] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact U.keeps _ _ n y hy
theorem calm_right {z} {l : Low U} {r} (hr : r ∈ (lawWith (low U) (call (Sum.inr z)) l).support) : U.fallen r.2.2 = U.fallen l.2 := by
  rw [lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  simp only [keeps] at hy
  split at hy
  · rw [mem_lawWith_pure.1 hy]
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    rw [(mem_lawWith_sample.1 hw).2]
theorem calm_relay {z} {l : Low U} {r} (hr : r ∈ (lawWith (low U) (relay T N F P z) l).support) : U.fallen r.2.2 = U.fallen l.2 := by
  rcases z with z | (ω | ω | ω)
  · exact calm_left (x := .inl (.inl (.oracle z))) nofun hr
  all_goals
    simp only [relay] at hr
    split_ifs at hr
    exacts [by rw [mem_lawWith_pure.1 hr], calm_right hr]
theorem calm_code {α : Type} (p : Code α) {l : Low U} {r} (hr : r ∈ (lawWith (low U) (p.via (relay T N F P)) l).support) :
    U.fallen r.2.2 = U.fallen l.2 := by
  rw [lawWith_via] at hr
  exact lawWith_inv (h := fun x t => lawWith (low U) (relay T N F P x) t) (Inv := fun l' : Low U => U.fallen l'.2 = U.fallen l.2)
    (fun _ _ e _ hr => (calm_relay hr).trans e) p rfl r hr

/-! ## The parties' code -/
/-- How a step moves the round of the party. -/
theorem step_round {C s i x O u} {l : Low U} {r}
    (hr : r ∈ (lawWith (low U) ((Run.step T N C loads s i x O u).via (relay T N F P)) l).support) :
    (∀ j, j ≠ i → r.1.2.round j = s.round j) ∧ if (r.1.1.bind Sum.getLeft?).isSome then
      22 ≤ s.round i ∧ s.round i ≤ 30 ∧ r.1.2.round i = s.round i + 1
      else r.1.2.round i = s.round i ∨ 22 ≤ s.round i ∧ (r.1.2.round i = 0 ∨ r.1.2.round i = 32) := by
  rcases e : (s.view i).take (s.round i) x with _ | p
  · rw [step_none O e] at hr
    rw [show r = _ from mem_lawWith_pure.1 hr]
    exact ⟨fun _ _ => rfl, .inl rfl⟩
  rw [step_some O e, via_map] at hr
  obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
  have range := take_range e
  unfold Plays.after
  dsimp only
  split_ifs with a c <;> try contradiction
  all_goals first
    | exact ⟨fun _ n => update_of_ne n .., .inr ⟨range.1, .inl (update_self ..)⟩⟩
    | exact ⟨fun _ n => by simp [update_of_ne n], .inr ⟨range.1, .inr (update_self ..)⟩⟩
    | exact ⟨fun _ n => by simp [update_of_ne n], range.1, by omega, by simp⟩
variable (h U) in
/-- The layer's round of h and its fallen parties are those of the parties and of the host below. -/
def Synced (ι : ℕ) (C : Finset Party) (t : (Bool × Desk D) × Low U) : Prop :=
  t.1.2.fallen = C ∧ U.fallen t.2.2 = C ∧ #C < T ∧ (t.1.1 = false → t.1.2.run.round h = 21 ∧ ι = 22) ∧
    (22 ≤ t.1.2.run.round h → t.1.2.run.round h ≤ 30 → ι = t.1.2.run.round h)
theorem reply_mem {i x O u n k} {l : Low U} {r}
    (hr : r ∈ (lawWith (low U) (acting T N loads D F P d b (.inl (.reply i x O u)) (n, k)) l).support) :
    U.fallen r.2.2 = U.fallen l.2 ∧ r.1.2.1 = n ∧ r.1.2.2.fallen = k.fallen ∧ (r.1.1.isSome → i ∈ honest N k.fallen) ∧
    (∀ j, j ≠ i → r.1.2.2.run.round j = k.run.round j) ∧ if r.1.1.isSome then
      22 ≤ k.run.round i ∧ k.run.round i ≤ 30 ∧ r.1.2.2.run.round i = k.run.round i + 1
      else r.1.2.2.run.round i = k.run.round i ∨ 22 ≤ k.run.round i ∧ (r.1.2.2.run.round i = 0 ∨ r.1.2.2.run.round i = 32) := by
  simp only [acting] at hr
  by_cases hi : i ∈ honest N k.fallen
  swap
  · rw [if_pos hi] at hr
    rw [mem_lawWith_pure.1 hr]
    exact ⟨rfl, rfl, rfl, nofun, fun _ _ => rfl, .inl rfl⟩
  rw [if_neg (not_not.2 hi)] at hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  have calm := calm_code _ hy
  have round := step_round hy
  split_ifs at hr
  · obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    exact ⟨(calm_left (x := .inl (.inr _)) nofun hw).trans calm, rfl, rfl, fun _ => hi, round⟩
  · rw [show r = _ from mem_lawWith_pure.1 hr]
    exact ⟨calm, rfl, rfl, fun _ => hi, round⟩
theorem fits : Fits h o (under (low U) (offing h loads D P d b o)) (under (low U) (acting T N loads D F P d b)) (Synced h U) where
  same x t n := by
    rcases x with (x | z | ⟨i, r, O, u⟩ | i) | σ <;> try rfl
    have q : i ≠ h := fun q => n r O u (by rw [q])
    simp only [under, offing, q, if_false, Option.map_id', lawWith_map, PMF.map_comp]
    rfl
  own r O u ι C t j := by
    obtain ⟨⟨n, k⟩, l⟩ := t
    simp only [under, offing, if_true, lawWith_map, PMF.map_comp]
    refine bind_congr_support _ fun y hy => congrArg PMF.pure ?_
    obtain ⟨-, -, -, -, -, round⟩ := reply_mem hy
    obtain ⟨⟨_ | m, s⟩, l'⟩ := y
    · rfl
    obtain ⟨a, a', e⟩ := round
    exact congrArg (fun z => (some (shifted o z m), s, l')) (e.trans (congrArg (· + 1) (j.2.2.2.2 a a').symm))
  reply i r O u ι C t j y₀ hy₀ := by
    obtain ⟨⟨n, k⟩, l⟩ := t
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy₀
    clear hy₀
    obtain ⟨calm, named, fallen, honest, other, round⟩ := reply_mem hy
    obtain ⟨j₁, j₂, few, waits, now⟩ := j
    dsimp only at j₁ j₂ waits now
    refine ⟨fun s => j₁ ▸ honest s, fallen.trans j₁, calm.trans j₂, few, ?_⟩
    dsimp only
    rw [named]
    by_cases q : i = h
    · subst q
      by_cases s : y.1.1.isSome
      · rw [if_pos s] at round
        rw [if_pos ⟨s, rfl⟩]
        exact ⟨fun z => by have := waits z; omega, fun _ _ => by have := now round.1 round.2.1; omega⟩
      · rw [if_neg s] at round
        rw [if_neg fun z => s z.1]
        exact ⟨fun z => by have := waits z; omega, fun _ _ => by omega⟩
    · rw [if_neg fun z => q z.2, other h (Ne.symm q)]
      exact ⟨waits, now⟩
  fall i ι C t j y₀ hy₀ := by
    obtain ⟨⟨n, k⟩, l⟩ := t
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy₀
    clear hy₀
    obtain ⟨j₁, j₂, few, rest⟩ := j
    simp only [acting] at hy
    by_cases big : N ≤ i.val
    · rw [if_pos big] at hy; rw [mem_lawWith_pure.1 hy]; exact ⟨nofun, j₁, j₂, few, rest⟩
    rw [if_neg big] at hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    rw [pass, lawWith_call, below_left] at hw
    obtain ⟨⟨_ | a, u⟩, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw <;> obtain ⟨iff, e⟩ := U.falls i _ _ hu
    · exact ⟨nofun, j₁, e.trans j₂, few, rest⟩
    · obtain ⟨new, lt⟩ := iff.1 rfl
      dsimp only at j₂
      rw [j₂] at new lt e
      exact ⟨fun _ => mem_honest.2 ⟨not_le.1 big, new⟩, congrArg (insert i) j₁, e,
        (card_insert_of_notMem new).trans_lt lt, rest⟩
  other x ι C t n n' j y₀ hy₀ := by
    obtain ⟨⟨named, k⟩, l⟩ := t
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy₀
    clear hy₀
    obtain ⟨j₁, j₂, few, waits, now⟩ := j
    rcases x with (x | z | ⟨i, r, O, u⟩ | i) | σ
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
      refine ⟨j₁, Eq.trans ?_ j₂, few, waits, now⟩
      split_ifs at hw with op
      · exact calm_left (by rintro i ⟨⟩; exact op) hw
      · rw [mem_lawWith_pure.1 hw]
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
      exact ⟨j₁, (calm_relay hw).trans j₂, few, waits, now⟩
    · exact (n i r O u rfl).elim
    · exact (n' i rfl).elim
    · cases named
      · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
        exact ⟨j₁, (congrArg (fun l : Low U => U.fallen l.2) (mem_lawWith_sample.1 hw).2).trans j₂, few, nofun, fun _ _ => (waits rfl).2⟩
      · rw [show y = _ from mem_lawWith_pure.1 hy]; exact ⟨j₁, j₂, few, waits, now⟩
end Carry
theorem carries : Carries := fun T N h loads D E F U P d b o y x l A room most lt zero start =>
  Carry.carried Carry.fits zero (fun f t => inCell h U f t.1.2.fallen t.2.2) (fun _ _ => mul_le_one' (ind_le_one _) (U.le_one ..))
    (fun f ι C t j ne => by
      have e : lead N C = h := by_contra fun n => ne (mul_eq_zero_of_left (ind_neg (j.1 ▸ n)) _)
      exact ⟨e ▸ (Plays.lead_mem room most j.2.2.1).1, e⟩)
    ⟨rfl, start, (Nat.zero_le _).trans_lt lt, fun _ => ⟨rfl, rfl⟩, fun a => absurd (show 22 ≤ 21 from a) (by decide)⟩ A
end Graupel.Adaptive.Keygen.Back.Gather
