import Graupel.Adaptive.Keygen.Proof.NetBack.Carries.Reply
import Graupel.Adaptive.Keygen.Proof.Pads
/-! # The pads that carry the move: falls, and the calls that keep the fallen parties -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack.Carry
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Padded View Halves Public honest lead)
open Net (Seat)
open Back.Gather (Low low offing Ans low_left)
open Back.Gather.Carry (pads pads_left lead_spec honest_insert reply_mem calm_left calm_relay)
open Pads (Edge Cover)
open Plays (mem_honest)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {h : Seat N} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {Δ : Keygen.Whole.Held} {c : Cover} {k : Desk D}

theorem own_keeps {x} (n : ∀ i, x ≠ .inl (.fall i)) {l : Low U} : ∀ r ∈ (own loads h U P d b o x (k, l)).support,
    r.2.1.fallen = k.fallen ∧ U.fallen r.2.2.2 = U.fallen l.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with (x | z | ⟨i, x, O, u⟩ | i) | σ
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    refine ⟨rfl, ?_⟩
    split_ifs at hw with op
    · exact calm_left (by rintro i ⟨⟩; exact op) hw
    · rw [mem_lawWith_pure.1 hw]
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact ⟨rfl, calm_relay hw⟩
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact ⟨(reply_mem hw).2.2.1, (reply_mem hw).1⟩
  · exact (n i rfl).elim
  · rw [show y = _ from mem_lawWith_pure.1 hy]; exact ⟨rfl, rfl⟩
theorem later_keeps {x : Pads.Call T N F} (n : ∀ i, x ≠ .inl (.inl (.fall i))) {tb} {l : Low U} :
    ∀ r ∈ (lawWith (pads (own loads h U P d b o)) (Pads.answer T N D F Cover.fell x c) (tb, k, l)).support,
      r.1.2.fallen = c.fallen ∧ r.2.2.1.fallen = k.fallen ∧ U.fallen r.2.2.2.2 = U.fallen l.2 := by
  intro r hr
  let mark : Call T N F ⊕ Names → Bool := fun | .inl (.fall _) => true | _ => false
  have few := Pads.answer_calls (D := D) (c := mark) (a := 0) (n := Sum.elim (fun y => (mark y).toNat) fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) Cover.fell x c
  have none : Sum.elim (fun y => (mark y).toNat) (fun _ => 0) x = 0 := by
    rcases x with ((x | z | _ | i) | σ) | z <;> first | rfl | exact (n i rfl).elim
  rw [none] at few
  obtain ⟨_, -, e⟩ := lawWith_inv_calls (Inv := fun m (s : Kept × Desk D × Low U) => m = 0 ∧ s.2.1.fallen = k.fallen ∧
      U.fallen s.2.2.2 = U.fallen l.2) (fun z s m le i y hy => by
    obtain ⟨tb', k', l'⟩ := s
    refine ⟨by simp only [i.1, Nat.zero_sub], ?_⟩
    rcases z with z | z
    · rw [pads_left] at hy
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      obtain ⟨a, a'⟩ := own_keeps (by rintro j rfl; rw [i.1] at le; cases le) w hw
      exact ⟨a.trans i.2.1, a'.trans i.2.2⟩
    · rw [pads, keeps_right] at hy
      obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact i.2) few (s := (tb, k, l)) ⟨rfl, rfl, rfl⟩ r hr
  refine ⟨?_, e⟩
  rcases x with ((x | z | ⟨i, x, O, u⟩ | i) | σ) | z
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
  · simp only [Pads.answer] at hr
    rcases q : (c.view i).take (c.round i) x with _ | p <;> rw [q] at hr
    · rw [mem_lawWith_pure.1 hr]
    obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨⟨_ | _, _⟩, -, rfl⟩ := mem_lawWith_map.1 hr <;> rfl
  · exact (n i rfl).elim
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
  · simp only [Pads.answer] at hr
    split_ifs at hr
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
    · rw [mem_lawWith_pure.1 hr]
variable (T N F) in
/-- What a fall shows, and the state after it. -/
def shows (k : Desk D) (i : Party) (y : Option (State E × List (State E))) : Call.Ans T N D F (.fall i) × Desk D :=
  y.elim (none, k) fun u => (some ({ k.run.inside T k.coins i with keys := if k.run.handle.isSome then u.1.secrets.keys else 0 },
    if k.run.round i = 32 then u else blank T N i), { k with fallen := insert i k.fallen })
theorem own_fall (i) (l : Low U) : own loads h U P d b o (.inl (.fall i)) (k, l) = if N ≤ i.val then .pure (none, k, l) else
    (U.answer (.inl (.inl (.corrupt i))) l.2).map fun r => ((shows T N F k i r.1).1, (shows T N F k i r.1).2, l.1, r.2) := by
  unfold own
  change PMF.map _ (lawWith _ (ite (N ≤ i.val) _ _) l) = _
  by_cases lt : N ≤ i.val
  · rw [if_pos lt, if_pos lt]; exact PMF.pure_map ..
  rw [if_neg lt, if_neg lt, lawWith_map, Back.Gather.law_pass, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun ⟨y, _⟩ => by cases y <;> rfl)
/-- The relation after a fall that leaves h honest. -/
theorem Tie.fall {u : Stage N D} {i : Party} (tie : Tie h o u.world.passed Δ c u.cover k u.desk) (move : u.world.passed = true → u.move = Δ)
    (hi : i ∈ honest N c.fallen) (safe : h.party ∈ honest N (insert i c.fallen)) : let u' := u.handed N D i
    Tie h o u.world.passed Δ (c.fell i) (Back.carry N o i u'.cover) { k with fallen := insert i k.fallen }
        { u'.desk with fallen := insert i u'.desk.fallen } ∧
      (∃ y, u'.desk = { k with run := { k.run with held := y } } ∧ y i = k.run.held i) ∧
      u'.took = (if u.world.passed then step N i c.fallen u.took else u.took) ∧ u'.cover.moved = u.cover.moved ∧
      u'.cover.fallen = c.fallen ∧ u'.world = u.world ∧ u'.firsts = u.firsts ∧ u'.move = u.move ∧ u'.lost = u.lost := by
  obtain ⟨w, f, c', mv, took, _, lost⟩ := u
  obtain ⟨y, rfl, held⟩ := tie.desk
  obtain ⟨-, ne⟩ := honest_insert.1 safe
  dsimp only at tie move held ⊢
  unfold Stage.handed
  dsimp only
  rw [tie.same]
  by_cases q : ¬ w.passed ∨ i ≠ lead N c.fallen
  · rw [if_pos q]
    have same (a) : weight h w.passed (insert i c.fallen) a = weight h w.passed c.fallen a := by
      unfold weight
      split_ifs with p
      exacts [by rw [extra, extra, lead_same safe (q.resolve_left (not_not.2 p))], rfl]
    refine ⟨⟨tie.plain, tie.adds, tie.round, tie.view, congrArg (insert i) tie.fallen, rfl,
      ⟨y, by rw [← tie.same], fun a ha => (held a (honest_insert.1 ha).1).trans (by rw [← same]; rfl)⟩,
      fun a ha l => (tie.check a (honest_insert.1 ha).1 l).trans (by rw [← same]; rfl), tie.early, tie.sync⟩,
      ⟨y, by rw [← tie.same], ?_⟩, ?_, rfl, tie.fallen, rfl, rfl, rfl, rfl⟩
    · rw [held i hi, weight]
      split_ifs with p
      · rw [extra, if_neg (q.resolve_left (not_not.2 p)), if_neg ne.symm, sub_self, zero_smul, add_zero]
      · rw [zero_smul, add_zero]
    · split_ifs with p
      exacts [(if_neg (q.resolve_left (not_not.2 p))).symm, rfl]
  rw [if_neg q]
  obtain ⟨p, e⟩ := not_or.1 q
  replace p : w.passed = true := not_not.1 p
  replace e : i = lead N c.fallen := not_not.1 e
  obtain rfl := move p
  obtain ⟨l₀, l₁⟩ := honest_insert.1 (lead_spec safe).1
  generalize hj : lead N (insert i c.fallen) = j at l₀ l₁ ⊢
  have more (a) (n : a ≠ i) : weight h w.passed (insert i c.fallen) a = weight h w.passed c.fallen a + if a = j then 1 else 0 := by
    simp only [weight, p, if_true, extra, hj, ← e, if_neg n]; ring
  refine ⟨⟨tie.plain, tie.adds, tie.round, tie.view, congrArg (insert i) tie.fallen, rfl,
    ⟨_, by rw [← tie.same], fun a ha => ?_⟩, fun a ha l => ?_, tie.early, tie.sync⟩,
    ⟨_, by rw [← tie.same], ?_⟩, by rw [if_pos p, step, if_pos e, hj], rfl, tie.fallen, rfl, rfl, rfl, rfl⟩
  · obtain ⟨m, n⟩ := honest_insert.1 ha
    show _ = _ + weight h w.passed (insert i c.fallen) a • mv
    rw [more a n]
    by_cases q : a = j
    · rw [q, update_self, held j l₀, if_pos rfl, add_smul, one_smul, add_assoc]
    · rw [update_of_ne q, update_of_ne n, held a m, if_neg q, add_zero]
  · obtain ⟨m, n⟩ := honest_insert.1 ha
    show c.check a = update c'.check j _ a + weight h w.passed (insert i c.fallen) a • (c.view a).check mv
    rw [more a n, tie.check a m l]
    by_cases q : a = j
    · subst q
      rw [update_self, if_pos (tie.round ▸ l), if_pos rfl, add_smul, one_smul, tie.view]; abel
    · rw [update_of_ne q, if_neg q, add_zero]
  · rw [update_of_ne l₁.symm, update_self, held i hi, weight, if_pos p, extra, if_pos e, if_neg ne.symm, sub_zero, one_smul,
      add_sub_cancel_right]
end Graupel.Adaptive.Keygen.NetBack.Carry
