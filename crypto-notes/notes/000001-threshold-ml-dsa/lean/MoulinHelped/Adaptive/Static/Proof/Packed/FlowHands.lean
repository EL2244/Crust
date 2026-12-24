-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.FlowHands`.
import MoulinHelped.Adaptive.Static.Proof.FlowBase
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeForms
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G} {b : Bool}

theorem place_le_of {n m : ℕ} (h : n ≤ m) : place t b n ≤ place t b m := place_mono t b h
theorem gives_high {n : ℕ} (h : 11 ≤ n) : gives t b n = 0 := by
  simp only [gives, mem_Icc]
  rw [if_neg (by omega), if_neg (show ¬ n = 6 by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ (4 ≤ n ∧ n ≤ 10) by omega),
    ite_self]
theorem place_high {n : ℕ} (h : 11 ≤ n) : place t b n = place t b 11 := place_late t b h
theorem place_le (n : ℕ) : place t b n ≤ place t b 11 := (le_total n 11).elim place_le_of fun h => (place_high h).le
theorem place_two : place t b 2 = 0 := place_2 t b
theorem place_three : place t b 3 = (count t b).1 := place_3 t b
theorem hands_keep (hk : t.slots ≠ 0) {n x : ℕ} (h : x < place t b (n + 1) ∨ place t b 11 ≤ x) (old new : Bool → Party G → Vals)
    (j : Party G) : t.receives n old new b j x = old b j x := by
  have := place_le (t := t) (b := b) (n + 2)
  simp only [Task.receives, if_neg hk]
  rw [if_neg (by omega)]
theorem hands_at (hk : t.slots ≠ 0) {n g : ℕ} (h : g < gives t b (n + 1)) (old new : Bool → Party G → Vals) (j : Party G) :
    t.receives n old new b j (place t b (n + 1) + g) = new b j g := by
  simp only [Task.receives, if_neg hk]
  rw [if_pos ⟨Nat.le_add_right _ _, by rw [place_succ t b (n + 1)]; omega⟩, Nat.add_sub_cancel_left]
theorem _root_.MoulinHelped.Adaptive.Task.hands_zero (t : Task G) (old new : Bool → Party G → Vals) : t.receives 0 old new = old := by
  by_cases hk : t.slots = 0
  · rw [Task.hands_plain hk, if_neg (by omega)]
  · funext b j x
    have : place t b (0 + 2) = 0 := place_two
    simp only [Task.receives, if_neg hk]
    rw [if_neg (by omega)]
theorem points_congr {i : Party G} {o o' : PartyState G} (hk : o.streams = o'.streams) {x : ℕ} (h : o.received b i x = o'.received b i x) :
    points t i o b x = points t i o' b x := by
  have hp : poly t i o b = poly t i o' b := by funext x g; simp only [poly, hk]
  simp only [points, hp, hk]
  split
  · simp only [cut, Pi.add_apply, h]
  · rfl

variable {γ γ' : ℕ → Broadcast G}
theorem got_congr (h3 : γ 3 = γ' 3) (h11 : γ 11 = γ' 11) : got t γ = got t γ' := by funext s j; simp only [got, h3, h11]
theorem ends_congr (h3 : γ 3 = γ' 3) (h11 : γ 11 = γ' 11) : ends t γ = ends t γ' := by funext s; simp only [ends, got_congr h3 h11]
theorem checked_congr (h3 : γ 3 = γ' 3) (h11 : γ 11 = γ' 11) : checked t γ = checked t γ' := by
  have : checkedAt t γ = checkedAt t γ' := by funext n; simp only [checkedAt, got_congr h3 h11, h3]
  simp only [checked, this]
theorem spent_congr (h3 : γ 3 = γ' 3) (h7 : γ 7 = γ' 7) : spent t γ = spent t γ' := by simp only [spent, h3, h7]
theorem listed_congr {n : ℕ} (h : γ n = γ' n) : listed t γ n = listed t γ' n := by simp only [listed, h]
theorem outs_congr (h3 : γ 3 = γ' 3) (h7 : γ 7 = γ' 7) (h11 : γ 11 = γ' 11) : outs t γ = outs t γ' := by
  have : coinOf t γ = coinOf t γ' := by funext τ; simp only [coinOf, ends_congr h3 h11]
  simp only [outs, this, h3, h7]
theorem ended_congr (h3 : γ 3 = γ' 3) (h7 : γ 7 = γ' 7) (h11 : γ 11 = γ' 11) : ended t γ = ended t γ' := by
  have : coinOf t γ = coinOf t γ' := by funext τ; simp only [coinOf, ends_congr h3 h11]
  simp only [ended, this, outs_congr h3 h7 h11, h3]
theorem course_congr (h : ∀ e ≤ 16, γ e = γ' e) : course t γ = course t γ' := by
  simp only [course, checked_congr (h 3 (by omega)) (h 11 (by omega)), spent_congr (h 3 (by omega)) (h 7 (by omega)),
    listed_congr (h 12 (by omega)), listed_congr (h 14 (by omega)), listed_congr (h 16 (by omega)), h 13 (by omega), h 15 (by omega)]
theorem test_three : Test t γ 3 ↔ #(γ 3).audited = t.audits ∧ (γ 3).audited ⊆ range t.candidates := Iff.rfl
theorem test_eleven : Test t γ 11 ↔ ∀ s < t.slots, (ends t γ s).isSome := Iff.rfl
theorem test_twelve : Test t γ 12 ↔ (fit G.point t.dealers.toFinset t.f (γ 12).list).isSome ∧ (course t γ).σ ≠ 0 := Iff.rfl
theorem test_fourteen : Test t γ 14 ↔ (fit G.point t.dealers.toFinset t.f (γ 14).list).isSome := Iff.rfl
theorem test_sixteen : Test t γ 16 ↔ (fit G.point t.dealers.toFinset t.f (γ 16).list).isSome ∧
    ∀ e ∈ Icc 1 (plan t).k2, (course t γ).r₂ ≠ (e : Check.Kp) := @decide_eq_true_iff _ (_)
theorem test_seventeen : Test t γ 17 ↔ ∃ p ∈ fit G.point t.parties (deg t) fun j => cut (24, 0) ((γ 17).list j),
    ∃ w ∈ fit G.point t.holders t.f fun j => skip (24, 0) ((γ 17).list j),
      ∑ s ∈ range t.slots, (course t γ).σ ^ (s + 1) * (quad (curve (deg t) p (slotAt s)) 0 * quad (curve (deg t) p (slotAt s)) 8) +
        quad (w 0) 0 * quad (w 0) 8 = quad (w 0) 16 := decide_eq_true_iff
theorem test_other {n : ℕ} (h : n ≠ 3 ∧ n ≠ 11 ∧ n ≠ 12 ∧ n ≠ 14 ∧ n ≠ 16 ∧ n ≠ 17) : Test t γ n := by
  obtain ⟨h3, h11, h12, h14, h16, h17⟩ := h
  simp only [Test, if_neg h3, if_neg h11, if_neg h12, if_neg h14, if_neg h16, if_neg h17, decide_true]
theorem test_congr {n : ℕ} (h : ∀ e ≤ n, γ e = γ' e) : Test t γ n ↔ Test t γ' n := by
  by_cases o : n ≠ 3 ∧ n ≠ 11 ∧ n ≠ 12 ∧ n ≠ 14 ∧ n ≠ 16 ∧ n ≠ 17
  · exact iff_of_true (test_other o) (test_other o)
  obtain rfl | rfl | rfl | rfl | rfl | rfl : n = 3 ∨ n = 11 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 17 := by omega
  · rw [test_three, test_three, h 3 le_rfl]
  · rw [test_eleven, test_eleven, ends_congr (h 3 (by omega)) (h 11 le_rfl)]
  · simp only [test_twelve, course, listed_congr (h 12 le_rfl), h 12 le_rfl]
  · rw [test_fourteen, test_fourteen, h 14 le_rfl]
  · rw [test_sixteen, test_sixteen, course_congr h, h 16 le_rfl]
  · rw [test_seventeen, test_seventeen, course_congr fun e he => h e (by omega), h 17 le_rfl]
theorem goes_congr {n : ℕ} (h : ∀ e ≤ n, γ e = γ' e) : Goes t γ n ↔ Goes t γ' n :=
  forall₂_congr fun _ he => test_congr fun e' he' => h e' (he'.trans he)
theorem Goes.mono {n m : ℕ} (h : Goes t γ n) (hm : m ≤ n) : Goes t γ m := fun e he => h e (he.trans hm)
theorem goes_high {n : ℕ} (h : Goes t γ 17) : Goes t γ n := fun e _ => by
  by_cases he : e ≤ 17
  · exact h e he
  · exact test_other (by omega)
theorem sentAt_one {i : Party G} {n : ℕ} (h : n ≤ 1) : sentAt t γ i n = {} := if_pos h
theorem sentAt_two {i : Party G} : sentAt t γ i 2 = { body := fun o => { deal := fun b => entry t i o b, toCoordinator := toldCovers t i o } } := rfl
theorem sentAt_three {i : Party G} : sentAt t γ i 3 =
    { echo := echo t i, body := fun o => { covered := covered t i {} 3 (showsAt t {} 3) o, toCoordinator := t.plan.roundingMessage t i o } } := rfl
theorem sentAt_show {i : Party G} {n : ℕ} (h : 4 ≤ n) (h' : n < 11) : sentAt t γ i n =
    { body := fun o => { (if n = 4 then t.plan.audit t i o (γ 3) else {}) with
      covered := covered t i (γ 3) n (showsAt t (γ 3) n) o
      sum := if n = 7 then o.padded t i 7 (256 * t.attempts) fun j => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o)) else 0 } } :=
  (if_neg (by omega)).trans <| (if_neg (by omega)).trans <| (if_neg (by omega)).trans (if_pos h')
theorem sentAt_eleven {i : Party G} : sentAt t γ i 11 =
    { echo := echo t i, body := fun o => { covered := covered t i (γ 3) 11 (showsAt t (γ 3) 11) o } } := rfl
theorem sentAt_twelve {i : Party G} : sentAt t γ i 12 = listSent i t.dealers.toFinset ∅ fun o => cat (8, 0) (narrow (ch t (vals t i o) true 0, 0))
    (narrow (ch t (vals t i o) true 8, (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (points t i o true))).2)) := rfl
theorem sentAt_thirteen {i : Party G} : sentAt t γ i 13 =
    sumSent t i 13 (16 * (plan t).second.len - 16) fun o => field2 t (course t γ) (vals t i o) i := rfl
theorem sentAt_fourteen {i : Party G} : sentAt t γ i 14 =
    listSent i t.dealers.toFinset ∅ fun o => narrow (ch t (vals t i o) true 16, 0) := rfl
theorem sentAt_fifteen {i : Party G} : sentAt t γ i 15 =
    sumSent t i 15 (16 * (plan t).fourth.len - 16) fun o => field4 t (course t γ) (vals t i o) i := rfl
theorem sentAt_sixteen {i : Party G} : sentAt t γ i 16 =
    listSent i t.dealers.toFinset ∅ fun o => narrow (ch t (vals t i o) true 24, 0) := rfl
theorem sentAt_seventeen {i : Party G} : sentAt t γ i 17 = listSent i t.parties (echo t i) (gate t (course t γ) i) := rfl
theorem sentAt_lock {i : Party G} {n : ℕ} (h : 18 ≤ n) : sentAt t γ i n = { echo := echo t i, step := .commit } := by
  unfold sentAt
  iterate 11 refine (if_neg (by omega)).trans ?_
  rfl
theorem flight_cases (n : ℕ) : n ≤ 1 ∨ n = 2 ∨ n = 3 ∨ (4 ≤ n ∧ n < 11) ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨
    n = 17 ∨ 18 ≤ n := by omega
theorem sentAt_congr (i : Party G) {n : ℕ} (h : ∀ e < n, γ e = γ' e) : sentAt t γ i n = sentAt t γ' i n := by
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  · rw [sentAt_one l, sentAt_one l]
  · rw [sentAt_two, sentAt_two]
  · rw [sentAt_three, sentAt_three]
  · rw [sentAt_show l l', sentAt_show l l', h 3 (by omega)]
  · rw [sentAt_eleven, sentAt_eleven, h 3 (by omega)]
  · rw [sentAt_twelve, sentAt_twelve]
  · have e : field2 t (course t γ) = field2 t (course t γ') := by
      funext v i e
      simp only [field2, c₁, c₁', course, checked_congr (h 3 (by omega)) (h 11 (by omega)),
        spent_congr (h 3 (by omega)) (h 7 (by omega)), listed_congr (h 12 (by omega))]
    rw [sentAt_thirteen, sentAt_thirteen, e]
  · rw [sentAt_fourteen, sentAt_fourteen]
  · have e : field4 t (course t γ) = field4 t (course t γ') := by
      funext v i e
      simp only [field4, c₃, c₃', c₁, c₁', course, checked_congr (h 3 (by omega)) (h 11 (by omega)),
        spent_congr (h 3 (by omega)) (h 7 (by omega)), listed_congr (h 12 (by omega)), listed_congr (h 14 (by omega)), h 13 (by omega)]
    rw [sentAt_fifteen, sentAt_fifteen, e]
  · rw [sentAt_sixteen, sentAt_sixteen]
  · rw [sentAt_seventeen, sentAt_seventeen, course_congr fun e he => h e (by omega)]
  · rw [sentAt_lock l, sentAt_lock l]
theorem sentAt_echo (i : Party G) (n : ℕ) : (sentAt t γ i n).echo = if n = 3 ∨ n = 11 ∨ 17 ≤ n then echo t i else ∅ := by
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  any_goals rfl
  · rw [sentAt_one l, if_neg (by omega)]
  · rw [sentAt_show l l', if_neg (by omega)]
  · rw [sentAt_lock l, if_pos (by omega)]
theorem sentAt_step (i : Party G) (n : ℕ) : (sentAt t γ i n).step = if 18 ≤ n then .commit else .other := by
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  any_goals rfl
  · rw [sentAt_one l, if_neg (by omega)]
  · rw [sentAt_show l l', if_neg (by omega)]
  · rw [sentAt_lock l, if_pos l]
theorem mem_echo (i : Party G) (hi : i ∈ t.parties) : i ∈ echo t i := by unfold echo; split <;> simp [hi]
theorem echo_holder {i : Party G} (hi : i ∈ t.holders) : echo t i = t.parties := if_pos hi
end MoulinHelped.Adaptive.Packed
namespace MoulinHelped.Adaptive
variable {G : Setup}
theorem Transcript.reply_upto_le (d : Transcript G) {n e : ℕ} (he : e ≤ n) (hn : 1 ≤ n) : (d.upto n).reply e = d.reply e := by
  simp only [reply, upto]
  rw [← List.take_reverse, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega)]
end MoulinHelped.Adaptive
