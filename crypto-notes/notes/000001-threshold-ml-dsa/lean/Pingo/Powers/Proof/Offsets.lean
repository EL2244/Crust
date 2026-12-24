import Pingo.Powers.Proof.Defs
import Pingo.Powers.Proof.Sums
/-! Shifts of hidden pads and blinds, and what they change. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} {P : G.Label → G.Group → Prop}

/-- The offsets are zero outside the hidden blinds and pads in `P`. -/
def Hid (P : G.Label → G.Group → Prop) (d : G.Table) : Prop := ∀ ℓ A, d ℓ A ≠ 0 → IsLink ℓ ∧ P ℓ A ∧ G.Secret A

/-- A table with the given blinds and pads, and zeros elsewhere. -/
def offset (b : G.Dg → Fin G.T → G.Group → G.F) (p : Fin 32 → G.Dg → G.Place → G.Group → G.F)
    (q : G.Dg → Fin G.T → G.Group → G.F) : G.Table
  | .blind g w => b g w
  | .pad r g x => p r g x
  | .verdict g w => q g w
  | _ => 0

/-- The table `t` with all blinds and pads taken from `d`. -/
def only (t d : G.Table) : G.Table := redraw (fun ℓ _ => IsLink ℓ) t d

theorem only_blind (t d : G.Table) (g w A) : only t d (.blind g w) A = d (.blind g w) A := if_pos trivial
theorem only_verdict (t d : G.Table) (g w A) : only t d (.verdict g w) A = d (.verdict g w) A := if_pos trivial

theorem Hid.zero {d : G.Table} (hd : Hid P d) {ℓ : G.Label} {A : G.Group} (h : ¬ (IsLink ℓ ∧ P ℓ A ∧ G.Secret A)) : d ℓ A = 0 :=
  by_contra fun n => h (hd ℓ A n)

theorem mix_plus {d : G.Table} (hd : Hid P d) (hid u k : G.Table) :
    mix (links P hid (u + d)) k = mix (links P hid u) k + d := by
  funext ℓ A
  simp only [mix, links, redraw, Pi.add_apply]
  split_ifs with h h'
  · rfl
  · rw [hd.zero fun a => h' ⟨a.1, a.2.1⟩, add_zero]
  · rw [hd.zero fun a => h a.2.2, add_zero]

theorem points_plus {d : G.Table} (hd : Hid P d) (how) (L : G.Lay) (t : G.Table) (pid : G.Dg) :
    inputs how L (t + d) pid = inputs how L t pid :=
  inputs_congr _ (fun _ => funext fun _ => add_eq_left.2 (hd.zero fun a => a.1))
    fun _ _ => funext fun _ => add_eq_left.2 (hd.zero fun a => a.1)
theorem inputs_only (how) (L : G.Lay) (t d : G.Table) (pid : G.Dg) : inputs how L (only t d) pid = inputs how L t pid :=
  inputs_congr _ (fun _ => funext fun _ => if_neg id) fun _ _ => funext fun _ => if_neg id
theorem inputs_links (how) (L : G.Lay) (t u k : G.Table) (pid : G.Dg) :
    inputs how L (mix (links P t u) k) pid = inputs how L (mix t k) pid :=
  inputs_congr _ (fun _ => funext fun _ => by simp [mix, links, redraw, IsLink])
    fun _ _ => funext fun _ => by simp [mix, links, redraw, IsLink]

theorem message_plus {d : G.Table} (hd : Hid P d) (L : G.Lay) (v : G.View) (t : G.Table) (j : Fin G.T) :
    message L v (t + d) j = message L v t j + ∑ l ∈ univ.erase j, padOf L v d j l := by
  have : ∀ l, padOf L v (t + d) j l = padOf L v t j l + padOf L v d j l := fun l => by
    simp only [padOf, ← keep_add]; congr 1; funext p; simp [mul_add]
  simp only [message, this, sum_add_distrib, add_assoc, termOf, points, points_plus hd]

theorem toward_plus {d : G.Table} (hd : Hid P d) (L : G.Lay) (v : G.View) (t : G.Table) (w j : Fin G.T) :
    toward L v (t + d) w j = toward L v t w j + toward L v (only t d) w j := by
  have : G.place.point (fun U => (t + d) (.blind v.now w) (group L U)) j =
      G.place.point (fun U => t (.blind v.now w) (group L U)) j + G.place.point (fun U => d (.blind v.now w) (group L U)) j := by
    simp [Places.point, mul_add, sum_add_distrib]
  simp only [toward, blinded, this, points, points_plus hd, inputs_only, only_blind]
  simp only [padTo, Pi.add_apply, mul_add, sum_add_distrib, only_verdict]
  ring

theorem toward_only {t t' : G.Table} {L : G.Lay} {v : G.View} (h : ∀ j, points L j t v.pid = points L j t' v.pid) (d : G.Table)
    (w j : Fin G.T) : toward L v (only t d) w j = toward L v (only t' d) w j := by
  simp only [toward, blinded, points, inputs_only] at h ⊢
  simp only [h, padTo, only_blind, only_verdict]

theorem kappaTo_hid {d : G.Table} (hd : Hid P d) (L : G.Lay) (v : G.View) (t : G.Table) (w : Fin G.T) :
    kappaTo L v (only t d) w = 0 := by
  refine sum_eq_zero fun l hl => ?_
  have hl : ¬ Honest L l := (mem_filter.1 hl).2
  have a : G.place.point (fun U => only t d (.blind v.now w) (group L U)) l = 0 :=
    sum_eq_zero fun U hU => by
      simp only [only_blind]
      rw [hd.zero fun a => open_group hl (mem_filter.1 hU).2 a.2.2, mul_zero]
  rw [blinded, a, mul_zero, zero_mul, sub_zero]
  refine sum_eq_zero fun j _ => ?_
  rw [padTo, only_verdict, hd.zero fun a => hl ((secret_pair L j l).1 a.2.2).2, mul_zero]

variable {s : Mid G} {t d : G.Table}

/-- Offsets that change no message in the log keep the match. -/
theorem Matches.plus (hm : Matches s t) (hd : Hid P d)
    (h1 : ∀ i ν h, s.hist i ν = some h → ∀ r ≤ h.v.len, r < 31 → ∑ l ∈ univ.erase h.j, padOf h.L (cut h.v r) d h.j l = 0)
    (h2 : ∀ i ν h, s.hist i ν = some h → h.v.len = 31 → ∀ w, w ≠ h.j → toward h.L h.v (only t d) w h.j = 0) :
    Matches s (t + d) := fun i ν h hh => by
  refine ⟨fun r le lt => ?_, fun e => ?_⟩
  · rw [message_plus hd, h1 i ν h hh r le lt, add_zero]; exact (hm i ν h hh).1 r le lt
  · rw [(hm i ν h hh).2 e]
    congr 1; funext w
    split_ifs with k
    · rfl
    · rw [toward_plus hd, h2 i ν h hh e w k, add_zero]

theorem padOf_zero (L : G.Lay) (v : G.View) (b q) (j l : Fin G.T) : padOf L v (offset b 0 q) j l = 0 := by
  simp only [padOf, offset, Pi.zero_apply, mul_zero]; exact keep_zero _ _

theorem toward_pads (L : G.Lay) (v : G.View) (t : G.Table) (p q) (w j : Fin G.T) :
    toward L v (only t (offset 0 p q)) w j = ∑ l ∈ univ.erase j, sign j l * q v.now w (pair L j l) := by
  simp [toward, blinded, padTo, only, redraw, IsLink, offset, Places.point]

/-- One pad of a round, under one digest. -/
def onePad (r : ℕ) (g : G.Dg) (A : G.Group) (δ : G.Msg) : G.Table :=
  offset 0 (fun r' g' p A' => if r' = round r ∧ g' = g ∧ A' = A then δ p else 0) 0

theorem hid_onePad {r g A} {δ : G.Msg} (hA : G.Secret A) (hP : ∀ p, δ p ≠ 0 → P (.pad (round r) g p) A) :
    Hid P (onePad r g A δ) := fun ℓ A' h => by
  cases ℓ <;> simp only [onePad, offset, Pi.zero_apply, ne_eq, not_true] at h
  split_ifs at h with k
  · obtain ⟨rfl, rfl, rfl⟩ := k; exact ⟨trivial, hP _ h, hA⟩
  · exact absurd rfl h

theorem padOf_onePad (L : G.Lay) (v : G.View) (r g A δ) (j l : Fin G.T) : padOf L v (onePad r g A δ) j l =
    if round (v.len + 1) = round r ∧ v.now = g ∧ pair L j l = A then keep L (v.len + 1) fun p => sign j l * δ p else 0 := by
  simp only [padOf, onePad, offset]
  split_ifs
  · rfl
  · simp only [mul_zero]; exact keep_zero _ _

theorem sum_pair {β : Type} [AddCommMonoid β] (L : G.Lay) {j l₀ : Fin G.T} (ne : l₀ ≠ j) (x : Fin G.T → β) :
    ∑ l ∈ univ.erase j, (if pair L j l = pair L j l₀ then x l else 0) = x l₀ := by
  rw [sum_eq_single l₀ (fun l _ hl => if_neg fun e => ?_) (fun h => absurd (by simpa using ne) h), if_pos rfl]
  rcases pair_eq e with ⟨-, k⟩ | ⟨k, -⟩
  · exact hl k
  · exact ne k.symm

/-- Pads of Verdict under one digest: toward each target `w`, the value `c l w` from `j` toward each honest `l`. -/
def fan (L : G.Lay) (g : G.Dg) (j : Fin G.T) (c : Fin G.T → Fin G.T → G.F) : G.Dg → Fin G.T → G.Group → G.F :=
  fun g' w A => if g' = g then ∑ l with Honest L l ∧ l ≠ j, if A = pair L j l then sign j l * c l w else 0 else 0

theorem fan_ne {L : G.Lay} {g g' : G.Dg} {j : Fin G.T} {c w A} (h : fan L g j c g' w A ≠ 0) :
    g' = g ∧ ∃ l, Honest L l ∧ l ≠ j ∧ A = pair L j l := by
  simp only [fan] at h
  split_ifs at h with e
  · obtain ⟨l, hl, k⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨e, l, (mem_filter.1 hl).2.1, (mem_filter.1 hl).2.2, by_contra fun n => k (if_neg n)⟩
  · exact absurd rfl h

theorem sum_fan_self (L : G.Lay) (g : G.Dg) (j : Fin G.T) (c) (w : Fin G.T) :
    ∑ l ∈ univ.erase j, sign j l * fan L g j c g w (pair L j l) = ∑ l with Honest L l ∧ l ≠ j, c l w := by
  simp only [fan, if_true, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun l hl => by rw [sum_pair L (mem_filter.1 hl).2.2, ← mul_assoc, sign_sq, one_mul]

theorem sum_fan_other (L : G.Lay) (g : G.Dg) {j j' : Fin G.T} (hj : Honest L j') (ne : j' ≠ j) (c) (w : Fin G.T) :
    ∑ l ∈ univ.erase j', sign j' l * fan L g j c g w (pair L j' l) = -c j' w := by
  simp only [fan, if_true, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, sum_eq_single j']
  · rw [pair_comm L j j', sum_pair L ne.symm, sign_swap ne, mul_comm (-_), ← mul_assoc, mul_comm (sign _ _), mul_assoc, mul_neg,
      sign_sq, mul_neg, mul_one]
  · refine fun l _ hl => sum_eq_zero fun l' _ => if_neg fun e => ?_
    rcases pair_eq e with ⟨k, -⟩ | ⟨k, -⟩
    · exact ne k
    · exact hl k.symm
  · exact fun h => absurd (by simpa using And.intro hj ne) h

theorem sum_fan_ne (L L' : G.Lay) {g g' : G.Dg} (ne : g' ≠ g) (j j' : Fin G.T) (c) (w : Fin G.T) :
    ∑ l ∈ univ.erase j', sign j' l * fan L g j c g' w (pair L' j' l) = 0 :=
  sum_eq_zero fun _ _ => by rw [fan, if_neg ne, mul_zero]

theorem hid_verdict {L : G.Lay} {g : G.Dg} {j : Fin G.T} (hj : Honest L j)
    (hP : ∀ w l, l ≠ j → P (.verdict g w) (pair L j l)) {b} (hb : ∀ g w A, b g w A ≠ 0 → P (.blind g w) A ∧ G.Secret A) (c) :
    Hid P (offset b 0 (fan L g j c)) := fun ℓ A h => by
  cases ℓ <;> simp only [offset, Pi.zero_apply, ne_eq, not_true] at h
  · exact ⟨trivial, hb _ _ _ h⟩
  · obtain ⟨rfl, l, hl, ne, rfl⟩ := fan_ne h
    exact ⟨trivial, hP _ l ne, (secret_pair ..).2 ⟨hj, hl⟩⟩

/-- A shift of one hidden piece of each blind under the digest of `v`, with the pads that keep the values of all honest holders
but `j`. -/
def blindShift (L : G.Lay) (v : G.View) (t : G.Table) (U : Sets G.T G.f) (j : Fin G.T) (β : Fin G.T → G.F) : G.Table :=
  let b : G.Dg → Fin G.T → G.Group → G.F := fun g w A => if g = v.now ∧ A = group L U then β w else 0
  offset b 0 (fan L v.now j fun l w => blinded L v (only t (offset b 0 0)) w l)

theorem hid_blindShift {L : G.Lay} {v : G.View} {U : Sets G.T G.f} {j : Fin G.T} (hU : G.Secret (group L U)) (hj : Honest L j)
    (hP : ∀ w l, l ≠ j → P (.verdict v.now w) (pair L j l)) (hB : ∀ w, P (.blind v.now w) (group L U)) (β) :
    Hid P (blindShift L v t U j β) := hid_verdict hj hP (fun g w A h => by
  split_ifs at h with k
  · obtain ⟨rfl, rfl⟩ := k; exact ⟨hB w, hU⟩
  · exact absurd rfl h) _

theorem blindShift_other {L : G.Lay} {v : G.View} (U : Sets G.T G.f) {j j' : Fin G.T} (hj : Honest L j') (ne : j' ≠ j) (β)
    (w : Fin G.T) : toward L v (only t (blindShift L v t U j β)) w j' = 0 := by
  unfold toward
  simp only [padTo, only_verdict]
  simp only [blindShift, offset]
  rw [sum_fan_other L v.now hj ne]
  simp only [blinded, points, only_blind, inputs_only, offset, add_neg_cancel]

theorem blindShift_self (ok : G.Ok) {L : G.Lay} {v : G.View} {U : Sets G.T G.f} {j : Fin G.T} {β}
    (hd : Hid P (blindShift L v t U j β)) (hj : Honest L j) (w : Fin G.T) :
    toward L v (only t (blindShift L v t U j β)) w j = β w * delta v.seen (values L t v.pid) := by
  have h := (sums G ok L v (only t (blindShift L v t U j β))).2.2.2.1 w
  rw [kappaTo_hid hd, add_zero,
    sum_eq_single j (fun l hl ne => blindShift_other U (mem_filter.1 hl).2 ne β w) fun h => absurd (by simpa using hj) h] at h
  rw [h, values, inputs_only]
  congr 1
  simp only [blindValue, value, only_blind, blindShift, offset, true_and, (group_injective L).eq_iff]
  simp

theorem blindShift_ne {L L' : G.Lay} {v v' : G.View} (ne : v'.now ≠ v.now) (t' : G.Table) (U : Sets G.T G.f) (j j' : Fin G.T) (β)
    (w : Fin G.T) : toward L' v' (only t' (blindShift L v t U j β)) w j' = 0 := by
  unfold toward blinded
  simp only [padTo, only_blind, only_verdict]
  simp only [blindShift, offset, sum_fan_ne L L' ne]
  simp [ne, Places.point]

end Pingo.Powers.Proof
