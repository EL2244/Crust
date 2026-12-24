import Pingo.Engine.Proof.Truths
import Pingo.Engine.Proof.Sums
import Pingo.Engine.Proof.Check
import Pingo.Engine.Proof.Shift
/-! Shifts of hidden pads and blinds, and what they change. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


/-- The table with offsets added to its blinds and pads. -/
def plus (t d : G.Table) : G.Table := { t with blind := t.blind + d.blind, pad := t.pad + d.pad, verdict := t.verdict + d.verdict }

/-- The offsets are zero at groups with a corrupt member. -/
def Hid (d : G.Table) : Prop := ∀ A, ¬ G.Secret A → (∀ g, d.blind g A = 0) ∧ (∀ r g, d.pad r g A = 0) ∧ ∀ g, d.verdict g A = 0

/-- A table with the given blinds and pads. -/
def offset (b : G.Dg → G.Group → Fin G.T → G.F) (p : Fin (G.circ.depth + G.top + 2) → G.Dg → G.Group → G.Msg)
    (q : G.Dg → G.Group → Fin G.T → G.F) : G.Table := ⟨fun _ _ => ⟨0, 0, 0, 0⟩, fun _ _ _ _ _ => false, b, p, q⟩

theorem plus_plus (t d : G.Table) : plus (plus t d) d = t := by
  have f : ∀ x : G.Dg → G.Group → Fin G.T → G.F, x + x = 0 := fun x => by
    funext _ _ _; exact CharTwo.add_self_eq_zero _
  have m : d.pad + d.pad = 0 := by funext _ _ _; exact msg_add_self _
  simp only [plus, add_assoc, f, m, add_zero]

theorem mix_plus {d : G.Table} (hd : Hid d) (hid u k : G.Table) :
    (hid.links (plus u d)).mix k = plus ((hid.links u).mix k) d := by
  simp only [Table.mix, Table.links, plus]
  congr 1
  · funext g A; simp only [pick, Pi.add_apply]; split_ifs with h; rfl; rw [(hd A h).1, add_zero]
  · funext r g A; simp only [pick, Pi.add_apply]; split_ifs with h; rfl; rw [(hd A h).2.1, add_zero]
  · funext g A; simp only [pick, Pi.add_apply]; split_ifs with h; rfl; rw [(hd A h).2.2, add_zero]

theorem message_plus (L : G.Lay) (v : G.View) (t d : G.Table) (j : Fin G.T) :
    message L v (plus t d) j = message L v t j + ∑ l ∈ univ.erase j, padOf L v d j l := by
  have : ∀ l, padOf L v (plus t d) j l = padOf L v t j l + padOf L v d j l := fun l => by
    simp only [padOf, ← keep_add, entry, plus]; split_ifs <;> simp
  simp only [message, this, sum_add_distrib, add_assoc]
  rfl

theorem toward_plus (L : G.Lay) (v : G.View) (t d : G.Table) (w j : Fin G.T) :
    toward L v (plus t d) w j = toward L v t w j + toward L v (t.links d) w j := by
  have : G.place.point (fun U => (plus t d).blind v.now (group L U) w) j =
      G.place.point (fun U => t.blind v.now (group L U) w) j + G.place.point (fun U => d.blind v.now (group L U) w) j := by
    simp [Places.point, plus, mul_add, sum_add_distrib]
  simp only [toward, blinded, this]
  simp only [plus, Table.links, Pi.add_apply, sum_add_distrib]
  show _ * _ * delta L v.seen (points L j t v.pid) + _ = _ * _ * delta L v.seen (points L j t v.pid) + _ +
    (_ * _ * delta L v.seen (points L j t v.pid) + _)
  ring

theorem kappaTo_hid (ok : G.Ok) {d : G.Table} (hd : Hid d) (L : G.Lay) (v : G.View) (t : G.Table) (w : Fin G.T) :
    kappaTo L v (t.links d) w = 0 := by
  refine sum_eq_zero fun l hl => ?_
  have hl : ¬ Honest L l := (mem_filter.1 hl).2
  have a : G.place.point (fun U => (t.links d).blind v.now (group L U) w) l = 0 :=
    sum_eq_zero fun U hU => by
      have : ¬ G.Secret (group L U) := fun s => (mem_filter.1 hU).2 ((secret_group L U).1 s l hl)
      simp [Table.links, (hd _ this).1]
  rw [blinded, a, mul_zero, zero_mul, zero_add]
  refine sum_eq_zero fun j _ => ?_
  have : ¬ G.Secret (pair L j l) := fun s => hl ((secret_pair L j l).1 s).2
  simp [Table.links, (hd _ this).2.2]

variable {s : Mid G} {t d : G.Table}

/-- Offsets that change no message in the log keep the match. -/
theorem Matches.plus (hm : Matches s t)
    (h1 : ∀ i ν h, s.hist i ν = some h → ∀ r ≤ h.v.len, r < last h.L → ∑ l ∈ univ.erase h.j, padOf h.L (cut h.v r) d h.j l = 0)
    (h2 : ∀ i ν h, s.hist i ν = some h → h.v.len = last h.L → ∀ w, w ≠ h.j → toward h.L h.v (t.links d) w h.j = 0) :
    Matches s (plus t d) := fun i ν h hh => by
  refine ⟨fun r le lt => ?_, fun e => ?_⟩
  · rw [message_plus, h1 i ν h hh r le lt, add_zero]; exact (hm i ν h hh).1 r le lt
  · rw [(hm i ν h hh).2 e]
    congr 1; funext w
    split_ifs with k
    · rfl
    · rw [toward_plus, h2 i ν h hh e w k, add_zero]

theorem padOf_zero (L : G.Lay) (v : G.View) (b q) (j l : Fin G.T) : padOf L v (offset b 0 q) j l = 0 := by
  simp only [padOf, offset, entry]; split_ifs <;> exact keep_zero _ _

theorem toward_pads (L : G.Lay) (v : G.View) (t : G.Table) (p q) (w j : Fin G.T) :
    toward L v (t.links (offset 0 p q)) w j = ∑ l ∈ univ.erase j, q v.now (pair L j l) w := by
  simp [toward, blinded, Table.links, offset, Places.point]

/-- One pad of a round, under one digest. -/
def onePad (r : ℕ) (g : G.Dg) (A : G.Group) (δ : G.Msg) : G.Table :=
  offset 0 (fun r' g' A' => if r'.val = r ∧ g' = g ∧ A' = A then δ else 0) 0

theorem hid_onePad {r g A δ} (hA : G.Secret A) : Hid (onePad r g A δ : G.Table) := fun A' h =>
  ⟨fun _ => rfl, fun _ _ => by simp only [onePad, offset]; rw [if_neg]; rintro ⟨-, -, rfl⟩; exact h hA, fun _ => rfl⟩

theorem padOf_onePad (L : G.Lay) (v : G.View) (lt : v.len < last L) (r g A δ) (j l : Fin G.T) :
    padOf L v (onePad r g A δ) j l = if v.len + 1 = r ∧ v.now = g ∧ pair L j l = A then keep L (v.len + 1) δ else 0 := by
  have := last_lt L
  simp only [padOf, onePad, offset, entry, dif_pos (show v.len + 1 < G.circ.depth + G.top + 2 by omega)]
  split_ifs
  · rfl
  · exact keep_zero _ _

theorem sum_pair {β : Type} [AddCommMonoid β] (L : G.Lay) {j l₀ : Fin G.T} (ne : l₀ ≠ j) (x : β) :
    ∑ l ∈ univ.erase j, (if pair L j l = pair L j l₀ then x else 0) = x := by
  rw [sum_eq_single l₀ (fun l _ hl => if_neg fun e => ?_) (fun h => absurd (by simpa using ne) h), if_pos rfl]
  rcases pair_eq e with ⟨-, k⟩ | ⟨k, -⟩
  · exact hl k
  · exact ne k.symm

/-- Pads of Verdict under one digest: toward each target `w`, the value `c l w` between `j` and each honest `l`. -/
def fan (L : G.Lay) (g : G.Dg) (j : Fin G.T) (c : Fin G.T → Fin G.T → G.F) : G.Dg → G.Group → Fin G.T → G.F :=
  fun g' A w => if g' = g then ∑ l with Honest L l ∧ l ≠ j, if A = pair L j l then c l w else 0 else 0

theorem fan_secret {L : G.Lay} {g : G.Dg} {j : Fin G.T} (hj : Honest L j) (c) {A : G.Group} (hA : ¬ G.Secret A) (g') :
    fan L g j c g' A = 0 := by
  funext w
  simp only [fan]
  split_ifs
  · refine sum_eq_zero fun l hl => if_neg fun e => hA ?_
    rw [e, secret_pair]; exact ⟨hj, (mem_filter.1 hl).2.1⟩
  · rfl

theorem sum_fan_self (L : G.Lay) (g : G.Dg) (j : Fin G.T) (c) (w : Fin G.T) :
    ∑ l ∈ univ.erase j, fan L g j c g (pair L j l) w = ∑ l with Honest L l ∧ l ≠ j, c l w := by
  simp only [fan, if_true]
  rw [sum_comm]
  exact sum_congr rfl fun l hl => sum_pair L (mem_filter.1 hl).2.2 _

theorem sum_fan_other (L : G.Lay) (g : G.Dg) {j j' : Fin G.T} (hj : Honest L j') (ne : j' ≠ j) (c) (w : Fin G.T) :
    ∑ l ∈ univ.erase j', fan L g j c g (pair L j' l) w = c j' w := by
  simp only [fan, if_true]
  rw [sum_comm, sum_eq_single j']
  · rw [pair_comm L j j']; exact sum_pair L ne.symm _
  · refine fun l _ hl => sum_eq_zero fun l' _ => if_neg fun e => ?_
    rcases pair_eq e with ⟨k, -⟩ | ⟨k, -⟩
    · exact ne k
    · exact hl k.symm
  · exact fun h => absurd (by simpa using And.intro hj ne) h

theorem sum_fan_ne (L L' : G.Lay) {g g' : G.Dg} (ne : g' ≠ g) (j j' : Fin G.T) (c) (w : Fin G.T) :
    ∑ l ∈ univ.erase j', fan L g j c g' (pair L' j' l) w = 0 := sum_eq_zero fun _ _ => if_neg ne

/-- A shift of one hidden piece of each blind under the digest of `v`, with the pads that keep the values of all honest signers
but `j`. -/
def blindShift (L : G.Lay) (v : G.View) (t : G.Table) (U : Sets G.T G.f) (j : Fin G.T) (β : Fin G.T → G.F) : G.Table :=
  let b : G.Dg → G.Group → Fin G.T → G.F := fun g A w => if g = v.now ∧ A = group L U then β w else 0
  offset b 0 (fan L v.now j fun l w => blinded L v (t.links (offset b 0 0)) w l)

theorem hid_blindShift {L : G.Lay} {v : G.View} {U : Sets G.T G.f} {j : Fin G.T} (hU : G.Secret (group L U)) (hj : Honest L j)
    (β) : Hid (blindShift L v t U j β) := fun A h =>
  ⟨fun _ => funext fun _ => by simp only [blindShift, offset]; rw [if_neg]; rfl; rintro ⟨-, rfl⟩; exact h hU, fun _ _ => rfl,
    fan_secret hj _ h⟩

theorem blindShift_other {L : G.Lay} {v : G.View} (U : Sets G.T G.f) {j j' : Fin G.T} (hj : Honest L j') (ne : j' ≠ j) (β)
    (w : Fin G.T) : toward L v (t.links (blindShift L v t U j β)) w j' = 0 := by
  unfold toward
  simp only [blindShift, Table.links, offset]
  rw [sum_fan_other L v.now hj ne]
  exact CharTwo.add_self_eq_zero _

theorem blindShift_self (ok : G.Ok) {L : G.Lay} {v : G.View} {U : Sets G.T G.f} {j : Fin G.T} (hU : G.Secret (group L U))
    (hj : Honest L j) (β) (w : Fin G.T) :
    toward L v (t.links (blindShift L v t U j β)) w j = β w * delta L v.seen (values L t v.pid) := by
  have h := (sums G ok L v (t.links (blindShift L v t U j β))).2.2.2.1 w
  rw [kappaTo_hid ok (hid_blindShift hU hj β), add_zero,
    sum_eq_single j (fun l hl ne => blindShift_other U (mem_filter.1 hl).2 ne β w) fun h => absurd (by simpa using hj) h] at h
  rw [h]
  congr 1
  simp only [blindValue, value, blindShift, Table.links, offset, true_and, (group_injective L).eq_iff]
  simp

theorem blindShift_ne {L L' : G.Lay} {v v' : G.View} (ne : v'.now ≠ v.now) (U : Sets G.T G.f) (j j' : Fin G.T) (β)
    (w : Fin G.T) : toward L' v' (t.links (blindShift L v t U j β)) w j' = 0 := by
  unfold toward blinded
  simp only [blindShift, Table.links, offset, sum_fan_ne L L' ne]
  simp [ne, Places.point]

end Pingo.Engine.Proof
