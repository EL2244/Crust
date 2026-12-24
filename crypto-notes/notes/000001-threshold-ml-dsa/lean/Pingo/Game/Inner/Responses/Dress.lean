import Pingo.Game.Inner.Responses.Pads
import Pingo.Game.Inner.Responses.Over
import Pingo.Game.Inner.Ledger.Backed
import Pingo.Game.Inner.Ledger.Agree

/-! # Pingo: the masks and locks behind simulated responses

From a state of stage 10 and a uniform table of masks, `dress` makes the state of stage 9 that has given the same answers. The pairs
with the least honest keeper are moved so that each response fits, and the lock of a keeper is what its response leaves. -/
noncomputable section
namespace Pingo.Game.Resp
open Classical Finset Function
open Common Coin Relation Pads
variable {Γ : Family}

abbrev Site (Γ : Family) := Scene Γ × Dig × Serial × Layout Γ
/-- The scene of a view, with its pool, block and layout. -/
def site (l : Ledger Γ) (vw : Dig) : Option (Site Γ) := (l.scene vw).bind fun x => (l.place x.ct).map (x, ·)
section Defs
variable (C : Finset (Party Γ)) (l : Ledger Γ) (T : Tapes Γ) (vw : Dig) (v : Place Γ → Vec 5 Fq) (u : Option (Place Γ → Vec 5 Fq))
/-- The honest active places and the honest keepers. -/
def hon (y : Site Γ) : Finset (Place Γ) := (Γ.actives y.2.2.1).filter (y.2.2.2.S · ∉ C)
def kep (y : Site Γ) : Finset (Place Γ) := (Γ.keepers y.2.2.1).filter (y.2.2.2.S · ∉ C)
/-- The masks of pairs with a cheater. -/
def term (y : Site Γ) (j : Place Γ) : Vec 5 Fq := Seeds.pads (Γ.actives y.2.2.1 \ hon C y) (pairAt T y.2.2.2 (.mask vw)) j
/-- The response less the known masks and the value. -/
def gap (y : Site Γ) (j : Place Γ) : Vec 5 Fq := (l.got (.respond vw j)).getD 0 - term C T vw y j - v j
/-- The places that have responded with no hidden lock, and the sums of masks that they must have. -/
def tied (y : Site Γ) : Finset (Place Γ) := (hon C y).filter fun j => l.Has (.respond vw j) ∧ (j ∈ Γ.keepers y.2.2.1 → u ≠ none)
def goal (y : Site Γ) (j : Place Γ) : Vec 5 Fq := gap C l T vw v y j - if j ∈ Γ.keepers y.2.2.1 then u.elim 0 (· j) else 0
def maskAt (m : Place Γ → Place Γ → Vec 5 Fq) : Place Γ → Place Γ → Vec 5 Fq :=
  (site l vw).elim m fun y => fix (kep C y).min (hon C y) (tied C l vw u y) (goal C l T vw v u y) m
def lockAt (M : Place Γ → Place Γ → Vec 5 Fq) (j : Place Γ) : Option (Vec 5 Fq) := (site l vw).bind fun y =>
  if l.Has (.respond vw j) then some (if j ∈ Γ.keepers y.2.2.1 then gap C l T vw v y j - Seeds.pads (hon C y) M j else 0) else none
/-- The fields of stage 9 for the masks `M`. -/
def wear (e : Extra Γ) (M : Pairs Γ) : Extra Γ where
  tapes := e.tapes
  M := M
  lock w := lockAt C l e.tapes w (e.value w) (M w)
  key := e.key
  locks w := (e.locks w).map fun _ q => (lockAt C l e.tapes w (e.value w) (M w) q).getD 0
  value _ _ := 0
def fitted (e : Extra Γ) (m : Pairs Γ) : Pairs Γ := fun w => maskAt C l e.tapes w (e.value w) (e.locks w) (m w)
def dress (w : Whole Γ) (m : Pairs Γ) : Whole Γ :=
  ((w.1.1, w.1.2.1, lay (wear C w.1.1 (extra w.1.2.2) (fitted C w.1.1 (extra w.1.2.2) m)) w.1.2.2), w.2)
/-- What holds in each state of stage 10. -/
structure Good (s : St Γ) : Prop where
  legal : l.Legal C
  locks : ∀ w u, s.locks w = some u → ∃ y, site l w = some y ∧ (∀ j ∈ hon C y, l.Has (.respond w j)) ∧
    ∀ k : Place Γ, (kep C y).min = k → u k = ∑ j ∈ hon C y, gap C l s.tapes w (s.value w) y j - ∑ j ∈ (kep C y).erase k, u j
  key : ∀ w i ξ, s.key w i = some ξ → ∃ y, site l w = some y ∧ ∃ p ∈ kep C y, y.2.2.2.S p = i
end Defs

variable {C : Finset (Party Γ)} {l : Ledger Γ} {T T' : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge} {vw : Dig} {x : Inner Γ}
  {a : x.Ans} {y : Site Γ} {j : Place Γ} {v : Place Γ → Vec 5 Fq} {u : Option (Place Γ → Vec 5 Fq)}
theorem site_some : site l vw = some y ↔ l.scene vw = some y.1 ∧ l.place y.1.ct = some y.2 := by
  obtain ⟨s, z⟩ := y
  simp only [site, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq]
  exact ⟨fun ⟨_, e, _, e', rfl, rfl⟩ => ⟨e, e'⟩, fun ⟨e, e'⟩ => ⟨_, e, _, e', rfl, rfl⟩⟩
theorem site_cons (h : l.Allows C T pick x) (e : site l vw = some y) : site (⟨x, a⟩ :: l) vw = some y :=
  site_some.2 ⟨h.scene (site_some.1 e).1, h.place (site_some.1 e).2⟩
theorem kep_subset : kep C y ⊆ hon C y := filter_subset_filter _ (keepers_subset _)
theorem exists_lead (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (y : Site Γ) : ∃ k ∈ kep C y, (kep C y).min = k :=
  let ⟨k, a, b, c⟩ := exists_min_keeper r few y.2.2.2 y.2.2.1; ⟨k, mem_filter.2 ⟨a, b⟩, (c k).2 rfl⟩
theorem site_of_has (g : l.Legal C) (m : l.Has (.respond vw j)) : site l vw ≠ none := by
  obtain ⟨s, e, z, e', -⟩ := g.backed m
  simp [(site_some (y := (s, z))).2 ⟨e, e'⟩]
/-- A signer that may respond is honest and active, and it has not responded. -/
theorem of_respond (g : l.Legal C) (h : l.Allows C T pick (.respond vw j)) :
    ∃ y, site l vw = some y ∧ j ∈ hon C y ∧ ¬ l.Has (.respond vw j) := by
  obtain ⟨s, e, n, z, e', p, -, o⟩ := h
  obtain ⟨L, f, c, -, ac⟩ := g.backed ⟨_, Ledger.got_mem o.2.1⟩
  cases f.symm.trans (Ledger.place_layout e')
  exact ⟨(s, z), site_some.2 ⟨e, e'⟩, mem_filter.2 ⟨mem_actives.2 ((active_turnOf ..).1 ac), c⟩, n _ _ e rfl⟩
/-- At a closing part all honest active signers have responded. -/
theorem of_closes {p} (g : l.Legal C) (h : l.Allows C T pick (.part vw j p)) (e : site l vw = some y) (c : l.Closes C y.2.2.2 vw j p) :
    ∀ q ∈ hon C y, l.Has (.respond vw q) := fun q hq => by
  obtain ⟨ac, hq⟩ := mem_filter.1 hq
  obtain ⟨e, e'⟩ := site_some.1 e
  by_cases n : q = j
  · obtain ⟨-, -, s, f, -, z, f', k, -⟩ := h
    cases f.symm.trans e; cases f'.symm.trans e'; exact n ▸ k (n ▸ mem_actives.1 ac)
  · obtain ⟨-, s, f, -, z, f', k⟩ := g.backed (c q hq n)
    cases f.symm.trans e; cases f'.symm.trans e'; exact k (mem_actives.1 ac)

/-! ## An entry that is no response under the view -/
section Skip
variable (n : ∀ j, .respond vw j ≠ x)
include n
theorem has_skip : Ledger.Has (⟨x, a⟩ :: l) (.respond vw j) ↔ l.Has (.respond vw j) := by simp [n j]
theorem gap_skip : gap C (⟨x, a⟩ :: l) T vw v y = gap C l T vw v y := by funext j; rw [gap, gap, Ledger.got_skip (n j)]
theorem tied_skip : tied C (⟨x, a⟩ :: l) vw u y = tied C l vw u y := by simp only [tied, has_skip n]
theorem goal_skip : goal C (⟨x, a⟩ :: l) T vw v u y = goal C l T vw v u y := by funext j; rw [goal, goal, gap_skip n]
variable (g : l.Legal C) (h : l.Allows C T' pick x)
include g h
theorem maskAt_skip : maskAt C (⟨x, a⟩ :: l) T vw v u = maskAt C l T vw v u := by
  funext m
  rcases e : site l vw with _ | y
  · have : ∀ y, tied C l vw u y = ∅ := fun y => filter_eq_empty_iff.2 fun j _ k => site_of_has g k.1 e
    simp only [maskAt, e, tied_skip n, this, fix_empty, Option.elim_none]
    cases site (⟨x, a⟩ :: l) vw <;> rfl
  · simp only [maskAt, e, site_cons h e, tied_skip n, goal_skip n]
theorem lockAt_skip : lockAt C (⟨x, a⟩ :: l) T vw v = lockAt C l T vw v := by
  funext M j
  rcases e : site l vw with _ | y
  · simp only [lockAt, e, has_skip n, if_neg fun k => site_of_has g k e, Option.bind_none]
    cases site (⟨x, a⟩ :: l) vw <;> rfl
  · simp only [lockAt, e, site_cons h e, has_skip n, gap_skip n]
end Skip
theorem fitted_skip (n : ∀ w j, .respond w j ≠ x) (g : l.Legal C) (h : l.Allows C T pick x) (e : Extra Γ) :
    fitted C (⟨x, a⟩ :: l) e = fitted C l e := by funext m w; simp only [fitted, maskAt_skip (n w) g h]
theorem wear_skip (n : ∀ w j, .respond w j ≠ x) (g : l.Legal C) (h : l.Allows C T pick x) (e : Extra Γ) :
    wear C (⟨x, a⟩ :: l) e = wear C l e := by
  have k (w : Dig) : lockAt C (⟨x, a⟩ :: l) e.tapes w (e.value w) = lockAt C l e.tapes w (e.value w) := lockAt_skip (n w) g h
  funext M; simp only [wear, k]
/-- The masks of a response split into known ones and those of honest pairs. -/
theorem pads_split (r : Lasting.OnLine Γ.row) (hj : j ∈ hon C y) (H : Hid Γ) (M : Pairs Γ) :
    Seeds.pads (Γ := Vec 5 Fq) (Γ.actives y.2.2.1) (pairAt (merge C y.2.2.2 T (remask H M)) y.2.2.2 (.mask vw)) j =
      term C T vw y j + Seeds.pads (hon C y) (M vw) j := by
  have c := (mem_filter.1 hj).2
  rw [pads_sdiff (H := hon C y) (filter_subset ..), term]
  congr 1
  · refine agree_merge.pads_to (fun p hp => ?_) ..
    simpa [hon, (mem_sdiff.1 hp).1] using (mem_sdiff.1 hp).2
  · refine pads_congr fun q hq => ⟨fun h => ?_, fun h => ?_⟩
    · exact merge_pair r h c (mem_filter.1 hq).2 _
    · exact merge_pair r h (mem_filter.1 hq).2 c _
end Pingo.Game.Resp
