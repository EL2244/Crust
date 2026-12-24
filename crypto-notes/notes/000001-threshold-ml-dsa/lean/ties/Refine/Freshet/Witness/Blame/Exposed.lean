import Refine.Freshet.Witness.Blame.Caught
/-! # The hearing on a dealer that too few senders fit -/
noncomputable section
namespace Refine.Freshet.Prepare.Caught
open Common Rust Spec Classical Honest Blame Polynomial
open Refine.RangeKeys (range_map_get cut_get)
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys.Honest (map_at)
open Refine.RangeKeys.Spec (cut)
variable {O : Oracles} {g : Group} {j : Judging} {k : ℕ} {W : List Bytes}

/-- The senders whose showing stands. -/
def stood (O : Oracles) (g : Group) (j : Judging) (k : ℕ) (W : List Bytes) : List ℕ :=
  (j.came g W).filter fun l => j.Stands O g k l W[l - 1]!
theorem stood_sub : (stood O g j k W).Sublist j.senders := List.filter_sublist.trans List.filter_sublist
theorem mem_expose {p : ℕ} : p ∈ (j.expose O g k W).counted.dealt.named ↔ p ∈ j.counted.dealt.named ∨
    p ∈ j.came g W ∧ ¬ j.Stands O g k p W[p - 1]! ∨ p = j.counted.dealers[k]! ∧ g.s.f < (stood O g j k W).length ∧
      ((j.narrowed (stood O g j k W)).examine O g k).misfits ≠ [] := by
  refine mem_notes.trans (or_congr_right (List.mem_append.trans (or_congr (List.mem_filter.trans (by simp)) ?_)))
  split
  · exact ⟨fun m => ⟨List.mem_singleton.1 m, ‹_›⟩, fun m => List.mem_singleton.2 m.1⟩
  · exact ⟨nofun, fun m => absurd m.2 ‹_›⟩
theorem part_stands (hs : g.s.Ok) (hL : Lengths O.toRange) (ok : j.Ok g) (hk : k < j.counted.dealers.length) {y out c x req replies s w}
    (f : Facing O g y out c x) (o : Blame.Opens O g c req replies j) (e : Sends O g x req replies s)
    (p : Part O g j s j.counted.dealers[k]! w) :
    me y ∈ j.senders ∧ w.length = j.counted.dealt.shape.showingLen g ∧ j.Stands O g k (me y) w := by
  obtain ⟨D, all, m, sub, sh, hm, ed, rfl⟩ := p
  have h := inv hs hL f
  have r := read_of o
  have sent := sent_of hs h r e
  obtain ⟨w', a, len, b⟩ := sent.shows hs h.ok.1 r sub
  obtain rfl := Except.ok.inj (sh.symm.trans a)
  obtain ⟨N, dealt⟩ := r.dealt
  have shp : j.counted.dealt.shape = c.shape := by rw [dealt]
  have := b m hm
  rw [ed, getElem!_pos _ k hk, (rising_nodup ok.1.2.1).idxOf_getElem] at this
  have le := Nat.mul_le_mul_left (c.shape.showingLen g) (show m + 1 ≤ D.length from hm)
  rw [Nat.mul_succ] at le
  rw [shp]
  exact ⟨sent.sender, by rw [Refine.RangeKeys.cut_length, len]; omega, this⟩
/-- If N - f senders give sums on polynomials through the slots, examine finds that 2f senders fit. -/
theorem fixed_of_curve (hs : g.s.Ok) (ok : j.Ok g) {H : List ℕ} (nd : H.Nodup) (sub : H ⊆ j.senders) (many : g.s.t ≤ H.length)
    (fit : ∀ r < 2, OnCurve g.s.degree g.s.slots H (fun u => (spotSums O g j.counted.dealt.shape j.counted.deal j.counted.dealers[k]!
      (atSlot O g j k u))[r]!) fun l => (j.sums[j.senders.idxOf l]!)[2 * k + r]!) : j.Fixed g (j.examine O g k) := by
  have rise := ok.2.2.1
  have snd := rising_nodup rise
  have top := rising_length rise
  have split := List.length_eq_length_filter_add (l := j.senders) (f := (· ∈ H))
  have inH : H.length ≤ (j.senders.filter (· ∈ H)).length :=
    (List.subperm_of_subset nd fun l hl => List.mem_filter.2 ⟨sub hl, decide_eq_true hl⟩).length_le
  have all : j.senders = (List.range j.senders.length).map (j.senders[·]!) :=
    Refine.RangeKeys.list_ext! (by simp) fun m hm => (range_map_get (j.senders[·]!) hm).symm
  have out (p : ℕ → Bool) (hp : ∀ m, p m = true ↔ j.senders[m]! ∉ H) :
      ((List.range j.senders.length).filter p).length = (j.senders.filter fun l => !decide (l ∈ H)).length := by
    conv_rhs => rw [all, List.filter_map, List.length_map]
    exact congrArg _ (List.filter_congr fun m _ => Bool.eq_iff_iff.2 ((hp m).trans (by simp)))
  have sz : 3 * g.s.f < g.s.n ∧ g.s.t + g.s.f = g.s.n := by have := hs.1; unfold Setting.t Setting.f; omega
  have miss : (j.examine O g k).misfits ⊆ j.senders.filter fun l => !decide (l ∈ H) := fun l hl => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    obtain ⟨lt, bad⟩ := List.mem_filter.1 hm
    have lt := List.mem_range.1 lt
    refine List.mem_filter.2 ⟨Laying.pick_mem lt, by_contra fun n => of_decide_eq_true bad fun r hr => ?_⟩
    obtain ⟨Q, q1, q2, q3⟩ := fit r hr
    have at' : ∀ m < j.senders.length, j.senders[m]! ∈ H → (j.sums.map (·[2 * k + r]!))[m]! = Q.eval ((j.senders[m]! : ℕ) : Fq) :=
      fun m hm t => by
        rw [q3 _ t, map_at _ (ok.2.2.2.1 ▸ hm), getElem!_pos j.senders m hm]
        beta_reduce
        rw [snd.idxOf_getElem]
    have := (meets_true hs rise q1 (T := (j.senders[·]! ∈ H)) at' (.inl (by rw [out]; exacts [by omega, fun _ => by simp])) m lt).2 (at' m lt (by simpa using n))
    rwa [List.map_congr_left fun u hu => q2 u (List.mem_range.1 hu)] at this
  have nd' : (j.examine O g k).misfits.Nodup := by
    refine List.Nodup.sublist ?_ snd
    conv_rhs => rw [all]
    exact List.filter_sublist.map _
  have := (List.subperm_of_subset nd' miss).length_le
  unfold Judging.Fixed
  omega

theorem exposed (hs : g.s.Ok) (hL : Lengths O.toRange) (ok : j.Ok g) (hk : k < j.counted.dealers.length) (W : List Bytes) :
    Exposed O g j k W (j.expose O g k W) := by
  refine ⟨fun p n => mem_expose.trans (or_congr_right (or_iff_left fun c => n c.1)), fun y out c x req replies s f o e p => ?_,
    fun y out c x req replies f o ei dec bind m => ?_, fun c req replies H s o rep nd parts => ?_⟩
  · obtain ⟨a, b, d⟩ := part_stands hs hL ok hk f o e p
    exact ⟨List.mem_filter.2 ⟨a, decide_eq_true b⟩, d⟩
  · refine (mem_expose.1 m).imp_right fun m => m.resolve_right fun ⟨_, many, bad⟩ => bad ?_
    refine narrowed_true hs hL ok hk f o ei dec stood_sub many fun l hl => ?_
    obtain ⟨-, v, hv, sums⟩ := of_decide_eq_true (List.mem_filter.1 hl).2
    obtain ⟨N, dealt⟩ := (read_of o).dealt
    have fr := ((inv hs hL f).mine ((read_of o).mem.1 (ei ▸ Laying.pick_mem hk)).2).1
    rw [ei, dealt] at hv
    rw [Gave, ← sums, ei, bind l (List.mem_filter.1 hl).1 v (fr ▸ hv)]
  intro Named
  have each : ∀ l ∈ H, l ∈ stood O g j k W ∧ Gave O g j k l (s l).earlier.held.high[j.counted.dealers[k]! - 1]! := fun l hl => by
    obtain ⟨y, out, x, f, rfl, e⟩ := rep l hl
    obtain ⟨a, b, d⟩ := part_stands hs hL ok hk f o e (parts _ hl)
    exact ⟨List.mem_filter.2 ⟨List.mem_filter.2 ⟨a, decide_eq_true b⟩, decide_eq_true d⟩, (sent_of hs (inv hs hL f) (read_of o) e).gave k hk⟩
  have curve (many : g.s.f < H.length) (n : ¬ Named) : ∀ r < 2, OnCurve g.s.degree g.s.slots H (fun u => (spotSums O g j.counted.dealt.shape
      j.counted.deal j.counted.dealers[k]! (atSlot O g j k u))[r]!) fun l => (j.sums[j.senders.idxOf l]!)[2 * k + r]! := fun r hr => by
    have le := (List.subperm_of_subset nd fun l hl => (each l hl).1).length_le
    have none : ((j.narrowed (stood O g j k W)).examine O g k).misfits = [] :=
      by_contra fun c => n (mem_expose.2 (.inr (.inr ⟨rfl, by omega, c⟩)))
    obtain ⟨Q, a, b, d⟩ := (fitted (O := O) hs (Judges.narrowed_ok ok (stood_sub (O := O) (k := k) (W := W))) k).fits r hr
    refine ⟨Q, a, b, fun l hl => (d l (List.mem_filter.2 ⟨(each l hl).1, by simp [none]⟩)).trans ?_⟩
    exact congrArg (·[2 * k + r]!) (narrowed_at (each l hl).1)
  refine ⟨fun many => or_iff_not_imp_left.2 fun n r hr => ?_, fun many short => by_contra fun n => short ?_⟩
  · obtain ⟨Q, a, b, d⟩ := curve many n r hr
    exact ⟨Q, a, b, fun l hl => (d l hl).trans ((cut_get _ _ 2 _ hr).symm.trans (congrArg (·[r]!) (each l hl).2))⟩
  · have : g.s.f < g.s.t := by have := hs.1; unfold Setting.t Setting.f; omega
    exact fixed_of_curve hs ok nd (fun l hl => stood_sub.subset (each l hl).1) many (curve (by omega) n)

end Refine.Freshet.Prepare.Caught
