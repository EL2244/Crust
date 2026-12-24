import SeedEngine.Proof.HonestDefs
import SeedEngine.Proof.Game.Sums
import SeedEngine.Proof.Game.PackTools
import SeedEngine.Proof.Pads
/-! The worlds of the parties of an honest batch share the values under its name. -/
noncomputable section
namespace SeedEngine.Proof.Honest
open Common Finset Function Classical Setting Game
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : G.Plan} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent}

variable (p hid) in
/-- The world of a party. -/
def world (ν : G.H → G.Dg) (v : G.View) (j : G.H) : G.World := (p.live ν j v).world (tab p hid j)

theorem ne_plus (ok : G.Ok) {j : G.H} (hj : j ∈ G.corrupt) {U : G.Sets} (hU : j ∉ U.1) : U ≠ G.plus :=
  fun e => hU (e ▸ ok.within hj)

theorem tab_honest {j : G.H} (hj : j ∉ G.corrupt) : tab p hid j = hid.mix p.known := if_neg hj
theorem tab_corrupt {j : G.H} (hj : j ∈ G.corrupt) : tab p hid j = p.known := if_pos hj

theorem tab_src (ok : G.Ok) {j : G.H} {U : G.Sets} (hU : j ∉ U.1) (n : G.Dg) :
    (tab p hid j).src n U = (hid.mix p.known).src n U := by
  unfold tab
  split_ifs with hj
  exacts [(if_neg (ne_plus ok hj hU)).symm, rfl]

theorem tab_side (ok : G.Ok) {j : G.H} {U : G.Sets} (hU : j ∉ U.1) (n : G.Dg) :
    (tab p hid j).side n U = (hid.mix p.known).side n U := by
  unfold tab
  split_ifs with hj
  exacts [(if_neg (ne_plus ok hj hU)).symm, rfl]

theorem tab_blind (ok : G.Ok) {j : G.H} {U : G.Sets} (hU : j ∉ U.1) (n : G.Dg) :
    (tab p hid j).blind n U = (hid.mix p.known).blind n U := by
  unfold tab
  split_ifs with hj
  exacts [(if_neg (ne_plus ok hj hU)).symm, rfl]

theorem not_quiet {j : G.H} (hj : j ∈ G.corrupt) (l : G.H) : ¬ Quiet s(j, l) := fun h => h j (Sym2.mem_mk_left j l) hj

theorem tab_pad (j l : G.H) (r : ZMod (2 ^ 16)) (g : G.Dg) :
    (tab p hid j).pad r g s(j, l) = (hid.mix p.known).pad r g s(j, l) := by
  unfold tab
  split_ifs with hj
  exacts [(if_neg (not_quiet hj l)).symm, rfl]

theorem tab_verdict (j l : G.H) (g : G.Dg) (w : G.H) :
    (tab p hid j).verdict g w s(j, l) = (hid.mix p.known).verdict g w s(j, l) := by
  unfold tab
  split_ifs with hj
  exacts [(if_neg (not_quiet hj l)).symm, rfl]

theorem mix_join {j : G.H} (hj : j ∈ G.corrupt) (n : G.Dg) (w : G.H) : (hid.mix p.known).join n j w = p.known.join n j w :=
  if_neg (not_quiet hj w)

theorem vals_values (fits : p.Fits X) (rid : G.Dg) : p.prog.Values (vals p hid rid).toHand := by
  refine ⟨fun s c => ⟨Subring.zero_mem _, ?_⟩, fun s l => ?_⟩
  · rw [fits.fresh]; rfl
  · show ((p.lasting s l).map fun y => ((none : Option G.H).map y.2).getD y.1).getD 0 ∈ _
    cases e : p.lasting s l with
    | none => exact Subring.zero_mem _
    | some y => exact (fits.shared s l y.1 y.2 e).1

theorem spread (ok : G.Ok) (fits : p.Fits X) (ν : G.H → G.Dg) (v : G.View) :
    Spread p.prog (vals p hid v.rid) (world p hid ν v) Set.univ :=
  ⟨vals_values fits _, fun _ _ _ hU => ⟨tab_src ok hU _, tab_side ok hU _⟩, fun _ _ _ _ _ => rfl,
    fun s c a h => by rw [fits.fresh] at h; cases h⟩

theorem lasts (fits : p.Fits X) (ν : G.H → G.Dg) (v : G.View) :
    Lasts p.prog (vals p hid v.rid) (world p hid ν v) Set.univ := by
  intro s l hl
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (fits.needs s l hl)
  have := (fits.shared s l y.1 y.2 e).2
  simpa only [world, vals, Plan.live, Plan.hand, Live.world, Store.at, e, Option.map_some, Option.getD_some, Option.map_none,
    Option.getD_none] using this

/-- The cover of a party reads one table of values of keys. -/
theorem covering_tab (v : G.View) (j : G.H) (b : G.Bundle) : covering p.prog (tab p hid j) v j (.bundle b) =
    (G.carrier b).slots.cover p.prog.preparers {B ∈ G.family | B ⊆ p.prog.preparers}
      ((hid.mix p.known).cover (v.len + 1 : ℕ) v.now · b) j := by
  refine sum_congr rfl fun B hB => congrArg (· * _) ?_
  unfold tab
  split_ifs with hj
  · simp only [Table.mix]
    simp only [mem_filter] at hB
    rw [if_neg fun d => disjoint_left.1 d hB.2 hj]
  · rfl

/-- The pads of a round cancel over the senders of a place. -/
theorem sum_padding (v : G.View) {y : G.Spot} (nb : ¬ y.IsBundle) :
    ∑ j ∈ p.prog.senders y, padding p.prog (tab p hid j) v j (fun _ => True) y = 0 := by
  simp only [Pack.padding_plain nb, filter_true, tab_pad]
  exact Pad.sum_signed _ fun a => (hid.mix p.known).pad (v.len + 1 : ℕ) v.now a y

theorem owner_prep (hP : p.prog.Shape X) {y : G.Spot} {j : G.H} (hy : p.prog.when y ≠ 0) (ho : p.prog.owner y = some j) :
    j ∈ p.prog.preparers := by
  by_cases hp : ∀ x, y ≠ .prog x
  · exact (hP.dealers j (dealer_of_when hy ho hp)).1
  · obtain ⟨x, rfl⟩ : ∃ x, y = .prog x := by simpa using hp
    have hf := (hP.places x).1
    unfold Program.Fitted at hf
    simp only [Program.owner] at ho
    cases e : p.prog.role x <;> rw [e] at hf ho <;> cases ho
    exacts [hf.2, hf.2]

theorem senders_prep (hP : p.prog.Shape X) (y : G.Spot) : p.prog.senders y ⊆ p.prog.preparers := senders_preparers hP y

theorem senders_owned {y : G.Spot} {j : G.H} (ho : p.prog.owner y = some j) : p.prog.senders y = ∅ := senders_of_owner ho

theorem pub_inView (r : ℕ) (a : G.Replies) : p.prog.pub (p.prog.before r (p.prog.inView a)) = p.prog.pub (p.prog.before r a) := by
  funext x
  cases e : p.prog.role x <;> simp only [Program.pub, Program.before, Program.inView, Program.target, e, if_true]

theorem seen_length (v : G.View) : v.seen.length = v.len := List.length_map _

end SeedEngine.Proof.Honest
