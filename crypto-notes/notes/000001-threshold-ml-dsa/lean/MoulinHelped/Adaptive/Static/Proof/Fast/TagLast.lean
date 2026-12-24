-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagLast`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLastBase
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {C : Crowd G} {Γ : Ghost G} {n : Noise G}

theorem cut_add (m : ℕ × ℕ) (x y : Vals) : cut m (x + y) = cut m x + cut m y := (cutL m).map_add x y
theorem cut_gap (x : Vals) (c : Twin) (of : ℕ) (tk v₀ : Elt) : cut (2944, 1280) (x + c • keyGap s of tk v₀) = cut (2944, 1280) x := by
  rw [cut_add, ← cutL_apply _ (c • _), map_smul, cutL_apply, keyGap, (cut_recGap ..).1, smul_zero, add_zero]
theorem cut_held {o o' : OutputShares} (h1 : o .key = o' .key) (h2 : o .tieMask = o' .tieMask) : cut (2944, 1280) (keyWithMasks o) = cut (2944, 1280) (keyWithMasks o') := by
  rw [keyWithMasks, keyWithMasks, cut_cat, cut_cat, h1, h2]
theorem lump_off (t : Task G) (ε : Vals) (j : Party G) {y : Output} (h : y ≠ .tagTest) : lump t ε j y = 0 := by
  unfold lump; split_ifs
  exacts [Pi.single_eq_of_ne h _, rfl]
theorem held_gap (good : Good s Γ g w ds) {b : OnlineRun G} (hb : b ∈ s.runs) (m : b.transcript.task matches .keygen _) (ε : ℕ → Vals) :
    let b' := (shift w ε).run b; let b'' := (realGap s Γ (crowds s w ds) n).run b'
    cut (2944, 1280) (keyWithMasks b'.own.2) = cut (2944, 1280) (keyWithMasks b.own.2) ∧
      cut (2944, 1280) (keyWithMasks b''.own.2) = cut (2944, 1280) (keyWithMasks b.own.2) := by
  obtain ⟨C, hC, F⟩ := good.well.tidy.runs b hb
  rw [F.under.1.t] at m
  obtain ⟨ρ, t⟩ : ∃ ρ, C.t = .keygen ρ := by revert m; cases C.t <;> simp
  have T : Tests C := by rw [Tests, t]; nofun
  have new : C.t.receivers = ∅ := by rw [t]; rfl
  have H := good.hides C (List.mem_of_getElem? hC)
  rw [if_pos T] at H
  have seat : b.party ∈ C.t.parties \ G.corrupt := by have := F.under.2.1; rwa [new, union_empty] at this
  have one {y : Output} (h : y ≠ .tagTest) : ((shift w ε).run b).own.2 y = b.own.2 y := (congrArg (_ + ·) (lump_off _ _ _ h)).trans (add_zero _)
  have two {y : Output} (h : y ≠ .tagTest) (h' : y ≠ .pad) (h'' : y ≠ .macKeys) :
      ((realGap s Γ (crowds s w ds) n).run ((shift w ε).run b)).own.2 y = b.own.2 y := by
    have z : (realGap s Γ (crowds s w ds) n).post b.own.1 b.party y = 0 := by
      have e : (crowds s w ds)[b.own.1]? = some C := hC
      simp only [realGap, e, Option.elim, if_pos T, Pi.sub_apply, lump_off _ _ _ h, (H.make new).2 _ _ seat y h' h, makeGap, Pi.add_apply,
        Pi.single_eq_of_ne h, Pi.single_eq_of_ne h'', add_zero, smul_zero, sub_zero]
    exact (congrArg₂ (· + ·) (one h) z).trans (add_zero _)
  exact ⟨cut_held (one nofun) (one nofun), cut_held (two nofun nofun nofun) (two nofun nofun nofun)⟩
theorem seen_eq (good : Good s Γ g w ds) : (member s Γ w ds n).2.1.seen = (ideal s Γ w ds n).2.1.seen := by
  simp only [State.seen, member, ideal, Gap.state, List.map_map, Prod.mk.injEq, true_and]
  refine ⟨List.map_congr_left fun x _ => Prod.ext rfl (Prod.ext rfl (cut_gap ..)), List.map_congr_left fun b hb => ?_⟩
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  show (if b.transcript.task matches .keygen _ then _ else _) = if b.transcript.task matches .keygen _ then _ else _
  split_ifs with m
  · exact (held_gap good hb m _).2.trans (held_gap (n := n) good hb m _).1.symm
  · rfl
theorem member_recs {y} (h : y ∈ (member s Γ w ds n).2.1.stored) : ∃ x ∈ s.stored,
    y = (x.1, x.2.1, x.2.2 + vanishing x.2.1.committee x.1 • keyGap s x.2.1.keyNo (nth n x.2.1.keyNo 6) (nth n x.2.1.keyNo 7)) := by
  obtain ⟨_, h', rfl⟩ := List.mem_map.1 h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h'
  exact ⟨x, hx, by simp only [shift, Pi.zero_apply, smul_zero, add_zero, realGap]⟩
theorem member_runs {y} (h : y ∈ (member s Γ w ds n).2.1.runs) : ∃ b ∈ s.runs,
    y = (realGap s Γ (crowds s w ds) n).run ((shift w (mask s Γ (crowds s w ds) n)).run b) := by
  obtain ⟨_, h', rfl⟩ := List.mem_map.1 h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h'
  exact ⟨b, hb, rfl⟩
theorem home_eq (hG : G.Ok) (W : Well w g s ds) (hC : C ∈ w.crowds ds) {x d} (hx : x ∈ s.stored) (h : Wrote g s C x d) :
    C.t.testers = G.members x.2.1.committee ∧ C.t.degree true = G.f x.2.1.committee := by
  obtain ⟨ρ, t, f, -⟩ := testers_on (crowd_facts W.tidy hC).1 h.plain
  have := (mem_filter.1 (show x.1 ∈ G.members ρ from t ▸ (mem_sdiff.1 h.tester).1)).2
  rw [(anchor hG W _ x hx rfl).1, this]
  exact ⟨t, f⟩
theorem unsplit (enters : Enters) (hG : G.Ok) (good : Good s Γ g w ds) (un : ¬ Bad s Γ w ds) : ¬ (member s Γ w ds n).2.1.Split := by
  rintro ⟨of, no⟩
  have T := good.well.tidy
  let b := (drew s of 0).getD 0
  have cb : cut (2944, 1280) b = b := by
    rcases e : drew s of 0 with _ | v
    · simp only [b, e]; exact map_zero (cutL _)
    · obtain ⟨C₀, h₀, m₀, o⟩ := good.noted.made _ v e
      simp only [b, e, Option.getD_some]
      rw [(good.noted.base C₀ h₀ m₀ v (o ▸ e)).2]; exact cut_cut ..
  let R := keyGap s of (nth n of 6) (nth n of 7)
  have fact {x} (hx : x ∈ s.stored) (e : x.2.1.keyNo = of) : ∃ C ∈ crowds s w ds, ∃ d, Wrote g s C x d ∧ ∃ c, c 0 = b ∧
      ∀ j ∈ G.members x.2.1.committee \ G.corrupt, C.record d (C.E j) = curve (G.f x.2.1.committee) c (G.point j) := by
    obtain ⟨C, hC, d, h⟩ := wrote T hx
    obtain ⟨v, hv, -, c, c0, hc⟩ := clean enters hG good un hC h
    obtain ⟨t, f⟩ := home_eq hG good.well hC hx h
    rw [h.of, e] at hv
    exact ⟨C, hC, d, h, c, by simp only [b, hv, c0, Option.getD_some], t ▸ f ▸ hc⟩
  refine no ⟨b + R, tagged_recGap _ _ _ cb, fun x' hx' e a' ha' na sa m => ?_, fun x' hx' e => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := member_recs hx'
    obtain ⟨a, ha, rfl⟩ := member_runs ha'
    obtain ⟨C, hC, d, h, c, c0, hc⟩ := fact hx e
    obtain ⟨ta, -, oa⟩ := own_of T hC h.plain ha (na.trans h.no.symm)
    obtain ⟨ρ, t⟩ : ∃ ρ, C.t = .keygen ρ := by
      change a.transcript.task matches .keygen _ at m
      rw [ta] at m; revert m; cases C.t <;> simp
    refine ⟨fun k => cut (2944, 1280) (c k), ?_, fun y' hy' ny _ => ?_⟩
    · show cut _ (c 0) = _
      rw [c0, show b + R = b + (1 : Twin) • R by rw [one_smul]]; exact (cut_gap ..).symm
    obtain ⟨y, hy, rfl⟩ := member_runs hy'
    obtain ⟨ty, sy, oy⟩ := own_of T hC h.plain hy (ny.trans h.no.symm)
    have hon : y.party ∈ G.members x.2.1.committee \ G.corrupt := by
      rw [← (home_eq hG good.well hC hx h).1, t, testers_make]; rw [t] at sy; simpa [Task.parties, Task.receivers] using sy
    have := congrArg (cutL (2944, 1280)) (hc _ hon)
    rw [map_curve', cutL_apply, record_make t, ← cut_moved _ (C.E x.1)] at this
    refine Eq.trans ?_ this
    rw [cut_add, cut_add, ← cutL_apply _ (_ - _), ← cutL_apply _ (_ - _), map_sub, map_sub, cutL_apply, cutL_apply, cutL_apply, cutL_apply,
      cut_gap, (held_gap good ha m _).2, (held_gap good hy (by rw [ty, t]) _).2, held_congr oa, held_congr oy, h.share, record_make t,
      show a.party = x.1 from sa]
  · obtain ⟨x, hx, rfl⟩ := member_recs hx'
    obtain ⟨C, hC, d, h, c, c0, hc⟩ := fact hx e
    obtain ⟨z, hz⟩ := (zAt_deg hG x.2.1.committee).map (LinearMap.toSpanSingleton Twin Vals R)
    have z0 : z 0 = R := by rw [← curve_at_zero (G.f x.2.1.committee) z, ← hz]; show zAt G _ 0 • R = R; rw [zAt_zero, one_smul]
    refine ⟨c + z, by rw [Pi.add_apply, c0, z0], fun j hj y' hy' => ?_⟩
    obtain ⟨y, hy, ey⟩ := member_recs hy'
    obtain ⟨rfl, ek, rfl⟩ : j = y.1 ∧ x.2.1 = y.2.1 ∧ y' = _ := by simpa only [Prod.mk.injEq] using ey
    obtain ⟨d', h', er⟩ := wrote_same hG T hC h hy (by rw [ek])
    rw [h'.share, (record_same er).1, hc _ hj, ← ek, show x.2.1.keyNo = of from e]
    exact (congrArg (_ + ·) (hz (G.point y.1))).trans (by simp only [curve, Pi.add_apply, smul_add, sum_add_distrib])
theorem lasts_of (enters : Enters) : Lasts := fun _ _ _ _ _ _ _ hG good => ⟨seen_eq good, unsplit enters hG good⟩
end MoulinHelped.Adaptive.Tags
