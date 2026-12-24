import MoulinMajority.Adaptive.Proof.SplitBookBase
import MoulinMajority.Adaptive.Proof.SplitSteps
/-! # What the invariant tells, and how falls and first commits keep it -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {l l' : Ledger G} {F : Finset (Party G)} {s : State G} {z z' : Stand G}

theorem Kept.told (K : Kept l F s) : Told l F s := by
  let _ := Bad.of (G := G) ∅
  refine ⟨K.sessions, fun x hx _ => K.stored x hx, fun τ hτ nb => ?_, fun a ha S key ρ ht => ?_⟩
  · obtain ⟨⟨I, hI, sid, -⟩, a, ha, pa, pre⟩ := K.tags τ hτ nb
    refine ⟨⟨I, hI, sid⟩, fun τ' hτ' e e' n => ?_⟩
    have sid' := e'.trans sid
    have nb' : ¬ Batch τ'.2.1 := by unfold Batch; rw [← (sid_facts sid').1, (sid_facts sid).1]; exact nb
    obtain ⟨-, b, hb, pb, pre'⟩ := K.tags τ' hτ' nb'
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 hb
    obtain rfl := K.apart c c' a b hc hc' (by unfold Batch; rw [← pre.t]; exact nb) (by unfold Batch; rw [← pre'.t]; exact nb')
      (pa.trans (e.symm.trans pb.symm)) ((pre.rid (sid_facts sid).2).symm.trans (e'.symm.trans (pre'.rid (sid_facts sid').2)))
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    exact pre'.eq pre n
  · rcases K.runs a ha with ⟨b, -⟩ | ⟨-, I, st, res, w⟩
    · simp [Batch, ht] at b
    refine ⟨⟨I, List.mem_of_getElem? st.no, st.sid⟩, res, fun k hk => ?_⟩
    obtain ⟨f, -, -, -, h⟩ := w k hk
    have e := (sid_facts st.sid).1
    rcases h S key ρ (e.trans ht) with ⟨n, rfl⟩ | ⟨n, -, rfl⟩ | ⟨n, c, -, -, rfl⟩ | ⟨n, key', rfl⟩
    · rw [if_pos n, e]; exact ⟨_, rfl⟩
    · rw [if_neg (by omega)]; exact deaf_coin _ _ _ _ _ _
    · rw [if_neg (by omega)]; exact deaf_rows _ _ _ _ _ _ _
    · rw [if_neg (by omega)]; exact fun _ _ => deaf_report _
theorem Kept.fall (K : Kept l z.fallen z.s) (j : Party G) : Kept l (z.without j).fallen (z.without j).s := by
  let _ := Bad.of (G := G) ∅
  let cut (a : OnlineRun G) : OnlineRun G := if a.party = j then { a with wait := none, result := none } else a
  have runs : (z.without j).s.runs = z.s.runs.map cut := rfl
  have after (a : OnlineRun G) : After a (cut a) := by
    simp only [cut]; split_ifs; exacts [⟨rfl, .refl _⟩, .refl a]
  have U : Up l z.fallen z.s l (z.without j).fallen (z.without j).s :=
    ⟨List.prefix_refl _, fun _ _ => ⟨rfl, rfl⟩, by rw [Stand.fallen_without]; exact subset_insert .., fun _ => id, fun _ => id⟩
  refine K.grow U (U.sessions rfl K.sessions) (fun _ => .inl) (fun b hb => ?_) (K.parted fun c b hb _ => ?_)
    (fun a ha => ⟨cut a, runs ▸ List.mem_map_of_mem ha, after a⟩) fun _ => .inl
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (runs ▸ hb)
    simp only [cut]
    split_ifs
    · rcases U.fine (K.runs a ha) with ⟨b, -⟩ | ⟨nb, I, st, -⟩
      · exact .inr (.inl ⟨b, nofun⟩)
      · exact .inr (.inr ⟨nb, I, ⟨st.sid, st.no, st.mem, st.one, st.make, st.hand⟩, nofun, nofun⟩)
    · exact .inl ha
  · rw [runs, List.getElem?_map] at hb
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact ⟨a, ha, after a⟩
theorem Kept.grown (hG : G.Fit) (hF : G.Bears z.fallen) (K : Kept l z.fallen z.s) (h : Grown z l z' l') : Kept l' z.fallen z.s := by
  rcases h with rfl | ⟨I, new, cm, same, ok, -, holds⟩
  · exact K
  have U : Up l z.fallen z.s l' z.fallen z.s :=
    ⟨cm ▸ List.prefix_append .., fun J hJ => same J fun e => new (e ▸ hJ), Subset.rfl, fun _ => id, fun _ => id⟩
  refine K.grow U ⟨?_, fun n J hn => ?_⟩ (fun _ => .inl) (fun _ => .inl) K.apart (fun a ha => ⟨a, ha, .refl a⟩) fun _ => .inl
  · rw [cm, List.nodup_append]
    exact ⟨K.sessions.1, List.nodup_singleton _, fun a ha b hb e => new (List.mem_singleton.1 hb ▸ e ▸ ha)⟩
  rw [cm] at hn
  rcases lt_or_ge n l.cm.length with x | x
  · rw [List.getElem?_append_left x] at hn; exact K.sessions.2 n J hn
  rw [List.getElem?_append_right x] at hn
  obtain rfl : I = J := by
    obtain ⟨y, e⟩ := List.getElem?_eq_some_iff.1 hn
    simpa using e
  refine ⟨ok, fun S key ρ ht => ?_⟩
  have held (j) (hj : j ∈ S \ z.fallen) : ∃ v, (j, key, v) ∈ z.s.stored :=
    mem_of_share (ρ := ρ) (mem_sdiff.1 hj).1 (ht ▸ holds j (by rw [ht]; exact hj))
  refine ⟨?_, held⟩
  let _ := Bad.of z.fallen
  obtain ⟨j, hj⟩ := honest_nonempty (hG.ok hF) ok
  rw [corrupt_of, ht] at hj
  obtain ⟨v, hv⟩ := held j hj
  rcases K.stored _ hv with ⟨_, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩ <;> exact (List.getElem?_eq_some_iff.1 e).1.trans_le x
end MoulinMajority.Adaptive.Apart
