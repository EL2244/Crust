import Refine.SeedEngine.Proof.CheckPrimes
import Refine.SeedEngine.Proof.Check.ResiduesWhole
/-! # The laws hold over P -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold

theorem ringsSix : Rings checkSix := ⟨nofun, fun _ => ⟨nofun, nofun⟩, nofun, fun _ => rfl, ⟨nofun, nofun⟩, nofun, nofun⟩
theorem lanesSix : Lanes checkSix := fun _ _ _ d v h => by
  obtain ⟨e, -, l⟩ := IsVec.psOf h
  have full : v.There → (v.ps.map inSix).length = _ := fun t => by rw [List.length_map, ← e, List.length_map, l t]
  refine ⟨?_, full⟩
  by_cases t : v.There
  · exact (full t).le
  · rw [not_not.1 t]; exact Nat.zero_le _
/-- The words of a vector modulo P are its lanes. -/
theorem seen_P {l : List store.Data} {w m planes count : ℕ} {v : Vec} (hw : w < l.length) (h : IsVec m planes .P count l[w]! v) :
    Words.wordAt Six l w = (fun i => (checkSix.lanes v).getD i 0) ∧ (v.There → Words.HasP l w count) := by
  have e : Words.words l w = wideOf l[w]! := by
    rw [Words.words, getElem!_pos l w hw, List.getElem?_eq_getElem hw]; cases l[w] <;> rfl
  obtain ⟨a, b, c⟩ := h.psOf
  refine ⟨funext fun i => ?_, fun t => ⟨⟨hw, e ▸ c t⟩, e ▸ b⟩⟩
  show _ = (v.ps.map inSix).getD i 0
  rw [Words.wordAt, e, ← a, List.map_map, Residue.nats_get]
  by_cases k : i < (wideOf l[w]!).length
  · rw [List.getD_eq_getElem _ _ (by simpa using k), List.getElem_map, getElem!_pos _ i k]; exact (inSix_resP _).symm
  · rw [getD_past (by simpa using k), getElem!_neg _ i k]; exact Nat.cast_zero
variable {P : Plan} {s : store.Store} {x : Mem}
theorem wire_P (hs : Stands P s x) {w c : ℕ} (h : IsWire P w .P c) : Words.wordAt Six s.points.val w =
    (fun i => (checkSix.lanes (x.points w)).getD i 0) ∧ ((x.points w).There → Words.HasP s.points.val w c) :=
  seen_P (hs.points.1 ▸ h.1) (h.2.1 ▸ h.2.2 ▸ hs.point h.1)
theorem shown_P (hs : Stands P s x) {u c : ℕ} (h : IsShown P u .P c) : Words.wordAt Six s.publics.val u =
    (fun i => (checkSix.lanes (x.publics u)).getD i 0) ∧ ((x.publics u).There → Words.HasP s.publics.val u c) :=
  seen_P (hs.publics.1 ▸ h.1) (h.2.1 ▸ h.2.2.1 ▸ hs.publics.at h.1 h.2.2.2)
theorem groupsSix (hP : Check.All.Base P) (hs : Stands P s x) {g} (h : Ready checkSix (fun a => RedP a.val) P x g) : Words.GroupsP s g ∧
    Words.leftP s g = leftLanes checkSix elSix g x.points ∧ Words.rightP s g = rightLanes checkSix g x.points := by
  have wire : ∀ w k, HasGroup checkSix P w k → IsWire P w .P (node P w).count.val := fun w k a => ⟨a.1, a.2.1, rfl⟩
  have grp : ∀ w k, HasGroup checkSix P w k → (x.points w).There → Words.GroupP s w k := fun w k a t =>
    ⟨_, hP.nodes _ a.1, (wire_P hs (wire w k a)).2 t, a.2.2⟩
  refine ⟨⟨h.grouped.weights, h.grouped.size, fun e m => ⟨grp _ _ (h.grouped.entries e m).1 (h.there e m).1,
    grp _ _ (h.grouped.entries e m).2.1 (h.there e m).2, (h.grouped.entries e m).2.2⟩⟩, List.flatMap_congr fun e m => ?_,
    List.flatMap_congr fun e m => ?_⟩
  · rw [(wire_P hs (wire _ _ (h.grouped.entries e m).1)).1]; rfl
  · rw [(wire_P hs (wire _ _ (h.grouped.entries e m).2.1)).1]; rfl
theorem grown_are {r : List prime.Six} {y} (h : Words.Grown [] r y) : Are (fun a : prime.Six => RedP a.val) elSix r y := by
  obtain ⟨v, rfl, h⟩ := h; exact h

theorem wholeSix (W : Words64) : WholeLaws checkSix (fun a => RedP a.val) elSix prime.Six.Insts.Seed_engineCheckWhole :=
  have h := Words.Primes.wholeSix_holds W
  { clone := fun _ => rfl
    clone' := fun _ => rfl
    zero := ⟨_, defaultSix_eq, isSix_zero⟩
    plus := fun a b ha hb => (h.1 a b ha hb).1
    minus := fun a b ha hb => (h.1 a b ha hb).2.1
    times := fun a b ha hb => (h.1 a b ha hb).2.2.1
    draw := h.2.2.1
    draws := fun _ _ _ _ _ _ => Words.Primes.draws_split
    none := fun _ _ => rfl
    nodes := ⟨nodes_Six, Nat.cast_one⟩
    node := h.2.1
    is_node := fun a ha => (h.1 a a ha ha).2.2.2.1
    basis := fun n a hn ha => spec_mono ((h.1 a a ha ha).2.2.2.2 n hn) fun _ => grown_are
    dot := fun a b ha hb => (h.2.2.2.2 a b ha hb).1
    of := fun _ _ _ d v e t => spec_mono (Words.Primes.of_spec d) fun r hr => by
      obtain ⟨a, b, c⟩ := IsVec.sixOf e
      rw [hr]; exact ⟨⟨b, a⟩, c t⟩
    wrap := fun _ _ v e _ => (spec_ok _).2 ⟨rfl, rfl, e, rfl⟩
    mix := fun v w size count hv hw h1 _ hc hl => spec_mono ((h.2.2.2.2 v w hv hw).2 size count h1 hc hl) fun _ => grown_are }

theorem lawsSix (W : Words64) : BigLaws checkSix (fun a => RedP a.val) elSix prime.Six.Insts.Seed_engineCheckBig where
  whole := wholeSix W
  pairs := rfl
  pack := ⟨⟨_, (Words.Primes.bigSix_holds W).1, rfl⟩, by decide, by decide, nofun⟩
  grouping := nofun
  rings := ringsSix
  lanes := lanesSix
  star P s x _ hs L w u v h hw hl lu lv := by
    have b := (((Words.Primes.bigSix_holds W).2 P s).1 L w h.count hw hl).2 u v lu lv
    cases c : L.form.star with
    | none => rw [b.1 c]; exact (spec_ok _).2 (by simp only [starLefts, starRights, c]; exact ⟨grows_nil _, grows_nil _⟩)
    | some a =>
      obtain ⟨p, w2, ⟨⟨_, z⟩, -⟩ | ⟨-, few, hp, w1⟩⟩ := h.form.1.1 a c
      · cases z
      have t1 := h.star a.1.val (by simp [starWires, c])
      have t2 := h.star a.2.val (by simp [starWires, c])
      have len := (lanesSix _ _ _ _ _ (w2.2.1 ▸ w2.2.2 ▸ hs.point w2.1)).2 t2
      refine spec_mono (b.2 a c p hp few ((wire_P hs w1).2 t1) ((wire_P hs w2).2 t2)).1 ?_
      rintro ⟨u', v'⟩ ⟨g1, g2⟩
      rw [(wire_P hs w1).1] at g1
      rw [(wire_P hs w2).1, ← len] at g2
      simp only [starLefts, starRights, c, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, len, rowWeight, entry,
        if_pos h.ring]
      refine ⟨g1, ?_⟩
      rwa [show (List.range _).map _ = checkSix.lanes (x.points a.2.val) from
        ext_getD (by simp) fun k hk => by rw [getD_range_map, if_pos (by simpa using hk)]] at g2
  rows P s x _ hs L w products h hw hl := by
    refine spec_mono ((((Words.Primes.bigSix_holds W).2 P s).1 L w h.count hw hl).1 products
      (fun a m => (wire_P hs (h.form.1.2.2 a m)).2 (h.form.2 a m)) (fun a m => (wire_P hs (h.wire a m).1).2 (h.wire a m).2)
      fun a m => (shown_P hs (h.shown a m).1).2 (h.shown a m).2) fun r hr => ⟨hr.1, hr.2.trans (sum_congr rfl fun i _ => ?_)⟩
    have at' : ∀ a ∈ formWires L.form, Words.wordAt Six s.points.val a i = entry checkSix L (x.points a) i := fun a m => by
      rw [(wire_P hs (h.form.1.2.2 a m)).1, entry, if_pos h.ring]
    rw [rowWeight, if_pos h.ring]
    refine congrArg _ (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_)
    · cases c : L.form.linear with
      | none => rfl
      | some a => exact at' _ (List.mem_append_right _ (by simp [c]))
    · cases c : L.wire with
      | none => rfl
      | some a => simp only [Option.elim, (wire_P hs (h.wire a c).1).1, entry, if_pos h.ring]
    · cases c : L.public with
      | none => rfl
      | some a => simp only [Option.elim, (shown_P hs (h.shown a c).1).1, entry, if_pos h.ring]
    · refine if_congr .rfl (congrArg _ (List.map_congr_left fun p m => ?_)) rfl
      rw [at' _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, m, by simp⟩)), at' _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, m, by simp⟩))]
  starless _ _ w u v e := by
    show prime.Six.Insts.Seed_engineCheckBig.star _ _ w u v = _
    unfold prime.Six.Insts.Seed_engineCheckBig.star; rw [e]
  joined _ _ _ _ _ _ _ _ _ _ h _ k := by rcases k.ring with e | e <;> cases h.ring.symm.trans e
  cross P s x hP hs g h := by
    obtain ⟨a, e1, e2⟩ := groupsSix hP hs h
    refine spec_mono (((Words.Primes.bigSix_holds W).2 P s).2 g a).1 fun r hr => ?_
    have := grown_are hr
    refine ⟨by simpa using this.length, this.1, fun m hm n hn => ?_⟩
    rw [this.2, getD_range_map, if_pos (by omega), show (m * 8 + n) / 8 = m by omega, show (m * 8 + n) % 8 = n by omega, e1, e2]
    rfl
  fold P s x hP hs g h first next u v h8 hf _ hn hu hv := by
    obtain e | ⟨e, -⟩ := hn
    · obtain ⟨a, e1, e2⟩ := groupsSix hP hs h
      have l : next.val.length = 1 := by simpa using congrArg List.length e
      refine spec_mono ((((Words.Primes.bigSix_holds W).2 P s).2 g a).2.2 first next u v h8 hf (by simp [hu]) (by simp [hv])) ?_
      rintro ⟨u', v'⟩ ⟨g1, g2⟩
      rw [hu, e1] at g1
      rw [hv, e2] at g2
      simp only [e, l, upto_one, blend_one (blend_length ..)]
      exact ⟨grown_are g1, grown_are g2⟩
    · cases e
  second _ _ _ _ _ _ _ e := nomatch e

end Refine.SeedEngine.Batch.Check.Proof
