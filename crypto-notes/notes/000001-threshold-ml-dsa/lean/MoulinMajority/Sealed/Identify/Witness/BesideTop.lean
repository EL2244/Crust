import MoulinMajority.Sealed.Identify.Witness.ReplayStatement
import MoulinMajority.Sealed.Identify.Witness.Met
import MoulinMajority.Sealed.Identify.Witness.Run
import MoulinMajority.Sealed.Identify.Proof.CountOpened
/-! # A key of four parties, the first set, and the step to the game -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Witness Shared.Games Moulin.Proof
open MoulinMajority.Sealed.Seen (Tables ora stores pubOf share_stores)
open MoulinMajority.Sessions (types mine drive isStart startsBatch share)

abbrev liar : Party four := ⟨0, by decide⟩
abbrev left : Party four := ⟨1, by decide⟩
abbrev right : Party four := ⟨2, by decide⟩
/-- The first set. -/
def chosen : List (Party four) := [liar, left, right]
theorem four_corrupt : four.corrupt = {liar} := rfl
theorem pick_chosen (z : Search four) : ({} : Selector four).pick 0 z = ({ allowed := List.finRange 4 }, some chosen) := by
  rw [Ablation.Judge.pickPlain four 0 {} z rfl rfl rfl rfl (by rw [four_all]; decide), four_all]
  simp only [List.toFinset_nil, sdiff_empty, Fin.sort_univ, Bool.false_eq_true, false_and, if_false, decide_false]
  rfl
theorem ask_plain {D : Form four Unit} {o a W h c} : Goes o (beside D a W) (askCorrupt {}) h ((), c) { a with said := W.say ({} : Seen four Unit) } h ((), c) :=
  (PMF.mem_support_pure_iff ..).2 rfl
section
attribute [local irreducible] Goes batch Selector.note
theorem life_one {D : Form four Unit} {o a W rd l key f h c c'} (home : key.committee = 0) (ek : a.key = key) (ea : a.attempts = 4)
    (go : Goes o (beside D a W) (batch rd l chosen liar key (4 : ℕ) 0) {} ((), c) (some f, false) h ((), c')) :
    Goes o (beside D a W) (do let a ← askCorrupt {}; pure (a.key, ← lifetime rd l a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 1 {})) {} ((), c)
      (key, Selector.note 0 { allowed := List.finRange 4 } chosen f, [(chosen, f)]) h ((), c') := by
  have life : Goes o (beside D a W) (lifetime rd l key 4 (0 + 1) {}) {} ((), c) (Selector.note 0 { allowed := List.finRange 4 } chosen f, [(chosen, f)]) h ((), c') := by
    simp only [lifetime]
    refine ask_plain.bind ?_
    rw [home, pick_chosen]
    refine Goes.bind go ((Goes.pure _).bind ?_)
    have : (if f.misfit.isSome then [liar, left, right] else (Selector.widen 0 { allowed := List.finRange 4 } [liar, left, right]).1) = chosen := ite_self _
    simp only [Option.map_some, Option.toList_some, this]
    exact .pure _
  refine ask_plain.bind ?_
  dsimp only
  rw [ek, ea, if_neg (by decide)]
  exact life.bind (.pure _)
end
/-- A set-up with a kept and reported key, and the step from a batch with a finding to a course of the game. -/
theorem beside_logs : ∃ (key : KeyInfo) (D : Form four Unit) (dec : Bytes → Inner four) (st : Party four → Store four) (pub : (types four Unit).Pub) (g : Oracles),
    key.committee = 0 ∧ D.wire.Undoes dec ∧ (∀ a, Premises D (fun _ _ _ m => some (dec m)) a) ∧ key ∈ pub.1 ∧
    (∀ i, (st i).2 = (fun _ => 0, 0)) ∧ (∀ j ∈ chosen.toFinset \ four.corrupt, Admits j (st j).1 (.batch chosen.toFinset key (4 : ℕ))) ∧
    ∀ (o : Tables four), ora o = g → ∀ (a : Answer four) (W : Words four), a.key = key → a.attempts = 4 → ∀ f h c,
      Goes o (beside D a W) (batch (fun _ _ _ m => some (dec m)) pub.1 chosen liar key (4 : ℕ) 0) {}
        ((), ⟨⟨pub, four.corrupt.toList.map .corrupt⟩, fun j => (st j, {}), ()⟩) (some f, false) h ((), c) →
      (((key, Selector.note 0 { allowed := List.finRange 4 } chosen f, [(chosen, f)], h.missed), h), c) ∈
        (fixed o ((model D).play four.corrupt (withLogs (beside D a W) (fun _ _ _ m => some (dec m)) 1))).support := by
  let t : Task four := .keygen 0
  have all : t.parties = univ := four_all
  have ok : t.Ok := ⟨subset_rfl, ⟨⟨0, by decide⟩, all ▸ mem_univ _⟩, by rw [all]; decide, trivial⟩
  have three : #(hon t) = 3 := by rw [hon, all]; decide
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := More.key_table four_ok t ok rfl δ
  obtain ⟨xs, n, key, w, s, hp, hk⟩ := MoulinMajority.Packed.Wit.keyN_at four_ok t rfl ok (card_pos.1 (by omega)) (by rw [three]; decide) (by decide) hδ hT
  obtain ⟨-, l, no, st, m⟩ := Sessions.driven_path four_ok hp.1 Lineage.inv_init.duty fun a m => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem mb
    have lt : k < ((hon t).sort (· ≤ ·)).length := by rw [length_sort, ← hk.count]; exact hk'
    have := hk.half.runs _ ((mem_sort _).1 (List.getElem_mem lt))
    rw [numberedC, zero_add, List.Nodup.idxOf_getElem (sort_nodup ..), List.getElem?_eq_getElem hk'] at this
    exact ⟨0, by rw [Option.some.inj this]; exact runAt_t ..⟩
  have home : key.committee = 0 := hk.home
  obtain ⟨⟨Wi, dec, hW⟩, -⟩ := decodes four four_ok (by decide)
  let D : Form four Unit := ⟨watching key l, fun _ _ => 3, Wi⟩
  obtain ⟨c, -, held, -⟩ := hk.line
  have mem {j} (hj : j ∉ four.corrupt) : j ∈ hon t := by rw [hon, all]; exact mem_sdiff.2 ⟨mem_univ _, hj⟩
  obtain ⟨j₀, h₀⟩ := hk.holds.1
  have calls (c : Move four → Bool) : Law.Calls c D.driver (3 * l.length) := Law.calls_map.2 (Law.calls_mono (telling_calls c 1 (Bool.toNat_le _) l ..)
    (by have := List.countP_le_length (p := c) (l := l); omega))
  have room : Sessions.Room D.driver (3 * l.length) (3 * l.length) 3 512 := ⟨Law.calls_map.2 (Law.calls_mono (telling_calls _ 0 le_rfl l ..) (by omega)), calls _, calls _,
    Law.calls_map.2 (Law.calls_mono (n := l.countP isStart + 2 * 0 * l.length) (by
      convert telling_calls isStart 0 le_rfl l [] false using 2; rename_i x; cases x <;> rfl) (by have := hk.count; dsimp only at st; omega)),
    by decide, by decide, by decide⟩
  have few (rd a W) := And.intro (counted_holds four _ D rd (beside D a W) 1 0 0 (fun _ _ => trivial) fun _ _ => trivial)
    (counted_opened_holds four _ D rd (beside D a W) 1 0 0 (fun _ _ => trivial) fun _ _ => trivial)
  refine ⟨key, D, dec, stores s key, pubOf s key, Chain.table, home, hW, fun a => ⟨four_ok, ⟨_, _, _, room⟩, reads_of_narrow four_ok (by decide) hW
      (plain_of_small fun ρ => (card_le_univ _).trans_lt (by show Fintype.card (Fin 4) < 2 * ((3 - 1) / 2) + 3; decide)), told_sound rfl, fun W =>
      ⟨⟨fun z => Law.calls_mono ((few _ a W).1.1 z) (by decide), fun z => Law.calls_mono ((few _ a W).1.2 z) (by decide)⟩,
        fun z => Law.calls_mono ((few _ a W).2.1 z) (by decide), fun z => Law.calls_mono ((few _ a W).2.2 z) (by decide)⟩⟩,
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨held _ (mem (j := left) (by decide)), by simp⟩, rfl⟩, fun _ => rfl,
    fun j hj => ⟨⟨by show _ ⊆ four.members key.committee; rw [home, four_all]; exact subset_univ _, ⟨j, (mem_sdiff.1 hj).1⟩, by show 3 ≤ #chosen.toFinset; decide,
      le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩, rfl, (mem_sdiff.1 hj).1, ?_⟩, fun o ho a W ek ea f h c' go => ?_⟩
  · rw [share_stores]
    simp only [State.share, Task.parties, (mem_sdiff.1 hj).1, if_true, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, held _ (mem (mem_sdiff.1 hj).2), by simp⟩
  have run := life_one home ek ea go
  rw [Model.play, fixed_then]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(pubOf s key, fun i => (stores s key i, {}), ()), ?_, ?_⟩
  · show _ ∈ (fixed o (_ >>= _)).support
    rw [fixed_then, Linking.Mch.fixed_via _ (ora o) o fun _ => rfl, ho]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, told_path m ⟨_, hk.holds.2.1 _ h₀⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · simp only [withLogs, Cheaters.opened, Hop.via_map, Common.serve_map]
    erw [serve_around]
    simp only [Functor.map_map, fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, run, rfl⟩
theorem beside_top : ∃ (key : KeyInfo) (D : Form four Unit) (dec : Bytes → Inner four) (st : Party four → Store four) (pub : (types four Unit).Pub) (g : Oracles),
    key.committee = 0 ∧ D.wire.Undoes dec ∧ (∀ a, Premises D (fun _ _ _ m => some (dec m)) a) ∧ key ∈ pub.1 ∧
    (∀ i, (st i).2 = (fun _ => 0, 0)) ∧ (∀ j ∈ chosen.toFinset \ four.corrupt, Admits j (st j).1 (.batch chosen.toFinset key (4 : ℕ))) ∧
    ∀ (o : Tables four), ora o = g → ∀ (a : Answer four) (W : Words four), a.key = key → a.attempts = 4 → ∀ f h c,
      Goes o (beside D a W) (batch (fun _ _ _ m => some (dec m)) pub.1 chosen liar key (4 : ℕ) 0) {}
        ((), ⟨⟨pub, four.corrupt.toList.map .corrupt⟩, fun j => (st j, {}), ()⟩) (some f, false) h ((), c) →
      (((key, Selector.note 0 { allowed := List.finRange 4 } chosen f, [(chosen, f)], h.missed), h.read), c) ∈
        (fixed o ((model D).play four.corrupt ((beside D a W).joined (fun _ _ _ m => some (dec m)) 1))).support := by
  obtain ⟨key, D, dec, st, pub, g, h₁, h₂, h₃, h₆, h₇, h₈, h₉⟩ := beside_logs
  refine ⟨key, D, dec, st, pub, g, h₁, h₂, h₃, h₆, h₇, h₈, fun o ho a W ek ea f h c go => ?_⟩
  have m := h₉ o ho a W ek ea f h c go
  rw [Model.play, fixed_then] at m ⊢
  obtain ⟨z, mz, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  refine (PMF.mem_support_bind_iff ..).2 ⟨z, mz, ?_⟩
  simp only [Cheaters.joined, Common.serve_map, fixed_map]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩
end MoulinMajority.Sealed.Identify
