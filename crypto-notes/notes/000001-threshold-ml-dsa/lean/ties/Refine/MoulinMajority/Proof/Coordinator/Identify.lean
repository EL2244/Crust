import Refine.MoulinMajority.Proof.Coordinator.Columns
import Refine.MoulinMajority.Proof.Coordinator.IdentifyReplay
open Common MoulinMajority MoulinMajority.ByteBlame
/-! # Identification from disclosures -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {t : MoulinMajority.Task G} {i : Party G} {parts : List Bytes}
  {s : coordinator.Preparing prepare.Either} {AtF AtR : Batcher → Here G → Course G → Prop}

theorem taken_none {l : Link G} {w : Words G} : ¬ (ByteBlame.sortMessages l w fun j d => d.length = 64 * (many l j + (l.task.partners j).length)).Nonempty ↔
    ∀ j ∈ l.task.partyList, (w j).isSome ∧ Sized' l w j := by
  simp only [Finding.Nonempty, ByteBlame.sortMessages, not_or, ne_eq, not_not, List.filter_eq_nil_iff, List.filterMap_eq_nil_iff, decide_eq_true_eq, Option.map_eq_none_iff,
    Option.isSome_none, Bool.false_eq_true, not_false_eq_true, and_true]
  refine ⟨fun ⟨a, b, c⟩ j hj => ?_, fun u => ⟨fun j hj ⟨d, hd, _, x⟩ => x ?_, fun j hj => ?_, fun j hj e => by simpa [e] using (u j hj).1⟩⟩
  · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (c j hj)
    refine ⟨by simp [hd], by_contra fun x => a j hj ⟨d, hd, by simpa [hd] using b j hj, by simpa [Sized', hd] using x⟩⟩
  · simpa [Sized', Option.mem_def.1 hd] using (u j hj).2
  · cases hd : w j with
    | none => rfl
    | some d =>
      have := (u j hj).2
      simp only [Sized', hd, Option.getD_some] at this
      exact List.find?_eq_none.2 fun a _ e => by rw [of_decide_eq_true e, Byte.le_length] at this; omega
theorem unequal_eq {l : Link G} {w : Words G} : ((l.task.partyList.product l.task.partyList).filterMap fun (i, j) =>
    if i < j ∧ j ∈ l.task.partners i ∧ keyOf l w i j ≠ keyOf l w j i then some ({i, j} : Finset (Party G)) else none) =
      (l.task.partyList.flatMap fun a => unequalTo l w a l.task.partyList).map fun y => {y.1, y.2} := by
  rw [List.product, List.filterMap_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  rw [unequalTo, List.filterMap_map, List.map_map, ← List.filterMap_eq_map, List.filterMap_filter]
  exact List.filterMap_congr fun b _ => by simp
theorem unbound_iff {l : Link G} {h : ByteBlame.RoundLog G} {w : Words G} {j : Party G} : (val X (h.fails l j ((seedsOf l w j).zipIdx.map .swap)) false ∨
    ((l.task.partners j).map fun a => (X.gOf "key" (keyOf l w j a :: l.sid :: ({ l with party := j }.ends a).map (le 2 ∘ l.task.number))).read 0 192) ≠
      h.octets 1 j) ↔ ¬ Bound X l h w j := by
  rw [(gives_fails l h j _).val, ← not_iff_not, not_not, not_or, not_not, List.any_map, List.any_eq_true]
  exact ⟨fun a => ⟨fun y hy => by_contra fun e => a.1 ⟨y, hy, decide_eq_true e⟩, a.2⟩,
    fun a => ⟨fun ⟨y, hy, e⟩ => of_decide_eq_true e (a.seeds y hy), a.keys⟩⟩
def passed (X : Tables) (l : Link G) (h : ByteBlame.RoundLog G) (w : Words G) (i : Party G) : ℕ :=
  (List.zipWith (fun s y => ¬ Same l.task i (s.body (heldBy X l h w i)) (y.2.1 i)) (dueFrom l h i) h).tail.findIdx id
theorem tells_pairs {g : group.Group} (hg : GroupIs g t) {f : select.Findings} {names : List (Party G)} {D : List (Party G × Party G)}
    (h1 : nats f.cheaters.val = names.map G.point) (h1' : names ⊆ t.partyList) (h2 : numsOf f.disputes.val = pointsOf G D)
    (h2' : ∀ y ∈ D, y.1 ∈ t.partyList ∧ y.2 ∈ t.partyList ∧ y.1 < y.2) (h3 : f.silent.val = []) (h4 : f.misfit = none) :
    Tells t f { blamed := names, disputes := D.map fun y => {y.1, y.2} } := by
  intro at' R
  have home : ∀ j ∈ t.partyList, j ∈ G.members t.committee := fun _ a => hg.sound.task.1 (mem_olds.1 a)
  refine ⟨_, hg.old, parties_of R h1 fun j a => home j (h1' a), ⟨?_, fun p hp => ?_⟩, by simp [h3, Plan.partiesOf, Plan.Indexed], by rw [h4]; trivial⟩
  · rw [Plan.pairsOf, show (f.disputes.val.map fun p => ({at' p.1.val, at' p.2.val} : Finset (Party G))) =
      (numsOf f.disputes.val).map fun p => {at' p.1, at' p.2} by simp [numsOf], h2, pointsOf, List.map_map]
    exact List.map_congr_left fun y hy => by
      simp only [Function.comp, (committee_at R (home _ (h2' y hy).1)).2, (committee_at R (home _ (h2' y hy).2.1)).2]
  · obtain ⟨y, hy, e⟩ := List.mem_map.1 (h2 ▸ List.mem_map_of_mem (f := fun y : U8 × U8 => (y.1.val, y.2.val)) hp : (p.1.val, p.2.val) ∈ pointsOf G D)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨a, b, c⟩ := h2' y hy
    refine ⟨e1 ▸ (committee_at R (home _ a)).1, e2 ▸ (committee_at R (home _ b)).1, fun q => c.ne ?_⟩
    rw [← (committee_at R (home _ a)).2, ← (committee_at R (home _ b)).2, e1, e2, q]
/-- After an early failure the findings are those of the game, up to a collision. A round whose audited seeds failed their
commitments ends in such a state too, and there the call only returns. -/
theorem identify_spec (hi : t.partyList.head? = some i) (F : Follows X .replay key t parts AtR) (S : Starts' X key t parts AtF AtR)
    {l h} (hs : Discloses X key z t i parts s l h) {ms w} (hw : Hears t ms w) :
    identify.Preparing.identify (X := X.ext) (either X) s ms ⦃ f =>
      (∀ y ∈ h[3]?, h.length = 4 → falseSeeds X y.1 (h.take 3) y.2.1 = []) → Tells t f (identified X l h w) ∨ Clash X l h w ⦄ := by
  obtain ⟨ch, three, most, rfl, last⟩ := hs.failed.chron
  have ht := hs.task; have hg := ht.group; have so := batch_parties (batch_of ht)
  have str (n) (a : n = 1 ∨ n = 2) : (z n).length = 64 := by
    have : n - 1 < s.strings.val.length := by rcases a with rfl | rfl <;> simp
    rw [hs.strings, List.getElem?_eq_getElem this]; simp
  have c : Told X key z l.task i parts h := ⟨hg.sound, batch_of ht, ch, most, str 1 (.inl rfl), str 2 (.inr rfl)⟩
  have N : Names' l.task l h := ⟨rfl, three, last⟩
  have lk : Road.lockAt l.task ≤ 17 := by unfold Road.lockAt; split <;> omega
  unfold identify.Preparing.identify identify.Preparing.failed_early
  refine spec_bind (complaints_spec hg (set_is ht) hw) fun f ⟨_, f1, f2, f3, f4, f5⟩ => spec_bind hg.size_spec fun n en => ?_
  rw [so] at en
  step with sort_spec ht hw en f f1 f2 as ⟨sh, g, g1, g2, g3, g4, g5⟩
  refine spec_bind hg.size_spec fun n' en' => ?_
  rw [so] at en'
  have ls : sh.len.val = (l.task.partyList.filter fun j => (w j).isSome ∧ Sized' l w j).length := by simpa [owned] using congrArg List.length g1
  split
  · refine (spec_ok _).2 fun _ => .inl ?_
    rw [identified, if_pos (not_not.1 fun a => ?_)]
    · exact tells_lists hg (set_is ht) g2 (List.filter_subset_self _) g3 List.filter_sublist (g4 ▸ f5) (g5.trans f3)
    · rw [List.filter_eq_self.2 fun j hj => decide_eq_true (taken_none.1 a j hj)] at ls; scalar_tac
  have le : l.task.partyList.length ≤ (l.task.partyList.filter fun j => (w j).isSome ∧ Sized' l w j).length := by scalar_tac
  have all : ∀ j ∈ l.task.partyList, (w j).isSome ∧ Sized' l w j := fun j hj =>
    of_decide_eq_true (List.filter_eq_self.1 (List.filter_sublist.eq_of_length_le le) j hj)
  have none' := taken_none.2 all
  rw [List.filter_eq_self.2 fun j hj => decide_eq_true (all j hj)] at g1
  have sz := fun j hj => (all j hj).2
  simp only [Finding.Nonempty, not_or, ne_eq, not_not] at none'
  have e1 : g.cheaters.val = [] := by simpa [none'.1, nats] using g2
  have e2 : g.silent.val = [] := by simpa [none'.2.2.1, nats] using g3
  have e3 : g.disputes.val = [] := by
    have := none'.2.1
    simp only [ByteBlame.sortMessages, List.filterMap_eq_nil_iff, Option.map_eq_none_iff] at this
    rw [List.filterMap_eq_nil_iff.2 fun j hj => ?_] at f5
    · rw [g4]; simpa [pairNums] using f5
    · have := this j hj; revert this; cases w j <;> simp [disputeOf]
  obtain ⟨-, -, n1, -⟩ := c.columns (by omega)
  have lc : s.commitments.val.length = l.task.partyList.length := by simpa [owned, n1] using congrArg List.length hs.commitments
  have ld : s.digests.val.length = h.length := by simpa using congrArg List.length hs.digests
  have lr : s.replies.val.length = h.length - 1 := by simpa using hs.replied.length_eq
  refine spec_bind hg.size_spec fun n2 en2 => ?_
  rw [so] at en2
  rw [if_neg (by scalar_tac)]
  step as ⟨r, er⟩
  rw [if_pos (by scalar_tac)]
  refine spec_bind hg.size_spec fun n3 en3 => spec_bind (test_spec ht c hs.toLogged (by omega) g1 sz hs.session (so ▸ en3) g e1 (by simp [e3]))
    fun u ⟨u1, u2, u3, u4⟩ => ?_
  rw [e3, show numsOf [] = [] from rfl, List.nil_append] at u2
  have model : identified X l h w = if (l.task.partyList.filter fun j => ¬ Bound X l h w j) ≠ [] ∨ (l.task.partyList.flatMap fun a => unequalTo l w a l.task.partyList) ≠ [] then
      { blamed := l.task.partyList.filter fun j => ¬ Bound X l h w j, disputes := (l.task.partyList.flatMap fun a => unequalTo l w a l.task.partyList).map fun y => {y.1, y.2} }
      else { blamed := l.task.partyList.filter fun i => passed X l h w i + 1 < h.length ∧ ∀ j ∈ l.task.partyList, passed X l h w i ≤ passed X l h w j } := by
    rw [identified, if_neg (taken_none.2 all), unequal_eq]
    simp only [unbound_iff, ne_eq, List.map_eq_nil_iff, mem_olds, passed]
  have found (a : u.cheaters.val ≠ [] ∨ u.disputes.val ≠ []) : Tells l.task u (identified X l h w) := by
    rw [model, if_pos (a.imp (fun a e => a (by rw [e] at u1; simpa [nats] using u1)) fun a e => a (by rw [e] at u2; simpa [pointsOf, numsOf] using u2))]
    refine tells_pairs hg u1 (List.filter_subset_self _) u2 (fun y hy => ?_) (u3 ▸ e2) (u4.trans (g5.trans f3))
    obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact ⟨ha, (List.mem_filter.1 hb).1, (of_decide_eq_true (List.mem_filter.1 hb).2).1⟩
  step as ⟨b1, eb1⟩
  split
  swap
  · exact (spec_ok _).2 fun _ => .inl (found (.inl (by simp_all)))
  step as ⟨b2, eb2⟩
  split
  swap
  · exact (spec_ok _).2 fun _ => .inl (found (.inr (by simp_all)))
  have z1 : u.cheaters.val = [] := by simp_all
  have z2 : u.disputes.val = [] := by simp_all
  step with starts_spec c hs.toLogged ht S (by omega) g1 sz as ⟨on, xs, rfl, hx⟩
  refine spec_bind (replay_spec F c N hs.toLogged hs.replied ht xs hx) fun v hv => (spec_ok _).2 fun sd => or_iff_not_imp_right.2 fun no => ?_
  have nb : (l.task.partyList.filter fun j => ¬ Bound X l h w j) = [] := by simpa [z1, nats] using u1
  obtain ⟨m, m1, m2, m3⟩ := hv ⟨fun j hj => by simpa using List.filter_eq_nil_iff.1 nb j hj, sd, no⟩
  rw [model, if_neg (by rw [nb]; simpa [z2, numsOf, pointsOf] using u2)]
  have := first_named (N := h.length - 1) (d := passed X l h w) (fun a _ m hm => c.differs (w := w) N a m (by omega)) m1 m2
  rw [show h.length - 1 + 1 = h.length by omega] at this
  refine tells_names hg (m3.trans (congrArg _ ?_)) (List.filter_subset_self _) z2 (u3 ▸ e2) (u4.trans (g5.trans f3))
  convert this.symm
/-- In each other state the call stops before the tests of seeds and keys. -/
theorem identify_idle (ht : BatchTaskIs s.task t parts) (h : s.digests.val.length ≠ s.replies.val.length + 1) (hr : s.replies.val.length < 64) (ms) :
    identify.Preparing.identify (X := X.ext) (either X) s ms ⦃ _ => True ⦄ := by
  obtain ⟨j, -⟩ := ht.group.sound.task.2.1
  obtain ⟨l, rfl⟩ : ∃ l : Link G, l.task = t := ⟨(Here.begin j t parts).l, rfl⟩
  have hg := ht.group; have so := batch_parties (batch_of ht)
  have hw : Hears l.task ms fun j => (ms.val[(l.task.partyList ++ l.task.receiverList).idxOf j]?).join.map (bytes ·.val) := fun _ _ => rfl
  unfold identify.Preparing.identify identify.Preparing.failed_early
  refine spec_bind (complaints_spec hg (set_is ht) hw) fun f ⟨_, f1, f2, _⟩ => spec_bind hg.size_spec fun n en => ?_
  step with sort_spec (X := X) ht hw (so ▸ en) f f1 f2 as ⟨sh, g⟩
  refine spec_bind hg.size_spec fun n' _ => ?_
  split
  · exact (spec_ok _).2 trivial
  refine spec_bind hg.size_spec fun n' _ => ?_
  split
  · exact (spec_ok _).2 trivial
  step as ⟨r, er⟩
  rw [if_neg (by scalar_tac)]
  exact (spec_ok _).2 trivial
end Refine.Moulin.Coordinator
