import Refine.SeedEngine.Proof.Bundle.Model
import Refine.SeedEngine.Proof.Draw.Pointed
import Refine.SeedEngine.Statement.Serving
/-! # Points and covers of the model on a family -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Finset Classical Draw
open seed_engine.program hiding Ring Unit

theorem pointedOn_holds : PointedOn := by
  intro F k rid G seed hk size hs R _ π x hx a piece j hj
  obtain ⟨v, en, -⟩ := hk.serves
  have n31 := v.2.2.1
  have ok := hk.kin F rfl
  have low : ∀ U ∈ nats F.sets.val, U < 2 ^ k.terms.n.val := fun U hU => en ▸ (ok.rising.2 U hU).1
  have mem {U : ℕ} : U ∈ nats k.sets.val ↔ U ∈ nats F.sets.val ∧ j ∉ among k.terms.n.val U := by
    rw [hk.sets, List.mem_filter, ← hj]; simp [among, Kin.setsOn]
  have card {U : ℕ} (hU : U ∈ nats F.sets.val) : (among k.terms.n.val U).card = k.terms.f.val := by
    rw [← size U hU, Rings.members_eq (by omega) (low U hU), Finset.card_map]
  have nodup : (nats k.sets.val).Nodup := hk.sets ▸ (ok.rising.1.imp fun h => h.ne).filter _
  let g (U : ℕ) : R := if InFamily G.family U then phi x a U j * piece (kappa (seed U) G.stream (bytes k.name.val) U rid) else 0
  calc overSets k rid G (fun U κ => phi x a U j * piece κ) = ∑ U ∈ (nats k.sets.val).toFinset, g U := by
        rw [List.sum_toFinset _ nodup, sum_map_range, nats_length, overSets, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi : i < (nats k.sets.val).length := by simpa using hi
        rw [hs, getElem!_pos (List.map seed _) _ (by simpa using hi), List.getElem_map, ← getElem!_pos (nats k.sets.val) i hi]
    _ = _ := by
        refine Finset.sum_bij_ne_zero (fun U hU _ => ⟨among _ U, card (mem.1 (List.mem_toFinset.1 hU)).1⟩) ?_ ?_ ?_ ?_
        · exact fun U hU _ => by simpa using (mem.1 (List.mem_toFinset.1 hU)).2
        · exact fun U hU _ V hV _ e => among_inj (low _ (mem.1 (List.mem_toFinset.1 hU)).1) (low _ (mem.1 (List.mem_toFinset.1 hV)).1)
            (congrArg Subtype.val e)
        · intro V hV ne
          have inF : ∑ l ∈ V.1, 2 ^ l.val ∈ nats F.sets.val := by
            by_contra c
            exact ne (by simp [c])
          have m : ∑ l ∈ V.1, 2 ^ l.val ∈ (nats k.sets.val).toFinset := List.mem_toFinset.2 (mem.2 ⟨inF, by rw [among_sum]; simpa using hV⟩)
          refine ⟨_, m, fun z => ne ?_, Subtype.ext (among_sum _)⟩
          have e := ((joined_holds _ (by omega)).2.2 R π x hx a _ (sum_lt V.1) j).1
          rw [among_sum] at e
          simp only [g] at z
          simp only [inF, true_and]
          split at z
          · rw [if_pos ‹_›, mul_comm, ← e]; exact z
          · rw [if_neg ‹_›, zero_mul]
        · intro U hU _
          have hF := (mem.1 (List.mem_toFinset.1 hU)).1
          have hU := low U hF
          simp only [g, sum_among hU, hF, true_and, ← ((joined_holds _ (by omega)).2.2 R π x hx a U hU j).1]
          split <;> simp [mul_comm]
theorem coversJoinedOn_holds : CoversJoinedOn := by
  intro on k hk R _ π S x a v w j hx ha hj hw
  have valid : Valid k.terms := by have := hk.serves; cases on; exacts [this, this.1]
  have word := fun B => ((slotsJoined_holds k.terms valid).2.2.2 R π S x a hx ha).2 B j
  obtain ⟨small, nd⟩ : (∀ B ∈ Kin.crewsOn k.terms on, B < 2 ^ k.terms.n.val) ∧ (Kin.crewsOn k.terms on).Nodup := by
    have c (t : keys.Terms) : (∀ B ∈ covers t, B < 2 ^ t.n.val) ∧ (covers t).Nodup :=
      ⟨fun B hB => List.mem_range.1 (List.mem_of_mem_filter hB), List.nodup_range.filter _⟩
    cases on with
    | none => exact c _
    | some F =>
      simp only [Kin.crewsOn]
      split
      exacts [c { k.terms with f := F.f }, by simp]
  have ec := hk.crews
  generalize Kin.crewsOn k.terms on = C at small nd ec ⊢
  generalize hL : C.filter (·.testBit k.me.val) = L at ec
  have len : k.crews.val.length = L.length := by rw [← ec, nats_length]
  have nodup : L.Nodup := hL ▸ nd.filter _
  rw [ec, len] at hw ⊢
  have mem : ∀ b < L.length, L[b]! ∈ C ∧ (L[b]!).testBit k.me.val := fun b hb => by
    rw [getElem!_pos L b hb]
    have := List.getElem_mem hb
    generalize L[b] = B at this ⊢
    exact List.mem_filter.1 (hL ▸ this)
  rw [Slots.cover]
  refine sum_bij (fun b _ => among _ L[b]!) (fun b hb => ?_) (fun b hb c hc e => ?_) (fun B hB => ?_) fun b hb => ?_
  · obtain ⟨u, u'⟩ := mem b (mem_range.1 hb)
    simp only [mem_filter, List.mem_toFinset]
    exact ⟨List.mem_map_of_mem u, by simpa [among, hj] using u'⟩
  · have := among_inj (small _ (mem b (mem_range.1 hb)).1) (small _ (mem c (mem_range.1 hc)).1) e
    rw [getElem!_pos L b (mem_range.1 hb), getElem!_pos L c (mem_range.1 hc)] at this
    exact nodup.getElem_inj_iff.1 this
  · simp only [mem_filter, List.mem_toFinset] at hB
    obtain ⟨u, u'⟩ := hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 u
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem (l := L) (hL ▸ List.mem_filter.2 ⟨hA, by simpa [among, hj] using u'⟩)
    exact ⟨b, mem_range.2 hb, by rw [getElem!_pos L b hb]⟩
  · rw [hw b (mem_range.1 hb), ← word, hj]

end Refine.SeedEngine.Batch.Proof
