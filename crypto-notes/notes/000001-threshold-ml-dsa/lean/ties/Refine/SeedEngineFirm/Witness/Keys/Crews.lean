import Refine.SeedEngineFirm.Statement.Met
import Refine.SeedEngineFirm.Proof.Crew.Sets
import Refine.SeedEngineFirm.Proof.Honest.Blame.Base
import Refine.SeedEngine.Witness.Keys
/-! # Keys of one set-up and their crews exist -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Keys
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof.Fit
open Refine.SeedEngineFirm.Honest Refine.SeedEngineFirm.Proof.Crew
open Common (Bytes)

theorem exists_array (N : Usize) {b : Bytes} (h : b.length = N.val) : ∃ a : Array U8 N, bytes a.val = b := ⟨.from (unbytes b) (by simpa using h), by simp⟩
theorem exists_keys {l : List Bytes} (h : ∀ b ∈ l, b.length = 32) (hl : l.length ≤ 2 ^ 31) : ∃ v, keyList v = l := by
  have := @usize_big
  choose f hf using fun b : {b // b ∈ l} => exists_array 32#usize (h b.1 b.2)
  exact ⟨.from (l.attach.map f) (by simp; omega), by simp [keyList, Function.comp_def, hf]⟩
theorem length_of {v : alloc.vec.Vec (Array U8 32#usize)} {l : List Bytes} (h : keyList v = l) : v.val.length = l.length := by simp [← h, keyList]
theorem either_of {k : keys.Keys} (f : Fit k) : Either k := ⟨by rw [← f.plain]; exact f, by simp [Marked, f.plain], by simp [f.plain]⟩
/-- Keys whose seed for the set U holds the number U. -/
theorem exists_holder {t : keys.Terms} (h : Valid t) {j : ℕ} (hj : j < t.n.val) : ∃ k, Fit k ∧ k.terms = t ∧ k.me.val = j ∧
    bytes k.«name».val = .replicate 64 0 ∧ keyList k.seeds = (nats k.sets.val).map (le 32) := by
  have := @usize_big
  have := (sizes h).1
  obtain ⟨k, f, rfl, e⟩ := SeedEngine.Witness.fits t h ⟨.ofNat _ j⟩ (by rwa [usize_mk_val _ (by omega)])
  have few := (keysServe_holds.1 k (either_of f)).sets.1
  obtain ⟨v, hv⟩ := exists_keys (l := (nats k.sets.val).map (le 32)) (by simp) (by simp; omega)
  obtain ⟨z, hz⟩ := exists_array 64#usize (b := .replicate 64 0) (by simp)
  exact ⟨{ k with «name» := z, seeds := v, origin := .Run, salt := z }, { f with seeds := by simpa using length_of hv, named := hz }, rfl,
    e ▸ usize_mk_val _ (by omega), hz, hv⟩
theorem crew_lt {t : keys.Terms} {P B : ℕ} (h : Staffed t P) (hB : B ∈ crewSets t P) : B < 2 ^ t.n.val := by
  rw [crewSets_eq h] at hB
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hB
  have lt := ranks_n t P ▸ covers_lt hC
  refine Blame.lt_of_bits fun i c => ?_
  obtain ⟨r, hr, rfl⟩ := (testBit_byRank lt i).1 c
  exact members_lt h.2.2.2.1 (listed_at (members_lt lt hr))
theorem exists_crew {k : keys.Keys} {P : ℕ} (h : Staffed k.terms P) (kid : Array U8 64#usize) :
    ∃ c, IsCrew k (bytes kid.val) P c ∧ Manned k.terms c := by
  have := @usize_big
  have n31 := (sizes h.1).1
  have p : 2 ^ k.terms.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) n31
  have lt (B) (m : B ∈ (crewSets k.terms P).filter (·.testBit k.me.val)) := crew_lt h (List.mem_filter.1 m).1
  have few := (few_items ((crewSets_sorted k.terms P).filter _).nodup lt).trans p
  obtain ⟨s, -, hs⟩ := spec_imp_exists (words_spec .U32 _ (by omega) fun B m => (lt B m).trans (show _ < 2 ^ 32 by omega))
  obtain ⟨a, ha⟩ := exists_keys (l := byPair k P (setKey k (bytes kid.val))) (fun b m => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 m
    split <;> simp [setKey, kBytes]) (by simp [byPair]; omega)
  obtain ⟨c, hc⟩ := exists_keys (l := (nats s.val).map (setKey k (bytes kid.val))) (by simp [setKey, kBytes]) (by rwa [List.length_map, hs])
  have e : (⟨.ofNat _ P⟩ : U32).val = P := Nat.mod_eq_of_lt (h.2.2.2.1.trans (show _ < 2 ^ 32 by omega))
  refine ⟨⟨⟨.ofNat _ P⟩, kid, k.«name», k.me, a, s, c⟩, ⟨⟨e, rfl, rfl, rfl⟩, ha, hs, hc⟩, by simpa [byPair] using length_of ha,
    ⟨by simpa using length_of hc, ?_⟩, e.symm ▸ h.2.2.2.1, hs ▸ lt⟩
  rw [← nats_length, hs, cap]
  omega
/-- Four holders, of which one may cheat, on two slots. -/
abbrev four : keys.Terms := SeedEngine.Witness.terms 4#usize 1#usize 2#usize
theorem four_staffed : Staffed four 15 := ⟨by simp [Valid, SeedEngine.Witness.terms], rfl, rfl, by decide, by decide⟩

theorem crewsMet : CrewsMet := by
  refine ⟨fun t P h => ?_, four, 15, four_staffed, ?_⟩
  · have pos := (sizes h.1).2.2.2.2
    choose k hk using fun j : Fin t.n.val => exists_holder h.1 j.isLt
    let k' (j : ℕ) := k ⟨j % t.n.val, Nat.mod_lt _ (by omega)⟩
    have hk' (j) (hj : j < t.n.val) := (congrArg (fun i => _ ∧ _ ∧ (k' j).me.val = i ∧ _) (Nat.mod_eq_of_lt hj)).mp
      (hk ⟨j % t.n.val, Nat.mod_lt _ (by omega)⟩)
    have ei (j) (hj : j < t.n.val) : Either (k' j) := either_of (hk' j hj).1
    have all : everyone t < 2 ^ t.n.val := Nat.sub_lt (by positivity) one_pos
    refine ⟨.replicate 64 0, le 32, k', ⟨all, fun j m => ?_⟩, ei, fun kid j m => ?_⟩
    · have lt := members_lt all m
      exact ⟨⟨keysServe_holds.1 _ (ei j lt), (hk' j lt).1.sets⟩, (hk' j lt).2⟩
    · have e := (hk' j (members_lt h.2.2.2.1 m)).2.1
      exact e ▸ exists_crew (e.symm ▸ h) kid
  · have := @usize_big
    have e : Proof.Crew.ranks four 15 = four := by
      rw [Proof.Crew.ranks, show #(members 15) = 4 by decide]
      congr 1 <;> exact UScalar.eq_of_val_eq (usize_mk_val _ (le_trans (by decide : _ ≤ 4) (by omega)))
    rw [crewSets_eq four_staffed, e, SeedEngine.Witness.covers_four]
    simp

end Refine.SeedEngineFirm.Met.Keys
