import Refine.SeedEngine.Proof.Relay.Unseal
import Refine.SeedEngine.Statement.Unsealing
/-! # The coordinator opens what the parties seal -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)
variable {P : Plan}

theorem xor_twice {a s : Bytes} (h : a.length ≤ s.length) : xorBytes (xorBytes a s) s = a := by
  refine List.ext_getElem (by simp [xorBytes, h]) fun i h1 h2 => Fin.ext ?_
  have lt (x y : Fin 256) : x.val ^^^ y.val < 256 := Nat.xor_lt_two_pow (n := 8) x.2 y.2
  simp [xorBytes, Nat.mod_eq_of_lt (lt _ _)]
theorem underSeal_twice (U r j : ℕ) (g t b : Bytes) : underSeal U r j g t (underSeal U r j g t b) = b := by
  rw [underSeal, underSeal_length, underSeal, xor_twice (by simp [Refine.Mldsa.read])]
theorem sealTag_length (k : keys.Keys) (r : ℕ) (g : Bytes) (l a b : ℕ) : (sealTag k r g l a b).length = 32 := by simp [sealTag, Refine.Mldsa.read]
theorem blocks_length {f : ℕ → Bytes} (hf : ∀ x, (f x).length = 32) (L : List ℕ) : (L.flatMap f).length = 32 * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; omega
theorem block_at {f : ℕ → Bytes} (hf : ∀ x, (f x).length = 32) (a : Bytes) {L : List ℕ} {j : ℕ} (hj : j ∈ L) :
    piece (a ++ L.flatMap f) (a.length + 32 * L.idxOf j) 32 = f j := by
  induction L generalizing a with
  | nil => cases hj
  | cons x L ih =>
    by_cases e : x = j
    · subst e; simp [piece, hf]
    · have := ih (a ++ f x) ((List.mem_cons.1 hj).resolve_left (Ne.symm e))
      rw [List.length_append, hf, List.append_assoc] at this
      rw [List.idxOf_cons_ne _ e, List.flatMap_cons, ← this]; congr 1; omega
theorem flatMap_if (p : ℕ → Bool) (f : ℕ → Bytes) (l : List ℕ) : (l.filter p).flatMap f = l.flatMap fun a => if p a then f a else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [e, ih]
theorem tagSum_length {t : Bytes} : (tagSum t).length = 32 := by
  refine List.foldlRecOn (motive := fun s : Bytes => s.length = 32) _ _ (by simp) fun s hs i hi => ?_
  have := List.mem_range.1 hi
  simp only [xorBytes, List.length_zipWith, hs, List.length_take, List.length_drop]; omega
/-- Both ends of a pair form one tag. -/
theorem sealTag_ends {k : ℕ → keys.Keys} (h : Matched P k) {j l : ℕ} (hj : j ∈ allTargets P) (hl : l ∈ allTargets P) (ne : l ≠ j) (r : ℕ) (g : Bytes)
    (a b : ℕ) : sealTag (k j) r g l a b = sealTag (k l) r g j a b := by
  obtain ⟨e, x, y, z⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨(h j hj).1, (h j hj).2 l hl ne⟩
  simp only [sealTag, tape, padTape, pairTape, e, (h l hl).1, x, y, z, min_comm j l, max_comm j l]

theorem unseals_holds : Unseals := by
  intro P k x b r g h hg hk hx m
  have form {j : ℕ} (hj : j ∈ allTargets P) : (x j).seal (k j) (b j) =
      ((if (sealers P r).testBit j then underSeal (guards P) r j g (tagsIn (k j) r g (guards P)) (b j) else b j) ++
        if (guards P).testBit j then tagsOut (k j) r g (sealers P r) else [],
      if (listers P r).testBit j then { x j with sum := tagSum (tagsIn (k j) r g (guards P)) } else x j) := by
    obtain ⟨e1, e2, e3, e4, -⟩ := hx j hj
    simp only [Party.seal, e1, e2, e3, e4]
  have at' {i : ℕ} (hi : i ∈ ranks P) : m[i]! = ((x (holder P i)).seal (k (holder P i)) (b (holder P i))).1 := by
    have := in_ranks.1 hi
    rw [getElem!_pos m i (by simpa [m] using this), holder, getElem!_pos (allTargets P) i this]; simp [m]
  have front {j : ℕ} (hj : j ∈ allTargets P) :
      (if (sealers P r).testBit j then underSeal (guards P) r j g (tagsIn (k j) r g (guards P)) (b j) else b j).length = sentIn P r j := by
    rw [← (hx j hj).2.2.2.2]; split
    exacts [underSeal_length .., rfl]
  have tags {j : ℕ} (hj : j ∈ allTargets P) (s : (sealers P r).testBit j) : tagsToward P r m j = tagsIn (k j) r g (guards P) := by
    have e : besides (guards P) j = (allTargets P).filter fun l => (guards P).testBit l ∧ l ≠ j := by
      rw [besides_eq, (listed_nodup _).erase_eq_filter, allTargets, listed, listed, List.filter_filter, List.filter_filter]
      refine List.filter_congr fun l _ => ?_
      have := congrArg (·.testBit l) h.kind.2
      simp only [Nat.testBit_and] at this
      cases q : (guards P).testBit l <;> by_cases c : l = j <;> simp_all
    rw [tagsIn, (hk j hj).1, e, ← map_holder P, List.filter_map, List.flatMap_map, flatMap_if, tagsToward_eq]
    refine List.flatMap_congr fun i hi => ?_
    have hl := holder_mem hi
    have j32 := (mem_listed.1 hj).1
    simp only [tagFrom, Function.comp, decide_eq_true_eq, mem_besides, j32, s, and_true, @ne_comm _ j]
    split
    · rename_i c
      rw [at' hi, form hl, if_pos c.1, ← front hl, tagsOut, (hk _ hl).1,
        block_at (fun _ => sealTag_length ..) _ (mem_besides.2 ⟨c.2.symm, j32, s⟩), sealTag_ends hk hj hl c.2]
    · rfl
  have len : Tagged P r m := fun i hi => by
    have hl := holder_mem hi
    rw [at' hi, form hl, List.length_append, front hl, tagBytes, tagsOut, (hk _ hl).1]
    split
    · rw [blocks_length fun _ => sealTag_length ..]
    · rfl
  refine ⟨?_, fun v hv c => ?_⟩
  · by_cases z : guards P = 0
    · have n : P.seals = none := Option.not_isSome_iff_eq_none.1 fun c => hg c z
      rw [unsealed, if_pos z]
      exact List.map_congr_left fun j hj => by simp [form hj, z, sealers_none n]
    rw [← map_holder P, List.map_map, unsealed, if_neg z]
    refine List.map_congr_left fun i hi => ?_
    have hl := holder_mem hi
    have cut := List.take_left' (l₂ := if (guards P).testBit (holder P i) then tagsOut (k (holder P i)) r g (sealers P r) else []) (front hl)
    simp only [if_neg (not_not.2 (len i hi)), Function.comp]
    rw [at' hi, form hl, cut]
    split
    · rw [tags hl ‹_›, underSeal_twice]
    · rfl
  · have hl := holder_mem hv
    obtain ⟨e1, e2, -, e4, -⟩ := hx _ hl
    dsimp only
    rw [form hl, sumTo]
    by_cases d : (listers P r).testBit (holder P v)
    · have z : guards P ≠ 0 := hg (Option.isSome_iff_ne_none.2 fun n => by simp [listers_none n] at d)
      have s : (sealers P r).testBit (holder P v) := by rw [listers, Nat.testBit_and, Bool.and_eq_true] at d; exact d.1
      simp [Party.untagged, e1, e2, e4, d, z, tags hl s, sumBytes, tagSum_length]
    · simp [Party.untagged, e1, e2, e4, d, sumBytes]

end Refine.SeedEngine.Batch.Proof.Relay
