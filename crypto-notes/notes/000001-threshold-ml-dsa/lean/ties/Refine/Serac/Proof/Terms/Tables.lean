import Refine.Serac.Proof.Terms.Stages
/-! # The streams give pads -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (block)
open Refine.Serac.Proof
open Common (Vec)

theorem blocks_nodup {p} (hp : Row p) (S : ℕ) : (blocks p S).Nodup := List.pairwise_iff_getElem.2 fun a b ha hb h e => by
  have := blocks_mono hp S hb h
  have := blocks_size hp _ (List.getElem_mem ha)
  rw [e] at *
  omega
theorem drawn_lengths (t : Tape) (os : List Part) (i : ℕ) {v e} (h : (os.mapM fun x => padQ t 1 (.replicate x.2.1 0)) i = some (v, e)) :
    v.map List.length = os.map (·.2.1) := by
  induction os generalizing i v with
  | nil => cases h; rfl
  | cons x os ih =>
    rw [List.mapM_cons] at h
    simp only [Bind.bind, StateT.bind, pure, StateT.pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨u, k⟩, h1, ⟨w, k'⟩, h2, rfl, rfl⟩ := h
    simp only [padQ, Option.map_eq_some_iff, Prod.mk.injEq] at h1
    obtain ⟨⟨π, _⟩, h0, rfl, -⟩ := h1
    have : ∀ n i π k, manyBelowQ t n i = some (π, k) → π.length = n := fun n => by
      induction n with
      | zero => intro i π k h; cases h; rfl
      | succ n ih =>
        intro i π k h
        simp only [manyBelowQ, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨a, -, ⟨b, c⟩, hb, rfl, -⟩ := h
        simp [ih _ _ _ hb]
    simp [ih _ h2, this _ _ _ _ h0]

theorem tables_holds : Tables := fun sh layer S d l hp => by
  have z : stages sh.group.profile * block sh.group.profile.cores = 1536 := hp.cores.block_eq.1
  have s0 : 0 < stages sh.group.profile := hp.stages.1
  have nd : (common sh S l).Nodup := ((blocks_nodup hp S).filter _).filter _
  have mem : ∀ x ∈ common sh S l, x ∈ blocks sh.group.profile S := fun x hx => (List.mem_filter.1 (List.mem_filter.1 hx).1).1
  generalize ep : sh.group.profile = p at hp z s0 mem
  have place : ∀ x ∈ common sh S l, ∀ s < stages p, ∀ k < x.2.1, s * block p.cores + x.1 + k < 6 * 256 ∧
      (s * block p.cores + x.1 + k) / block p.cores = s ∧ (s * block p.cores + x.1 + k) % block p.cores - x.1 = k := fun x hx s hs k hk => by
    have within := blocks_within hp x (mem x hx)
    have := Nat.mul_le_mul_right (block p.cores) (Nat.succ_le_of_lt hs)
    rw [Nat.succ_mul, z] at this
    refine ⟨by omega, ?_, ?_⟩
    · rw [add_assoc, mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    · rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]
  refine ⟨⟨fun e => let x := blockAt p S e.1.val
    (Nat.testBit (number (Mldsa.read ((padsOf sh layer S d).tape "serac/top" 0 l)
      (((common sh S l).take ((common sh S l).idxOf x)).map (topBytes p)).sum (topBytes p x)))
      ((e.2.val * stages p + e.1.val / block p.cores) * x.2.1 + (e.1.val % block p.cores - x.1))).toNat, fun b x hx => ?_⟩, fun s hs h => ?_⟩
  · obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    have idx := nd.idxOf_getElem b hb
    have m := List.getElem_mem hb
    generalize (common sh S l)[b] = x at idx m
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, topOn, Nat.testBit_ofBits, ep]
    split
    swap
    · simp [*]
    rename_i hi
    have size := blocks_size hp x (mem x m)
    have k := Nat.mod_lt i (show 0 < x.2.1 by omega)
    obtain ⟨lt, dv, md⟩ := place x m _ (Nat.mod_lt (i / x.2.1) s0) _ k
    have e4 : i / x.2.1 / stages p < 4 := by
      rw [Nat.div_lt_iff_lt_mul s0, Nat.div_lt_iff_lt_mul (by omega)]; exact hi
    rw [entry₂_of_lt _ lt e4, toNat_one, decide_eq_true hi, Bool.true_and]
    dsimp only
    rw [blockAt_eq hp (mem x m) _ k, idx, dv, md, Nat.div_add_mod', Nat.div_add_mod']
  · rw [StateT.run', Option.map_eq_map, Option.isSome_map, Option.isSome_iff_exists] at h
    obtain ⟨⟨v, e⟩, h⟩ := h
    have len := drawn_lengths _ _ _ h
    refine ⟨fun i => let x := blockAt p S i.val; (v[(common sh S l).idxOf x]!)[i.val % block p.cores - x.1]!, ?_⟩
    rw [StagePad, StateT.run', h]
    have lv : v.length = (common sh S l).length := by simpa using congrArg List.length len
    refine congrArg some (List.ext_getElem (by simpa using lv) fun b h1 h2 => ?_)
    have hb : b < (common sh S l).length := by simpa using h2
    have idx := nd.idxOf_getElem b hb
    have m := List.getElem_mem hb
    have lb : v[b].length = (common sh S l)[b].2.1 := by
      have := List.getElem_of_eq len (i := b) (by simpa using h1)
      rwa [List.getElem_map, List.getElem_map] at this
    rw [List.getElem_map]
    generalize (common sh S l)[b] = x at idx m lb
    refine List.ext_getElem (by simp [lowOn, lb]) fun k k1 k2 => ?_
    have hk : k < x.2.1 := lb ▸ k1
    obtain ⟨lt, -, md⟩ := place x m s hs k hk
    simp only [lowOn, List.getElem_map, List.getElem_range, ep, entry_of_lt _ lt, blockAt_eq hp (mem x m) s hk, idx, md]
    rw [getElem!_pos v b h1, getElem!_pos _ k k1]

end Refine.Serac.Terms.Proof
