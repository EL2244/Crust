import Refine.SeedEngineFirm.Proof.Honest.Track.Zero
/-! # A level keeps the claims -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Track
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Slots (Claims head TestOk LineOk)
open Finset hiding fold
variable {R T : Type} [CommRing R] {C : Field R T} {pt slot : ℕ → R} {P : Plan} {t : Test}
open Slots (smalls wholes claim blocks)
variable {x : ℕ → Mem} {v : Mem} {σ : ℕ → Claims R} {τ : Claims R} {l s : ℕ}

theorem inSlot_past {a : Claims R} (h : a.length ≤ s) (now : ℕ → Vec) : inSlot a s now = ⟨[], [], [], [], 0⟩ := by simp [inSlot, h]
theorem inSlot_next {a : Claims R} (h : s < a.length) (y : Mem) (b : ℕ) (apart : Bool) (kept : List R) (z : R) (now : ℕ → Vec) :
    inSlot (Slots.next C a y b apart kept z) s now =
      (inSlot a s (if apart then now else y.points)).next C.toChecks b apart (if s = 0 then kept else []) z := by
  simp [inSlot, Slots.next, h]
theorem parts_congr {S d p p'} {e : Check.Parts R} (h : PartsOn pt slot S s d p e) (k : ∀ j ∈ members S, p j = p' j) : PartsOn pt slot S s d p' e :=
  ⟨on_congr h.1 fun j hj => by rw [k j hj], on_congr h.2.1 fun j hj => by rw [k j hj], on_congr h.2.2.1 fun j hj => by rw [k j hj],
    on_congr h.2.2.2.1 fun j hj => by rw [k j hj], h.2.2.2.2.congr (fun j hj => by rw [k j hj]) rfl⟩
theorem fold_some {y : Mem} {a a' : Claims R} {u i j} (e : Slots.fold C P t a y l u i = some (some a', j)) :
    ∃ kept z, a' = Slots.next C a y (blocks t l) (t.split && l == 0) kept z := by
  obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.1 e
  have e := (Prod.mk.inj e).1
  split at e
  · cases e
  · exact ⟨_, _, (Option.some.inj e).symm⟩
theorem Levelled.length (h : Levelled C P t v l τ) : τ.length = P.terms.slots.val := by
  induction h with
  | first u i τ j e => obtain ⟨a, -, e⟩ := Option.map_eq_some_iff.1 e; simp [← (Prod.mk.inj e).1]
  | next l τ u i τ' j _ e ih => obtain ⟨kept, z, rfl⟩ := fold_some e; simp [Slots.next, ih]
/-- What holds of the first claim of a slot and is kept by levels holds after them. -/
theorem Levelled.keeps {I : ℕ → Check.Parts R → Prop} (hs : s < P.terms.slots.val) (h0 : ∀ w, I 0 (claim C P t v w false s v.points))
    (h1 : ∀ l p kept z, I l p → I (l + 1) (p.next C.toChecks (blocks t l) (t.split && l == 0) (if s = 0 then kept else []) z))
    (h : Levelled C P t v l τ) : I l (inSlot τ s v.points) := by
  induction h with
  | first u i τ j e =>
    obtain ⟨a, -, e⟩ := Option.map_eq_some_iff.1 e
    rw [← (Prod.mk.inj e).1, inSlot_range, if_pos hs]; exact h0 _
  | next l τ u i τ' j k e ih =>
    obtain ⟨kept, z, rfl⟩ := fold_some e
    rw [inSlot_next (Levelled.length k ▸ hs), ite_self]; exact h1 _ _ _ _ ih
theorem Levelled.dvd (h : Levelled C P t v l τ) (hs : s < P.terms.slots.val) : C.pack ∣ (inSlot τ s v.points).xs.length :=
  Levelled.keeps (I := fun _ p => C.pack ∣ p.xs.length) hs (fun _ => pack_dvd ..) (fun l p kept z _ => by
    cases (t.split && l == 0) <;> simp [next_joined, next_apart, Check.Parts.near]) h
theorem degree_levels (h0 : t.blocks.val ≠ []) : degreeZ P t = P.terms.f.val := if_neg fun k => h0 k.1
theorem values_getD (D : Checks R) (p : Check.Parts R) {b m : ℕ} (h : m ∈ Ico 1 (2 * b - 1)) :
    (p.values D b).getD (m - 1) 0 = (p.laid D b).part D.nodes b (p.size D b) (D.nodes m) () := by
  have := mem_Ico.1 h
  rw [Check.Parts.values, List.range'_eq_map_range, List.map_map, getD_range_map, if_pos (by omega), Function.comp, show 1 + (m - 1) = m by omega]
/-- How the error of one slot moves. -/
theorem next_error (L : Sited C pt slot P) (p : Check.Parts R) {b : ℕ} (h1 : 1 ≤ b) (h8 : b ≤ 8) (hd : C.pack ∣ p.xs.length) (apart : Bool)
    (kept : List R) (z : R) : let δ (m : ℕ) := (p.values C.toChecks b).getD (m - 1) 0 - kept.getD (m - 1) 0
    (p.next C.toChecks b apart kept z).error C.toChecks = lag C.nodes (2 * b - 1) 0 z * (p.error C.toChecks - ∑ m ∈ Ico 1 b, δ m) +
      ∑ m ∈ Ico 1 (2 * b - 1), lag C.nodes (2 * b - 1) m z * δ m := by
  obtain ⟨e1, e2⟩ := layouts_holds R C.toChecks p b L.pack h1 hd
  rw [(e2 apart _ z).2, SeedEngine.Proof.levelError _ _ _ L.nodes b _ h1 h8, e1]
  simp only [univ_unique, sum_singleton]
  congr 1
  · exact congrArg _ (congrArg _ (sum_congr rfl fun m hm => by rw [values_getD _ _ (Ico_subset_Ico_right (by omega) hm)]))
  · exact sum_congr rfl fun m hm => by rw [values_getD _ _ hm]

theorem level_in (hP : FirmOk P) (L : Sited C pt slot P) (ht : TestOk C P t) : LevelIn C pt slot P t := fun l hl x v σ τ T G => by
  have h0 : t.blocks.val ≠ [] := List.length_pos_iff.1 (by omega)
  have b := ht.at hl
  have len := Levelled.length T.levelled
  have parts (now) (g : GroupsOn C pt slot P t l now v) (s) :
      PartsOn pt slot (preparers P) s P.terms.f.val (fun j => inSlot (σ j) s (now j)) (inSlot τ s v.points) := by
    have := T.shared now g s
    rwa [degree_levels h0] at this
  have sums (m) (hm : m < 2 * blocks t l - 2) : ((List.range (2 * blocks t l - 2)).map fun m =>
      (τ.map fun p => ((p v.points).values C.toChecks (blocks t l)).getD m 0).sum).getD m 0 =
      ∑ s ∈ range P.terms.slots.val, ((inSlot τ s v.points).values C.toChecks (blocks t l)).getD m 0 := by
    rw [getD_range_map, if_pos hm, sum_claims τ v.points fun p => (p.values C.toChecks (blocks t l)).getD m 0, len]
  refine ⟨fun m => ?_, fun u i e K => ?_⟩
  · by_cases hm : m < 2 * blocks t l - 2
    swap; · simp only [Slots.values, getD_range_map, if_neg hm, mul_zero, sum_const_zero]
    rw [sums m hm, ← sum_congr rfl fun s _ => interp L ht ((on_values (C := C.toChecks) (parts _ G s) (blocks t l)).2 m) hP.parties.2.2.1, sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [Slots.values, getD_range_map, if_pos hm, hP.senders.2.2.2.1, sum_slots (σ j) (x j).points fun s p =>
      (p.values C.toChecks (blocks t l)).getD m 0 * (C.weight P.terms P.parties.preparers.val j s *
        Ring.inverse (C.weight P.terms P.parties.preparers.val j 0)), T.slots j hj, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_left_comm, mul_left_comm (C.weight _ _ _ _), show P.parties.preparers.val = preparers P from rfl,
      Ring.mul_inverse_cancel _ (unit_first L ht hj), mul_one, mul_comm]
  have lv := fun τ' j => Levelled.next l τ u i τ' j T.levelled
  unfold Slots.fold at lv ⊢
  generalize C.draw u 1 i = o at lv ⊢
  cases o with
  | none => exact fun _ => rfl
  | some a =>
    simp only [Option.map_some]
    by_cases c : Meets C.nodes (a.1.getD 0 0)
    · simp only [if_pos c, implies_true]
    simp only [if_neg c]
    dsimp only at e K
    refine ⟨_, fun j => rfl, fun j hj => by simp [Slots.next, T.slots j hj], fun now G' s => ?_,
      lv _ a.2 (by simp only [Option.map_some, if_neg c]), ?_, T.stars⟩
    · rw [degree_levels h0]
      by_cases hs : s < P.terms.slots.val
      · have k := on_next (C := C.toChecks) (parts (fun j => if (t.split && l == 0) = true then now j else (x j).points) ?_ s) (blocks t l)
          (t.split && l == 0) (kept := fun j => if s = 0 then C.values (keptAt P (x j) (nats t.levels.val)[l]!) else [])
          (e := if s = 0 then C.values (keptAt P v (nats t.levels.val)[l]!) else []) (fun k => ?_) (a.1.getD 0 0)
        · simp only [inSlot_next (len ▸ hs : s < τ.length), ite_self]
          exact parts_congr k fun j hj => (inSlot_next (T.slots j hj ▸ hs) ..).symm
        · cases ha : (t.split && l == 0)
          · exact G
          · obtain ⟨sp, rfl⟩ : t.split = true ∧ l = 0 := by simpa using ha
            exact fun _ => G' ⟨h0, .inr ⟨rfl, sp⟩⟩
        · split
          · next s0 => rw [e, s0]; exact K.2 k
          · exact OnCurve.zero ..
      · rw [inSlot_past (a := Slots.next ..) (by simp [Slots.next, len]; omega)]
        exact parts_congr (p := fun _ => ⟨[], [], [], [], 0⟩) ⟨on_nil, on_nil, on_nil, on_nil, OnCurve.zero ..⟩ fun j hj =>
          (inSlot_past (by simp [Slots.next, T.slots j hj]; omega) _).symm
    · have z := T.zero
      rw [sum_claims τ v.points (·.error C.toChecks), len] at z
      have δ (m) (hm : m ∈ Ico 1 (2 * blocks t l - 1)) : ∑ s ∈ range P.terms.slots.val, (((inSlot τ s v.points).values C.toChecks (blocks t l)).getD (m - 1) 0 -
          (if s = 0 then C.values (keptAt P v (nats t.levels.val)[l]!) else []).getD (m - 1) 0) = 0 := by
        have := mem_Ico.1 hm
        rw [sum_sub_distrib, ← sums _ (by omega), ← e, sum_eq_single_of_mem 0 (mem_range.2 ht.plan.1.2.2.2.2.1) fun s _ k => by simp [k],
          if_pos rfl, sub_self]
      rw [sum_claims _ v.points (·.error C.toChecks), Slots.next, List.length_mapIdx, ← Slots.next, len, sum_congr rfl fun s hs => by
        rw [inSlot_next (len ▸ mem_range.1 hs), ite_self, next_error L _ (by omega) b.2 (Levelled.dvd T.levelled (mem_range.1 hs))],
        sum_add_distrib, ← mul_sum, sum_sub_distrib, z, sum_comm, sum_eq_zero fun m hm => δ m (Ico_subset_Ico_right (by omega) hm), sub_zero,
        mul_zero, zero_add, sum_comm]
      exact sum_eq_zero fun m hm => by rw [← mul_sum, δ m hm, mul_zero]

end Refine.SeedEngineFirm.Honest.Track
