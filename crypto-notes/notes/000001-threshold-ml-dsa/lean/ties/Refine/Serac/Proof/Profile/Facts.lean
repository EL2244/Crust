import Refine.Serac.Statement.Profile
import Refine.NunatakCores.Proof.Profile
import Mathlib.Combinatorics.Colex
/-! # Facts on rows and blocks -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open Refine.NunatakCores (block chain lines Serves deg Wide Cores wideChain)
open Refine.NunatakCores.Proof (mem_listed listed_length)
open Refine.SeedEngine.Batch (listed)
variable {p : Profile} {S : ℕ}

theorem nonce_val : profile.NONCE.val = 1280 := by simp [profile.NONCE]
theorem core_val : profile.CORE.val = 1536 := by simp [profile.CORE]

/-! ## Rows -/
/-- T, N, f, κ, b', r, r₂ and k of each row. -/
def allRows : List (List ℕ) := [[2, 3, 1, 1, 18, 10, 9, 480], [3, 3, 1, 1, 18, 10, 9, 480], [3, 5, 2, 1, 18, 10, 9, 480],
  [5, 5, 2, 1, 18, 10, 10, 480], [5, 9, 4, 1, 18, 10, 10, 384], [3, 4, 1, 2, 18, 10, 9, 480], [5, 7, 2, 3, 18, 10, 10, 480],
  [7, 10, 3, 4, 18, 10, 10, 480], [9, 13, 4, 5, 18, 10, 10, 480], [17, 25, 8, 9, 19, 11, 10, 480]]
def numbers (p : Profile) : List ℕ := [T p, N p, f p, slots p, p.cores.block_digits.val, p.cores.cell_bits.val, kept p, p.scale.val]
theorem table_mem {t n g : ℕ} {l : List ℕ} (h : (table t n g).map (·.1) = some l) : t :: n :: g :: l ∈ allRows := by
  unfold table at h
  split at h <;> simp at h <;> subst h <;> decide
theorem _root_.Refine.Serac.Row.mem (h : Row p) : numbers p ∈ allRows := table_mem h.row
theorem _root_.Refine.Serac.Row.wide (h : Row p) : Wide p.cores := ⟨h.coarse.1, h.coarse.2, h.stages,
  (by decide : ∀ l ∈ allRows, [l[1]!, l[2]!, l[3]!, l[4]!, l[6]! - 4, l[5]!] ∈ [[3, 1, 1, 18, 5, 10], [5, 2, 1, 18, 5, 10],
    [5, 2, 1, 18, 6, 10], [9, 4, 1, 18, 6, 10], [4, 1, 2, 18, 5, 10], [7, 2, 3, 18, 6, 10], [10, 3, 4, 18, 6, 10], [13, 4, 5, 18, 6, 10],
    [25, 8, 9, 19, 6, 11]]) _ h.mem⟩
theorem _root_.Refine.Serac.Row.cores (h : Row p) : Cores p.cores := .inr h.wide
/-- The numbers of all rows. -/
theorem _root_.Refine.Serac.Row.sizes (h : Row p) : 1 ≤ f p ∧ f p ≤ 8 ∧ f p + 1 ≤ T p ∧ T p ≤ 17 ∧ T p ≤ N p ∧ 2 * f p + 1 ≤ N p ∧ N p ≤ 25 ∧
    1 ≤ slots p ∧ slots p ≤ f p + 1 ∧ 9 ≤ kept p ∧ kept p ≤ 10 ∧ kept p ≤ p.cores.cell_bits.val ∧ p.cores.cell_bits.val ≤ 11 ∧
    (p.scale.val = 384 ∨ p.scale.val = 480) :=
  (by decide : ∀ l ∈ allRows, 1 ≤ l[2]! ∧ l[2]! ≤ 8 ∧ l[2]! + 1 ≤ l[0]! ∧ l[0]! ≤ 17 ∧ l[0]! ≤ l[1]! ∧ 2 * l[2]! + 1 ≤ l[1]! ∧ l[1]! ≤ 25 ∧
    1 ≤ l[3]! ∧ l[3]! ≤ l[2]! + 1 ∧ 9 ≤ l[6]! ∧ l[6]! ≤ 10 ∧ l[6]! ≤ l[5]! ∧ l[5]! ≤ 11 ∧ (l[7]! = 384 ∨ l[7]! = 480)) _ h.mem
/-- The same on the fields. -/
theorem _root_.Refine.Serac.Row.fields (h : Row p) : 1 ≤ p.cores.f.val ∧ p.cores.f.val ≤ 8 ∧ p.cores.f.val + 1 ≤ p.t.val ∧ p.t.val ≤ 17 ∧
    p.t.val ≤ p.cores.n.val ∧ 2 * p.cores.f.val + 1 ≤ p.cores.n.val ∧ p.cores.n.val ≤ 25 ∧ 1 ≤ p.cores.slots.val ∧
    p.cores.slots.val ≤ p.cores.f.val + 1 ∧ 5 ≤ p.cores.middle.val ∧ p.cores.middle.val ≤ 6 ∧ p.cores.middle.val + 4 ≤ p.cores.cell_bits.val ∧
    p.cores.cell_bits.val ≤ 11 ∧ 1 ≤ p.cores.stages.val ∧ p.cores.stages.val ≤ 3 := by
  have := h.sizes; have := h.stages
  simp only [T, N, f, slots, kept, stages] at *
  omega
theorem _root_.Refine.Serac.Row.first_iff (h : Row p) : p.kind = .First ↔ T p = f p + 1 := by
  rw [h.kind]; split <;> simp [*]
theorem kind_cases (k : Kind) : k = .First ∨ k = .Second := by cases k <;> simp
theorem _root_.Refine.Serac.Row.first (h : Row p) (k : p.kind = .First) : T p = f p + 1 ∧ N p = 2 * f p + 1 ∧ slots p = 1 ∧ T p ≤ 5 :=
  (by decide : ∀ l ∈ allRows, l[0]! = l[2]! + 1 → l[0]! = l[2]! + 1 ∧ l[1]! = 2 * l[2]! + 1 ∧ l[3]! = 1 ∧ l[0]! ≤ 5) _ h.mem (h.first_iff.1 k)
theorem _root_.Refine.Serac.Row.second (h : Row p) (k : p.kind = .Second) : T p = 2 * f p + 1 :=
  (by decide : ∀ l ∈ allRows, l[0]! ≠ l[2]! + 1 → l[0]! = 2 * l[2]! + 1) _ h.mem fun e => by simp [h.first_iff.2 e] at k
theorem _root_.Refine.Serac.Row.t_mem (h : Row p) : T p ∈ [2, 3, 5, 7, 9, 17] :=
  (by decide : ∀ l ∈ allRows, l[0]! ∈ [2, 3, 5, 7, 9, 17]) _ h.mem
theorem _root_.Refine.Serac.Row.stages_mem (h : Row p) : stages p ∈ [1, 2, 3] := by
  have := h.stages
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega
/-- The flag of the sealed form leaves a row a row. -/
theorem row_form (p : Profile) (b : Bool) : Row { p with sealed := b } ↔ Row p :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩
/-- T, N, f, the stages and the form fix a row. -/
theorem row_ext {p p' : Profile} (h : Row p) (h' : Row p') (e0 : T p = T p') (e1 : N p = N p') (e2 : f p = f p') (e3 : stages p = stages p')
    (e4 : p.sealed = p'.sealed) : p = p' := by
  have r := h.row
  rw [e0, e1, e2, h'.row] at r
  simp only [Option.some.injEq, List.cons.injEq, and_true, kept] at r
  obtain ⟨a, b, c, d, e⟩ := r
  have k : p.kind = p'.kind := by rw [h.kind, h'.kind, e0, e2]
  obtain ⟨c0, c1, c2, c3⟩ := h.coarse
  obtain ⟨d0, d1, d2, d3⟩ := h'.coarse
  have c4 := h.plain.trans h'.plain.symm
  obtain ⟨_, _, _, ⟨⟩, _⟩ := p
  obtain ⟨_, _, _, ⟨⟩, _⟩ := p'
  simp only [Profile.mk.injEq, nunatak_cores.profile.Profile.mk.injEq]
  exact ⟨k, UScalar.eq_of_val_eq e0, UScalar.eq_of_val_eq e.symm, ⟨c0.trans d0.symm, UScalar.eq_of_val_eq e1, UScalar.eq_of_val_eq e2,
    UScalar.eq_of_val_eq e3, UScalar.eq_of_val_eq (c1.trans d1.symm), UScalar.eq_of_val_eq b.symm, UScalar.eq_of_val_eq (Nat.add_right_cancel d.symm),
    UScalar.eq_of_val_eq c.symm, Aeneas.Std.Array.ext _ _ (NunatakCores.Proof.nats_inj (c2.trans d2.symm)), UScalar.eq_of_val_eq a.symm,
    UScalar.eq_of_val_eq (c3.trans d3.symm), c4⟩, e4⟩
theorem profileBytes_length (p : Profile) : (profileBytes p).length = 5 := by simp [profileBytes]
theorem profileBytes_inj {p p' : Profile} (h : Row p) (h' : Row p') (e : profileBytes p = profileBytes p') : p = p' := by
  have one : ∀ x, le 1 x = [⟨x % 256, Nat.mod_lt _ (by norm_num)⟩] := fun x => by simp [le]; rfl
  simp only [profileBytes, one, List.cons_append, List.nil_append, List.cons.injEq, Fin.mk.injEq, and_true] at e
  have := h.sizes; have := h'.sizes; have := h.stages; have := h'.stages
  refine row_ext h h' (by omega) (by omega) (by omega) (by omega) ?_
  have := e.2.2.2.2
  revert this
  cases p.sealed <;> cases p'.sealed <;> simp
theorem chain_table (h : Row p) : (table (T p) (N p) (f p)).map (·.2) = some (lines p.cores, dealers p) := by
  rw [dealers, lines, h.wide.chain_eq]
  exact (by decide : ∀ l ∈ allRows, (table l[0]! l[1]! l[2]!).map (·.2) =
    some ((wideChain l[2]!).lines.length, (wideChain l[2]!).D - if (wideChain l[2]!).lines.length = 1 then 1 else 0)) _ h.mem
theorem summands_pos (h : Row p) : 2 ≤ (chain p.cores).D := by
  rw [h.wide.chain_eq]
  exact (by decide : ∀ l ∈ allRows, 2 ≤ (wideChain l[2]!).D) _ h.mem

/-! ## Blocks -/
/-- The first places and the sizes of t blocks on n places. -/
def cuts (t n : ℕ) : List (ℕ × ℕ) := (List.range t).map fun b => (b * n / t, (b + 1) * n / t - b * n / t)
def span (x : Part) : ℕ × ℕ := (x.1, x.2.1)
theorem blocks_span (p : Profile) (S : ℕ) : (blocks p S).map span = cuts (if p.kind = .First then 1 else T p) (block p.cores) := by
  unfold blocks cuts
  dsimp only
  split <;> simp [span]
theorem cuts_all : ∀ t ∈ [1, 2, 3, 5, 7, 9, 17], ∀ s ∈ [1, 2, 3], let c := cuts t (1536 / s)
    (∀ x ∈ c, x.1 + x.2 ≤ 1536 / s ∧ 30 ≤ x.2) ∧ (c.map (·.2)).sum = 1536 / s ∧ (∀ b < t, (c.getD b (0, 0)).1 = ((c.take b).map (·.2)).sum) ∧
    c.flatMap (fun x => List.range' x.1 x.2) = List.range (1536 / s) := by decide +kernel
theorem cuts_row (h : Row p) : let c := (blocks p S).map span
    (∀ x ∈ c, x.1 + x.2 ≤ block p.cores ∧ 30 ≤ x.2) ∧ (c.map (·.2)).sum = block p.cores ∧
    (∀ b < c.length, (c.getD b (0, 0)).1 = ((c.take b).map (·.2)).sum) ∧ c.flatMap (fun x => List.range' x.1 x.2) = List.range (block p.cores) := by
  have := cuts_all (if p.kind = .First then 1 else T p) (by split; exacts [by simp, List.mem_cons_of_mem _ h.t_mem]) _ h.stages_mem
  rw [blocks_span]
  simpa only [cuts, List.length_map, List.length_range, block] using this
theorem blocks_count (p : Profile) (S : ℕ) : (blocks p S).length = if p.kind = .First then 1 else T p := by
  have := congrArg List.length (blocks_span p S)
  simpa [cuts] using this
theorem blocks_length (h : Row p) : (blocks p S).length ≤ 17 := by
  have := h.sizes
  rw [blocks_count]; split <;> omega
theorem blocks_pos (h : Row p) : 1 ≤ (blocks p S).length := by
  have := h.sizes
  rw [blocks_count]; split <;> omega
/-- Each block lies inside its stage, and the blocks follow one another. -/
theorem blocks_within (h : Row p) : ∀ x ∈ blocks p S, x.1 + x.2.1 ≤ block p.cores :=
  fun _ hx => ((cuts_row h).1 _ (List.mem_map_of_mem hx)).1
theorem blocks_size (h : Row p) : ∀ x ∈ blocks p S, 30 ≤ x.2.1 := fun _ hx => ((cuts_row h).1 _ (List.mem_map_of_mem hx)).2
theorem blocks_sum (h : Row p) : ((blocks p S).map (·.2.1)).sum = block p.cores := by
  simpa only [List.map_map, Function.comp_def, span] using (cuts_row (S := S) h).2.1
theorem blocks_first (h : Row p) (b : ℕ) (hb : b < (blocks p S).length) : (blocks p S)[b].1 = (((blocks p S).take b).map (·.2.1)).sum := by
  have := (cuts_row (S := S) h).2.2.1 b (by simpa)
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, ← List.map_take, List.map_map] at this
  exact this
theorem blocks_tile (h : Row p) : ((blocks p S).flatMap fun x => List.range' x.1 x.2.1) = List.range (block p.cores) := by
  simpa only [List.flatMap_map, span] using (cuts_row (S := S) h).2.2.2

/-! ## Openers -/
theorem testBit_sum (s : Finset ℕ) (j : ℕ) : (∑ i ∈ s, 2 ^ i).testBit j ↔ j ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
theorem listed_nodup (S : ℕ) : (listed S).Nodup := List.nodup_range.filter _
theorem listed_get {a : ℕ} (ha : a < (listed S).length) : (listed S)[a]! ∈ members S := by
  rw [getElem!_pos (listed S) a ha]; exact mem_listed.1 (List.getElem_mem _)
theorem listed_inj {a b : ℕ} (ha : a < (listed S).length) (hb : b < (listed S).length) (e : (listed S)[a]! = (listed S)[b]!) : a = b := by
  rw [getElem!_pos (listed S) a ha, getElem!_pos (listed S) b hb] at e
  exact (listed_nodup S).getElem_inj_iff.1 e
theorem listed_index {j : ℕ} (hj : j ∈ members S) : ∃ a < (listed S).length, (listed S)[a]! = j := by
  obtain ⟨a, ha, e⟩ := List.getElem_of_mem (mem_listed.2 hj)
  exact ⟨a, ha, by rw [getElem!_pos (listed S) a ha, e]⟩
theorem _root_.Refine.Serac.Chosen.length (hS : Chosen p S) : (listed S).length = T p := (listed_length S).trans hS.1
theorem _root_.Refine.Serac.Chosen.lt (hS : Chosen p S) {j : ℕ} (hj : j ∈ members S) : j < N p := by
  simpa using members_subset hS.2 hj
theorem testBit_openers (t b j : ℕ) : (openers S t b).testBit j ↔ ∃ i < t / 2 + 1, (listed S)[(b + i) % t]! = j := by
  simp [openers, testBit_sum, -Order.lt_add_one_iff]
/-- Signer number a opens block b. -/
def Opens (t b a : ℕ) : Prop := ∃ i < t / 2 + 1, (b + i) % t = a
instance (t b a : ℕ) : Decidable (Opens t b a) := by unfold Opens; infer_instance
theorem opens_iff {t a : ℕ} (ht : (listed S).length = t) (ha : a < t) (b : ℕ) : (openers S t b).testBit (listed S)[a]! ↔ Opens t b a := by
  have m (i : ℕ) : (b + i) % t < (listed S).length := ht ▸ Nat.mod_lt _ (by omega)
  rw [testBit_openers]
  exact exists_congr fun i => and_congr_right fun _ => ⟨listed_inj (m i) (ht ▸ ha), fun e => by rw [e]⟩
theorem members_openers {t : ℕ} (ht : (listed S).length = t) (h0 : 0 < t) (b : ℕ) :
    members (openers S t b) = (Finset.range (t / 2 + 1)).image fun i => (listed S)[(b + i) % t]! := by
  ext j
  rw [mem_members, testBit_openers]
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨(·.2), fun ⟨i, hi, e⟩ => ⟨e ▸ (mem_members.1 (listed_get ((Nat.mod_lt _ h0).trans_eq ht.symm))).1, i, hi, e⟩⟩
theorem openers_lt {t n : ℕ} (ht : (listed S).length = t) (h0 : 0 < t) (hS : S < 2 ^ n) (b : ℕ) : openers S t b < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun j hj => Bool.eq_false_iff.2 fun h => by
    obtain ⟨i, -, e⟩ := (testBit_openers ..).1 h
    have := members_subset hS (listed_get (S := S) ((Nat.mod_lt (b + i) h0).trans_eq ht.symm))
    rw [e, Finset.mem_range] at this
    omega
theorem opens_all : ∀ t ∈ [2, 3, 5, 7, 9, 17], (∀ b < t, ∀ i < t / 2 + 1, ∀ i' < t / 2 + 1, (b + i) % t = (b + i') % t → i = i') ∧
    (∀ a < t, ∀ a' < t, ∃ b < t, Opens t b a ∧ Opens t b a') ∧ ∀ s ∈ [1, 2, 3], ∀ a < t,
      768 ≤ s * ((((List.range t).filter fun b => Opens t b a).map fun b => (b + 1) * (1536 / s) / t - b * (1536 / s) / t).sum) := by
  decide +kernel

theorem inBounds_holds : InBounds := fun p S h hS => by
  have z := h.sizes
  have len := hS.length
  obtain ⟨inj, both, many⟩ := opens_all _ h.t_mem
  refine ⟨by omega, by omega, by omega, ?_, ?_, blocks_tile h, ?_⟩ <;> unfold blocks <;> dsimp only <;> split
  · simp only [List.mem_singleton, forall_eq]
    exact ⟨subset_rfl, hS.2, by have := hS.1; omega⟩
  · have two := h.second ((kind_cases _).resolve_left ‹_›)
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp]
    rintro _ b hb rfl
    dsimp only
    rw [members_openers len (by omega)]
    refine ⟨fun j hj => ?_, openers_lt len (by omega) hS.2 b, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      exact listed_get ((Nat.mod_lt _ (by omega)).trans_eq len.symm)
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      · omega
      · exact fun i hi i' hi' e => inj b hb i (by simpa using hi) i' (by simpa using hi')
          (listed_inj ((Nat.mod_lt _ (by omega)).trans_eq len.symm) ((Nat.mod_lt _ (by omega)).trans_eq len.symm) e)
  · intro j hj
    have := h.cores.block_eq.1
    simp only [opened, List.filter_cons, (mem_members.1 hj).2, if_true, List.filter_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, stages]
    omega
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := listed_index hj
    rw [len] at ha
    refine (many _ h.stages_mem a ha).trans_eq ?_
    simp only [opened, List.filter_map, List.map_map, Function.comp_def, block]
    congr 3
    exact List.filter_congr fun b _ => by rw [Bool.eq_iff_iff, decide_eq_true_iff, opens_iff len ha]
  · exact fun j hj l hl => ⟨_, List.mem_singleton_self _, (mem_members.1 hj).2, (mem_members.1 hl).2⟩
  · intro j hj l hl
    obtain ⟨a, ha, rfl⟩ := listed_index hj
    obtain ⟨a', ha', rfl⟩ := listed_index hl
    rw [len] at ha ha'
    obtain ⟨b, hb, o, o'⟩ := both a ha a' ha'
    exact ⟨_, List.mem_map_of_mem (List.mem_range.2 hb), (opens_iff len ha b).2 o, (opens_iff len ha' b).2 o'⟩

end Refine.Serac.Proof
