import Proof.Common.MemoryWords
import Witness.ArmDetermined
import Witness.ArmSites
import Witness.Keccak

/-!
# An aarch64 routine that does nothing, and one that does no harm

The first is refused by every statement of correctness. The second is close to the programs of
`Witness/ArmRefused.lean`, and passes the test which they fail.
-/

namespace FrodoAsm.Witness.ArmRefused

open FrodoAsm.Arm Spec.Arm Frodo Keccak Isa.Core Caller Start Faulty ArmCalls
open Isa (W stepM runM)
open ArmDetermined (nth_of_word byte part table_unique used)

attribute [local irreducible] extreme table bytes_of

variable {x : Site}

/-! ## No work -/

/-- A run changes only the bytes that its events store. -/
theorem mem_kept {fetch o n u s t es} (h : runM fetch o n u s = some (t, es)) (a : W)
    (ha : ∀ e ∈ es, e.isStore → e.size ≤ (a - e.addr).toNat) : t.mem a = s.mem a := by
  have one {μ : Micro} {sym nx u s t e} (h : μ.step sym nx u s = some (t, e))
      (ha : e.isStore → e.size ≤ (a - e.addr).toNat) : t.mem a = s.mem a := by
    obtain ⟨acc, _, _, _, _, _⟩ := μ
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    cases acc with
    | none => rfl
    | some x =>
      dsimp only at ha ⊢
      split
      · rfl
      next c => exact ite_eq_right (Nat.not_lt.2 (ha (by simpa using c)))
  induction n generalizing u s es with
  | zero => cases h; rfl
  | succ n ih =>
    unfold runM at h
    split at h
    · cases h
    next e =>
      split at h <;> cases h
      next r =>
        rw [ih r fun x hx => ha x (.tail _ hx)]
        unfold stepM step at e
        split at e
        · cases e
        split at e
        · cases e
        exact one e (ha _ (.head _))

abbrev ret : Bytes := words [0xd65f03c0]

/-- The memory at a call of `ret`. -/
abbrev Site.mem (x : Site) (v : Byte) : Memory := (start arm ret x.T x.U x.args 256 (base v)).mem

/-- After `ret`, memory is as before. -/
theorem idle {post} (h : runs arm ret x.T x.U x.args x.ws post) (f : fits x.T ∧ fits x.U) (v : Byte)
    (k : shows arm 2 (x.state ret v) fun _ es => es.all (!·.isStore)) :
    ∃ z, post (x.mem v) z (x.mem v) := by
  rw [state_eq f] at k
  simp only [shows, Bool.and_eq_true, List.all_eq_true] at k
  obtain ⟨y, hy, -, -, -, q⟩ := ending (h 256 (base v)) k.1.1
  obtain ⟨n, -, run⟩ := List.mem_filterMap.1 (List.mem_filter.1 hy).1
  have e : y.1.mem = x.mem v := funext fun a => mem_kept run a fun e he hs => by
    simpa [hs] using k.2 y hy e he
  exact ⟨_, e ▸ q⟩

/-- From page 6 on, memory at a call is that of `base`. -/
theorem high (f : fits x.T ∧ fits x.U) (v : Byte) {i o : Nat} (hi : i = 6 ∨ i = 7) (ho : o < 2 ^ 20) :
    x.mem v (page i + N o) = (base v).mem (page i + N o) := by
  have : ret.length = 4 := rfl
  have := f.1
  have := f.2
  refine start_data _ ?_
  have e : 6 * 2 ^ 20 ≤ (page i + N o).toNat ∧ (page i + N o).toNat < 8 * 2 ^ 20 := by
    rcases hi with rfl | rfl <;> simp only [page, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  generalize page i + N o = a at e
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply outside <;>
    simp only [page, stack, BitVec.toNat_ofNat] <;> omega

theorem bytes_high (f : fits x.T ∧ fits x.U) (v : Byte) {i k : Nat} (hi : i = 6 ∨ i = 7)
    (hk : k ≤ 2 ^ 20) :
    B (x.mem v) (page i) k = (List.range k).map fun o => (base v).mem (page i + N o) :=
  (load_list_range ..).trans (List.map_congr_left fun _ ho =>
    high f v hi (Nat.lt_of_lt_of_le (List.mem_range.1 ho) hk))

/-- Page 7 is the same at every call. -/
theorem page7 (f : fits x.T ∧ fits x.U) {k : Nat} (hk : k ≤ 2 ^ 20) :
    B (x.mem 1) (page 7) k = B (x.mem 0) (page 7) k := by
  rw [bytes_high f _ (.inr rfl) hk, bytes_high f _ (.inr rfl) hk]
  refine List.map_congr_left fun o ho => ?_
  have := List.mem_range.1 ho
  have : page 7 + N o ≠ page 6 := fun e => by
    have := congrArg BitVec.toNat e
    simp only [page, BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  simp only [base, ite_eq_right this]

/-- The first byte of the output is 0 at one call and 1 at the other. -/
theorem unset (f : fits x.T ∧ fits x.U) {len : Nat}
    (h : nth 0 (B (x.mem 0) (page 6) len) = nth 0 (B (x.mem 1) (page 6) len))
    (hl : 0 < len := by decide) : False :=
  absurd ((high f 0 (.inl rfl) (by decide)).symm.trans
    ((byte hl h).trans (high f 1 (.inl rfl) (by decide)))) (by decide)

local macro "run" : term => `(by decide +kernel)

/-- `ret` -/
theorem does_nothing : refused correct_forms [0xd65f03c0] := by
  have hc : fits ret := by decide
  have t {layout c K} := fits_table (layout := layout) (c := c) (S := extreme 640) (K := K) valid
  have z : (zeros (w := 8) 176).length = 176 := List.length_replicate
  have k := fits_keys z
  have stores : ∀ x ∈ sites, ∀ v ∈ [0, 1],
      shows arm 2 (x.state ret v) fun _ es => es.all (!·.isStore) := run
  have both {x post} (h : runs arm ret x.T x.U x.args x.ws post) (f : fits x.T ∧ fits x.U)
      (hx : x ∈ sites) : (∃ z, post (x.mem 0) z (x.mem 0)) ∧ ∃ z, post (x.mem 1) z (x.mem 1) :=
    ⟨idle h f 0 (stores x hx 0 (by decide)), idle h f 1 (stores x hx 1 (by decide))⟩
  have prep' {layout} (h : prep_correct ret layout) : False := by
    have f : fits prep.T ∧ fits prep.U := ⟨fits_extreme, none_fits⟩
    obtain ⟨⟨_, p⟩, _, q⟩ := both (x := prep) (prep_runs_of h hc 640 true _ valid small) f (by simp [sites])
    rw [page7 f (by decide)] at q
    exact unset f (table_unique valid (by decide) (by cases layout <;> simp [used]) p.1 p.2 q.1 q.2)
  have rows {layout} (h : rows_sa_correct ret layout) : False := by
    have f : fits (rows_sa layout).T ∧ fits (rows_sa layout).U := ⟨t, none_fits⟩
    obtain ⟨⟨_, p⟩, -⟩ := both (x := rows_sa layout)
      (rows_sa_runs_of h hc 1344 0 640 4 _ counts small) f (by cases layout <;> simp [sites])
    rw [bytes_high f _ (.inl rfl) (by decide), bytes_high f _ (.inr rfl) (by decide)] at p
    exact absurd (p 0 0 (by decide) (by decide)) run
  have squeeze' {L j} (h : squeeze_correct ret L j) (hL : (L, j) ∈ [(2, 224), (3, 224), (4, 624)])
      (hx : squeeze L j ∈ sites) (h0 : 0 < L ∧ L ≤ 4) : False := by
    have f : fits (squeeze L j).T ∧ fits (squeeze L j).U := ⟨fits_constants, none_fits⟩
    obtain ⟨⟨_, p⟩, _, q⟩ := both (x := squeeze L j) (squeeze_runs_of h hc hL 1344 8 counts) f hx
    rw [(Determined.same_words (a := page 7) (k := 25 * L)).2 (page7 f (by omega))] at q
    exact unset f (part ((p 0 h0.1).trans (q 0 h0.1).symm) (by decide) (by decide)) (by omega)
  have permute' {j} (h : keccak_correct ret j) (hj : j = 128 ∨ j = 64) (hx : permute j ∈ sites) :
      False := by
    have f : fits (permute j).T ∧ fits (permute j).U := ⟨fits_constants, none_fits⟩
    obtain ⟨⟨_, p⟩, -⟩ := both (x := permute j) (keccak_runs_of h hc hj) f hx
    have z : memory_words (page 6) 25 ((permute j).mem 0) = zeros 25 :=
      ((Determined.same_words (m := fun _ => 0)).2
        ((bytes_high f _ (.inl rfl) (by decide)).trans run)).trans run
    rw [z] at p
    exact absurd (p.trans KeccakTests.KECCAK_F_ZERO_KAT) (by decide)
  simp only [refused, correct_forms, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  refine ⟨?_, prep', prep', ?_, ?_, ?_, ?_, ?_, ?_, rows, rows, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_⟩
  · intro h
    obtain ⟨_, p⟩ := idle (x := sample) (sample_runs_of h hc 128 _ counts rfl (by decide))
      (by decide) 2 run
    rw [bytes_high (x := sample) (by decide) _ (.inl rfl) (by decide)] at p
    exact absurd (p.2 0 run) run
  iterate 2
    intro h
    obtain ⟨⟨_, p⟩, _, q⟩ := both (x := as_tile _ _)
      (as_tile_runs_of h hc (by decide) 640 0 1 _ _ counts small z) ⟨t, k⟩ (by simp [sites])
    exact unset (x := as_tile _ _) ⟨t, k⟩ (nth_of_word (is_as_unique p.1 q.1 _ (by decide)))
  iterate 2
    intro h
    obtain ⟨⟨_, p⟩, _, q⟩ := both (x := sa_tile _)
      (sa_tile_runs_of h hc 640 0 1 _ _ counts small z) ⟨t, k⟩ (by simp [sites])
    exact unset (x := sa_tile _) ⟨t, k⟩ (nth_of_word (is_sa_tile_unique p.2.2.1 q.2.2.1 _ (by decide)))
  iterate 2
    intro h
    obtain ⟨⟨_, p⟩, _, q⟩ := both (x := rows_as _ _)
      (rows_as_runs_of h hc (by decide) 640 1344 _ counts small) ⟨t, none_fits⟩ (by simp [sites])
    rw [page7 (x := rows_as _ _) ⟨t, none_fits⟩ (by decide)] at q
    exact unset (x := rows_as _ _) ⟨t, none_fits⟩ (nth_of_word (is_as_unique p q _ (by decide)))
  iterate 3 exact squeeze' h (by decide) (by simp [sites]) (by decide)
  iterate 2 exact permute' h (by decide) (by simp [sites])

/-! ## A program that passes

It loads and stores in bounds, branches on a pointer, and writes `x9`, `x17`, `v16` and the high
half of `v8`. -/

/-- No result of the first `k` steps is undefined. -/
def defined : Nat → State → Bool
  | 0, _ => true
  | k + 1, s =>
    (((arm.fetch s.mem).seenBy watched).code s.rip).all (fun x => (sem x.1).all (·.undef.isEmpty)) &&
      (stepM arm.fetch watched (fun _ => 0) s).all fun y => defined k y.1

theorem run_defined {k s} (h : defined k s) (u) : runM arm.fetch watched k u s = go arm k s := by
  induction k generalizing s u with
  | zero => rfl
  | succ k ih =>
    simp only [defined, Bool.and_eq_true] at h
    have e : stepM arm.fetch watched (u 0) s = stepM arm.fetch watched (fun _ => 0) s := by
      have h := h.1
      unfold stepM step
      split
      · rfl
      next c =>
        split
        · rfl
        next m =>
          simp only [c, m, Option.all_some, List.isEmpty_iff] at h
          simp only [Micro.step, h, List.map_nil]
    simp only [go, runM, e]
    split
    · rfl
    next r => rw [r] at h; rw [ih h.2]; rfl

/-- `ldr x9, [x0]; cbz x0, #8; nop; add x17, x17, #1; movi v16.2d, #0; mov v8.d[1], x9;
stp x9, x30, [x0]; ret` -/
def fair : List Nat :=
  [0xf9400009, 0xb4000040, 0xd503201f, 0x91000631, 0x6f00e410, 0x4e181d28, 0xa9007809, 0xd65f03c0]

theorem passes : calm (words fair) sample := by
  let evs : List Event := ⟨page 1, page 6, 8, false, []⟩ :: ⟨page 1 + 4, 0, 0, false, [1]⟩ ::
    ([8, 12, 16, 20].map fun i => ⟨page 1 + i, 0, 0, false, []⟩) ++
    [⟨page 1 + 24, page 6, 16, true, []⟩, ⟨page 1 + 28, 0, 0, false, []⟩]
  refine ⟨evs, by unfold inbounds inside; decide +kernel, fun v hv u => ?_⟩
  have h : defined 8 (sample.state (words fair) v) ∧
      (go arm 8 (sample.state (words fair) v)).any fun y => y.2 = evs ∧ y.1.rip = 256 ∧
        y.1.reg arm.sp = stack + arm.pop ∧
        ∀ l ∈ arm.kept, y.1.reg l = (sample.state (words fair) v).reg l := by
    revert v
    decide +kernel
  obtain ⟨y, hy, h2⟩ := (Option.any_eq_true ..).1 h.2
  obtain ⟨a, b, c, d⟩ := of_decide_eq_true h2
  refine ⟨8, y.1, y.2, (run_defined h.1 u).trans hy, b, c, d, fun p hp => mem_kept hy p ?_, a⟩
  have : 16 ≤ (p - page 6).toNat := Nat.le_of_not_lt fun hlt =>
    hp _ (.head _) ⟨(p - page 6).toNat, by dsimp only; omega, by simp; bv_omega⟩
  rw [a]
  simpa [evs] using this

end FrodoAsm.Witness.ArmRefused
