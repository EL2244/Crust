import Aggregate.Honest.Proof.RegHash
import Aggregate.Unregistered.Statement.Circuit
open Aggregate.Iop.Fidelity Aggregate.Iop.Fields

/-! # Rooted calls of the inner hash can miss the target

The kernel runs the twelve rounds of the permutation on the six inputs of a record with two hash calls and two
transcripts. -/

namespace Aggregate.Missed
open Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Honest
open Aggregate.Iop.Fidelity.Transcript (enter capOut bufOut ivFs cv)
open Aggregate.Built (sponge)

/-! ## The calls on machine words -/

def out (ws cap : List UInt64) : Reg.St :=
  Reg.call ws ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, cap.getD 0 0, cap.getD 1 0, cap.getD 2 0, cap.getD 3 0,
    cap.getD 4 0, cap.getD 5 0, cap.getD 6 0, cap.getD 7 0⟩
def capW (ws cap : List UInt64) : List UInt64 := (List.range 8).map fun l => (out ws cap).lane (17 + l)
def bufW (ws cap : List UInt64) : List UInt64 := (List.range 7).map fun l => (out ws cap).lane l
def enterW (cap : List UInt64) : List (List UInt64) → List UInt64
  | [] => cap
  | ws :: older => capW ws (enterW cap older)
def spongeW (cap : List UInt64) : List (List UInt64) → List (List UInt64 × List UInt64)
  | [] => []
  | ws :: older => (ws, enterW cap older) :: spongeW cap older

theorem call_out (ws cap : List UInt64) {c : ℕ} (h : 49 ≤ c) (h' : c < 64) :
    call limbs (ws.map wd) (fun i => (cap.map wd).getD i 0) c = wd ((out ws cap).lane (if c < 56 then c - 49 else c - 39)) :=
  Reg.call_eq ws _ (fun l hl => by rw [Reg.getD_wd]; interval_cases l <;> rfl) h h'

theorem cap_wd (ws cap : List UInt64) : capOut limbs (ws.map wd) (cap.map wd) = (capW ws cap).map wd := by
  rw [capOut, capW, List.map_map]
  refine List.map_congr_left fun l hl => ?_
  have := List.mem_range.1 hl
  rw [call_out ws cap (by omega) (by omega), if_neg (by omega), show 56 + l - 39 = 17 + l by omega]
  rfl

theorem buf_wd (ws cap : List UInt64) : bufOut limbs (ws.map wd) (cap.map wd) = (bufW ws cap).map wd := by
  rw [bufOut, bufW, List.map_map]
  refine List.map_congr_left fun l hl => ?_
  have := List.mem_range.1 hl
  rw [call_out ws cap (by omega) (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  rfl

theorem enter_wd (cap : List UInt64) : ∀ bs : List (List UInt64),
    enter limbs (cap.map wd) (bs.map (·.map wd)) = (enterW cap bs).map wd
  | [] => rfl
  | ws :: older => by rw [List.map_cons, enter, enter_wd cap older, cap_wd, enterW]

theorem sponge_wd (cap : List UInt64) : ∀ bs : List (List UInt64),
    sponge (cap.map wd) (bs.map (·.map wd)) = (spongeW cap bs).map fun x => (x.1.map wd, x.2.map wd)
  | [] => rfl
  | ws :: older => by rw [List.map_cons, sponge, enter_wd, sponge_wd cap older, spongeW, List.map_cons]

/-- A call as its first capacity, its blocks, and whether it starts a hash or a transcript. -/
abbrev Row := List UInt64 × List (List UInt64) × Bool

/-- No two inputs of the permutation share the digest lanes or the capacity lanes, and none gives a starting state. -/
def Clean (R : List Row) : Prop :=
  let I := R.flatMap fun r => spongeW r.1 r.2.1
  (∀ x ∈ I, ∀ y ∈ I, x ≠ y → bufW x.1 x.2 ≠ bufW y.1 y.2 ∧ capW x.1 x.2 ≠ capW y.1 y.2) ∧
    ∀ x ∈ I, ∀ r ∈ R, r.2.2 = true → capW x.1 x.2 ≠ r.1

theorem miss {α} {A : List α} {opening : α → List K} {blocks : α → List (List K)} {P : α → Prop} {R : List Row} (hR : Clean R)
    (h : ∀ c ∈ A, ∃ r ∈ R, opening c = r.1.map wd ∧ blocks c = r.2.1.map (·.map wd) ∧ (P c → r.2.2 = true)) :
    let I := A.flatMap fun c => sponge (opening c) (blocks c)
    ¬ ((∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ (bufOut limbs x.1 x.2 = bufOut limbs y.1 y.2 ∨
      capOut limbs x.1 x.2 = capOut limbs y.1 y.2)) ∨ ∃ x ∈ I, ∃ c ∈ A, P c ∧ capOut limbs x.1 x.2 = opening c) := by
  intro I
  have inj : Function.Injective (List.map wd) := List.map_injective_iff.2 wd_injective
  have lift : ∀ x ∈ I, ∃ u ∈ R.flatMap fun r => spongeW r.1 r.2.1, x = (u.1.map wd, u.2.map wd) := fun x hx => by
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨r, hr, e1, e2, -⟩ := h c hc
    rw [e1, e2, sponge_wd] at hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    exact ⟨u, List.mem_flatMap.2 ⟨r, hr, hu⟩, rfl⟩
  rintro (⟨x, hx, y, hy, ne, e⟩ | ⟨x, hx, c, hc, hP, e⟩)
  · obtain ⟨u, hu, rfl⟩ := lift x hx
    obtain ⟨v, hv, rfl⟩ := lift y hy
    obtain ⟨a, b⟩ := hR.1 u hu v hv fun e => ne (e ▸ rfl)
    simp only [buf_wd, cap_wd] at e
    exact e.elim (fun e => a (inj e)) fun e => b (inj e)
  · obtain ⟨u, hu, rfl⟩ := lift x hx
    obtain ⟨r, hr, e1, -, e3⟩ := h c hc
    simp only [cap_wd, e1] at e
    exact hR.2 u hu r hr (e3 hP) (inj e)

/-! ## The records -/

/-- The salt with seven words `n`, a round of one block of sixteen words `n`, and an input of `len` words 7. -/
noncomputable def salt (n : UInt64) : Shown.sorts.Salt := fun _ => wd n
@[inherit_doc salt] noncomputable def round (n : UInt64) : Shown.sorts.Msg := ⟨[List.replicate 16 (wd n)], by simp⟩
@[inherit_doc salt] noncomputable def words (len : Fin 32) : Shown.sorts.Ws :=
  ⟨List.replicate len (wd 7), by have := len.2; simp only [List.length_replicate]; omega⟩
/-- The chaining value after `round 4`, from the start under `salt 1` and the tag 8. -/
noncomputable def next : Fin 8 → K := fun i =>
  (capOut limbs (List.replicate 16 (wd 4)) (ivFs limbs (Shown.wide (salt 1)) (wd 8))).getD i 0

/-- The starting state under the salt with words `s`, with `x` in lane 23. -/
def iv (s x : UInt64) : List UInt64 := [s, s, s, s, s, s, x, s]
/-- Two hash calls of one label, on 1 and on 17 words, a transcript of two rounds and one of one round. The hash on 17
words runs under the salt `z` and the second transcript under `s'`. -/
def rows (s' z : UInt64) : List Row :=
  [(iv 1 0x10000010001, [7 :: List.replicate 15 0], true),
   (iv z 0x110000010001, [7 :: List.replicate 15 0, List.replicate 16 7], true),
   (iv 1 0x2c0008, [List.replicate 16 4], true),
   (capW (List.replicate 16 4) (iv 1 0x2c0008), [List.replicate 16 5], false),
   (iv s' 0x2c0009, [List.replicate 16 6], true)]

theorem clean : Clean (rows 1 1) ∧ Clean (rows 2 3) := by
  unfold Clean
  decide +kernel

/-- The record for registered keys, under one salt. -/
noncomputable def built : List Built.Input :=
  [.hash (salt 1) (wd 1, 1) (words 1), .hash (salt 1) (wd 1, 1) (words 17), .start ⟨salt 1, wd 8, round 4⟩,
    .step next (round 5), .start ⟨salt 1, wd 9, round 6⟩]
/-- The record for unregistered keys, under the salts of a list, an identifier and a table. -/
noncomputable def unregistered : List Unregistered.Input :=
  [.hash () (wd 1, 1) (salt 1, words 1, ⟨[], Nat.zero_le _⟩), .hash () (wd 1, 1) (salt 3, words 17, ⟨[], Nat.zero_le _⟩),
    .start ⟨(), wd 8, salt 1, round 4⟩, .step next (0, round 5), .start ⟨(), wd 9, salt 2, round 6⟩]

theorem iv_wd (s t x : UInt64) (n : ℕ) (h : t ^^^ n.toUInt64 = x) :
    (List.range 6).map (Shown.wide (salt s)) ++ [wd t + word n, Shown.wide (salt s) 6] = (iv s x).map wd := by
  rw [← wd_toUInt64, ← wd_xor, h]
  rfl
theorem fill_1 : Shown.fill [wd 7] = (7 :: List.replicate 15 0).map wd := by
  rw [List.map_cons, List.map_replicate, wd_zero]; rfl
theorem fill_17 : ((List.range (((words 17).1.length - 1) / 16 + 1)).reverse.map fun i =>
    Shown.fill (((words 17).1.drop (16 * i)).take 16)) =
    [7 :: List.replicate 15 0, List.replicate 16 7].map (·.map wd) := by
  have gen (x : K) : ((List.range (((List.replicate 17 x).length - 1) / 16 + 1)).reverse.map fun i =>
      Shown.fill (((List.replicate 17 x).drop (16 * i)).take 16)) = [Shown.fill [x], List.replicate 16 x] := by
    rw [List.length_replicate, show List.range ((17 - 1) / 16 + 1) = [0, 1] by decide]
    rfl
  rw [List.map_cons, ← fill_1, List.map_singleton, List.map_replicate]
  exact gen (wd 7)
theorem start_wd : ivFs limbs (Shown.wide (salt 1)) (wd 8) = (iv 1 0x2c0008).map wd := iv_wd 1 8 _ _ (by decide)
theorem next_eq : List.ofFn next = capOut limbs (List.replicate 16 (wd 4)) (ivFs limbs (Shown.wide (salt 1)) (wd 8)) := by
  refine List.ext_getElem (by simp [capOut]) fun i h h' => ?_
  rw [List.getElem_ofFn, next, List.getD_eq_getElem _ _ h']
theorem next_wd : List.ofFn next = (capW (List.replicate 16 4) (iv 1 0x2c0008)).map wd := by
  rw [next_eq, start_wd, ← cap_wd, List.map_replicate]
theorem tags : wd 8 ≠ wd 9 := fun h => absurd (wd_injective h) (by decide)

/-- **Rooted calls can miss the target,** for registered keys. -/
theorem registeredKeys : Built.Rooted (salt 1) built ∧ ¬ Built.Target built := by
  refine ⟨⟨wd 8, wd 9, .next (.first ⟨salt 1, wd 8, round 4⟩) next (round 5), .first ⟨salt 1, wd 9, round 6⟩, _, _,
    .next _ _ [List.replicate 16 (wd 5)] (.first _ [List.replicate 16 (wd 4)] rfl) next_eq rfl,
    .first _ [List.replicate 16 (wd 6)] rfl, tags, ?_, ?_⟩, miss clean.1 ?_⟩
  · simp [Chain.prefixes, Chain.last, WalkGame.lastMsg, round, built]
  · simp only [built, List.forall_mem_cons]
    exact ⟨.inl ⟨_, _, rfl, .tail _ (.head _)⟩, .inl ⟨_, _, rfl, .tail _ (.head _)⟩,
      .inr ⟨_, .tail _ (.head _), rfl⟩, .inr ⟨_, .head _, rfl⟩, .inr ⟨_, .tail _ (.tail _ (.head _)), rfl⟩, by simp⟩
  · simp only [built, List.forall_mem_cons]
    exact ⟨⟨_, .head _, iv_wd 1 1 _ _ (by decide), congrArg ([·]) fill_1, fun _ => rfl⟩,
      ⟨_, .tail _ (.head _), iv_wd 1 1 _ _ (by decide), fill_17, fun _ => rfl⟩,
      ⟨_, .tail _ (.tail _ (.head _)), start_wd, rfl, fun _ => rfl⟩,
      ⟨_, .tail _ (.tail _ (.tail _ (.head _))), next_wd, rfl, fun h => (h _ _ rfl).elim⟩,
      ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), iv_wd 1 9 _ _ (by decide), rfl, fun _ => rfl⟩, by simp⟩

theorem plain : ¬ Unregistered.counted (1 : Fin (2 ^ 24)).val := by unfold Unregistered.counted; decide
theorem opens (s w e) : Unregistered.opening (.hash () (wd 1, 1) (s, w, e)) = Built.opening (.hash s (wd 1, 1) w) := by
  rw [Unregistered.opening, if_neg plain]
  rfl
theorem cuts (s w e) : Unregistered.blocks (.hash () (wd 1, 1) (s, w, e)) = Built.blocks (.hash s (wd 1, 1) w) := by
  rw [Unregistered.blocks, if_neg plain]
  rfl

/-- **Rooted calls can miss the target,** for unregistered keys. -/
theorem unregisteredKeys : Unregistered.Rooted (salt 1) (salt 2) (salt 3) unregistered ∧
    ¬ Unregistered.Target unregistered := by
  refine ⟨⟨wd 8, wd 9, .next (.first ⟨(), wd 8, salt 1, round 4⟩) next (0, round 5), .first ⟨(), wd 9, salt 2, round 6⟩, _, _,
    .next _ _ [List.replicate 16 (wd 5)] (.first _ [List.replicate 16 (wd 4)] rfl) next_eq rfl,
    .first _ [List.replicate 16 (wd 6)] rfl, tags, ?_, ?_⟩, miss clean.2 ?_⟩
  · simp [Chain.prefixes, Chain.last, WalkGame.lastMsg, round, unregistered]
  · simp only [unregistered, List.forall_mem_cons]
    exact ⟨.inl ⟨_, _, rfl, rfl, .inl rfl⟩, .inl ⟨_, _, rfl, rfl, .inr rfl⟩,
      .inr ⟨_, .tail _ (.head _), rfl⟩, .inr ⟨_, .head _, rfl⟩, .inr ⟨_, .tail _ (.tail _ (.head _)), rfl⟩, by simp⟩
  · simp only [unregistered, List.forall_mem_cons]
    exact ⟨⟨_, .head _, (opens _ _ _).trans (iv_wd 1 1 _ _ (by decide)), (cuts _ _ _).trans (congrArg ([·]) fill_1),
        fun _ => rfl⟩,
      ⟨_, .tail _ (.head _), (opens _ _ _).trans (iv_wd 3 1 _ _ (by decide)), (cuts _ _ _).trans fill_17, fun _ => rfl⟩,
      ⟨_, .tail _ (.tail _ (.head _)), start_wd, rfl, fun _ => rfl⟩,
      ⟨_, .tail _ (.tail _ (.tail _ (.head _))), next_wd, rfl, fun h => (h _ _ rfl).elim⟩,
      ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), iv_wd 2 9 _ _ (by decide), rfl, fun _ => rfl⟩, by simp⟩

end Aggregate.Missed
