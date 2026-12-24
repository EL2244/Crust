import Sponge.PathA
import Sponge.Keccak
/-! The sponge walks along its path, and what the simulator reads. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)

theorem mix_zeros (s : St) (b : Bytes) (n : Nat) : mix s (b ++ .replicate n 0) = mix s b := by
  funext i
  unfold mix
  congr 2
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i.val < b.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := b) (by omega), List.getElem?_replicate]
    split <;> rfl
theorem mix_nil (s : St) : mix s [] = s := funext fun i => Fin.ext (by rw [mix_val]; simp)
theorem walk_append (π : St → St) (s : St) (p q : List Bytes) : walk π s (p ++ q) = walk π (walk π s p) q := List.foldl_append
theorem walk_blocks (π : St → St) (r n : Nat) (s : St) (P : Bytes) : walk π s (blocks r n P) = absorb π r n s P := by
  induction n generalizing s P with
  | zero => rfl
  | succ n ih => rw [blocks, absorb, ← ih, ← mix_zeros s (P.take r) (168 - r)]; rfl
theorem walk_zeros (π : St → St) (n : Nat) (s : St) : walk π s (.replicate n (.replicate 168 0)) = Nat.repeat π n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', walk_append, ih, Nat.repeat]
    show π (mix _ ([] ++ List.replicate 168 0)) = _
    rw [mix_zeros, mix_nil]
theorem sponge_walk (π : St → St) (d M j) (i : Fin 64) :
    sponge π (d, M, j) i = walk π zero (path (d, M, (64 * j + i) / rate d)) (.ofNat 200 ((64 * j + i) % rate d)) := by
  show _ = walk π zero (blocks _ _ _ ++ _) _
  rw [walk_append, walk_blocks, walk_zeros, sponge_eq]; rfl
theorem xor_val (a b : Fin 256) : (a ^^^ b).val = a.val ^^^ b.val :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.isLt b.isLt)
theorem length_diff (x z : St) : (diff x z).length = 168 := by
  rw [diff, List.length_map, List.length_take, List.length_finRange]; rfl
theorem diff_at (x z : St) {k : Nat} (h : k < 168) :
    (diff x z)[k]'(by rw [length_diff]; exact h) = (x ⟨k, by omega⟩).val ^^^ (z ⟨k, by omega⟩).val := by
  simp only [diff, List.getElem_map, List.getElem_take, List.getElem_finRange, xor_val]; rfl
theorem inner_eq {x y : St} : inner x = inner y ↔ ∀ i : Fin 200, 168 ≤ i.val → x i = y i := by
  unfold inner
  rw [List.map_inj_left]
  refine ⟨fun h i hi => h i ?_, fun h i hi => h i ?_⟩
  · exact List.mem_iff_getElem.2 ⟨i - 168, by rw [List.length_drop, List.length_finRange]; omega,
      by rw [List.getElem_drop, List.getElem_finRange]; exact Fin.ext (by show 168 + (i.val - 168) = i; omega)⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
    rw [List.getElem_drop, List.getElem_finRange]
    show 168 ≤ 168 + k
    omega
theorem diff_mix {b : Bytes} (z : St) (h : b.length = 168 ∧ IsBytes b) : diff (mix z b) z = b ∧ inner (mix z b) = inner z := by
  refine ⟨List.ext_getElem ((length_diff ..).trans h.1.symm) fun k h1 h2 => ?_, inner_eq.2 fun i hi => Fin.ext ?_⟩
  · rw [diff_at _ _ (by omega), mix_val, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2]
    exact Nat.mod_eq_of_lt (h.2 _ (List.getElem_mem h2))
  · rw [mix_val, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact Nat.xor_zero _
theorem diff_inj {x y z : St} (h : diff x z = diff y z) (h' : inner x = inner y) : x = y := by
  funext i
  by_cases hi : 168 ≤ i.val
  · exact inner_eq.1 h' i hi
  · have a := diff_at x z (k := i) (by omega)
    have b := diff_at y z (k := i) (by omega)
    simp only [h] at a
    have c := congrArg (· ^^^ (z i).val) (a.symm.trans b)
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at c
    exact Fin.ext c
theorem inner_first : inner firstBlock = inner zero ∧ inner (keccakF firstBlock) ≠ inner zero := by
  refine ⟨inner_eq.2 fun i hi => Fin.ext ?_, fun h => ?_⟩
  · have l : Keccak.cshakePrefix.length = 136 := Keccak.prefix_length
    rw [firstBlock, mix_val, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  · have k : ∀ i : Fin 200, 168 ≤ i.val → Keccak.byte (Keccak.start .cshake) i = 0 := fun i hi => by
      rw [← lanesOf_first, byte_lanesOf, inner_eq.1 h i hi]; rfl
    rw [Keccak.start_lit] at k
    revert k
    decide +kernel

theorem gives_asks (O : XQ → Y) (e : Nat → XQ) (l : List Nat) :
    Gives O (l.mapM fun j => (Prog.ask (e j) .ret : Orc Y)) (l.map fun j => O (e j)) := Orc.gives_mapM l fun _ _ => rfl
theorem chunks_at (F : Nat → Y) (a n k : Nat) (h : k < 64 * n) :
    (((List.range' a n).map F).flatMap bytesOf)[k]? = some (F (a + k / 64) (.ofNat 64 (k % 64))).val := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    have l : (bytesOf (F a)).length = 64 := by rw [bytesOf, List.length_map, List.length_finRange]
    rw [List.range'_succ, List.map_cons, List.flatMap_cons]
    by_cases c : k < 64
    · rw [List.getElem?_append_left (by omega), bytesOf, List.getElem?_map, List.getElem?_eq_getElem (by simpa using c),
        List.getElem_finRange, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
      exact congrArg (fun i => some (F a i).val) (Fin.ext (Nat.mod_eq_of_lt c).symm)
    · rw [List.getElem?_append_right (by omega), l, ih _ _ (by omega), show a + 1 + (k - 64) / 64 = a + k / 64 by omega,
        show (k - 64) % 64 = k % 64 by omega]
theorem rate_le (d : Dom) : 64 ≤ rate d ∧ rate d ≤ 168 ∧ rate d % 8 = 0 := by cases d <;> decide
/-- What the simulator reads. -/
theorem block_gives (O : XQ → Y) (d M i) :
    Gives O (block (d, M, i)) ((List.range (rate d)).map fun k => (byteAt O (d, M, rate d * i + k)).val) := by
  have g := (gives_asks O (fun j => (d, M, j)) (List.range' (rate d * i / 64) 4)).map fun ys =>
    ((ys.flatMap bytesOf).drop (rate d * i % 64)).take (rate d)
  have r := rate_le d
  suffices e : ((((List.range' (rate d * i / 64) 4).map fun j => O (d, M, j)).flatMap bytesOf).drop (rate d * i % 64)).take (rate d) =
      (List.range (rate d)).map fun k => (byteAt O (d, M, rate d * i + k)).val by rw [← e]; exact g
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_take, List.getElem?_map]
  split
  · rename_i hk
    rw [List.getElem?_drop, chunks_at (fun j => O (d, M, j)) _ _ _ (by omega), List.getElem?_range hk]
    generalize rate d * i = a
    show _ = some (O (d, M, (a + k) / 64) (.ofNat 64 ((a + k) % 64))).val
    rw [show a / 64 + (a % 64 + k) / 64 = (a + k) / 64 by omega, show (a % 64 + k) % 64 = (a + k) % 64 by omega]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl
theorem block_budget (q : XQ) : (block q).Budget (fun _ => 1) 4 := by
  obtain ⟨d, M, i⟩ := q
  exact Orc.budget_map (Orc.budget_mapM (k := 1) (f := fun j => (Prog.ask (d, M, j) .ret : Orc Y))
    (fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩) (List.range' (rate d * i / 64) 4)) _
theorem step_budget (next : Rule) (s : Sim) (p : PQ) : (s.step next p).Budget (fun _ => 1) 4 := by
  obtain ⟨_ | _, x⟩ := p <;> simp only [Sim.step] <;> split
  · trivial
  · exact fun _ _ => trivial
  · trivial
  · intro u _
    split
    · trivial
    · refine Orc.budget_map ?_ _
      cases parse _ with
      | none => trivial
      | some q => exact block_budget q
end Threshold.Sponge
