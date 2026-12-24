import Rime.Mldsa87.Proof.HashBytes.OrderBase
import Rime.Mldsa87.Proof.HashBytes.Read
import Rime.Mldsa87.Proof.HashBytes.Spec
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Joined
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Stamped Rime.Mldsa87.Encoding Rime.Mldsa87.Whole
variable {ρ : Row} {W : World ρ.n}
def place : Stamped.Point ρ W → ℕ
  | .handle _ => 36 | .token .. => 37 | .nonce .. => 38 | .commit .. => 39 | .stamp .. => 40 | .session .. | .digits .. | .offset .. => 41
  | .challenges .. => 42 | .coin .. => 43 | .mask .. => 44
theorem session (x : Stamped.Point ρ W) : (place x < 71 ∧ 36 ≤ place x) ∧ ∃ p, p ≠ [] ∧ input x = frame (head (place x)) p := by
  cases x <;> exact ⟨by simp [place], _, List.cons_ne_nil _ _, rfl⟩
theorem tops_len {r k : ℕ} (x : Fin k → Mldsa87.Bound r) : (tops x).length = 256 * (23 - r) * k := by
  rw [tops, flat_len _ (256 * (23 - r)) fun v => by rw [bitPack_length]; omega, List.length_ofFn]
theorem tops_inj {r k : ℕ} (h : r < 23) : Injective (tops (r := r) (k := k)) := fun _ _ e =>
  List.ofFn_injective (flat_inj _ (256 * (23 - r)) (by omega) (fun v => by rw [bitPack_length]; omega)
    (fun a b u => funext fun i => Fin.ext
      (congrFun (bitPack_inj (b := 23 - r) (by omega) (fun i => (a i).2) (fun i => (b i).2) u) i)) e)
theorem members_len {n : ℕ} (S : Finset (Fin n)) (d d' : S → Dig) : (members S d).length = (members S d').length :=
  each_len _ _ _ fun j => by split_ifs <;> simp
theorem label_inj (h : ρ.Sizes) {j j' : Fin ρ.slots} (e : le16 (label ρ j) = le16 (label ρ j')) : j = j' := by
  obtain ⟨-, -, -, -, hK, -, hm, -⟩ := h
  have a : j.val < ρ.K + ρ.K + ρ.m := j.2
  have b : j'.val < ρ.K + ρ.K + ρ.m := j'.2
  have := le16_inj (by unfold label; split_ifs <;> omega) (by unfold label; split_ifs <;> omega) e
  refine Fin.ext ?_
  unfold label at this; split_ifs at this <;> omega
theorem tail_inj {mu mu' : Dig} {f f' : Fin 256} {y y' : Bytes} (e : mu.bytes ++ f :: y = mu'.bytes ++ f' :: y') :
    mu = mu' ∧ f = f' ∧ y = y' := by
  obtain ⟨a, b⟩ := List.append_inj e (by simp)
  exact ⟨bytes_inj.1 a, List.cons.inj b⟩
theorem input_inj (h : ρ.Sizes) {x y : Stamped.Point ρ W} (hx : Sized x) (hy : Sized y) (t : place x = place y)
    (l : (input x).length < 2 ^ 64) (e : input x = input y) : x = y := by
  have hn := h.2.2.1
  have hK : ρ.K ≤ 2 ^ 16 := h.2.2.2.2.1.trans (by norm_num)
  have seat {i j : Fin ρ.n} (e : le16 (i + 1) = le16 (j + 1)) : i = j := party_inj (G := setting ρ W) hn e
  cases x <;> cases y <;> simp only [place] at t <;> (try omega) <;>
    replace e := frame_parts l e <;> simp only [List.cons.injEq, and_true, bytes_inj] at e
  case handle => rw [e]
  case token => rw [e.1, seat e.2.1, e.2.2.1, e.2.2.2.1, Subtype.ext (setNo_inj hn e.2.2.2.2)]
  case nonce => rw [e.1, label_inj h e.2]
  case commit => rw [e.1, seat e.2.1, e.2.2]
  case stamp =>
    obtain ⟨rfl, s, m, v⟩ := e
    obtain rfl := Subtype.ext (setNo_inj hn s)
    obtain ⟨m, c⟩ := List.append_inj' m (by rw [tops_len, tops_len])
    obtain ⟨a, b⟩ := List.append_inj m (members_len ..)
    rw [members_inj _ a, members_inj _ v,
      Prod.ext (tops_inj (by omega) b) (tops_inj (by have := h.2.2.2.2.2.2.2.1; omega) c)]
  case session.session => rw [e.1, (tail_inj e.2).1]
  case digits.digits => rw [e.1, (tail_inj e.2).1, index_inj hK (tail_inj e.2).2.2]
  case offset.offset => rw [e.1, (tail_inj e.2).1, index_inj hK (tail_inj e.2).2.2]
  case challenges c d c' d' =>
    have : (List.finRange ρ.K).flatMap d = (List.finRange ρ.K).flatMap d' := by
      simpa only [List.flatMap_def, ← List.ofFn_eq_map] using e.2
    rw [e.1, funext fun k => each_eq _ _ _ (fun k => (hx k).trans (hy k).symm) this k (List.mem_finRange _)]
  case coin => rw [e.1, e.2.1, index_inj hK e.2.2]
  case mask => rw [e.1, index_inj hK e.2]
  all_goals exact absurd (tail_inj e.2).2.1 (by decide)
theorem input_lt (h : ρ.Sizes) (x : Stamped.Point ρ W) (s : Sized x) : (input x).length < 2 ^ 64 := by
  obtain ⟨-, -, hn, -, hK, -, hm, -⟩ := h
  cases x <;> refine frame_lt (by decide +kernel) (by simp) ?_ <;> simp only [List.forall_mem_cons, bytes_length, le16_length,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, List.length_append, List.length_cons]
  case stamp _ S cms total pads =>
    have a : (members S.1 cms).length ≤ 64 * 8 := by
      refine (flat_le_mem (m := 64) fun j _ => by split_ifs <;> simp).trans ?_
      rw [List.length_finRange]; exact Nat.mul_le_mul_left _ hn
    have b : 256 * (23 - 13) * ρ.K ≤ 256 * 23 * 256 := Nat.mul_le_mul (by omega) hK
    have c : 256 * (23 - ρ.nu) * ρ.m ≤ 256 * 23 * 256 := Nat.mul_le_mul (by omega) hm
    exact ⟨by omega, by omega, by rw [tops_len, tops_len]; omega, members_le hn ..⟩
  case challenges => exact ⟨by omega, cts_le (by omega) s⟩
  all_goals omega
theorem packs {L : ℕ} (h : 1000 + 280 * ρ.m ≤ L) (x : Stamped.Point ρ W) :
    Packs ((Streamed.flows ρ W).law x) (read · x) (pack x) L := by
  cases x with
  | commit => exact packs_two (by omega)
  | _ => exact packs_one (by omega)
theorem flows_count (x : Stamped.Point ρ W) : Countable ((Streamed.flows ρ W).A x) ∧ Countable ((Streamed.flows ρ W).Z x) := by
  show Countable (Streamed.Ans x) ∧ Countable (Streamed.Side x)
  cases x <;> exact ⟨inferInstance, inferInstance⟩
variable {w : Wire (setting ρ W)}
theorem wire_sizes (h : ρ.Sizes) (i : Wired w 10 "rime/stamped-87/") : Sizes w := ⟨i.1, i.2.1, h.2.2.1, by rw [i.2.2.1]; decide⟩
theorem sound (h : ρ.Sizes) (i : Wired w 10 "rime/stamped-87/") : (code w).Sound := by
  have L : (code w).L = 1000 + 5888 * (pieceSets (setting ρ W)).length + 32 * (setting ρ W).width + 280 * ρ.m := rfl
  refine sound_from (code w) i.1 h.2.2.1 (wire_sizes h i).pre (b := 16) le_rfl (36 ≤ ·) (fun x s => ?_) place session
    (fun _ _ => input_inj h) (by omega) (packs (by omega)) fun x => (flows_count x).1
  obtain ⟨a, b⟩ := framedStamped i.2.2.1 x (not_other s)
  exact ⟨by omega, b⟩
end Rime.Mldsa87.Joined
