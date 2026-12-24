import MoulinMajority.Counted.Kept.Proof.Base
import MoulinMajority.Counted.Proof.Forgery.AnsLaySet
open Cost MoulinMajority.Counted.Forgery
noncomputable section
set_option exponentiation.threshold 2100
set_option linter.unusedVariables false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Kept
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy MoulinMajority.Counted.Forgery.Ans
open Cost.Kept (Table value)
open MoulinMajority.Counted.Programs.Ans (dispatch)

abbrev laneAt (k : Code) : Code := .comp (.keep 18) (.comp k .fst)
abbrev onLane (i : ℕ) (key : Code) (n : ℕ) : Code := .pair (.num i) (.pair key (.num n))
abbrev twoL : Code := joinC (laneAt .fst) (laneAt .snd)
abbrev endH : Code := staged (topped (laneAt .id) 2048) (onLane 0 (.pair (.num 1) topZ) 2048)
abbrev endHash : Code := staged (topped (laneAt .id) 512) (onLane 0 (.pair (.num 3) tops) 512)
abbrev endPrf : Code := staged twoL (.pair (onLane 0 (.pair (.num 5) tops) 10240) (onLane 0 (.pair (.num 5) tops) 268425216))
def chainOwnH : Chain := ⟨⟨pass 1, endH, 0, 1⟩, .num 0⟩
def chainHash : Chain := ⟨⟨pass 1, endHash, 0, 1⟩, .num 0⟩
def chainPrf : Chain := ⟨⟨pass 1, endPrf, 0, 1⟩, .num 0⟩
theorem size_ownH : chainOwnH.size ≤ 2100 := by decide +kernel
theorem size_hash : chainHash.size ≤ 560 := by decide +kernel
theorem size_prf : chainPrf.size ≤ 120 := by decide +kernel

section
variable {a g b b' r r' k k' z z' : ℕ} {low : Bool} {τ : Shape} {N N' K K' Y : Ab'}
theorem nz_twoL (o : Owns b b' N) (o' : Owns b b' N') [Live' K] [Live' K']
    [Wire' (node N (node K (kn (num 10240)))) r] [Txt' (node N (node K (kn (num 10240)))) k] [Siz (node N (node K (kn (num 10240)))) z]
    [Wire' (node N' (node K' (kn (num 268425216)))) r'] [Txt' (node N' (node K' (kn (num 268425216)))) k']
    [Siz (node N' (node K' (kn (num 268425216)))) z'] :
    Nz (lanes low a b b' τ) a g twoL (node (node (node N (node K (kn (num 10240)))) (node N' (node K' (kn (num 268425216))))) Y) 268435457 0
      (fun n => r + k + 3239 + (min n 10241 + min n 10240 + min n 268435456 +
        paid (Ans.skip (n - 10240)) (r' + k' + min (Ans.skip (n - 10240)) (268425216 + 1) + 3201)))
      (fun n => sponge z 10240 n + sponge z' 268425216 (Ans.skip (n - 10240))) fun _ => 0 :=
  have hi := nz_lane (Y := Y) (g := g) (low := low) (τ := τ) o' (gt_snd (A := node (node N (node K (kn (num 10240)))) _)) (by decide) (by decide)
  (nz_add (nz_lane o gt_fst (by decide) (by decide)).1 (nz_shlLive hi.1 hi.2 (by decide) (by decide)) (by decide) (by decide)).le
    (by decide) le_rfl fun n => ⟨by have := paid_le n (r + k + min n (10240 + 1) + 3201); omega, le_rfl, by omega⟩
theorem two_paid {n p x : ℕ} (h : n ≤ 1088 * p + 1 ∨ 2 ^ 28 ≤ 1088 * p) (hx : x ≤ 3400) : min n 10241 + min n 10240 + min n 268435456 +
    paid (Ans.skip (n - 10240)) (x + min (Ans.skip (n - 10240)) (268425216 + 1) + 3201) ≤ 3267 + 3927 * (p - 1) := by
  unfold paid Ans.skip; split_ifs <;> omega
end

variable {G : Setup} {E : Library} {c : ℕ → ℕ} {b : ℕ} {below : Bool} {φ : Shape} {v : Val} {a₀ a₁ a₂ a₃ a₄ : Code}
theorem span_top {z : ℕ} (h : z ≠ 0) : (Ab'.span 1 (top z).size).Has (.bits (top z).size) := span_bits (top_pos h) (top_pos h) le_rfl
theorem serves_ownH (r : Row c 0 [7, 1] [6521, 1, 0, 0, 0, 1, 1, 19, 0, 0, 0, 0, 2879, 0, 1]) :
    Serves G E c b below 0 chainOwnH (dispatch ownH a₁ a₂ a₃ a₄) φ v := fun a _ g => by
  rw [if_neg (by decide)]
  refine chained_pass rfl (by decide) (flows_num 0) (r.takes g).ge (fun _ x y z h _ => ?_) fun _ x y z h _ w Λ _ l => ?_
  all_goals obtain ⟨rfl, rfl, rfl, u, e⟩ := calls_h h; have hz : z ≠ 0 := e ▸ pack_ne u
  · have keys : Gt' (lanes below a 0 1 (.known (num 0))) a g (.pair (onLane 0 (.pair (.num 1) topZ) 2048) (.num 0))
      (endAb (Nat.size 0) (Nat.size 0) z.size zero zero (Ab'.span 1 (top z).size) zero (around (φ.fill v))) _ _ := inferInstance
    have call := nz_lane (Y := zero) (g := g) (low := below) (τ := .known (num 0)) (a := a) (K := node (kn (num 1)) (Ab'.span 1 (top z).size))
      (owns_num le_rfl one_pos) gt_id (w := 2048) (by decide) (by decide)
    refine tot_ends (tot_after keys (nz_topLive (k := 2049) call.1 call.2 Nat.size_pow (by decide) (by decide)).tot)
      (end_has top_none top_none (span_top hz) rfl (around_has _)) r (by decide) (W := 2049) rfl fun n p h1 h2 => ?_
    have := top_le z
    clear keys call; generalize (top z).size = k at *
    simp +ground only [sponge, paid, top_zero, Nat.zero_mul]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  · have q (n) := through_call (T := num 0) (w := w) (b := 0) (Λ := Λ) (q := n)
      (show grown 0 0 (Λ 0) (blocks z) (pair (num 1) (num (top z))) = some (pair (num 1) (num z)) by rw [l 0 one_pos, grown_two, stacked_top hz]; rfl)
    refine Eq.trans ?_ dispatch_h.symm
    change value E (through (num 0) 0 0 0 (blocks z) Λ w) endH _ = _
    simp only [val_comp, val_pair, val_fst, val_snd, val_num, val_id, val_op, val_keep, fst_pair, snd_pair, Option.bind_some, Option.map_some, q]
theorem serves_hash (r : Row c 2 [7, 1] [4793, 1, 0, 0, 0, 1, 1, 22, 0, 0, 0, 0, 0, 0, 0]) :
    Serves G E c b below 2 chainHash (dispatch a₀ a₁ hashC a₃ a₄) φ v := fun a _ g => by
  rw [if_neg (by decide)]
  refine chained_pass rfl (by decide) (flows_num 0) (r.takes g).ge (fun _ x y z h _ => ?_) fun _ x y z h _ w Λ _ l => ?_
  all_goals obtain ⟨rfl, rfl, rfl, u, e⟩ := calls_hash h; have hz : z ≠ 0 := e ▸ pack_ne u
  · have keys : Gt' (lanes below a 0 1 (.known (num 0))) a g (.pair (onLane 0 (.pair (.num 3) tops) 512) (.num 0))
      (endAb (Nat.size 0) (Nat.size 0) z.size zero zero (Ab'.span 1 (top z).size) zero (around (φ.fill v))) _ _ := inferInstance
    have call := nz_lane (Y := zero) (g := g) (low := below) (τ := .known (num 0)) (a := a)
      (K := node (kn (num 3)) (node zero (node zero (Ab'.span 1 (top z).size)))) (owns_num le_rfl one_pos) gt_id (w := 512) (by decide) (by decide)
    refine tot_ends (tot_after keys (nz_topLive (k := 513) call.1 call.2 Nat.size_pow (by decide) (by decide)).tot)
      (end_has top_none top_none (span_top hz) rfl (around_has _)) r (by decide) (W := 513) rfl fun n p h1 h2 => ?_
    have := top_le z
    clear keys call; generalize (top z).size = k at *
    simp +ground only [sponge, paid, top_zero, Nat.zero_mul]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  · have q (n) := through_call (T := num 0) (w := w) (b := 0) (Λ := Λ) (q := n) (l 0 one_pos ▸ grown_tops (x := 0) (y := 0) (t := num 3) hz)
    refine Eq.trans ?_ dispatch_hash.symm
    change value E (through (num 0) 0 0 0 (blocks z) Λ w) endHash _ = _
    simp only [val_comp, val_pair, val_fst, val_snd, val_num, val_id, val_op, val_keep, fst_pair, snd_pair, Option.bind_some, Option.map_some, q]
theorem serves_prf (r : Row c 4 [7, 1] [6574, 1, 0, 0, 0, 1, 1, 43, 0, 0, 0, 0, 3927, 0, 1]) :
    Serves G E c b below 4 chainPrf (dispatch a₀ a₁ a₂ a₃ prfC) φ v := fun a _ g => by
  rw [if_neg (by decide)]
  refine chained_pass rfl (by decide) (flows_num 0) (r.takes g).ge (fun _ x y z h _ => ?_) fun _ x y z h _ w Λ _ l => ?_
  all_goals obtain ⟨rfl, u, u', u'', e, e', e''⟩ := calls_prf h; have hz : z ≠ 0 := e'' ▸ pack_ne u''
  · have keys : Gt' (lanes below a 0 1 (.known (num 0))) a g
      (.pair (.pair (onLane 0 (.pair (.num 5) tops) 10240) (onLane 0 (.pair (.num 5) tops) 268425216)) (.num 0))
      (endAb x.size y.size z.size (Ab'.nat (top x).size 0) (Ab'.nat (top y).size 0) (Ab'.span 1 (top z).size) zero (around (φ.fill v))) _ _ := inferInstance
    refine tot_ends (tot_after keys (nz_twoL (owns_num le_rfl one_pos) (owns_num le_rfl one_pos)).tot)
      (end_has (nat_bits le_rfl) (nat_bits le_rfl) (span_top hz) rfl (around_has _)) r (by decide) (width_stream (by decide)) fun n p h1 h2 => ?_
    have := top_le x; have := top_le y; have := top_le z
    have := top_pos (e ▸ pack_ne u : x ≠ 0); have := top_pos (e' ▸ pack_ne u' : y ≠ 0); have := top_pos hz
    clear keys; generalize (top x).size = i at *; generalize (top y).size = j at *; generalize (top z).size = k at *
    refine ⟨(Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (two_paid h2 (by simp +ground only []; omega)) _) _) _) _).trans (by simp +ground only []; omega), ?_, by omega⟩
    rw [Nat.one_mul ((_ + _) / _), ite_self, Nat.add_zero]
    by_cases s : i + j + k < 900
    · exact (sponge_two (m := 1000) (j := 4) (by simp +ground only []; omega) (by simp +ground only []; omega) h2 (by decide)).trans (by split_ifs <;> omega)
    · exact sponge_two (by simp +ground only []; omega) (by simp +ground only []; omega) h2 (by decide)
  · have q (n) := through_call (T := num 0) (w := w) (b := 0) (Λ := Λ) (q := n) (l 0 one_pos ▸ grown_tops (x := x) (y := y) (t := num 5) hz)
    refine Eq.trans ?_ dispatch_prf.symm
    change value E (through (num 0) x y 0 (blocks z) Λ w) endPrf _ = _
    simp only [val_comp, val_pair, val_fst, val_snd, val_num, val_op, val_keep, fst_pair, snd_pair, Option.bind_some, Option.map_some, q]
end MoulinMajority.Counted.Kept
