import MoulinMajority.Counted.Kept.Proof.Plain
open Cost Cost.Kept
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
open MoulinMajority.Counted.Programs.Ans (dispatch rest both' tailC)

abbrev firstOnly : Code := .ite (.comp .fst .fst) (.num 0) wires
abbrev tagK : Code := .ite tieK (.num 2) (.num 4)
abbrev tagEnd : Code := .ite (both' (ap .eq sizeY (.num 113)) (ap .eq sizeZ (.num 1121)))
  (.comp tagK (.pair topY (ap .add carried (ap .shl topZ (.num 1088))))) (.num 4)
abbrev endWith (k : Code) : Code := staged twoL (.pair (onLane 0 (.pair k tops) 10240) (onLane 0 (.pair (.num 4) tops) 268425216))
def chainGenK : Chain := ⟨⟨hand firstOnly 1, endWith tagEnd, 0, 1⟩, .num 0⟩
theorem size_genK : chainGenK.size ≤ 1000 := by decide +kernel
def firstShape (m : ℕ) : Shape := if m = 1 then .bits 1088 else nought'
def firstValue (z m : ℕ) : Val := if m = 1 then num (blockAt z 0) else num 0

section
variable {L : Lent} {a g i y z : ℕ} {X Y K S : Ab'} {E : Library} {u u' : Kept.Table} {v : Val} {Λ : ℕ → ℕ}
theorem apart {i j : ℕ} (h : i ≠ j) : Apart (Nat.beq i j) := ⟨Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)⟩
theorem tag_off (h : ¬ (y = 113 ∧ z = 1121)) : Gt' L a g tagEnd (endAb i y z zero X Y K S) (Ab'.nat 3 3) (max y.size z.size + 60) := by
  by_cases c : y = 113
  · subst c
    have := apart (show z ≠ 1121 by omega)
    exact (Gt'.into inferInstance (known_nat (by decide) (by decide))).le (by simp +ground only [Val.size]; omega)
  · have := apart c
    exact (Gt'.into inferInstance (known_nat (by decide) (by decide))).le (by simp +ground only []; omega)
theorem tag_test : Gt' L a g tagK (node (Ab'.nat 113 0) (Ab'.nat 1122 0)) (Ab'.nat 3 3) 3426 := by
  have tail : Gt' L a g tailC (node (Ab'.nat (min (1122 - 536) 584) (min (0 - 536) 584)) (kn (num Moulin.P))) (Ab'.nat 1 1) 3000 :=
    gt_tail.from (nodes (nat_le (by omega) (by decide)) (.refl _))
  exact (Gt'.into inferInstance (nat_le (by decide +kernel) (by decide +kernel))).le (by decide +kernel)
theorem tag_on : Gt' L a g tagEnd (endAb i 113 1121 zero (Ab'.span 1 113) (Ab'.span 1 33) (reg 1088) S) (Ab'.nat 3 3) 5738 := by
  have join : Gt' L a g (.pair topY (ap .add carried (ap .shl topZ (.num 1088))))
      (endAb i 113 1121 zero (Ab'.span 1 113) (Ab'.span 1 33) (reg 1088) S) (node (Ab'.nat 113 0) (Ab'.nat 1122 0)) _ :=
    Gt'.into inferInstance (nodes (span_in le_rfl) (span_in (by decide)))
  have := gt_comp (h' := join) (h := tag_test)
  exact Gt'.le inferInstance (by decide +kernel)
theorem tie_off (h : ¬ (y.size = 113 ∧ z.size = 1121)) : value E u tagK (pair (num y) (num z)) = some (num 4) := by
  have s : z / 2 ^ 1120 = 1 → z.size = 1121 := fun e => by
    have h1 := @Nat.size_le z 1121; have h2 := @Nat.lt_size 1120 z
    rw [pow_succ] at h1
    rw [Nat.div_eq_iff (by positivity)] at e
    have : 0 < 2 ^ 1120 := by positivity
    generalize 2 ^ 1120 = P at *
    have := h1.2 (by omega); have := h2.2 (by omega); omega
  have l : y = 7249175142880567716409634230464365 → y.size = 113 := fun e => by rw [e]; decide +kernel
  simp only [val_ite, val_comp, val_pair, val_fst, val_snd, val_num, val_op, fst_pair, snd_pair, Option.bind_some, Option.map_some,
    Op.run, nat_num, num.injEq]
  by_cases c : y = 7249175142880567716409634230464365
  · have : ¬ z / 2 ^ 1120 = 1 := fun e => h ⟨l c, s e⟩
    simp only [this, if_false, if_true, ite_self, Option.bind_some]
  · simp only [c, if_false, if_true, Option.bind_some]
theorem calm_tag : calm tagK = true := by decide +kernel
theorem first_top (h : blocks z = 1) : blockAt z 0 + top z * 2 ^ 1088 = z := by
  have := low_top z
  rw [h, Nat.mul_one] at this; rwa [blockAt, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_comm]
theorem val_join (k s : ℕ) : value E u (.pair topY (ap .add carried (ap .shl topZ (.num k)))) (endIn 0 y z (num s) v) =
    some (pair (num (top y)) (num (s + top z * 2 ^ k))) := rfl
theorem val_tag : value E u' tagEnd (endIn 0 y z (firstValue z (blocks z)) v) = value E u tagK (pair (num y) (num z)) := by
  have test : value E u' (both' (ap .eq sizeY (.num 113)) (ap .eq sizeZ (.num 1121))) (endIn 0 y z (firstValue z (blocks z)) v) =
      some (num (if y.size = 113 ∧ z.size = 1121 then 1 else 0)) := by
    simp only [val_ite, val_comp, val_pair, val_fst, val_snd, val_num, val_op, fst_pair, snd_pair, Option.bind_some, Option.map_some,
      Op.run, num.injEq]
    by_cases d : y.size = 113 <;> simp [d]
  rw [Sound.value_ite, test, Option.bind_some]
  by_cases c : y.size = 113 ∧ z.size = 1121
  · have b : blocks z = 1 := by rw [blocks, c.2]
    have join : value E u' (.pair topY (ap .add carried (ap .shl topZ (.num 1088)))) (endIn 0 y z (firstValue z (blocks z)) v) =
        some (pair (num y) (num z)) := by
      rw [b, firstValue, if_pos rfl, val_join, first_top b, top_short (show blocks y = 0 by rw [blocks, c.1])]
    rw [if_pos c, if_neg (by simp), Sound.value_comp, join, Option.bind_some, val_calm calm_tag]
  · rw [if_neg c, if_pos rfl, tie_off c]; rfl
theorem val_with {k k' : Code} {s : Val} (hz : z ≠ 0) (l : Λ 0 = z % 2 ^ (1088 * blocks z))
    (h : value E (through (num 0) 0 y 0 (blocks z) Λ u) k' (endIn 0 y z s v) = value E u k (pair (num y) (num z))) :
    value E (through (num 0) 0 y 0 (blocks z) Λ u) (endWith k') (endIn 0 y z s v) =
      value E u (staged twoC (.comp (.pair (.pair (.pair k (.pair (.num 0) .id)) (.num 10240))
        (.pair (.pair (.num 4) (.pair (.num 0) .id)) (.num 268425216))) rest)) (pair (pair (num 12) (pair (num y) (num z))) v) := by
  have q (t n) := through_call (T := num 0) (w := u) (b := 0) (Λ := Λ) (q := n) (l ▸ grown_tops (x := 0) (y := y) (t := t) hz)
  rcases e : value E u k (pair (num y) (num z)) with _ | t <;> rw [e] at h <;>
    simp only [val_comp, val_pair, val_fst, val_snd, val_num, val_id, val_op, val_keep, fst_pair, snd_pair, Option.bind_some, Option.map_some,
      Option.bind_none, Option.map_none, q, h, e]
end

variable {G : Setup} {E : Library} {c : ℕ → ℕ} {b : ℕ} {below : Bool} {φ : Shape} {v : Val} {a₀ a₁ a₂ a₄ : Code}
theorem serves_genK (r : Row c 3 [13, 1] [12449, 0, 1, 0, 0, 1, 1, 42, 0, 0, 0, 0, 3927, 0, 1]) :
    Serves G E c b below 3 chainGenK (dispatch a₀ a₁ a₂ genK a₄) φ v := fun a _ g => by
  rw [if_neg (by decide)]
  refine chained_hand (i' := 7) rfl (by decide) (flows_num 0) firstShape firstValue rfl (fun _ => rfl) (fun m => ?_) (fun m => ?_) (fun z m w => ?_)
    (r.takes g).ge (fun _ x y z h _ => ?_) fun _ x y z h _ w Λ _ l => ?_
  · unfold firstShape; split_ifs <;> decide
  · cases m
    · exact Flows.test (flows_fst.comp flows_fst) (by rw [if_pos rfl]; exact flows_wires)
    · exact (Flows.test (flows_fst.comp flows_fst) (by rw [if_neg (by simp)]; exact flows_num 0)).le fun _ => by omega
  · cases m <;> simp [val_ite, val_comp, val_fst, val_snd, val_num, fst_pair, snd_pair, firstValue]
  all_goals obtain ⟨rfl, rfl, u, u', e, e'⟩ := calls_g h; have hy : y ≠ 0 := e ▸ pack_ne u; have hz : z ≠ 0 := e' ▸ pack_ne u'
  · obtain ⟨K, n₀, hK, tag, hn⟩ : ∃ K n₀, K.Has (firstShape (blocks z)) ∧ Gt' (lanes below a 0 1 (.known (num 0))) a g tagEnd
        (endAb (Nat.size 0) y.size z.size zero (Ab'.span 1 (top y).size) (Ab'.span 1 (top z).size) K (around (φ.fill v))) (Ab'.nat 3 3) n₀ ∧
        n₀ + (top y).size + (top z).size ≤ 5873 + (y.size + z.size).size := by
      by_cases s : y.size = 113 ∧ z.size = 1121
      · have b : blocks z = 1 := by rw [blocks, s.2]
        have b' : blocks y = 0 := by rw [blocks, s.1]
        have e1 : (top y).size = 113 := by have := size_top y; omega
        have e2 : (top z).size = 33 := by have := size_top z; omega
        rw [b, e1, e2, s.1, s.2]
        exact ⟨_, _, reg_bits (by decide) le_rfl, tag_on, by decide⟩
      · have := top_le y; have := top_le z
        have := Nat.size_le_size (Nat.le_add_right y.size z.size); have := Nat.size_le_size (Nat.le_add_left z.size y.size)
        exact ⟨_, _, around_has _, tag_off s, by omega⟩
    have keys := gt_pair (h := gt_pair (h := gt_pair (h := gt_num (i := 0)) (h' := gt_pair (h := gt_pair (h := tag) (f' := tops)) (h' := gt_num (i := 10240))))
      (f' := onLane 0 (.pair (.num 4) tops) 268425216)) (h' := gt_num (i := 0))
    refine tot_ends (tot_after keys (nz_twoL (owns_num le_rfl one_pos) (owns_num le_rfl one_pos)).tot)
      (end_has top_none (span_top hy) (span_top hz) hK (around_has _)) r (by decide) (width_stream (by decide)) fun n p h1 h2 => ?_
    have := top_le y; have := top_le z; have := top_pos hy; have := top_pos hz
    clear keys tag; generalize (top y).size = j at *; generalize (top z).size = k at *
    refine ⟨(Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (two_paid h2 (by simp +ground only []; omega)) _) _) _) _).trans (by simp +ground only [Nat.zero_add]; omega), ?_, by omega⟩
    rw [Nat.one_mul ((_ + _) / _), ite_self, Nat.add_zero]
    by_cases s : j + k < 900
    · exact (sponge_two (m := 1000) (j := 3) (by simp +ground only []; omega) (by simp +ground only []; omega) h2 (by decide)).trans (by split_ifs <;> omega)
    · exact sponge_two (by simp +ground only [top_zero]; omega) (by simp +ground only [top_zero]; omega) h2 (by decide)
  · exact (val_with hz (l 0 one_pos) val_tag).trans dispatch_g.symm
end MoulinMajority.Counted.Kept
