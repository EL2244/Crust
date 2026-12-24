import Faest.QProof.IcmTreeDefs
/-! A2*: reading the cipher is programming uniform blocks. -/
namespace Faest.QI.Tr
open Prog hiding pure bind
open Ideal Ctx Swap
variable {κ d b K : Nat} {β : Type} {P : Prog (ChalSig κ) β}

namespace Read

def Agr (E : Cipher κ 128) (l : List (Triple κ 128)) : Prop := ∀ s ∈ l, E.enc s.1 s.2.1 = s.2.2

def usedY (k : BitVec κ) (l : List (Triple κ 128)) : List Block := (l.filter (·.1 = k)).map (·.2.2)

theorem mem_usedY {k : BitVec κ} {l : List (Triple κ 128)} {y} : y ∈ usedY k l ↔ ∃ s ∈ l, s.1 = k ∧ s.2.2 = y := by
  simp only [usedY, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

theorem step {l : List (Triple κ 128)} {s} (h : WFs (s :: l)) (f : Cipher κ 128 → Rat) :
    icm (fun E => ind (Agr E l) * f (sw s E)) =
      (2 ^ 128 - (usedY s.1 l).length) * icm fun E => ind (Agr E (s :: l)) * f E := by
  obtain ⟨k, x, y⟩ := s
  have ⟨h1, h2⟩ := List.pairwise_cons.1 h
  have hn : (usedY k l).Nodup := by
    rw [usedY, List.Nodup, List.pairwise_map]
    refine (h2.filter _).imp_of_mem fun ha hb e => (e ?_).2
    rw [of_decide_eq_true (List.mem_filter.1 ha).2, of_decide_eq_true (List.mem_filter.1 hb).2]
  have hl := length_le_card hn
  rw [card_bitVec] at hl
  have hc : (((unusedG 128 (usedY k l)).length : Nat) : Rat) = 2 ^ 128 - (usedY k l).length := by
    have : (unusedG 128 (usedY k l)).length + (usedY k l).length = 2 ^ 128 := by
      rw [length_unusedG hn]; omega
    have := congrArg (Nat.cast : Nat → Rat) this
    rw [Rat.natCast_add, Rat.natCast_pow] at this
    have e : ((2 : Nat) : Rat) = 2 := rfl
    rw [e] at this; grind
  have ec (E : Cipher κ 128) : Agr E ((k, x, y) :: l) ↔ Agr E l ∧ E.enc k x = y := List.forall_mem_cons.trans And.comm
  simp only [ec, sw]
  rw [← hc, ← lsum_const]
  calc _ = icm fun E => lsum (unusedG 128 (usedY k l)) fun v =>
          ind (Agr E l ∧ E.enc k x = v) * f (swapOut E k v y) := by
        refine icm_congr fun E hE => ?_
        by_cases ha : Agr E l
        · have hm : E.enc k x ∈ unusedG 128 (usedY k l) := mem_unusedG.2 fun hm => by
            obtain ⟨t, m, e1, e2⟩ := mem_usedY.1 hm
            have := ha t m
            rw [e1, e2] at this
            exact (h1 t m e1.symm).1 (hE.inj this).symm
          rw [lsum_congr (g := fun v => ind (v = E.enc k x) * f (swapOut E k (E.enc k x) y)) fun v _ => by
            by_cases e : v = E.enc k x
            · subst e; rw [ind_true ⟨ha, rfl⟩, ind_true rfl]
            · rw [ind_false e, ind_false fun h => e h.2.symm, Rat.zero_mul, Rat.zero_mul],
            lsum_mul_right, lsum_ind_eq_of_nodup (nodup_unusedG ..), ind_true hm, ind_true ha]
        · rw [ind_false ha, Rat.zero_mul, lsum_congr (g := fun _ => 0) fun v _ => by
            rw [ind_false fun h => ha h.1, Rat.zero_mul], lsum_zero]
    _ = _ := by
        rw [icm_lsum]
        refine lsum_congr fun v hv => ?_
        rw [← icm_swapOut k v y fun E => ind (Agr E l ∧ E.enc k x = y) * f E]
        refine icm_congr fun E _ => ?_
        congr 1
        refine ind_congr ?_
        simp only [swapOut, ite_true, swap_eq_right, Agr]
        refine and_congr_left fun _ => forall_congr' fun t => forall_congr' fun m => ?_
        split
        · rename_i e
          have a1 : t.2.2 ≠ v := fun e' => mem_unusedG.1 hv (mem_usedY.2 ⟨t, m, e, e'⟩)
          have a2 : t.2.2 ≠ y := fun e' => (h1 t m e.symm).2 e'.symm
          unfold swap; grind
        · rfl

noncomputable def W (E : Cipher κ 128) (l : List (Triple κ 128)) : Rat := ind (Agr E l) * (2 ^ 128) ^ l.length

theorem W_append (E : Cipher κ 128) (l l') : W E (l ++ l') = W E l * W E l' := by
  simp only [W, Agr, List.forall_mem_append, ind_and, List.length_append, pow_add']; grind

theorem W_nil (E : Cipher κ 128) : W E [] = 1 := by
  rw [W, ind_true (p := Agr E []) fun _ h => nomatch h]; simp

theorem cond_le (hb : b < 2 ^ 128) {l : List (Triple κ 128)} (h : WFs l) (hl : l.length ≤ b) {g : Cipher κ 128 → Rat}
    (hg : ∀ E, 0 ≤ g E) : icm (fun E => W E l * g E) ≤ ratio b ^ l.length * icm fun E => g (prog l E) := by
  induction l generalizing g with
  | nil => simp only [W_nil, Rat.one_mul, List.length_nil, Rat.pow_zero]; exact Rat.le_refl
  | cons s l ih =>
    rw [List.length_cons] at hl
    have i := ih (g := fun E => g (sw s E)) (List.pairwise_cons.1 h).2 (by omega) fun _ => hg _
    have e (l : List (Triple κ 128)) (g : Cipher κ 128 → Rat) :
        icm (fun E => W E l * g E) = (2 ^ 128) ^ l.length * icm fun E => ind (Agr E l) * g E := by
      unfold icm; rw [← expect_mul_left]; congr 1; funext E; unfold W; grind
    rw [e, step h] at i
    rw [e, List.length_cons, Rat.pow_succ _ l.length, Rat.pow_succ _ l.length]
    have hu : (usedY s.1 l).length ≤ b := by
      have := List.length_filter_le (fun t : Triple κ 128 => decide (t.1 = s.1)) l
      rw [usedY, List.length_map]; omega
    have r := (pi_ratio_le hu (cast_lt hb)).1
    rw [← show ratio b = _ from ite_eq_left hb] at r
    have u1 : ((usedY s.1 l).length : Rat) ≤ b := Rat.natCast_le_natCast.2 hu
    have u2 := cast_lt hb
    have x0 : 0 ≤ icm fun E => ind (Agr E (s :: l)) * g E := expect_nonneg _ fun E => Rat.mul_nonneg (ind_nonneg _) (hg E)
    have n0 : (0 : Rat) ≤ (2 ^ 128) ^ l.length := Rat.pow_nonneg (by decide +kernel)
    have r0 : 0 ≤ ratio b := Rat.le_trans (by decide) (one_le_ratio b)
    show _ ≤ _ * icm fun E => g (sw s (prog l E))
    generalize (2 : Rat) ^ 128 = N at *
    generalize ((usedY s.1 l).length : Rat) = u at *
    have a := Rat.mul_le_mul_of_nonneg_right r (show 0 ≤ N - u by grind)
    rw [show N / (N - u) * (N - u) = N by grind] at a
    have a2 := Rat.mul_le_mul_of_nonneg_right a (Rat.mul_nonneg n0 x0)
    have a3 := Rat.mul_le_mul_of_nonneg_left i r0
    clear e ih
    generalize N ^ l.length = z at *
    generalize ratio b ^ l.length = z' at *
    grind

theorem draw_eq (E : Cipher κ 128) (k : BitVec κ) (xs : List Block) (f : List Block → Rat) :
    (drawUnif xs).expect (fun ys => W E ((xs.zip ys).map fun xy => (k, xy)) * f ys) = f (xs.map (E.enc k)) := by
  induction xs generalizing f with
  | nil => simp only [drawUnif, mapList, expect_pure, List.zip_nil_left, List.map_nil, W_nil, Rat.one_mul]
  | cons x xs ih =>
    have e (y : Block) (l) : W E ((k, x, y) :: l) = ind (y = E.enc k x) * 2 ^ 128 * W E l := by
      rw [← List.singleton_append, W_append, W, ind_congr (q := y = E.enc k x) (by simp [Agr, eq_comm])]; simp
    simp only [drawUnif, mapList, expect_bind, expect_pure, expect_bits, List.zip_cons_cons, List.map_cons, e,
      Rat.mul_assoc, expect_mul_left] at ih ⊢
    simp only [ih fun ys => f (_ :: ys)]
    rw [avg_congr (g := fun y => ind (y = E.enc k x) * (2 ^ 128 * f (E.enc k x :: xs.map (E.enc k)))) fun y => by
      by_cases h : y = E.enc k x
      · rw [h]
      · rw [ind_false h, Rat.zero_mul, Rat.zero_mul], avg_mul_right, avg_ind_eq, card_bitVec, ← Rat.mul_assoc,
      show (1 : Rat) / (2 ^ 128 : Nat) * 2 ^ 128 = 1 by decide +kernel, Rat.one_mul]

theorem slots_cons (c : Chal κ) (cs) : slots (c :: cs) = slots cs ++ (c.ins.zip c.outs).map fun xy => (c.k, xy) := by
  simp [slots]

theorem run_eq (E : Cipher κ 128) (P : Prog (ChalSig κ) β) (cs) (g : β → Rat) :
    (P.simulate (logged drawUnif) cs).expect (fun r => W E (slots r.2) * g r.1) = W E (slots cs) * (Rl P E).expect g := by
  induction P generalizing cs with
  | pure a => rfl
  | unif m k ih => simp only [Rl, simulate_unif, lift_unif, expect_unif, ← avg_mul_left] at ih ⊢; simp only [ih]
  | query q k ih =>
    simp only [Rl, simulate_query, lift_query, Ideal.logged, bind_assoc', pure_bind', expect_bind] at ih ⊢
    simp only [ih, slots_cons, W_append, Rat.mul_assoc, expect_mul_left]
    rw [draw_eq E q.1 q.2 fun ys => ((k ys).lift (S := ChalSig κ) fun c => .pure (c.2.map (E.enc c.1))).expect g]

theorem slots_ins {cs : List (Chal κ)} (h : ∀ c ∈ cs, c.outs.length = c.ins.length) :
    ((slots cs).map (·.2.1)).Perm (cs.flatMap (·.ins)) := by
  induction cs with
  | nil => exact .refl _
  | cons c cs ih =>
    rw [slots_cons, List.map_append, List.flatMap_cons, List.map_map,
      show ((fun s : Triple κ 128 => s.2.1) ∘ fun xy : Block × Block => (c.k, xy)) = Prod.fst from rfl,
      List.map_fst_zip (Nat.le_of_eq (h c List.mem_cons_self).symm)]
    exact List.perm_append_comm.trans ((ih fun c m => h c (List.mem_cons_of_mem _ m)).append_left _)

theorem wf_of_agr {E : Cipher κ 128} (hE : Valid E) {l : List (Triple κ 128)} (hn : (l.map (·.2.1)).Nodup) (h : Agr E l) :
    WFs l := by
  rw [List.Nodup, List.pairwise_map] at hn
  refine hn.imp_of_mem fun {a b} ha hb e k => ⟨e, fun e' => e (hE.inj (k := b.1) ?_)⟩
  rw [h _ hb, ← k, h _ ha, e']

end Read
open Read

theorem real_le (h : CallOK P b K) (hb : b < 2 ^ 128) {g : β → Cipher κ 128 → Rat} (hg : ∀ o E, 0 ≤ g o E) :
    icm (fun E => (Rl P E).expect fun o => g o E) ≤
      ratio b ^ b * (U P).expect fun r => ind (WFs (slots r.2)) * icm fun E => g r.1 (prog (slots r.2) E) := by
  have e (E) : (Rl P E).expect (fun o => g o E) = (U P).expect fun r => W E (slots r.2) * g r.1 E := by
    rw [U, run_eq E P [] fun o => g o E, show slots [] = [] from rfl, W_nil, Rat.one_mul]
  simp only [e]
  rw [icm, expect_comm, ← expect_mul_left]
  refine expect_mono_on h.size fun r ⟨h1, h2, h3⟩ => ?_
  have p := slots_ins h3
  have hl : (slots r.2).length ≤ b := by have := p.length_eq; rw [List.length_map] at this; omega
  by_cases w : WFs (slots r.2)
  · rw [ind_true w, Rat.one_mul]
    exact Rat.le_trans (cond_le hb w hl (hg r.1)) (Rat.mul_le_mul_of_nonneg_right (pi_pow_mono (one_le_ratio b) hl)
      (expect_nonneg _ fun _ => hg _ _))
  · rw [ind_false w, Rat.zero_mul, Rat.mul_zero]
    refine expect_le_on all_valid fun E hE => ?_
    rw [Read.W, ind_false fun a => w (wf_of_agr hE (p.nodup_iff.2 h1) a), Rat.zero_mul, Rat.zero_mul]
    exact Rat.le_refl

end Faest.QI.Tr
