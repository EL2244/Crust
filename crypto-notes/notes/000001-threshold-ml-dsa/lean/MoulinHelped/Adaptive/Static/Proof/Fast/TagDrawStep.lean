-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagDrawStep`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagDrawLoc
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLocalRare
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Hand
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {C : Crowd G} {i : Party G}
  {d : Transcript G} {n n' : Noise G} {k : ℕ} {v u : Vals}
attribute [local irreducible] Check.instFintypeF4 instFintypeF8

variable (w s C d k) in
def after (u : Fin 128 → Twin) : State G := drawnState w s C d k (noted (C.t.receivers ≠ ∅) k C.r (errs s C d) (nth u))
theorem mix_one (c : Fin 8) (y z : Loc) : (fun c' => if c' = c then y c' else z c') = update z c (y c) := funext fun c' => by
  by_cases e : c' = c
  · rw [if_pos e, e, update_self]
  · rw [if_neg e, update_of_ne e]
theorem mean_set (j : Fin G.maxRuns) (c : Fin 8) (Ψ : Noise G → ℝ≥0∞) :
    avg (unif (Noise G)) Ψ = avg (unif (Noise G)) fun n => avg (unif Elt) fun y => Ψ (update n j (update (n j) c y)) := by
  rw [mean_mix j (· = c) Ψ]
  exact congrArg _ (funext fun n => by simp only [mix_one]; exact mean_one c fun y => Ψ (update n j (update (n j) c y)))
theorem mean_element (c : Fin 8) (ψ : Elt → ℝ≥0∞) : avg (unif (Fin 128 → Twin)) (fun u => ψ (element (nth u) c)) = avg (unif Elt) ψ :=
  (mean_elements fun y => ψ (y c)).trans (mean_one c ψ)
theorem near_one {no : ℕ} (lt : no < G.maxRuns) {c : Fin 8} (hc : c.val < 5) (y : Elt) : Near no n (update n ⟨no, lt⟩ (update (n ⟨no, lt⟩) c y)) :=
  near_set lt fun c' h => update_of_ne (by rintro rfl; omega) ..
theorem mend_drawn (hk : 5 ≠ k) (un : drew s C.no 5 = none) (x : Loc) : mend (drawnState w s C d k v) (turned v C) Γ x = 0 :=
  mend_none (s := drawnState w s C d k v) (C := turned v C) ((drew_else (C := C) (by decide) (.inr hk)).trans un) x

variable (enters : Enters) (hG : G.Ok) (good : Good s Γ g w ds) (hC : C ∈ crowds s w ds) (ht : Tests C) (re : s.Reached C i d)
  (Φ : Z3 G → ℝ≥0∞)
include hG good hC ht re
theorem mean_third (st : C.at d = C.lag 3) (un : drew s C.no 3 = none) : avg (unif (Noise G)) (fun n => Φ (member s Γ w ds n)) =
    avg (unif (Fin 128 → Twin)) fun u => avg (unif (Noise G)) fun n => Φ (member (after w s C d 3 u) Γ w ds n) := by
  have lt := good.no_lt hC
  have un4 := good.before hC hG (k := 3) (by decide) un
  have un5 := good.before hC hG (k := 4) (by decide) un4
  have N : notes s C.no = 0 := by simp [notes, un, un4, un5]
  let j : Fin G.maxRuns := ⟨C.no, lt⟩
  let F (n : Noise G) := lessOf (testRow C Γ) (n j) (nth n C.keyNo 6) (nth n C.keyNo 7) C.r (recGap (nth n C.keyNo 6) (nth n C.keyNo 7) (first s C d))
  have step (u n) : member (after w s C d 3 u) Γ w ds n = member s Γ w ds (update n j (three (n j) (nth n C.keyNo 6 + element (nth u) 0)
      (C.r * nth n C.keyNo 7 + element (nth u) 1) (element (nth u) 6 - F n (element (nth u) 0) (element (nth u) 1)))) := by
    have near {a b c} : Near C.no n (update n j (three (n j) a b c)) := near_set lt fun c h => by
      fin_cases c <;> first | rfl | simp at h
    refine member_drawn hG good hC ht (by decide) un near un5 ?_ (mend_drawn (by decide) un5 _)
    rw [loc_drawn hG good hC ht re st (by decide) un (coin_noted ht (by decide) ..), loc_here hG good hC ht re st (by decide) near,
      drew_self, drew_else (by decide) (.inr (by decide)), drew_else (by decide) (.inr (by decide)), un, un4, un5, nth_set, nth_row lt, N]
    refine locOf_three _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ (fun h => ?_) fun m h8 h2 h6 => ?_ <;> rw [element_zero, zero_add]
    exacts [noted_at _ (.inl rfl) _ _ _ (by simp), noted_at _ (.inl rfl) _ _ _ (by simp), noted_at _ (.inl rfl) _ _ _ (by simpa using h),
      noted_off _ (by decide) _ _ _ h8 (absurd · h6) (by simpa using h2)]
  simp only [step]
  rw [Up.mean_comm, mean_mix j (fun c => c = 0 ∨ c = 1 ∨ c = 4)]
  refine congrArg _ (funext fun n => Eq.symm ?_)
  refine (mean_elements fun e => Φ (member s Γ w ds (update n j (three (n j) (_ + e 0) (_ + e 1) (e 6 - F n (e 0) (e 1)))))).trans
    ((mean_shifts _ _ (F n) fun a b c => Φ (member s Γ w ds (update n j (three (n j) a b c)))).trans (congrArg _ (funext fun y => ?_)))
  congr 3
  funext c; fin_cases c <;> rfl
theorem mean_fourth (st : C.at d = C.lag 4) (un : drew s C.no 4 = none) : avg (unif (Noise G)) (fun n => Φ (member s Γ w ds n)) =
    avg (unif (Fin 128 → Twin)) fun u => avg (unif (Noise G)) fun n => Φ (member (after w s C d 4 u) Γ w ds n) := by
  have lt := good.no_lt hC
  have un5 := good.before hC hG (k := 4) (by decide) un
  have d3 := good.sent hC hG ht re (k := 3) (by decide) (st ▸ lag_lt (by decide) (by decide))
  let j : Fin G.maxRuns := ⟨C.no, lt⟩; let N := element (notes s C.no)
  let c (n : Noise G) := gapOf N (nth n C.keyNo 6) (nth n C.keyNo 7) C.r (element (C.l d) 0) (element (C.l d) 1) (nth n C.keyNo 6 + N 0)
    (C.r * nth n C.keyNo 7 + N 1) (recGap (nth n C.keyNo 6) (nth n C.keyNo 7) (first s C d))
  have step (u n) : member (after w s C d 4 u) Γ w ds n = member s Γ w ds (update n j (update (n j) 3 (c n + element (nth u) 4))) := by
    have near {y} : Near C.no n (update n j (update (n j) 3 y)) := near_one lt (by decide) y
    have off (m) (h : m < 2) : element (noted (C.t.receivers ≠ ∅) 4 C.r (errs s C d) (nth u)) m = 0 :=
      noted_off _ (by decide) _ _ _ (by omega) (by omega) (by simp; omega)
    obtain ⟨l0, l1⟩ := turned_l (d := d) hG (good.ok hC) ht (coin_noted ht (by decide) ..) (off 0 (by decide)) (off 1 (by decide))
    refine member_drawn hG good hC ht (by decide) un near un5 ?_ (mend_drawn (by decide) un5 _)
    rw [loc_drawn hG good hC ht re st (by decide) un (coin_noted ht (by decide) ..), loc_here hG good hC ht re st (by decide) near,
      drew_self, drew_else (by decide) (.inr (by decide)), drew_else (by decide) (.inr (by decide)), un, d3, un5, nth_set, nth_row lt, l0, l1,
      ← noted_at (C.t.receivers ≠ ∅) (k := 4) (.inr rfl) C.r (errs s C d) (nth u) (m := 4) (by simp)]
    exact locOf_four _ _ _ _ _ _ _ _ _ _ _ _ (cut_noted ..) (off 0 (by decide)) (off 1 (by decide)) fun h => fit_noted h (by decide) ..
  simp only [step]
  rw [Up.mean_comm, mean_set j 3]
  refine congrArg _ (funext fun n => Eq.symm ?_)
  exact (mean_element 4 fun e => Φ (member s Γ w ds (update n j (update (n j) 3 (c n + e))))).trans
    (Up.mean_unif_add' (c n) fun y => Φ (member s Γ w ds (update n j (update (n j) 3 y))))
omit hG re in
theorem key_lt : C.keyNo < G.maxRuns := by
  have make {C : Crowd G} (hC : C ∈ crowds s w ds) : C.of < G.maxRuns := by
    refine lt_of_le_of_lt ?_ (good.no_lt hC)
    obtain ⟨m, D, -, rfl⟩ := mem_crowds.1 hC
    exact List.countP_le_length.trans (List.length_take_le ..)
  rcases ht.cases with ⟨ρ, m⟩ | ⟨S, y, ρ, m⟩
  · rw [Crowd.keyNo, m]; exact make hC
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((good.hid hC ht).hand (new_hand (good.ok hC) m)).1
    obtain ⟨C₀, h₀, -, o⟩ := good.noted.made _ b hb
    exact o ▸ make h₀
include enters in
theorem mean_fifth (nb : ¬ Bad s Γ w ds) (st : C.at d = C.lag 5) (un : drew s C.no 5 = none) (one : ∀ z, Φ z ≤ 1) :
    avg (unif (Noise G)) (fun n => Φ (member s Γ w ds n)) ≤
      (avg (unif (Fin 128 → Twin)) fun u => avg (unif (Noise G)) fun n => Φ (member (after w s C d 5 u) Γ w ds n)) + 1 / 2 ^ 346 := by
  have lt := good.no_lt hC
  have p {k} (h1 : 1 ≤ k) (h : k < 5) : C.lag k < C.at d := st ▸ lag_lt h1 h
  have d3 := good.sent hC hG ht re (k := 3) (by decide) (p (by decide) (by decide))
  have d4 := good.sent hC hG ht re (k := 4) (by decide) (p (by decide) (by decide))
  have pr := (good.hid hC ht).prod (good.unstuck hC hG ht re enters (p (by decide) (by decide)))
    (good.fit hC hG ht re enters nb (p (by decide) (by decide)))
  let j : Fin G.maxRuns := ⟨C.no, lt⟩; let N := element (notes s C.no); let e := errs s C d
  let c (tk v₀ : Elt) := gapOf N tk v₀ C.r (element (C.l d) 0) (element (C.l d) 1) (tk + N 0) (C.r * v₀ + N 1) (recGap tk v₀ (first s C d))
  let x (n : Noise G) := xOf (nth n C.keyNo 6) (nth n C.keyNo 7) (first s C d) e C.r
  have hx (tk v₀) : C.y d + c tk v₀ = xOf tk v₀ (first s C d) e C.r := by
    refine x_eq tk v₀ C.r _ good.cut_first (mo := C.more) ?_ fun k hk => (good.noted.zero C hC ht).1 k (by simp at hk ⊢; omega)
    unfold Crowd.record; cases C.t <;> exact cut_cut ..
  let bad (n : Noise G) : Prop := Dirty4 e ∧ (x n).1 = 0 ∨ Dirty8 e ∧ (x n).2 = 0
  have step (u n) (hb : ¬ bad n) : member (after w s C d 5 u) Γ w ds n =
      member s Γ w ds (update n j (update (n j) 2 (split (x n) (n j 2) (element (nth u) 5)))) := by
    have near {y} : Near C.no n (update n j (update (n j) 2 y)) := near_one lt (by decide) y
    obtain ⟨c4, c8⟩ := x_clean (nth n C.keyNo 6) (nth n C.keyNo 7) C.r _ (good.cut_first (C := C) (d := d)) e
    obtain ⟨b4, b8⟩ := not_or.1 hb
    have five := noted_five (C.t.receivers ≠ ∅) C.r e (nth u)
    have off (m) (h : m < 5) : element (noted (C.t.receivers ≠ ∅) 5 C.r e (nth u)) m = 0 :=
      noted_off _ (by decide) _ _ _ (by omega) (by omega) (by simp; omega)
    have coin := coin_noted ht (k := 5) (by decide) C.r e (nth u)
    obtain ⟨l0, l1⟩ := turned_l (d := d) hG (good.ok hC) ht coin (off 0 (by decide)) (off 1 (by decide))
    have y (d) := turned_y (d := d) hG (good.ok hC) ht coin fun m hm => off m (by simp at hm; omega)
    have sp : split (x n) (n j 2) (element (nth u) 5) = split (x n) (n j 2) (element (noted (C.t.receivers ≠ ∅) 5 C.r e (nth u)) 5) := by
      rw [five]
      refine Prod.ext ?_ ?_ <;> simp only [split] <;> split_ifs with h h' <;> first | rfl | exact absurd (c4 h') h | exact absurd (c8 h') h
    have here := loc_here hG good hC ht re st (by decide) (near (y := split (x n) (n j 2) (element (nth u) 5)))
    rw [un, d3, d4, nth_set] at here
    refine member_drawn hG good hC ht (by decide) un near un ?_ ?_
    · rw [loc_drawn hG good hC ht re st (by decide) un coin, here, drew_self, drew_else (by decide) (.inr (by decide)),
        drew_else (by decide) (.inr (by decide)), d3, d4, nth_row lt, l0, l1, y, sp, show x n = _ from (hx _ _).symm]
      exact locOf_five _ _ _ _ _ _ _ _ _ _ _ (cut_noted ..) (off 0 (by decide)) (off 1 (by decide)) (off 4 (by decide))
        (good.notes_five hC un) fun h => fit_noted h (by decide) ..
    · have e2 : loc s C Γ (update n j (update (n j) 2 (split (x n) (n j 2) (element (nth u) 5)))) 2 = split (x n) (n j 2) (element (nth u) 5) := by
        rw [here]; exact update_self (2 : Fin 8) _ (n j)
      have e3 : loc s C Γ (update n j (update (n j) 2 (split (x n) (n j 2) (element (nth u) 5)))) 3 = c (nth n C.keyNo 6) (nth n C.keyNo 7) := by
        rw [here]; rfl
      rw [mend, if_pos (by rw [show (turned _ C).no = C.no from rfl, drew_self]; rfl), e2, e3, y, show (turned _ C).no = C.no from rfl,
        (pr _ _).2, notes_drawn (by decide) un, Pi.add_apply, Pi.single_eq_same, element_add, good.notes_five hC un, coin_drawn,
        show coinDigest s (turned _ C) = coinDigest s C from rfl, y_congr (rep_coin hG good.well.tidy hC ht re (p (by decide) (by decide))),
        mul_comm (C.y d), ← mul_add, hx, zero_add, five, ← row_single_zero 5]
      congr 2
      refine Prod.ext ?_ ?_ <;> simp only [split, Prod.fst_sub, Prod.snd_sub, Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero]
      · split_ifs with h h' h'
        exacts [absurd ⟨h', h⟩ b4, by rw [show (xOf _ _ _ _ _).1 = 0 from h, mul_zero, sub_zero], sub_eq_zero.2 (div_mul_cancel₀ _ h),
          absurd (c4 h') h]
      · split_ifs with h h' h'
        exacts [absurd ⟨h', h⟩ b8, by rw [show (xOf _ _ _ _ _).2 = 0 from h, mul_zero, sub_zero], sub_eq_zero.2 (div_mul_cancel₀ _ h),
          absurd (c8 h') h]
  have rare : avg (unif (Noise G)) (fun n => ind (bad n)) ≤ 1 / 2 ^ 346 := by
    have := x_rare C.r _ (good.cut_first (C := C) (d := d)) e fun h => good.unrooted hC hG ht re enters nb (p (by decide) (by decide)) (.inl h)
    simp only [ite_ind] at this
    refine le_of_eq_of_le ?_ this
    simp only [bad, x, nth_row (key_lt good hC ht)]
    exact mean_keys _ fun κ => ind (Dirty4 e ∧ (xOf κ.1 κ.2 (first s C d) e C.r).1 = 0 ∨ Dirty8 e ∧ (xOf κ.1 κ.2 (first s C d) e C.r).2 = 0)
  have law : avg (unif (Noise G)) (fun n => Φ (member s Γ w ds n)) = avg (unif (Noise G)) fun n => avg (unif Elt) fun z =>
      Φ (member s Γ w ds (update n j (update (n j) 2 (split (x n) (n j 2) z)))) := by
    rw [mean_set j 2, mean_set j 2 fun n => avg (unif Elt) fun z => Φ (member s Γ w ds (update n j (update (n j) 2 (split (x n) (n j 2) z))))]
    refine congrArg _ (funext fun n => ?_)
    rw [← mean_split (x n)]
    refine congrArg _ (funext fun y => congrArg _ (funext fun z => ?_))
    have near : Near C.no n (update n j (update (n j) 2 y)) := near_one lt (by decide) y
    simp only [x, near.high _ (c := 6) (by decide), near.high _ (c := 7) (by decide), update_self, update_idem]
  rw [law, Up.mean_comm (unif (Fin 128 → Twin))]
  refine le_trans (Up.mean_mono _ fun n _ => ?_) ((Up.mean_add ..).trans_le (add_le_add le_rfl rare))
  by_cases hb : bad n
  · exact (Up.mean_le _ fun z _ => one _).trans (by rw [ind, if_pos hb]; exact le_add_self)
  · simp only [step _ n hb]
    exact (mean_element 5 fun z => Φ (member s Γ w ds (update n j (update (n j) 2 (split (x n) (n j 2) z))))).symm.trans_le le_self_add
end MoulinHelped.Adaptive.Tags
