import MoulinHelped.Adaptive.Proof.SplitBlind
/-! # The draw before a step of the test keeps the weighted mean over the members -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags MoulinHelped.Adaptive.Hand
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {C : Crowd G} {i : Party G}
  {d : Transcript G} {V : Noise G → Prop}
attribute [local irreducible] Check.instFintypeF4 instFintypeF8

variable (hG : G.Ok) (good : Good s Γ g w ds) (hC : C ∈ crowds s w ds) (ht : Tests C) (re : s.Reached C i d)
  (hV : ∀ n n', Near C.no n n' → (V n ↔ V n')) (Φ : Z3 G → ℝ≥0∞)
include hG good hC ht re hV
theorem third (st : C.at d = C.lag 3) (un : drew s C.no 3 = none) : avg (unif (Noise G)) (fun n => if V n then Φ (member s Γ w ds n) else 0) =
    avg (unif (Fin 128 → Twin)) fun u => avg (unif (Noise G)) fun n => if V n then Φ (member (Tags.after w s C d 3 u) Γ w ds n) else 0 := by
  have lt := good.no_lt hC
  have un4 := good.before hC hG (k := 3) (by decide) un
  have un5 := good.before hC hG (k := 4) (by decide) un4
  have N : notes s C.no = 0 := by simp [notes, un, un4, un5]
  let j : Fin G.maxRuns := ⟨C.no, lt⟩
  let F (n : Noise G) := lessOf (testRow C Γ) (n j) (nth n C.keyNo 6) (nth n C.keyNo 7) C.r (recGap (nth n C.keyNo 6) (nth n C.keyNo 7) (Tags.first s C d))
  have near (n : Noise G) (a b c) : Near C.no n (update n j (three (n j) a b c)) := near_set lt fun c h => by
    fin_cases c <;> first | rfl | simp at h
  let Ψ (n : Noise G) := if V n then Φ (member s Γ w ds n) else 0
  have step (u n) : member (Tags.after w s C d 3 u) Γ w ds n = member s Γ w ds (update n j (three (n j) (nth n C.keyNo 6 + element (nth u) 0)
      (C.r * nth n C.keyNo 7 + element (nth u) 1) (element (nth u) 6 - F n (element (nth u) 0) (element (nth u) 1)))) := by
    have near {a b c} := near n a b c
    refine member_drawn hG good hC ht (by decide) un near un5 ?_ (mend_drawn (by decide) un5 _)
    rw [loc_drawn hG good hC ht re st (by decide) un (coin_noted ht (by decide) ..), loc_here hG good hC ht re st (by decide) near,
      drew_self, drew_else (by decide) (.inr (by decide)), drew_else (by decide) (.inr (by decide)), un, un4, un5, nth_set, nth_row lt, N]
    refine locOf_three _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ (fun h => ?_) fun m h8 h2 h6 => ?_ <;> rw [element_zero, zero_add]
    exacts [noted_at _ (.inl rfl) _ _ _ (by simp), noted_at _ (.inl rfl) _ _ _ (by simp), noted_at _ (.inl rfl) _ _ _ (by simpa using h),
      noted_off _ (by decide) _ _ _ h8 (absurd · h6) (by simpa using h2)]
  have step' (u n) : (if V n then Φ (member (Tags.after w s C d 3 u) Γ w ds n) else 0) = Ψ (update n j (three (n j) (nth n C.keyNo 6 + element (nth u) 0)
      (C.r * nth n C.keyNo 7 + element (nth u) 1) (element (nth u) 6 - F n (element (nth u) 0) (element (nth u) 1)))) := by
    rw [step]; exact if_congr (hV _ _ (near ..)) rfl rfl
  simp only [step']
  rw [Up.mean_comm, mean_mix j (fun c => c = 0 ∨ c = 1 ∨ c = 4)]
  refine congrArg _ (funext fun n => Eq.symm ?_)
  refine (mean_elements fun e => Ψ (update n j (three (n j) (_ + e 0) (_ + e 1) (e 6 - F n (e 0) (e 1))))).trans
    ((mean_shifts _ _ (F n) fun a b c => Ψ (update n j (three (n j) a b c))).trans (congrArg _ (funext fun y => ?_)))
  refine congrArg (fun x => Ψ (update n j x)) ?_
  funext c; fin_cases c <;> rfl
theorem fourth (st : C.at d = C.lag 4) (un : drew s C.no 4 = none) : avg (unif (Noise G)) (fun n => if V n then Φ (member s Γ w ds n) else 0) =
    avg (unif (Fin 128 → Twin)) fun u => avg (unif (Noise G)) fun n => if V n then Φ (member (Tags.after w s C d 4 u) Γ w ds n) else 0 := by
  have lt := good.no_lt hC
  have un5 := good.before hC hG (k := 4) (by decide) un
  have d3 := good.sent hC hG ht re (k := 3) (by decide) (st ▸ lag_lt (by decide) (by decide))
  let j : Fin G.maxRuns := ⟨C.no, lt⟩; let N := element (notes s C.no)
  let c (n : Noise G) := gapOf N (nth n C.keyNo 6) (nth n C.keyNo 7) C.r (element (C.l d) 0) (element (C.l d) 1) (nth n C.keyNo 6 + N 0)
    (C.r * nth n C.keyNo 7 + N 1) (recGap (nth n C.keyNo 6) (nth n C.keyNo 7) (Tags.first s C d))
  have step (u n) : member (Tags.after w s C d 4 u) Γ w ds n = member s Γ w ds (update n j (update (n j) 3 (c n + element (nth u) 4))) := by
    have near {y} : Near C.no n (update n j (update (n j) 3 y)) := near_one lt (by decide) y
    have off (m) (h : m < 2) : element (noted (C.t.receivers ≠ ∅) 4 C.r (errs s C d) (nth u)) m = 0 :=
      noted_off _ (by decide) _ _ _ (by omega) (by omega) (by simp; omega)
    obtain ⟨l0, l1⟩ := turned_l (d := d) hG (good.ok hC) ht (coin_noted ht (by decide) ..) (off 0 (by decide)) (off 1 (by decide))
    refine member_drawn hG good hC ht (by decide) un near un5 ?_ (mend_drawn (by decide) un5 _)
    rw [loc_drawn hG good hC ht re st (by decide) un (coin_noted ht (by decide) ..), loc_here hG good hC ht re st (by decide) near,
      drew_self, drew_else (by decide) (.inr (by decide)), drew_else (by decide) (.inr (by decide)), un, d3, un5, nth_set, nth_row lt, l0, l1,
      ← noted_at (C.t.receivers ≠ ∅) (k := 4) (.inr rfl) C.r (errs s C d) (nth u) (m := 4) (by simp)]
    exact locOf_four _ _ _ _ _ _ _ _ _ _ _ _ (cut_noted ..) (off 0 (by decide)) (off 1 (by decide)) fun h => fit_noted h (by decide) ..
  let Ψ (n : Noise G) := if V n then Φ (member s Γ w ds n) else 0
  have step' (u n) : (if V n then Φ (member (Tags.after w s C d 4 u) Γ w ds n) else 0) = Ψ (update n j (update (n j) 3 (c n + element (nth u) 4))) := by
    rw [step]; exact if_congr (hV _ _ (near_one lt (by decide) _)) rfl rfl
  simp only [step']
  rw [Up.mean_comm, mean_set j 3]
  refine congrArg _ (funext fun n => Eq.symm ?_)
  exact (mean_element 4 fun e => Ψ (update n j (update (n j) 3 (c n + e)))).trans
    (Up.mean_unif_add' (c n) fun y => Ψ (update n j (update (n j) 3 y)))
theorem fifth (nb : ¬ Rooty s Γ w ds) (st : C.at d = C.lag 5) (un : drew s C.no 5 = none) (miss : ∀ n, V n → ¬ Met s C d 5 n) :
    avg (unif (Noise G)) (fun n => if V n then Φ (member s Γ w ds n) else 0) =
    avg (unif (Fin 128 → Twin)) fun u => avg (unif (Noise G)) fun n => if V n then Φ (member (Tags.after w s C d 5 u) Γ w ds n) else 0 := by
  have lt := good.no_lt hC
  have p {k} (h1 : 1 ≤ k) (h : k < 5) : C.lag k < C.at d := st ▸ lag_lt h1 h
  have d3 := good.sent hC hG ht re (k := 3) (by decide) (p (by decide) (by decide))
  have d4 := good.sent hC hG ht re (k := 4) (by decide) (p (by decide) (by decide))
  have pr := (good.hid hC ht).prod (good.unstuck hC hG ht re enters_holds (p (by decide) (by decide)))
    (fit_of hG good hC ht re nb (p (by decide) (by decide)))
  let j : Fin G.maxRuns := ⟨C.no, lt⟩; let N := element (notes s C.no); let e := errs s C d
  let c (tk v₀ : Elt) := gapOf N tk v₀ C.r (element (C.l d) 0) (element (C.l d) 1) (tk + N 0) (C.r * v₀ + N 1) (recGap tk v₀ (Tags.first s C d))
  let x (n : Noise G) := xOf (nth n C.keyNo 6) (nth n C.keyNo 7) (Tags.first s C d) e C.r
  have hx (tk v₀) : C.y d + c tk v₀ = xOf tk v₀ (Tags.first s C d) e C.r := by
    refine x_eq tk v₀ C.r _ good.cut_first (mo := C.more) ?_ fun k hk => (good.noted.zero C hC ht).1 k (by simp at hk ⊢; omega)
    unfold Crowd.record; cases C.t <;> exact cut_cut ..
  let bad (n : Noise G) : Prop := Dirty4 e ∧ (x n).1 = 0 ∨ Dirty8 e ∧ (x n).2 = 0
  have step (u n) (hb : ¬ bad n) : member (Tags.after w s C d 5 u) Γ w ds n =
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
  let Ψ (n : Noise G) := if V n then Φ (member s Γ w ds n) else 0
  have law : avg (unif (Noise G)) Ψ = avg (unif (Noise G)) fun n => avg (unif Elt) fun z =>
      Ψ (update n j (update (n j) 2 (split (x n) (n j 2) z))) := by
    rw [mean_set j 2, mean_set j 2 fun n => avg (unif Elt) fun z => Ψ (update n j (update (n j) 2 (split (x n) (n j 2) z)))]
    refine congrArg _ (funext fun n => ?_)
    rw [← mean_split (x n)]
    refine congrArg _ (funext fun y => congrArg _ (funext fun z => ?_))
    have near : Near C.no n (update n j (update (n j) 2 y)) := near_one lt (by decide) y
    simp only [x, near.high _ (c := 6) (by decide), near.high _ (c := 7) (by decide), update_self, update_idem]
  refine law.trans ?_
  rw [Up.mean_comm (unif (Fin 128 → Twin))]
  refine congrArg _ (funext fun n => ?_)
  have same (y) : V n ↔ V (update n j (update (n j) 2 y)) := hV _ _ (near_one lt (by decide) y)
  by_cases hn : V n
  · simp only [if_pos hn, step _ n fun b => miss n hn (.inr ⟨rfl, b⟩), Ψ, if_pos ((same _).1 hn)]
    exact (mean_element 5 fun z => Φ (member s Γ w ds (update n j (update (n j) 2 (split (x n) (n j 2) z))))).symm
  · simp only [if_neg hn, Ψ, if_neg (mt (same _).2 hn), Up.mean_const]
end MoulinHelped.Adaptive.Rift
