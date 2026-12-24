import MoulinTables.Proof.Honest.Fresh
import MoulinTables.Proof.Honest.Run
import MoulinTables.Proof.Honest.Point
import MoulinTables.Proof.Honest.Pass
import MoulinTables.Proof.Verdict
import MoulinTables.Proof.Known
import MoulinTables.Proof.TableBounds
import MoulinCores.Proof.Rate.Spans
import Common.Threshold.Proof.Fixed

/-! # The rate of one attempt, from key generation on -/
noncomputable section
namespace MoulinTables
namespace Rate
open Common Common.KeyOnly Function Classical Honest
open Finset hiding image
open MoulinCores (Chal bits commitment)
open MoulinCores.Rate (law_le_of_fixed Spans keysSpan)
open scoped ENNReal
variable {p : Profile} {H : Bytes → Out} {key : Key} {C C' : Finset p.Party} {Q : ℕ} {v : Choices p}

attribute [local irreducible] Verifies chalAt sigAt Admitted Vault.Passes Brief Close
abbrev helped (v : Choices p) (y : Pair) : Choices p := { v with help := fun _ => y }
def sumsOf (A : Mat) (V : Vault p) (Y : Pair) : Sums := (modq Y.1 - (V.nonces 0).mask, modq Y.2 + A.app (V.nonces 0).mask)
theorem mean_stock (h1 : v.stock = 1) (F : List Sums × Vault p → ℝ≥0∞) :
    (mean (followers C (v.points 0)) fun y => mean (lawWith (fun x => beside H key (.inr x)) (stockCalls C (helped v y)) {}) F) =
      mean (filled key v) fun V => mean (whole C (v.points 0) (V.nonces 0).x) fun Y => F ([sumsOf key.1.2 V Y], V) := by
  have e (y : Pair) : mean (lawWith (fun x => beside H key (.inr x)) (stockCalls C (helped v y)) {}) F =
      mean (filled key v) fun V => mean (honest C (v.points 0) (V.nonces 0).x) fun z => F ([sumsOf key.1.2 V (∑ j, z j + y)], V) := by
    have two : List.range (2 * 1) = [0, 1] := rfl
    have one : List.range 1 = [0] := rfl
    simp only [stockCalls, h1, two, one, List.forM, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, mean_lawWith_call_seq, bind_map_left,
      mean_lawWith_pure, filled, mean_bind', mean_map', beside]
    iterate 5 refine congrArg _ (funext fun _ => ?_)
    simp only [Vault.answer, mean_bind', mean_pure', honest, sumsOf, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, modq_add]
    exact congrArg _ (funext fun z => by rw [sub_add_eq_add_sub, add_right_comm])
  simp only [e, whole, mean_bind, mean_map]
  exact mean_comm ..
theorem filled_shifts : ∀ V ∈ (filled key v).support, V.shifts = fun _ => none := by
  refine fun V hV => by_contra fun n => (mean_ind_eq_zero (filled key v) fun V => V.shifts ≠ fun _ => none).1 ?_ V hV n
  simp only [filled, Vault.answer, mean_bind', mean_map', mean_pure', ne_eq, not_true, ind_false, mean_const]

/-- The position of the one attempt, and its candidate of rank 0. -/
def spot (v : Choices p) (A : Mat) (s : Sums) : Position := ⟨0, v.commit A 0 s, 0⟩
/-- The output of the first list passes Verify. -/
def Won (H : Bytes → Out) (pk : PK) (msg : Bytes) (o : Outcome) : Prop := ∃ r ∈ o.first, Verifies H pk msg r.made
/-- The tests at the challenge of rank 0. -/
def Wins (H : Bytes → Out) (key : Key) (v : Choices p) (msg : Bytes) (r : List Sums × Vault p) (y : Plus) : Prop :=
  let l := v.first key.1.2 r.1 msg; let s := r.1.getD 0 0; let x := spot v key.1.2 s; let c := chalAt H key l x y 0
  r.2.shifts = (fun _ => none) ∧ Admitted c ∧ r.2.Passes key x c ∧ Verifies H key.pub.pk msg (sigAt H key r.2 l x y 0 s)
theorem run_wins (h : Runs C Q v key) (h1 : v.stock = 1) (msg msg' : Bytes) :
    mean (lawWith (fun x => beside H key (.inr x)) (stockCalls C v) {}) (fun r => mean (unif Plus) fun y => ind (Wins H key v msg r y)) ≤
      mean (honestRun C C' Q v H key msg msg') fun r => ind (Won H key.pub.pk msg r.1.1) := by
  rw [honestRun, Honest.fixed_serve, around_eq, mean_lawWith_serve, coordinate, mean_lawWith_seq]
  have k : lawWith (under (beside H key) (parties C C' Q)) (ask .key) ({}, {}) = PMF.pure (some key.pub, { key := some key.pub, keyed := True }, {}) := by
    rw [MoulinTables.ask, lawWith_call]
    simp only [under, parties, Book.step, if_false, lawWith_map, vault, lawWith_call, beside, Vault.answer, if_pos h.2.2.2.2.2.2.2.2]
    exact (PMF.map_comp ..).trans (PMF.pure_map ..)
  rw [k, mean_pure]
  obtain ⟨law, st⟩ := stock_run (w := beside H key) (C' := C') (k := key.pub) h.2.2.2.2.2.1 (fun a => (h.2.2.2.2.2.2.2.1 a).1)
    { key := some key.pub, keyed := True } {} ⟨rfl, fun _ _ => ⟨funext fun _ => by simp [free], rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩
  dsimp only
  rw [mean_lawWith_seq, ← law, mean_map]
  refine mean_mono _ fun ⟨sums, B, V⟩ hr => ?_
  have s : Stocked C v key.pub sums B := st _ hr
  by_cases new : V.shifts = fun _ => none
  swap; · simp [Wins, new]
  set l := v.first key.1.2 sums msg with hl
  refine le_of_le_of_eq ?_ (mean_lawWith_serve (beside H key) (parties C C' Q) _ B V fun r => ind (Won H key.pub.pk msg r.1.1))
  refine one_shift (x := (V.coins 0, l, 0)) (by rw [new]) fun G _ r hr => ind_mono fun ⟨_, adm, pass, ver⟩ => ?_
  rw [lawWith_serve, PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  have pos : l.positions = [spot v key.1.2 (sums.getD 0 0)] := by simp [hl, Choices.first, h1, spot]
  have len : v.plan.sum = l.positions.length := by simp [hl, Choices.first, h.2.2.2.2.2.2.1]
  have ch : Chosen H key G V l 0 (spot v key.1.2 (sums.getD 0 0)) 0 := ⟨by rw [pos]; rfl, firstRank_zero adm⟩
  refine All.bind (H := H) (key := key) (C := C) (C' := C') (Q := Q) (G := G) (g := Vault.answer key) (P := fun o _ => Won H key.pub.pk msg o)
    (serve_run (V := V) (ready_first h s msg) sums v.plan len) (fun o t ⟨_, sv⟩ => ?_) r hr
  rcases sv with ⟨i, a, -, c⟩ | ⟨-, a⟩ | ⟨i, done, x, j, a, -, -, b, c, -, -, -, rfl⟩
  · obtain rfl : i = 0 := by rw [pos] at a; simpa using a
    have c : pickAt H key G V l 0 = none := c
    rw [pickAt, ch.1, Option.bind_some, firstAdmitted_eq, ch.2] at c
    cases c
  · exact absurd (ch.pass.2 pass) (a 0 (by rw [pos]; simp)).1
  · obtain rfl : i = 0 := by rw [pos] at c; simp at c; omega
    obtain rfl : x = _ := Option.some.inj (a.1.symm.trans ch.1)
    obtain rfl : j = 0 := Option.some.inj (a.2.symm.trans ch.2)
    exact All.bind (M := fun _ _ => True) (fun _ _ => trivial) fun _ _ _ => .pure ⟨_, rfl, ver⟩

/-- The run under a key, with the last test. -/
def under' (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (key : Key) (msg msg' : Bytes) : P Prop := do
  let y ← sample (followers C (v.points 0))
  let r ← (around C C' Q (coordinate C (helped v y) msg msg')).serve (keeper key) {}
  match r.1.1.first with | some o => verify call key.pub.pk msg o.made | none => pure False
/-- The tests on values. -/
def Good (key : Key) (z : (Vault p × Pair × Plus) × Chal) : Prop :=
  Admitted z.2 ∧ z.1.1.Passes key ⟨0, 0, 0⟩ z.2 ∧ Brief z.1.2.1 ∧ Close key.pub.2 z.2 z.1.2.1
theorem at_key (h : Runs C Q v key) (h1 : v.stock = 1) (pr : p.Priced v.digits) (s1 : size key.2.1 ≤ 4) (s2 : size key.2.2 ≤ 4) (msg msg' : Bytes) :
    mean ballLaw (fun c => mean (values key C v) fun z => ind (Good key (z, c))) ≤
      mean (law (under' C C' Q v key msg msg') fun _ => none) ind + 1 / 2 ^ 60 := by
  let w (z : Vault p × Pair × Plus) : High := p.candidate key.1.2 (v.commit key.1.2 0 (sumsOf key.1.2 z.1 z.2.1)) z.2.2 0
  refine (probe_fresh key.pub.pk msg (values key C v) w (φ := fun z => ind (Good key z)) fun _ => ind_le_one _).trans (add_le_add_left ?_ _)
  refine (law_le_of_fixed _ _ _ ind 0 fun H => ?_).trans_eq (add_zero _)
  have e : mean (fixed H (under' C C' Q v key msg msg')) ind = mean (followers C (v.points 0)) fun y =>
      mean (honestRun C C' Q (helped v y) H key msg msg') fun r => ind (Won H key.pub.pk msg r.1.1) := by
    refine (mean_bind ..).trans (congrArg _ (funext fun y => ?_))
    refine (congrArg (mean · ind) (Threshold.Witness.fixed_bind H ((around C C' Q (coordinate C (helped v y) msg msg')).serve (keeper key) {}) _)).trans
      ((mean_bind ..).trans (congrArg _ (funext fun r => ?_)))
    unfold Won
    cases r.1.1.first with
    | none => exact (mean_pure ..).trans (by simp)
    | some o => exact (congrArg (mean · ind) (fixed_verify ..)).trans ((mean_pure ..).trans (by simp))
  rw [add_zero, fixed_probe, e]
  refine le_trans ?_ (mean_mono _ fun y _ => run_wins (v := helped v y) h h1 msg msg')
  refine le_of_le_of_eq ?_ (mean_stock h1 fun r => mean (unif Plus) fun y => ind (Wins H key v msg r y)).symm
  simp only [values, mean_joint]
  refine mean_mono _ fun V hV => mean_mono _ fun Y _ => mean_mono _ fun y _ => ind_mono fun g => ?_
  obtain ⟨a, b, c, d⟩ := g
  have e : chalAt H key (v.first key.1.2 [sumsOf key.1.2 V Y] msg) (spot v key.1.2 (sumsOf key.1.2 V Y)) y 0 =
      sampleInBall (H (commitment H key.pub.pk msg (w (V, Y, y)))) := by simp only [chalAt, hashAt, Choices.first, spot, w]
  dsimp only at a b c d
  rw [← e] at a b d
  simp only [Wins, List.getD_cons_zero]
  refine ⟨filled_shifts V hV, a, by simpa only [Vault.Passes, spot] using b, ?_⟩
  obtain ⟨ds, len, sum, com⟩ := forms h 0 (sumsOf key.1.2 V Y)
  exact verifies (V := V) (l := v.first key.1.2 [sumsOf key.1.2 V Y] msg) (x := spot v key.1.2 (sumsOf key.1.2 V Y)) s1 s2 (by rw [len]; exact pr.2.2) sum com c d
end Rate

open Common Common.KeyOnly Function Classical Rate
open MoulinCores (Chal bits)
open MoulinCores.Rate (Spans keysSpan)
open scoped ENNReal
theorem rate_of (pass : PassRate) : Rate := by
  intro p C C' Q v msg msg' runs h1 pr sh
  let W (key : Key) := mean (law (under' C C' Q v key (msg key.pub) (msg' key.pub)) fun _ => none) ind
  let L := ENNReal.ofReal 0.53 * mean ballLaw fun c => ind (Admitted c)
  have key (s : Pair) (hs : s ∈ Stock.key.support) (test : KeyTest s) (sp : Spans s.1) :
      L ≤ mean (unif (Rho × Mat)) (fun a => W (a, s)) + 1 / 2 ^ 60 := by
    have short := Stock.key_short hs
    rw [← mean_add_const]
    refine le_trans ?_ (mean_mono _ fun a _ => at_key (key := (a, s)) (runs _ test) h1 pr short.1 short.2 _ _)
    rw [mean_comm]
    simp only [L, ← mean_mul]
    refine mean_mono _ fun c hc => ?_
    by_cases adm : Admitted c
    swap; · simp [ind_neg adm]
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
    have fit := fit_sampleInBall o adm
    obtain ⟨ok, -, -, -, -, -, -, sums, -⟩ := runs (0, s) test
    have far := close_often ok (sums 0).1 sh pr fit
    rw [← keysSpan.2 s sp, mean_map] at far
    have far' : mean (unif (Rho × Mat)) (fun a => mean (drawn C (v.points 0)) fun z => ind ¬ Close (image a.2 s) (sampleInBall o) z.2) ≤ .ofReal 0.00002 := by
      rw [mean_unif_prod]; simpa only [mean_const] using far
    have good := le_mean (unif (Rho × Mat)) fun a _ => values_good (a, s) C v pass ok (sums 0).1 sh pr short.1 short.2 test fit
    rw [mean_add] at good
    simp only [ind_true, mul_one, Good, adm, true_and]
    refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (le_trans ?_ (good.trans (add_le_add_right far' _)))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have e : law (passes C C' Q v msg msg') (fun _ => none) True = mean Stock.key fun s => mean (unif (Rho × Mat)) fun a => W (a, s) := by
    rw [← mean_ind_true, mean_comm]
    exact (mean_bind ..).trans (by simp only [ideal, mean_bind', mean_pure']; rfl)
  have L1 : L ≤ 1 := mul_le_one' (ENNReal.ofReal_le_one.2 (by norm_num)) (mean_ind_le_one ..)
  have main : L * mean Stock.key (fun s => ind (KeyTest s)) ≤ law (passes C C' Q v msg msg') (fun _ => none) True + 1 / 2 ^ 20 := by
    rw [e, ← mean_mul]
    refine (mean_le_add_bad (B := fun s => ¬ Spans s.1) (g' := fun s => mean (unif (Rho × Mat)) (fun a => W (a, s)) + 1 / 2 ^ 60) _
      (fun _ => mul_le_one' L1 (ind_le_one _)) fun s hs sp => ?_).trans ?_
    · by_cases test : KeyTest s
      · rw [ind_pos test, mul_one]; exact key s hs test (not_not.1 sp)
      · simp [ind_neg test]
    · rw [mean_add_const, add_assoc]
      refine add_le_add_right ((add_le_add_right keysSpan.1 _).trans ?_) _
      simp only [← Smoothing.ofReal_half_pow]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h := toReal_le_add (PMF.apply_ne_top _ _) (by simp) main
  simp only [L, ENNReal.toReal_mul, mean_ind] at h
  rw [ENNReal.toReal_ofReal (by norm_num), ← Smoothing.ofReal_half_pow, ENNReal.toReal_ofReal (by positivity)] at h
  rw [MoulinCores.Join.bits_ofNat, sub_le_iff_le_add, mul_right_comm]
  exact h
theorem rate : Rate := rate_of (passRate_of (verdict coinTail knownErrors) knownErrors shifts tableBounds)

end MoulinTables
