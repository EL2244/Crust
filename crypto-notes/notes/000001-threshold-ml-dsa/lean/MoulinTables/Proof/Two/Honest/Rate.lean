import MoulinTables.Proof.Two.Honest.Noise
import MoulinTables.Proof.Two.Honest.Run
import MoulinTables.Proof.Honest.Rate

/-! # The rate of one attempt in two rounds, from key generation on -/
noncomputable section
namespace MoulinTables.Two
namespace Rate
open Common Common.KeyOnly Function Classical Honest
open Finset hiding image
open MoulinCores (Chal bits commitment)
open MoulinCores.Rate (law_le_of_fixed Spans keysSpan)
open MoulinTables.Rate (joint mean_joint Brief Close Verifies verifies fixed_verify probe_fresh fixed_probe)
open MoulinTables.Honest (enter enter_apply firstRank_zero)
open scoped ENNReal
variable {p : Profile} {α : Type} {H : Bytes → Out} {key : Key}

/-- A bound under each function for the shifts that reads one new value of it holds in the mean over this value. -/
theorem one_shift {c : Code p α} {V : Vault p} {x} (hx : V.shifts x = none) {φ : α × Vault p → ℝ≥0∞} {ψ : Plus → ℝ≥0∞}
    (h : ∀ G, Ext G V → ∀ r ∈ (lawWith (guided H key G) c V).support, ψ (G x) ≤ φ r) : mean (unif Plus) ψ ≤ mean (lawWith (beside H key) c V) φ := by
  induction c generalizing V with
  | ret a =>
    refine (mean_le _ fun y _ => ?_).trans (Eq.ge (mean_pure _ _))
    have := h (update (fun z => (V.shifts z).getD 0) x y) (fun z u e => by rw [update_of_ne (by rintro rfl; simp [hx] at e)]; simp [e]) (a, V)
      ((PMF.mem_support_pure_iff _ _).2 rfl)
    rwa [update_self] at this
  | draw l k ih =>
    exact (le_mean _ fun b hb => ih b hx fun G e r hr => h G e r ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩)).trans (mean_bind ..).ge
  | ask y k ih =>
    have step (z) (hz : z ∈ (beside H key y V).support) (G) (e : Ext G z.2) (r) (hr : r ∈ (lawWith (guided H key G) (k z.1) z.2).support) :
        ψ (G x) ≤ φ r := by
      rcases plus_or (H := H) (key := key) y with ⟨κ, l, i, rfl⟩ | o
      · obtain ⟨a, b⟩ := plus_mem.1 hz
        have g : G (κ, l, i) = z.1 := e _ _ (by rw [b]; simp [enter_apply])
        refine h G (fun w u hw => ?_) r ((PMF.mem_support_bind_iff _ _ _).2 ⟨z, (PMF.mem_support_pure_iff _ _).2 (Prod.ext g.symm (by rw [b, draw, g])), hr⟩)
        by_cases e' : w = (κ, l, i)
        · subst e'; exact g.trans (a u hw)
        · exact e w u (by rw [b]; simpa [enter_apply, e'] using hw)
      · exact h G (fun w u hw => e w u ((o V).2 z hz ▸ hw)) r ((PMF.mem_support_bind_iff _ _ _).2 ⟨z, ((o V).1 G).symm ▸ hz, hr⟩)
    refine le_trans ?_ (mean_bind ..).ge
    by_cases hit : y = .inr (.plus x.1 x.2.1 x.2.2)
    · subst hit
      have e : beside H key (.inr (.plus x.1 x.2.1 x.2.2)) V = (unif Plus).map fun u => (u, { V with shifts := enter V.shifts x u }) := by
        show PMF.map _ (lookUp V.shifts x) = _
        rw [lookUp, hx]; exact PMF.map_comp ..
      have step' (u : Plus) := step (u, { V with shifts := enter V.shifts x u }) (e ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨u, PMF.mem_support_uniformOfFintype _, rfl⟩)
      rw [e, mean_map]
      refine mean_mono _ fun u _ => le_mean _ fun r hr => ?_
      obtain ⟨G, g, hr⟩ := mem_guided.1 hr
      have := step' u G g r hr
      rwa [g x u (by simp [enter_apply])] at this
    · refine le_mean _ fun z hz => ih z.1 ?_ (step z hz)
      rcases plus_or (H := H) (key := key) y with ⟨κ, l, i, rfl⟩ | o
      · rw [(plus_mem.1 hz).2]; simp only [enter_apply, hx]; exact if_neg fun e => hit (by rw [e])
      · rw [(o V).2 z hz, hx]

section Values
variable (C : Finset p.Party) (v : Choices p) (key)
/-- The vault after two coins and an attempt. -/
def filled : PMF (Vault p) := do
  let V ← Vault.answer key (.coin 0) {}; let V ← Vault.answer key (.coin 1) V.2
  (·.2) <$> Vault.answer key (.attempt 0 (v.pieces 0)) V.2
/-- The vault, the sum of all noises and the shift. -/
def values : PMF (Vault p × Pair × Plus) := joint (filled key v) fun V => joint (whole C (v.points 0) (V.attempts 0).x) fun _ => unif Plus
theorem filled_nonce (φ : Pair → ℝ≥0∞) : mean (filled key v) (fun V => φ (V.attempts 0).x) = mean p.row.table φ := by
  simp only [filled, Vault.answer, mean_bind', mean_map', mean_pure', update_self, mean_const]
/-- The bound on the chance of a pass. -/
def least (p : Profile) : ℝ := 0.99 * Real.exp (-p.row.level - widest p.row p.seeds p.digit)
theorem filled_passes (pass : PassRate) (ok : p.Ok) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (hk : KeyTest key.2) {c : Chal} (hc : Fit c) :
    1 / 3 ≤ least p ∧ .ofReal (least p) ≤ mean (filled key v) fun V => ind (V.Passes ⟨0, 0, 0⟩ c) := by
  obtain ⟨a, this⟩ := pass p key c (v.pieces 0) ok h1 h2 hk hc
  rw [← mean_ind] at this
  refine ⟨a, ?_⟩
  simp only [filled, Vault.answer, mean_bind', mean_map', mean_pure', Vault.Passes, update_self, mean_const] at this ⊢
  exact this
theorem values_good (pass : PassRate) (ok : p.Ok) {δ : ℝ} (d₀ : 0 ≤ δ) (d₁ : δ ≤ 1 / 3)
    (b : mean (drawn C (v.points 0)) (fun z => ind ¬ Brief z.2) ≤ .ofReal δ)
    (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (hk : KeyTest key.2) {c : Chal} (hc : Fit c) :
    .ofReal (least p - δ) ≤ mean (values key C v) (fun z => ind (z.1.Passes ⟨0, 0, 0⟩ c ∧ Brief z.2.1 ∧ Close key.pub.2 c z.2.1)) +
      mean (drawn C (v.points 0)) fun z => ind ¬ Close key.pub.2 c z.2 := by
  have of (φ : Pair → ℝ≥0∞) : mean (values key C v) (fun z => φ z.2.1) = mean (drawn C (v.points 0)) fun z => φ z.2 := by
    simp only [values, mean_joint, mean_const]
    exact filled_nonce key v fun x => mean (whole C (v.points 0) x) φ
  have l := (filled_passes key v pass ok h1 h2 hk hc).1
  have a : .ofReal (least p) ≤ mean (values key C v) fun z => ind (z.1.Passes ⟨0, 0, 0⟩ c) := by
    simp only [values, mean_joint, mean_const]; exact (filled_passes key v pass ok h1 h2 hk hc).2
  rw [← of fun Y => ind ¬ Brief Y] at b
  rw [← of fun Y => ind ¬ Close key.pub.2 c Y, ← mean_add]
  refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (le_trans ?_ (add_le_add_right b _))
  rw [← ENNReal.ofReal_add (by linarith) d₀, ← mean_add]
  refine (ENNReal.ofReal_le_ofReal (by linarith)).trans (a.trans (mean_mono _ fun z _ => ?_))
  refine (ind_mono fun h => ?_).trans ((ind_or_le _ _).trans (add_le_add_left (ind_or_le _ _) _))
  exact (Classical.em _).elim (fun b => .inl ((Classical.em _).imp_left fun g => ⟨h, b, g⟩)) .inr

end Values
variable {C C' : Finset p.Party} {Q : ℕ} {v : Choices p}

attribute [local irreducible] Verifies chalAt sigAt Admitted Vault.Passes Brief MoulinTables.Rate.Close
abbrev helped (v : Choices p) (y : Pair) : Choices p := { v with help := fun _ => y }
def sumsOf (A : Mat) (V : Vault p) (Y : Pair) : Sums := (modq Y.1 - (V.attempts 0).mask, modq Y.2 + A.app (V.attempts 0).mask)
theorem mean_stock (h1 : v.stock = 1) (F : List Sums × Vault p → ℝ≥0∞) :
    (mean (followers C (v.points 0)) fun y => mean (lawWith (fun x => beside H key (.inr x)) (stockCalls C (helped v y)) {}) F) =
      mean (filled key v) fun V => mean (whole C (v.points 0) (V.attempts 0).x) fun Y => F ([sumsOf key.1.2 V Y], V) := by
  have e (y : Pair) : mean (lawWith (fun x => beside H key (.inr x)) (stockCalls C (helped v y)) {}) F =
      mean (filled key v) fun V => mean (honest C (v.points 0) (V.attempts 0).x) fun z => F ([sumsOf key.1.2 V (∑ j, z j + y)], V) := by
    have one : List.range 1 = [0] := rfl
    simp only [stockCalls, h1, one, List.forM, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, mean_lawWith_call_seq, bind_map_left,
      mean_lawWith_pure, filled, mean_bind', mean_map', Honest.beside]
    iterate 3 refine congrArg _ (funext fun _ => ?_)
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
  let l := v.from key.1.2 r.1 v.signers msg 0 0; let s := r.1.getD 0 0; let x := spot v key.1.2 s; let c := chalAt H key l x y 0
  r.2.shifts = (fun _ => none) ∧ Admitted c ∧ r.2.Passes x c ∧ Verifies H key.pub.pk msg (sigAt H key r.2.masks l x y 0 s)
theorem run_wins (h : Runs C Q v key) (h1 : v.stock = 1) (msg msg' : Bytes) :
    mean (lawWith (fun x => beside H key (.inr x)) (stockCalls C v) {}) (fun r => mean (unif Plus) fun y => ind (Wins H key v msg r y)) ≤
      mean (honestRun C C' Q v H key msg msg') fun r => ind (Won H key.pub.pk msg r.1.1) := by
  rw [honestRun, Honest.fixed_serve, around_eq, mean_lawWith_serve, coordinate, mean_lawWith_seq]
  have k : lawWith (under (beside H key) (parties C C' Q)) (ask .key) ({}, {}) = PMF.pure (some key.pub, { key := some key.pub, keyed := True }, {}) := by
    rw [Two.ask, lawWith_call]
    simp only [under, parties, Book.step, if_false, lawWith_map, vault, lawWith_call, Honest.beside, Vault.answer, if_pos h.2.2.2.2.2.2.2.2]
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
  set l := v.from key.1.2 sums v.signers msg 0 0 with hl
  refine le_of_le_of_eq ?_ (mean_lawWith_serve (beside H key) (parties C C' Q) _ B V fun r => ind (Won H key.pub.pk msg r.1.1))
  refine one_shift (x := (V.coins 0, l, 0)) (by rw [new]) fun G _ r hr => ind_mono fun ⟨_, adm, pass, ver⟩ => ?_
  rw [lawWith_serve, PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  have pos : l.positions = [spot v key.1.2 (sums.getD 0 0)] := by simp [hl, Choices.from, h1, spot]
  have len : v.plan.sum = l.positions.length := by simp [hl, Choices.from, h.2.2.2.2.2.2.1]
  have ch : Chosen H key G V l 0 (spot v key.1.2 (sums.getD 0 0)) 0 := ⟨by rw [pos]; rfl, firstRank_zero adm⟩
  refine All.bind (H := H) (key := key) (C := C) (C' := C') (Q := Q) (G := G) (g := Vault.answer key) (P := fun o _ => Won H key.pub.pk msg o)
    (serve_run (V := V) (ready_first h s msg) sums v.plan len) (fun o t ⟨_, sv⟩ => ?_) r hr
  rcases sv with ⟨i, a, -, c⟩ | ⟨-, a⟩ | ⟨i, x, j, a, -, -, -, -, -, rfl⟩
  · obtain rfl : i = 0 := by rw [pos] at a; simpa using a
    have c : pickAt H key G V l 0 = none := c
    rw [pickAt, ch.1, Option.bind_some, firstAdmitted_eq, ch.2] at c
    cases c
  · exact absurd (ch.pass.2 pass) (a 0 (by rw [pos]; simp)).1
  · obtain rfl : i = 0 := by have := (List.getElem?_eq_some_iff.1 a.1).1; rw [pos] at this; simpa using this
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
  Admitted z.2 ∧ z.1.1.Passes ⟨0, 0, 0⟩ z.2 ∧ Brief z.1.2.1 ∧ Close key.pub.2 z.2 z.1.2.1
theorem at_key (h : Runs C Q v key) (h1 : v.stock = 1) (pr : digitError v.digits p.T₂ ≤ 36000) (s1 : size key.2.1 ≤ 4) (s2 : size key.2.2 ≤ 4) (msg msg' : Bytes) :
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
  have e : chalAt H key (v.from key.1.2 [sumsOf key.1.2 V Y] v.signers msg 0 0) (spot v key.1.2 (sumsOf key.1.2 V Y)) y 0 =
      sampleInBall (H (commitment H key.pub.pk msg (w (V, Y, y)))) := by simp only [chalAt, hashAt, Choices.from, spot, w]
  dsimp only at a b c d
  rw [← e] at a b d
  simp only [Wins, List.getD_cons_zero]
  refine ⟨filled_shifts V hV, a, by simpa only [Vault.Passes, spot] using b, ?_⟩
  obtain ⟨ds, len, sum, com⟩ := forms h 0 (sumsOf key.1.2 V Y)
  exact verifies (V := V.masks) (l := v.from key.1.2 [sumsOf key.1.2 V Y] v.signers msg 0 0) (x := spot v key.1.2 (sumsOf key.1.2 V Y)) s1 s2 (by rw [len]; exact pr) sum com c d
end Rate

open Common Common.KeyOnly Function Classical Rate
open MoulinCores (Chal bits)
open MoulinCores.Rate (Spans keysSpan)
open MoulinTables.Rate (Close)
open scoped ENNReal
/-- The rate, where the response is long with a chance of at most `δ`. -/
theorem rate_under (pass : PassRate) (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (msg msg' : Public → Bytes)
    (runs : ∀ key, KeyTest key.2 → Runs C Q v key) (h1 : v.stock = 1) (sh : (v.points 0).Shared C)
    (cap : p.row.step₂ ^ 2 * p.row.v₂ + p.T₂ * p.dev.2 ^ 2 ≤ 18760 ^ 2) (pr : digitError v.digits p.T₂ ≤ 36000) {δ ε : ℝ} (d₀ : 0 ≤ δ) (d₁ : δ + 0.001 ≤ ε)
    (d₂ : ε ≤ 1 / 3) (b : p.Ok → (v.points 0).Sums C 0 → mean (drawn C (v.points 0)) (fun z => ind ¬ MoulinTables.Rate.Brief z.2) ≤ .ofReal δ) :
    1 / 3 ≤ least p ∧ (least p - ε) * keyShare * challengeShare - bits 20 ≤ Pr (passes C C' Q v msg msg') := by
  have t₀ : KeyTest 0 := by simp [KeyTest, gram, cross, MoulinCores.sideSquares, Negacyclic.mul, Negacyclic.elt]
  obtain ⟨third, most⟩ := pass p (0, 0) 0 0 (runs (0, 0) t₀).1 (by simp [size]) (by simp [size]) t₀
    ⟨by simp [Admitted, MoulinCores.sideSquares, Negacyclic.mul], by simp, by simp⟩
  replace third : 1 / 3 ≤ least p := third
  replace most : least p ≤ 1 := ENNReal.ofReal_le_one.1 (most.trans (mean_ind _ _ ▸ mean_ind_le_one ..))
  refine ⟨third, ?_⟩
  let W (key : Key) := mean (law (under' C C' Q v key (msg key.pub) (msg' key.pub)) fun _ => none) ind
  let L := ENNReal.ofReal (least p - ε) * mean ballLaw fun c => ind (Admitted c)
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
    have far := close_often ok (sums 0).1 sh cap fit
    rw [← keysSpan.2 s sp, mean_map] at far
    have far' : mean (unif (Rho × Mat)) (fun a => mean (drawn C (v.points 0)) fun z => ind ¬ Close (image a.2 s) (sampleInBall o) z.2) ≤ .ofReal 0.00002 := by
      rw [mean_unif_prod]; simpa only [mean_const] using far
    have good := le_mean (unif (Rho × Mat)) fun a _ => values_good (a, s) C v pass ok d₀ (by linarith) (b ok (sums 0).1) short.1 short.2 test fit
    rw [mean_add] at good
    simp only [ind_true, mul_one, Good, adm, true_and]
    refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (le_trans ?_ (good.trans (add_le_add_right far' _)))
    rw [← ENNReal.ofReal_add (by linarith) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have e : law (passes C C' Q v msg msg') (fun _ => none) True = mean Stock.key fun s => mean (unif (Rho × Mat)) fun a => W (a, s) := by
    rw [← mean_ind_true, mean_comm]
    exact (mean_bind ..).trans (by simp only [ideal, mean_bind', mean_pure']; rfl)
  have L1 : L ≤ 1 := mul_le_one' (ENNReal.ofReal_le_one.2 (by linarith)) (mean_ind_le_one ..)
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
  rw [ENNReal.toReal_ofReal (by linarith), ← Smoothing.ofReal_half_pow, ENNReal.toReal_ofReal (by positivity)] at h
  rw [MoulinCores.Join.bits_ofNat, sub_le_iff_le_add, mul_right_comm]
  exact h
theorem rate_of (pass : PassRate) : Rate := fun p C C' Q v msg msg' runs h1 pr sh => by
  have := rate_under pass p C C' Q v msg msg' runs h1 sh pr.2.1 pr.2.2 (δ := 0.022) (ε := 0.023) (by norm_num) (by norm_num) (by norm_num)
    fun ok sums => brief_often ok sums sh pr
  exact ⟨show _ ≤ least p - 0.023 by linarith [this.1], this.2⟩
theorem rateWide_of (pass : PassRate) : RateWide := fun p C C' Q v msg msg' runs h1 pr sh => by
  have := rate_under pass p C C' Q v msg msg' runs h1 sh pr.2.1 pr.2.2 (δ := 0.105) (ε := 0.106) (by norm_num) (by norm_num) (by norm_num)
    fun ok sums => brief_wide ok sums sh pr
  exact ⟨show _ ≤ least p - 0.106 by linarith [this.1], this.2⟩

end MoulinTables.Two
