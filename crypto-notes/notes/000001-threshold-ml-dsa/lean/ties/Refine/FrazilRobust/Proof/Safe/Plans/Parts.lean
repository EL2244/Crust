import Refine.FrazilRobust.Proof.Safe.Plans.Gates
/-! # The nonces and the kits of a slot -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
open Refine.Frazil (Script.source Script.given Script.low Script.keep Script.keepUnder Script.opens Script.output Script.readyAt Script.word Script.vec
  Script.linear)
open frazil.batch (Builder Lift Kits)
open Refine.Frazil.Batch (Builds call gates fair newLift newLifts under digitForms Bare)
open Refine.Frazil.Tables (vector slice close)
open Refine.Frazil.Joined (depth SteadyTo FormRel FormUpto Upto Form.Small Form.Named Lively digitsOf)
set_option maxRecDepth 8000
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.tables (Constants Table)
open Refine.Frazil (ringBits cells rowOf)
open Refine.Frazil.Joined (alias_ok' rows_ok' verdicts_ok')
variable {p : Profile} {κ : Constants} {o : Order} {b : Builder} {n k U : ℕ}
abbrev AGo := CGo fun _ => True
theorem CGo.all {J a w b b'} (g : CGo J a w b b') : AGo a w b b' := g.weaken (fun _ _ => trivial) le_rfl le_rfl
theorem upto_zero (m j : ℕ) : Upto 0 ((List.replicate m 0).take j) ∧ Upto 0 ((List.replicate m 0).drop j) :=
  ⟨fun _ h => (List.eq_of_mem_replicate (List.mem_of_mem_take h)).le, fun _ h => (List.eq_of_mem_replicate (List.mem_of_mem_drop h)).le⟩
/-- The wires and replies of the kits of a slot on k lanes. -/
structure KitAt (P : Plan) (k : ℕ) (l : Kits) : Prop where
  covered : IsWire P l.covered.val (.Z 22#usize) k ∧ (node P l.covered.val).op = .Given ∧ IsShown P l.shown.val (.Z 22#usize) k
  lifts : 1 ≤ (node P l.covered.val).ready.val ∧ ∀ a ∈ l.circle.val ++ l.low.val, Lft P k (node P l.covered.val).ready.val a
  verdicts : ∀ w ∈ l.verdicts.val, IsWire P w.val .Bit k ∧ (node P w.val).op = .Shown
theorem Grows.kit {P P' l} (g : Grows P P') (h : KitAt P k l) : KitAt P' k l :=
  ⟨⟨g.isWire h.covered.1, (g.op h.covered.1.1).trans h.covered.2.1, g.isShown h.covered.2.2⟩,
    (g.ready h.covered.1.1).symm ▸ ⟨h.lifts.1, fun a m => g.lft (h.lifts.2 a m)⟩,
    fun w m => ⟨g.isWire (h.verdicts w m).1, (g.op (h.verdicts w m).1.1).trans (h.verdicts w m).2⟩⟩

variable (E : Engine) (W : Words64) (k0 : 0 < k) (hU : k + 1024 = U)
include E W k0 hU
theorem fair_go' (count : ℕ) (h : CSt b n) (hn : n + count * (2 * U) < 2 ^ 31) : fair count k b ⦃ x b' =>
    CSt b' (n + count * (2 * U)) ∧ SGo 0 0 b b' ∧ List.Forall₂ (Bits k b') x (List.replicate count 0) ⦄ := by
  simpa [fair] using fair_go E W k0 hU (List.range count) h (by simpa)
theorem digitForms_go {T : Table} {w : ℕ} (fit : Frazil.Tables.Fit T w) (w5 : w ≤ 5) {bits : List Wire} (h : CSt b n) (hn : n + 1200 * U < 2 ^ 31)
    (hb : List.Forall₂ (Bits k b) bits (List.replicate (w + T.bits.val) 0)) :
    digitForms T w bits b ⦃ y b' => CSt b' (n + 1200 * U) ∧ SGo (96 * (k + 8)) 0 b b' ∧ (∃ s, List.Forall₂ (FormRel (Bits k b')) y s ∧ ∀ t ∈ s, FormUpto 67 t) ∧
      y.length = w ∧ (∀ t ∈ y, Form.Small 1 t) ∧ (Lively T w (digitsOf w) → ∀ t ∈ y, Form.Named t) ⦄ := by
  have len : bits.length = w + T.bits.val := by simpa using hb.length_eq
  have e : (bits.take w).length = w := by simp [len]
  have big : 2 ^ w ≤ 32 := Nat.pow_le_pow_right (n := 2) (by norm_num) w5
  have c2 : (5 * 2 ^ w + 1000 + 2 * w) * U ≤ 1200 * U := Nat.mul_le_mul_right _ (by omega)
  have a := alias_ok' (steady' E W k0 hU) (c := (b, 0)) T (digitsOf w) h (by rw [e, List.length_map, List.length_range]; omega)
    (List.forall₂_take w hb) (List.forall₂_drop w hb) (e.symm ▸ fit) (by simp [len]) (upto_zero _ _).1 (upto_zero _ _).2 (by omega)
  simp only [e, List.length_map, List.length_range] at a
  have := fit.bits
  exact counted_go ((alias_count gates T _ _ _).le (by rw [e]; omega)) _ (spec_mono a fun ⟨_, _⟩ t =>
    ⟨t.1.mono (by omega), t.2.1, ⟨_, t.2.2.1, t.2.2.2.2.2.2⟩, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1⟩)
theorem part_go (hk : frazil.tables.constants p.row = ok κ) {a : ℕ} (ha : a < 2) (h : CSt b n) (hn : n + 1500 * U < 2 ^ 31) :
    Frazil.Batch.part p κ o a k b ⦃ r b' => CSt b' (n + 1500 * U) ∧ AGo (101 * (k + 8)) ((5 + a) * k) b b' ∧
      (∀ l ∈ r.1, Lft b'.program.plan k r.2 l) ∧ b'.program.plan.lines.val ≠ [] ⦄ := by
  obtain ⟨fit, rows⟩ := Frazil.Batch.cell_facts (Frazil.Batch.shaped hk) ha
  have hb64 := fit.bits
  have r4 := rows.2.2.2.1
  have rb := Frazil.Proof.ringBits_le p
  have ra : 16 ≤ ringBits p a ∧ ringBits p a ≤ 19 := by interval_cases a <;> omega
  have c1 : (4 + a + (κ.cells.val[a]!).bits.val) * (2 * U) ≤ 138 * U := by nlinarith
  have c2 : (4 + a) * (7 * U) ≤ 35 * U := by nlinarith
  have c3 : (4 + a) * ((16 + 5) * U) ≤ 105 * U := by nlinarith
  have c4 : (4 + a) * (k + 8) ≤ 5 * (k + 8) := Nat.mul_le_mul_right _ (by omega)
  unfold Frazil.Batch.part
  dsimp only
  refine then_spec (fair_go' E W k0 hU _ h (by omega)) fun bits b1 ⟨s1, g1, r1⟩ => ?_
  refine then_spec (newLifts_go E W k0 hU (by omega) s1 (by omega)) fun lifts b2 ⟨s2, g2, l2, r2, nd⟩ => ?_
  refine then_spec (newLift_go E W k0 hU (by omega) s2 (by omega)) fun sign b3 ⟨s3, g3, r3, t3, new, ln⟩ => ?_
  have hb := r1.imp (S := Bits k b3) fun _ _ => (g2.trans g3).1.live
  have len : bits.length = 4 + a + (κ.cells.val[a]!).bits.val := by simpa using hb.length_eq
  refine then_spec (P := fun y d => CSt d (n + 1380 * U) ∧ SGo (96 * (k + 8)) 0 b3 d ∧ (∃ s, List.Forall₂ (FormRel (Bits k d)) y s ∧ ∀ t ∈ s, FormUpto 67 t) ∧
    y.length = 4 + a ∧ ∀ t ∈ y, Form.Small 16 t) ?_ fun forms b4 ⟨s4, g4, ⟨s, r4, u4⟩, l4, m4⟩ => ?_
  · split
    · exact spec_mono (digitForms_go E W k0 hU fit (by omega) s3 (by omega) hb) fun ⟨_, _⟩ t =>
        ⟨t.1.mono (by omega), t.2.1, t.2.2.1, t.2.2.2.1, fun x hx => ⟨(t.2.2.2.2.1 x hx).1.trans (by omega), (t.2.2.2.2.1 x hx).2⟩⟩
    · have e : (bits.take (4 + a - 1)).length = 4 + a - 1 := by rw [List.length_take]; omega
      have big : 2 ^ (4 + a - 1) ≤ 16 := by interval_cases a <;> norm_num
      exact counted_go ((rows_count gates _ _ _).le (by rw [e, List.length_drop]; omega)) _ (spec_mono (rows_ok' (steady' E W k0 hU) (c := (b3, 0)) _ s3 (by omega)
        (List.forall₂_take _ hb) (List.forall₂_drop _ hb) (by omega) (by rw [List.length_drop]; omega) (upto_zero _ _).1 (upto_zero _ _).2 (by omega))
        fun ⟨y, d⟩ ⟨s, g, r, l, m, u⟩ => ⟨s.mono (by omega), g, ⟨_, r, fun t ht => ⟨fun a ha => ((u t ht).1 a ha).imp (·.trans (by omega)) (·.trans (by omega)),
          fun a ha => ((u t ht).2 a ha).trans (by omega)⟩⟩, by rw [l, e]; omega, m⟩)
  obtain ⟨m, z1, z2, z4⟩ := g4.unused r3 id
  refine then_spec (call_go (f := fun _ => Script.low sign.drawn) (J := (sign.drawn = ·)) s4.2
    (low_go E W s4.1 z1 z2 k0 z4.2.1 (K := U) (by omega) (by omega))) fun w b5 ⟨s5, g5, r5⟩ => ?_
  have tk : (lifts ++ [sign]).take forms.length = lifts := by rw [l4, ← l2]; simp
  have g35 := g4.all.trans g5.all
  refine spec_mono (under_go E W k0 hU 16 (y := some 0) (r₀ := 67) (by omega) (by simp) s5 (by rw [l4]; omega) (r4.imp fun _ _ => g5.form) (.some r5)
    (fun t ht => ⟨m4 t ht, .inr rfl⟩) u4 (tk.symm ▸ fun l hl => g5.unused ((g3.trans g4).unused (r2 l hl).1 id) fun q => ?_) (tk.symm ▸ nd)
    fun l hl => (List.mem_append.1 hl).elim (fun hl => (g3.all.trans g35).1.grows.lft (r2 l hl).2.1) fun hl => List.eq_of_mem_singleton hl ▸ g35.1.grows.lft t3)
    fun ⟨r, b6⟩ ⟨s6, g6, _, _, a2⟩ => ?_
  · have := (r2 l hl).2.1.1.1
    rw [q] at new; omega
  · rw [l4] at s6 g6
    exact ⟨s6.mono (by omega), ((((g1.trans g2).trans g3).all.trans g35).trans g6.all).le (by omega) (by rw [show 5 + a = 4 + a + 1 by omega, Nat.succ_mul]; omega), a2,
      (g35.trans g6.all).1.lines (ln (by omega))⟩
theorem digits_go (l : List (Table × ℕ)) : ∀ {lifts : List Lift} {b : Builder} {n : ℕ}, CSt b n → n + l.length * (1400 * U) < 2 ^ 31 →
    (∀ x ∈ l, Frazil.Tables.Fit x.1 x.2 ∧ x.2 ≤ 5 ∧ Lively x.1 x.2 (digitsOf x.2)) → (∀ x ∈ lifts, Unused b.program k x ∧ Lft b.program.plan k 0 x) →
    (drawns lifts).Nodup → Frazil.Batch.digits k l lifts b ⦃ r b' => CSt b' (n + l.length * (1400 * U)) ∧
      CGo (· ∈ drawns lifts) (l.length * (101 * (k + 8))) 0 b b' ∧ (r.2 ≤ 68 ∧ r.2 ≤ top b'.program.plan ∧ (l ≠ [] → lifts ≠ [] → 1 ≤ r.2)) ∧
      r.1.length = lifts.length ∧ ∀ x ∈ r.1, Lft b'.program.plan k r.2 x ⦄ := by
  induction l with
  | nil => exact fun h _ _ hl _ => .ret ⟨by simpa using h, (CGo.refl _ _).le (Nat.zero_le _) le_rfl, by simp, rfl, fun x m => (hl x m).2⟩
  | cons T l ih =>
    obtain ⟨T, w⟩ := T
    intro lifts b n h hn hx hl nd
    obtain ⟨fit, w5, live⟩ := hx (T, w) (by simp)
    have w1 : 1 ≤ w := fit.cells.2.1
    have bits : T.bits.val ≤ 64 := fit.bits
    rw [List.length_cons, show n + (l.length + 1) * (1400 * U) = n + 1400 * U + l.length * (1400 * U) by ring] at *
    have c1 : (w + T.bits.val) * (2 * U) ≤ 138 * U := by nlinarith
    have c3 : w * ((1 + 5) * U) ≤ 30 * U := by nlinarith
    have c4 : w * (k + 8) ≤ 5 * (k + 8) := Nat.mul_le_mul_right _ w5
    unfold Frazil.Batch.digits
    refine then_spec (fair_go' E W k0 hU _ h (by omega)) fun x b1 ⟨s1, g1, r1⟩ => ?_
    refine then_spec (digitForms_go (w := w) E W k0 hU fit w5 s1 (by omega) r1) fun forms b2 ⟨s2, g2, ⟨s, r2, u2⟩, len, small, named⟩ => ?_
    have g := g1.trans g2
    rw [← List.take_append_drop w lifts, drawns, List.map_append, List.nodup_append] at nd
    refine then_spec (under_go E W k0 hU 1 (y := none) (r₀ := 67) (by omega) (by simp) s2 (by rw [len]; omega) r2 .none
      (fun t ht => ⟨small t ht, .inl (named live t ht)⟩) u2 (fun y hy => g.unused (hl y (List.mem_of_mem_take (List.mem_of_mem_take hy))).1 id)
      (nd.1.sublist ((List.take_sublist ..).map _)) fun y hy => g.1.grows.lft (hl y (List.mem_of_mem_take hy)).2) fun these b3 ⟨s3, g3, ⟨t1, t2, t3⟩, t4, t5⟩ => ?_
    rw [len] at s3 g3
    refine then_spec (ih (s3.mono (m := n + 1400 * U) (by omega)) hn (fun y hy => hx y (by simp [hy]))
      (fun y hy => ⟨g3.unused (g.unused (hl y (List.mem_of_mem_drop hy)).1 id) fun q => nd.2.2 _ q _ (List.mem_map_of_mem hy) rfl,
        (g.1.grows.trans g3.1.grows).lft (hl y (List.mem_of_mem_drop hy)).2⟩) nd.2.1)
      fun rest b4 ⟨s4, g4, ⟨u1, u2, _⟩, u3, u4⟩ => .ret ⟨s4, ((g.any.trans (g3.weaken (fun _ q => ((List.take_sublist ..).map _).subset q) le_rfl le_rfl)).trans
        (g4.weaken (fun _ q => ((List.drop_sublist ..).map _).subset q) le_rfl le_rfl)).le (by rw [Nat.succ_mul l.length]; omega) le_rfl,
        ⟨max_le t1 u1, max_le (t2.trans g4.1.grows.top) u2, fun _ z => (t3 (List.ne_nil_of_length_pos (by omega)) ?_).trans (le_max_left ..)⟩,
        by simp [t4, u3]; omega, fun y hy => (List.mem_append.1 hy).elim (fun hy => (g4.1.grows.lft (t5 y hy)).mono (le_max_left ..))
          fun hy => (u4 y hy).mono (le_max_right ..)⟩
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil z
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' w1
    simp
theorem lows_go : ∀ (l : List Lift) {b : Builder} {n : ℕ}, CSt b n → n + l.length * U < 2 ^ 31 → (∀ x ∈ l, Unused b.program k x) →
    (drawns l).Nodup → l.mapM (fun x => call fun _ => Script.low x.drawn) b ⦃ out b' => CSt b' (n + l.length * U) ∧ AGo 0 0 b b' ∧
      List.Forall₂ (Bits k b') out (List.replicate l.length 0) ⦄
  | [], _, _, h, _, _, _ => .ret ⟨by simpa using h, .refl _ _, .nil⟩
  | x :: l, b, n, h, hn, hl, nd => by
    obtain ⟨m, z1, z2, z4⟩ := hl x (by simp)
    obtain ⟨nd1, nd2⟩ := List.nodup_cons.1 nd
    rw [List.length_cons, show n + (l.length + 1) * U = n + U + l.length * U by ring] at *
    rw [List.mapM_cons]
    refine then_spec (call_go (f := fun _ => Script.low x.drawn) (J := (x.drawn = ·)) h.2
      (low_go E W h.1 z1 z2 k0 z4.2.1 (K := U) (by omega) (by omega))) fun w b1 ⟨s1, g1, r1⟩ => ?_
    exact then_spec (lows_go l s1 hn (fun z hz => g1.unused (hl z (by simp [hz])) fun q => nd1 (List.mem_map.2 ⟨z, hz, q.symm⟩)) nd2)
      fun ws b2 ⟨s2, g2, r2⟩ => .ret ⟨s2, g1.all.trans g2, .cons (g2.1.live r1) r2⟩
omit k0 hU in
theorem outputs_go : ∀ (l : List Wire) {b : Builder} {n : ℕ}, CSt b n → n + l.length < 2 ^ 31 → (∀ w ∈ l, Build.Has b.program w.val) →
    (l.forM fun w => call fun _ => Script.output w) b ⦃ _a b' => CSt b' (n + l.length) ∧ SGo 0 0 b b' ⦄
  | [], _, _, h, _, _ => .ret ⟨h, .refl _ _⟩
  | w :: l, b, n, h, hn, hw => by
    rw [List.length_cons] at *
    refine then_spec (x := call fun _ => Script.output w) (call_go (f := fun _ => Script.output w) (J := fun _ => False) (P := fun _ _ => True) h.2
      (spec_mono (output_go E W h.1 (hw w (by simp)) (by omega)) fun ⟨_, _⟩ t => ⟨t.1, t.2, trivial⟩))
      fun _ b1 ⟨s1, g1, _⟩ => spec_mono (outputs_go l s1 (by omega) fun y hy => g1.1.has _ (hw y (by simp [hy])))
        fun ⟨_, b2⟩ ⟨s2, g2⟩ => ⟨s2.mono (by omega), g1.trans g2⟩
theorem kits_go (hk : frazil.tables.constants p.row = ok κ) {panel : ℕ} (h : CSt b n) (hp : Sends b.program (Build.set panel) False)
    (hn : n + 28100 * U < 2 ^ 31) : Frazil.Batch.kits p κ k panel b ⦃ x b' =>
      CSt b' (n + 28100 * U) ∧ AGo (1000 * (k + 8)) (44 * k) b b' ∧ b'.program.plan.lines.val ≠ [] ∧ KitAt b'.program.plan k x ⦄ := by
  have S := Frazil.Batch.shaped hk
  obtain ⟨g7, g1, k1, d4, d0, d5⟩ : Nat.log 2 (cells p) ≤ 7 ∧ 1 ≤ Nat.log 2 (cells p) ∧ (rowOf p).k₀ < 2 ^ Nat.log 2 (cells p) ∧
      (rowOf p).digits.length ≤ 4 ∧ 1 ≤ (rowOf p).digits.length ∧ ∀ d ∈ (rowOf p).digits, d.1 ≤ 5 := by
    unfold Frazil.cells rowOf; cases p.row <;> decide +kernel
  have top : Frazil.Tables.Fit κ.top (Nat.log 2 (cells p)) := S.top.1
  have dl := S.digits.length_eq
  have ds : ∀ x ∈ κ.digits.val.zip ((rowOf p).digits.map (·.1)), Frazil.Tables.Fit x.1 x.2 ∧ x.2 ≤ 5 ∧ Lively x.1 x.2 (digitsOf x.2) := fun x hx => by
    refine ⟨?_, ?_, Frazil.Joined.lively hk x hx⟩
    · rw [List.zip_map_right] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (List.forall₂_zip S.digits hy).1
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.of_mem_zip hx).2
      exact e ▸ d5 y hy
  unfold Frazil.Batch.kits
  generalize Nat.log 2 (cells p) = g at *
  generalize hz : κ.digits.val.zip ((rowOf p).digits.map (·.1)) = z at *
  have zl : 1 ≤ z.length ∧ z.length ≤ 4 := by rw [← hz]; simp; omega
  have big : 2 ^ g ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) g7
  have c1 : (22 - g) * (7 * U) ≤ 154 * U := by
    have : 22 - g ≤ 22 := by omega
    nlinarith
  have c2 : z.length * (1400 * U) ≤ 5600 * U := by nlinarith
  have c3 : (g + 44) * (2 * U) ≤ 102 * U := by nlinarith
  have c4 : g * U ≤ 7 * U := Nat.mul_le_mul_right _ g7
  have c5 : z.length * (101 * (k + 8)) ≤ 4 * (101 * (k + 8)) := Nat.mul_le_mul_right _ zl.2
  have c6 : (22 - g) * k ≤ 21 * k := Nat.mul_le_mul_right _ (by omega)
  refine then_spec (newLifts_go E W k0 hU (by omega) h (by omega)) fun circle b1 ⟨s1, e1, l1, r1, n1⟩ => ?_
  refine then_spec (newLifts_go E W k0 hU (by omega) s1 (by omega)) fun lifts b2 ⟨s2, e2, l2, r2, n2⟩ => ?_
  refine then_spec (digits_go E W k0 hU z (s2.mono (m := n + 308 * U) (by omega)) (by omega) ds
    (fun y hy => ⟨(r2 y (List.mem_of_mem_tail hy)).1, (r2 y (List.mem_of_mem_tail hy)).2.1⟩) (n2.sublist ((List.tail_sublist _).map _)))
    fun x b3 ⟨s3, e3, ⟨x1, x2, x3⟩, l3, r3⟩ => ?_
  have x3 := x3 (List.ne_nil_of_length_pos zl.1) (List.ne_nil_of_length_pos (by simp [l2]; omega))
  refine then_spec (call_go (f := fun _ => Script.given (.Z 22#usize) k x.2) (J := fun _ => False) s3.2
    (given_go E W (s3.1.mono (m := n + 5908 * U) (by omega)) k0 x2 (K := U) (by omega) (by omega))) fun covered b4 ⟨s4, e4, v4, o4⟩ => ?_
  have e04 := ((e1.trans e2).all.trans e3.all).trans e4.all
  have v : (Script.vec ([] : List (Wire × Wire))).val = [] := nil_val
  obtain ⟨a, ea⟩ := form_facts s4.1 (v := Script.vec []) (x := some covered) (q := []) (y := some x.2) (.inr rfl) (by rw [v]; exact .nil) (.some v4)
  refine then_spec (call_go (f := fun _ => Script.opens (Script.linear covered) panel) (J := fun _ => False) s4.2
    (opens_go E W s4.1 a rfl k0 (by rw [ea]; simp [depth, Frazil.Joined.most]; omega) ⟨rfl, by decide⟩
      (by rw [v, show ([] ≠ []) = False by simp]; exact hp.same e04.1.same.1)
      (fun w m o => absurd o4 (by rw [show covered.val = w by simpa [reads, formWires, starWires, v, eq_comm] using m]; exact o.2.2))
      (K := 4 * U) (by rw [v]; simp; omega) (by omega))) fun shown b5 ⟨s5, e5, t5, y5⟩ => ?_
  refine then_spec (fair_go' E W k0 hU _ s5 (by omega)) fun bits b6 ⟨s6, e6, r6⟩ => ?_
  have cl : (circle.drop (22 - g)).length = g := by simp [l1]; omega
  refine then_spec (lows_go E W k0 hU (circle.drop (22 - g)) (s6.mono (m := n + 6015 * U) (by omega)) (by rw [cl]; omega)
    (fun l hl => ((e4.trans e5).trans e6).unused (e3.unused (e2.unused (r1 l (List.mem_of_mem_drop hl)).1 id) fun q => ?_) id)
    (n1.sublist ((List.drop_sublist ..).map _))) fun cell b7 ⟨s7, e7, r7⟩ => ?_
  · obtain ⟨y, hy, q⟩ := List.mem_map.1 q
    have := (r2 y (List.mem_of_mem_tail hy)).2.2
    have := (r1 l (List.mem_of_mem_drop hl)).2.1.1.1
    have : y.drawn.val = l.drawn.val := congrArg (·.val) q
    omega
  rw [cl] at s7 r7
  have bl : bits.length = g + 44 := by simpa using r6.length_eq
  have tl : (bits.take g).length = g := by simp [bl]
  have el : cell.length = g := by simpa using r7.length_eq
  have r6' := r6.imp (S := Bits k b7) fun _ _ => e7.1.live
  have tb := top.bits
  refine then_spec (counted_go ((verdicts_count gates κ.top _ _ _ _).le (k' := 576) (by rw [tl, el]; omega))
    (fun y d => (∀ w ∈ y, ∃ r, Bits k d w r) ∧ y.length = 2 ^ g ∧ ∀ w ∈ y, w.val < d.program.plan.nodes.val.length ∧ (node d.program.plan w.val).op = .Shown)
    (spec_mono (verdicts_ok' (steady' E W k0 hU) (c := (b7, 0)) κ.top _
      (fun d w => w.val < d.1.program.plan.nodes.val.length ∧ (node d.1.program.plan w.val).op = .Shown)
      (fun ⟨_, _, e⟩ y => ⟨y.1.trans_le e.1.grows.le, (e.1.grows.op y.1).trans y.2⟩) ?_
      (s7.mono (m := n + 6022 * U) (by omega)) (by omega) r7 (List.forall₂_take g r6') (List.forall₂_drop g r6')
      (tl.symm ▸ top) (by simp [bl, S.top.2]) (by rw [tl, el]) (tl.symm ▸ k1) (r := 0) (fun _ q => (List.eq_of_mem_replicate q).le)
      (upto_zero _ _).1 (upto_zero _ _).2 (by omega)) fun ⟨_, _⟩ t => ⟨t.1, t.2.1, fun _ => live_mem t.2.2.1, tl ▸ t.2.2.2.1, t.2.2.2.2.1⟩))
    fun vs b8 ⟨s8, e8, r8, l8, k8⟩ => ?_
  · intro d q y w d' e ⟨m, s, hm⟩ h0 ⟨_, _, y1, y2⟩
    exact keep_shown E W k0 hU s hm h0 y1 y2 (keep_count gates q y d _ e).1
  refine then_spec (outputs_go E W vs s8 (by omega) fun w hw => (r8 w hw).choose_spec.1) fun _ b9 ⟨s9, e9⟩ => ?_
  have e59 := (e6.all.trans e7).trans (e8.trans e9).all
  have e49 := e5.all.trans e59
  have cv := e49.1.grows.ready v4.1.1
  refine .ret ⟨s9.mono (by omega), (e04.trans e49).le (by omega) (by omega), e59.1.lines y5, ⟨e49.1.grows.isWire v4.2.1, (e49.1.grows.op v4.1.1).trans o4,
    e59.1.grows.isShown t5.1⟩, ?_, fun w hw => ?_⟩
  · dsimp only
    rw [cv, v4.2.2.1, vector_val (l := circle) (by omega), vector_val (l := lifts.take 1 ++ x.1) (by simp [l3, l2]; omega)]
    have e39 := e4.1.grows.trans e49.1.grows
    refine ⟨x3, fun l hl => ?_⟩
    simp only [List.mem_append] at hl
    rcases hl with hl | hl | hl
    exacts [((e2.1.grows.trans (e3.1.grows.trans e39)).lft (r1 l hl).2.1).mono (Nat.zero_le _),
      ((e3.1.grows.trans e39).lft (r2 l (List.mem_of_mem_take hl)).2.1).mono (Nat.zero_le _), e39.lft (r3 l hl)]
  · rw [vector_val (l := vs) (by omega)] at hw
    exact ⟨e9.1.grows.isWire (r8 w hw).choose_spec.2.1, (e9.1.grows.op (k8 w hw).1).trans (k8 w hw).2⟩

end Refine.RobustPlans
