import Refine.Frazil.Proof.Joined.Plan.Parts
/-! # The kits of a slot -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
open frazil.batch (Builder Lift Nonces Kits)
open frazil.profile (Profile)
open frazil.tables (Table)
open Refine.Frazil.Batch (Builds call gates fair newLift newLifts ofKits)
open Refine.Frazil.Tables (vector)
set_option maxRecDepth 8000
variable (E : Engine) (W : Words64)
include E W

section
variable {k U n : ℕ} {b : Builder} (hU : k + 1024 = U)
include hU
theorem steady' : Steady gates BSt BGo (Bits k) U := hU ▸ steady E W k
theorem fair_ok' (count : ℕ) (h : BSt b n) (hn : n + count * (2 * U) < 2 ^ 31) : fair count k b ⦃ l b' =>
    BSt b' (n + count * (2 * U)) ∧ BGo b b' ∧ List.Forall₂ (Bits k b') l (List.replicate count 0) ⦄ := by
  subst hU; exact fair_ok E W count h hn
theorem newLifts_ok' {m count : ℕ} (hm : count ≤ m ∧ m ≤ 41) (h : BSt b n) (hn : n + count * (7 * U) < 2 ^ 31) :
    newLifts m count k b ⦃ l b' => BSt b' (n + count * (7 * U)) ∧ BGo b b' ∧ l.length = count ∧ ∀ x ∈ l, Lft b'.program k 0 x ⦄ := by
  subst hU; exact newLifts_ok E W hm h hn
theorem under_ok' {forms s} {lifts : List Lift} (h : BSt b n) (hn : n + forms.length * (6 * U) < 2 ^ 31)
    (hf : List.Forall₂ (FormRel (Bits k b)) forms s) (hs : ∀ t ∈ forms, Form.Small 1 t ∧ Form.Named t) (hl : ∀ l ∈ lifts, Lft b.program k 0 l) :
    Batch.under none forms lifts b ⦃ r b' => BSt b' (n + forms.length * (6 * U)) ∧ BGo b b' ∧ r.1.length = lifts.length ∧
      (∀ l ∈ r.1, Lft b'.program k r.2 l) ∧ r.2 * 512 ≤ n + forms.length * (6 * U) ∧ (forms ≠ [] → lifts ≠ [] → 1 ≤ r.2) ⦄ := by
  subst hU
  exact spec_mono (under_ok E W 1 (y := none) h hn hf .none (fun t ht => ⟨(hs t ht).1, .inl (hs t ht).2⟩) hl)
    fun ⟨_, _⟩ p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2⟩
end
theorem digits_ok {k U : ℕ} (hU : k + 1024 = U) (l : List (Table × ℕ)) : ∀ {lifts : List Lift} {b : Builder} {n : ℕ}, BSt b n → n + l.length * (1400 * U) < 2 ^ 31 →
    (∀ x ∈ l, Tables.Fit x.1 x.2 ∧ x.2 ≤ 5 ∧ Lively x.1 x.2 (digitsOf x.2)) → (∀ x ∈ lifts, Lft b.program k 0 x) →
    Batch.digits k l lifts b ⦃ r b' => BSt b' (n + l.length * (1400 * U)) ∧ BGo b b' ∧ r.1.length = lifts.length ∧
      (∀ x ∈ r.1, Lft b'.program k r.2 x) ∧ r.2 * 512 ≤ n + l.length * (1400 * U) ∧ (l ≠ [] → lifts ≠ [] → 1 ≤ r.2) ⦄ := by
  induction l with
  | nil => exact fun h _ _ hl => .ret ⟨by simpa using h, .refl _, rfl, hl, by simp, by simp⟩
  | cons T l ih =>
    obtain ⟨T, w⟩ := T
    intro lifts b n h hn hx hl
    obtain ⟨fit, w5, live⟩ := hx (T, w) (by simp)
    have w1 : 1 ≤ w := fit.cells.2.1
    have bits : T.bits.val ≤ 64 := fit.bits
    have big : 2 ^ w ≤ 32 := Nat.pow_le_pow_right (n := 2) (by norm_num) w5
    rw [List.length_cons, show n + (l.length + 1) * (1400 * U) = n + 1400 * U + l.length * (1400 * U) by ring] at *
    have c1 : (w + T.bits.val) * (2 * U) ≤ 138 * U := by nlinarith
    have c2 : (5 * 2 ^ w + 1000 + 2 * w) * U ≤ 1170 * U := Nat.mul_le_mul_right _ (by omega)
    have c3 : w * (6 * U) ≤ 30 * U := by nlinarith
    unfold Batch.digits
    refine then_spec (fair_ok' E W hU _ h (by omega)) fun x b1 ⟨s1, g1, r1⟩ => ?_
    have e : x.length = w + T.bits.val := by simpa using r1.length_eq
    have e1 : (x.take w).length = w := by simp [e]
    have a := alias_ok (steady' E W hU) T (digitsOf w) (s1.mono (m := n + 138 * U) (by omega)) (by rw [e1, List.length_map, List.length_range]; omega)
      (List.forall₂_take w r1) (List.forall₂_drop w r1) (e1.symm ▸ fit) (by simp [e])
    simp only [e1, List.length_map, List.length_range] at a
    refine then_spec a fun forms b2 ⟨s2, g2, r2, len, small, named⟩ => ?_
    have g := g1.trans g2
    refine then_spec (under_ok' E W hU (s2.mono (m := n + 1308 * U) (by omega))
      (by rw [len]; omega) r2 (fun t ht => ⟨small t ht, named live t ht⟩) fun y hy => g.lft (hl y (List.mem_of_mem_take hy)))
      fun these b3 ⟨s3, g3, t1, t2, t4, t5⟩ => ?_
    rw [len] at s3 t4
    refine then_spec (ih (s3.mono (m := n + 1400 * U) (by omega)) hn (fun y hy => hx y (by simp [hy]))
      fun y hy => (g.trans g3).lft (hl y (List.mem_of_mem_drop hy))) fun rest b4 ⟨s4, g4, u1, u2, u4, _⟩ =>
        .ret ⟨s4, (g.trans g3).trans g4, by simp [t1, u1]; omega, fun y hy => ?_, ?_, fun _ z => ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      exacts [(g4.lft (t2 y hy)).mono (le_max_left ..), (u2 y hy).mono (le_max_right ..)]
    · show max these.2 rest.2 * 512 ≤ _
      omega
    · refine (t5 (List.ne_nil_of_length_pos (by omega)) ?_).trans (le_max_left ..)
      obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil z
      obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' w1
      simp
theorem outputs_ok : ∀ (l : List Wire) {b : Builder} {n : ℕ}, BSt b n → n + l.length < 2 ^ 31 → (∀ w ∈ l, Has b.program w.val) →
    (l.forM fun w => call fun _ => Script.output w) b ⦃ _a b' => BSt b' (n + l.length) ∧ BGo b b' ∧ ∀ w ∈ l, Marked b'.program.plan w ⦄
  | [], _, _, h, _, _ => .ret ⟨h, .refl _, by simp⟩
  | w :: l, b, n, h, hn, hw => by
    rw [List.length_cons] at *
    refine then_spec (x := call fun _ => Script.output w) (call_spec (f := fun _ => Script.output w) (output_go E W h (hw w (by simp)) (by omega)))
      fun _ b1 ⟨s1, g1, m1⟩ => spec_mono (outputs_ok l s1 (by omega) fun y hy => g1.goes.1.has _ (hw y (by simp [hy])))
        fun ⟨_, b2⟩ ⟨s2, g2, m2⟩ => ⟨s2.mono (by omega), g1.trans g2, List.forall_mem_cons.2 ⟨g2.grows.marked m1, m2⟩⟩

theorem kits_ok {p : Profile} {k} (hk : frazil.tables.constants p.row = ok k) {lanes panel : ℕ} {b : Builder} {n : ℕ} (h : BSt b n)
    (hn : n + (32000 * (lanes + 1024) + 2 ^ 23) < 2 ^ 31) : Batch.kits p k lanes panel b ⦃ x b' =>
      BSt b' (n + (32000 * (lanes + 1024) + 2 ^ 23)) ∧ Go [x.covered.val] b.program b'.program ∧ KitsAt b'.program lanes x ⦄ := by
  generalize hU : lanes + 1024 = U at *
  obtain ⟨B, hB⟩ : ∃ B : ℕ, 4194304 = B := ⟨_, rfl⟩
  rw [show 2 ^ 23 = 2 * B by omega] at hn ⊢
  have S := Frazil.Batch.shaped hk
  obtain ⟨g7, g1, k0, d4, d0, d5⟩ : Nat.log 2 (cells p) ≤ 7 ∧ 1 ≤ Nat.log 2 (cells p) ∧ (rowOf p).k₀ < 2 ^ Nat.log 2 (cells p) ∧
      (rowOf p).digits.length ≤ 4 ∧ 1 ≤ (rowOf p).digits.length ∧ ∀ d ∈ (rowOf p).digits, d.1 ≤ 5 := by
    unfold cells rowOf; cases p.row <;> decide +kernel
  have top : Tables.Fit k.top (Nat.log 2 (cells p)) := S.top.1
  have dl := S.digits.length_eq
  have ds : ∀ x ∈ k.digits.val.zip ((rowOf p).digits.map (·.1)), Tables.Fit x.1 x.2 ∧ x.2 ≤ 5 ∧ Lively x.1 x.2 (digitsOf x.2) := fun x hx => by
    refine ⟨?_, ?_, lively hk x hx⟩
    · rw [List.zip_map_right] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (List.forall₂_zip S.digits hy).1
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.of_mem_zip hx).2
      exact e ▸ d5 y hy
  unfold Batch.kits
  generalize Nat.log 2 (cells p) = g at *
  generalize hz : k.digits.val.zip ((rowOf p).digits.map (·.1)) = z at *
  have zl : 1 ≤ z.length ∧ z.length ≤ 4 := by rw [← hz]; simp; omega
  have big : 2 ^ g ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) g7
  have c1 : (22 - g) * (7 * U) ≤ 154 * U := by
    have : 22 - g ≤ 22 := by omega
    nlinarith
  have c2 : z.length * (1400 * U) ≤ 5600 * U := by nlinarith
  have c3 : (g + 44) * (2 * U) ≤ 102 * U := by nlinarith
  refine then_spec (newLifts_ok' E W hU (by omega) h (by omega)) fun circle b1 ⟨s1, e1, l1, r1⟩ => ?_
  refine then_spec (newLifts_ok' E W hU (by omega) s1 (by omega)) fun lifts b2 ⟨s2, e2, l2, r2⟩ => ?_
  refine then_spec (digits_ok E W hU z (s2.mono (m := n + 308 * U) (by omega)) (by omega) ds
    fun y hy => r2 y (List.mem_of_mem_tail hy)) fun x b3 ⟨s3, e3, l3, r3, x1, x2⟩ => ?_
  have x3 := x2 (List.ne_nil_of_length_pos zl.1) (List.ne_nil_of_length_pos (by simp [l2]; omega))
  refine then_spec (call_spec (f := fun _ => Script.given (.Z 22#usize) lanes x.2) (given_go E W (s3.mono (m := n + 5908 * U) (by omega))
    (.inr (.inl ⟨_, .inl rfl, by decide⟩)) (K := U + B) (by omega) (by omega) (by omega))) fun covered b4 ⟨s4, e4, v4, o4⟩ => ?_
  have v : (Script.vec ([] : List (Wire × Wire))).val = [] := vec_val (by simp)
  obtain ⟨a, -⟩ := form_facts (v := Script.vec []) (x := some covered) (q := []) (y := some x.2) (.inr rfl) (by rw [v]; exact .nil) (.some v4)
  have pr : price b4.program ⟨Script.vec [], some covered, none⟩ (.Z 22#usize) lanes 0 ≤ 4 * U := by
    simp only [price, v, room_Z, starWires, Option.toList, List.flatMap_nil, List.map_nil, List.sum_nil, List.length_nil]; omega
  refine then_spec (call_spec (f := fun _ => Script.opens (Script.linear covered) panel) (opens_go E W s4 a _ 0 (K := 4 * U)
    pr (by omega))) fun shown b5 ⟨s5, e5, t5, _⟩ => ?_
  refine then_spec (fair_ok' E W hU _ s5 (by omega)) fun bits b6 ⟨s6, e6, r6⟩ => ?_
  have e16 := e2.trans (e3.trans (e4.trans (e5.trans e6)))
  have cl : (circle.drop (22 - g)).length = g := by simp [l1]; omega
  refine then_spec (list_ok (circle.drop (22 - g)) 4 _ (fun _ w d => Bits lanes d w 0)
    (s6.mono (m := n + 6020 * U + B) (by omega)) (by omega) Go.live fun l hl d m e s hm => ?_) fun cell b7 ⟨s7, e7, r7⟩ => ?_
  · obtain ⟨_, y, -⟩ := (e16.trans e).lft (r1 l (List.mem_of_mem_drop hl))
    exact spec_mono (call_spec (f := fun _ => Script.low l.drawn) (low_go E W s y hm)) fun ⟨_, _⟩ t => ⟨t.1, t.2.1, t.2.2.1⟩
  have bl : bits.length = g + 44 := by simpa using r6.length_eq
  have tl : (bits.take g).length = g := by simp [bl]
  have r6' := r6.imp (S := Bits lanes b7) fun _ _ => e7.live
  have r7' : List.Forall₂ (Bits lanes b7) cell (List.replicate g 0) := List.forall₂_iff_get.2 ⟨by simp [← r7.length_eq, cl], fun i h1 h2 => by
    simpa using (List.forall₂_iff_get.1 r7).2 i (r7.length_eq ▸ h1) h1⟩
  refine then_spec (verdicts_ok (steady' E W hU) k.top _ (fun d w => Kept d.program.plan w) (fun e y => e.grows.kept y)
    (fun d q y w d' e ⟨m, s, hm⟩ h0 ⟨_, _, y1, y2⟩ => by have := keep_gate E W s (hU ▸ hm) h0 y1 y2; rw [e] at this; simp at this; exact this.2.2.2)
    (s7.mono (m := n + 6021 * U + B) (by omega)) (by omega) r7' (List.forall₂_take g r6') (List.forall₂_drop g r6')
    (tl.symm ▸ top) (by simp [bl, S.top.2]) (by rw [tl, ← r7.length_eq, cl]) (tl.symm ▸ k0)) fun vs b8 ⟨s8, e8, r8, l8, k8⟩ => ?_
  rw [tl] at l8
  refine then_spec (outputs_ok E W vs s8 (by omega) fun w hw => (live_mem r8 hw).choose_spec.1) fun _ b9 ⟨s9, e9, m9⟩ => ?_
  have e59 := e6.trans (e7.trans (e8.trans e9))
  have e39 := e4.trans (e5.trans e59)
  refine .ret ⟨s9.mono (by omega), e1.trans (e2.trans (e3.trans e39)), ⟨(e5.trans e59).grows.isOp o4, x.2, x3, ((e5.trans e59).live v4).2,
    fun l hl => ?_⟩, ⟨_, e59.grows.told t5⟩, fun w hw => ?_⟩
  · simp only [ofKits, vector_val (l := circle) (by omega), vector_val (l := lifts.take 1 ++ x.1) (by simp [l3, l2]; omega), List.mem_append] at hl
    rcases hl with hl | hl | hl
    exacts [((e2.trans (e3.trans e39)).lft (r1 l hl)).mono (Nat.zero_le _), ((e3.trans e39).lft (r2 l (List.mem_of_mem_take hl))).mono (Nat.zero_le _),
      e39.lft (r3 l hl)]
  · rw [vector_val (l := vs) (by omega)] at hw
    exact ⟨(live_mem r8 hw).imp fun _ => e9.live, e9.grows.kept (k8 w hw), m9 w hw⟩

end Refine.Frazil.Joined
