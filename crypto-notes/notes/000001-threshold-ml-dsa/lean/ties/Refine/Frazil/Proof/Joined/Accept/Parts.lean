import Refine.Frazil.Proof.Joined.Accept.Gates
import Refine.Frazil.Proof.Joined.Plan.Parts
/-! # A part of the nonces and the kits of a slot break no rule -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
open frazil.batch (Builder Lift Nonces Kits)
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.tables (Constants Table)
open Refine.Frazil.Batch (part nonces call digitForms gates)
open Refine.Frazil.Tables (vector «alias» rows)
set_option maxRecDepth 8000
variable {p : Profile} {k : Constants} {o : Order} {b : Builder} {n v lanes U : ℕ}
abbrev AGo := CGo fun _ => True
theorem CGo.all {J b b'} (g : CGo J b b') : AGo b b' := g.weaken fun _ _ => trivial
theorem upto_zero (m j : ℕ) : Upto 0 ((List.replicate m 0).take j) ∧ Upto 0 ((List.replicate m 0).drop j) :=
  ⟨fun _ h => (List.eq_of_mem_replicate (List.mem_of_mem_take h)).le, fun _ h => (List.eq_of_mem_replicate (List.mem_of_mem_drop h)).le⟩
theorem nil_val : (Script.vec ([] : List (Wire × Wire))).val = [] := vec_val (by simp)
theorem not_own {c : Program} {w : Wire} (h : IsOp c.plan w .Given) : ¬ Own c.plan w.val := fun o => o.2.2 h.2

variable (E : Engine) (W : Words64)
include E W
/-- A given wire is opened. -/
theorem linear_cl {c : Program} {w : Wire} {ring k r K P} (S : St c n) (h : Clean v c) (l : Live c w ring k r) (g : IsOp c.plan w .Given)
    (nr : Near c w.val) (pl : ¬ Build.Inner ring ∧ (∀ n, ring = .Z n → n.val ≤ v) ∧ 0 < k) (s : Sends c ring (Build.set P) False) (hr : r < 180)
    (hk : 2 * (k + 1) + Build.room ring k + 520 ≤ K) (hn : n + K < 2 ^ 31) :
    Script.opens (Script.linear w) P 0 c ⦃ _u c' => St c' (n + K) ∧ Clean v c' ∧ Still c c' ∧ c'.plan.lines.val ≠ [] ⦄ := by
  obtain ⟨a, e⟩ := form_facts (v := Script.vec []) (x := some w) (q := []) (y := some r) (.inr rfl) (by rw [nil_val]; exact .nil) (.some l)
  have rd : reads ⟨Script.vec [], some w, none⟩ = [w.val] := by simp [reads, formWires, starWires, nil_val]
  refine spec_mono (opens_cl E W S h (f := ⟨Script.vec [], some w, none⟩) ⟨a, by simpa [rd] using nr, pl, nofun⟩ (by simpa [nil_val] using s)
    (by simpa [rd] using fun q => absurd q (not_own g)) (by rw [Nat.max_zero, e]; simp [depth, most]; omega) (K := K)
    (by simpa [price, nil_val, starWires] using hk) hn) fun ⟨_, _⟩ t => ⟨t.1.1, t.2⟩
section
variable (k0 : 0 < lanes) (hU : lanes + 1024 = U)
include k0 hU
theorem digitForms_cl {T : Table} {w : ℕ} (fit : Tables.Fit T w) (w5 : w ≤ 5) {bits : List Wire} (h : CSt v b n) (hn : n + 1200 * U < 2 ^ 31)
    (hb : List.Forall₂ (CBits lanes b) bits (List.replicate (w + T.bits.val) 0)) :
    digitForms T w bits b ⦃ y b' => CSt v b' (n + 1200 * U) ∧ SGo b b' ∧ (∃ s, List.Forall₂ (FormRel (CBits lanes b')) y s ∧ ∀ t ∈ s, FormUpto 67 t) ∧
      y.length = w ∧ (∀ t ∈ y, Form.Small 1 t) ∧ (Lively T w (digitsOf w) → ∀ t ∈ y, Form.Named t) ⦄ := by
  have len : bits.length = w + T.bits.val := by simpa using hb.length_eq
  have e : (bits.take w).length = w := by simp [len]
  have big : 2 ^ w ≤ 32 := Nat.pow_le_pow_right (n := 2) (by norm_num) w5
  have c2 : (5 * 2 ^ w + 1000 + 2 * w) * U ≤ 1200 * U := Nat.mul_le_mul_right _ (by omega)
  have a := alias_ok' (steady_cl (v := v) E W k0 hU) T (digitsOf w) h (by rw [e, List.length_map, List.length_range]; omega)
    (List.forall₂_take w hb) (List.forall₂_drop w hb) (e.symm ▸ fit) (by simp [len]) (upto_zero _ _).1 (upto_zero _ _).2 (by omega)
  simp only [e, List.length_map, List.length_range] at a
  exact spec_mono a fun ⟨_, _⟩ t => ⟨t.1.mono (by omega), t.2.1, ⟨_, t.2.2.1, t.2.2.2.2.2.2⟩, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1⟩
theorem part_cl (hk : frazil.tables.constants p.row = ok k) {a : ℕ} (ha : a < 2) (hv : ringBits p 0 ≤ v) (h : CSt v b n)
    (hn : n + 1500 * U < 2 ^ 31) :
    part p k o a lanes b ⦃ r b' => CSt v b' (n + 1500 * U) ∧ AGo b b' ∧ r.2 ≤ 68 ∧ r.2 * 512 ≤ n + 1500 * U ⦄ := by
  obtain ⟨fit, rows⟩ := Batch.cell_facts (Batch.shaped hk) ha
  have hb64 := fit.bits
  have r4 := rows.2.2.2.1
  have rb := Proof.ringBits_le p
  have ra : 16 ≤ ringBits p a ∧ ringBits p a ≤ ringBits p 0 := by interval_cases a <;> omega
  have c1 : (4 + a + (k.cells.val[a]!).bits.val) * (2 * U) ≤ 138 * U := by nlinarith
  have c2 : (4 + a) * (7 * U) ≤ 35 * U := by nlinarith
  have c3 : (4 + a) * ((16 + 5) * U) ≤ 105 * U := by nlinarith
  unfold part
  dsimp only
  refine then_spec (fair_cl E W k0 hU _ h (by omega)) fun bits b1 ⟨s1, g1, r1⟩ => ?_
  refine then_spec (newLifts_cl E W k0 hU (by omega) (by omega) s1 (by omega)) fun lifts b2 ⟨s2, g2, l2, r2, nd⟩ => ?_
  refine then_spec (newLift_cl E W k0 hU (by omega) (by omega) s2 (by omega)) fun sign b3 ⟨s3, g3, r3, new⟩ => ?_
  have hb := r1.imp (S := CBits lanes b3) fun _ _ => (g2.trans g3).bits
  have len : bits.length = 4 + a + (k.cells.val[a]!).bits.val := by simpa using hb.length_eq
  refine then_spec (P := fun y d => CSt v d (n + 1380 * U) ∧ SGo b3 d ∧ (∃ s, List.Forall₂ (FormRel (CBits lanes d)) y s ∧ ∀ t ∈ s, FormUpto 67 t) ∧
    y.length = 4 + a ∧ ∀ t ∈ y, Form.Small 16 t) ?_ fun forms b4 ⟨s4, g4, ⟨s, r4, u4⟩, l4, m4⟩ => ?_
  · split
    · exact spec_mono (digitForms_cl E W k0 hU fit (by omega) s3 (by omega) hb) fun ⟨_, _⟩ t =>
        ⟨t.1.mono (by omega), t.2.1, t.2.2.1, t.2.2.2.1, fun x hx => ⟨(t.2.2.2.2.1 x hx).1.trans (by omega), (t.2.2.2.2.1 x hx).2⟩⟩
    · have e : (bits.take (4 + a - 1)).length = 4 + a - 1 := by rw [List.length_take]; omega
      exact spec_mono (rows_ok' (steady_cl (v := v) E W k0 hU) _ s3 (by omega) (List.forall₂_take _ hb) (List.forall₂_drop _ hb) (by omega)
        (by rw [List.length_drop]; omega) (upto_zero _ _).1 (upto_zero _ _).2 (by omega)) fun ⟨y, d⟩ ⟨s, g, r, l, m, u⟩ =>
        ⟨s.mono (by omega), g, ⟨_, r, fun t ht => ⟨fun a ha => ((u t ht).1 a ha).imp (·.trans (by omega)) (·.trans (by omega)),
          fun a ha => ((u t ht).2 a ha).trans (by omega)⟩⟩, by rw [l, e]; omega, m⟩
  obtain ⟨m, z1, -, z3, z4⟩ := g4.unused r3 id
  refine then_spec (call_cl (f := fun _ => Script.low sign.drawn) (J := (sign.drawn = ·)) (P := fun w c => Live c w .Bit lanes 0 ∧ Near c w.val) s4.2.2
    (spec_mono (low_cl E W s4.1 s4.2.1 z1 z3 k0 z4.2.1 (by omega)) fun ⟨_, _⟩ t => ⟨t.1.1, t.2.1, t.2.2.1, t.1.2.2.1, t.2.2.2⟩))
    fun w b5 ⟨s5, g5, r5⟩ => ?_
  have tk : (lifts ++ [sign]).take forms.length = lifts := by rw [l4, ← l2]; simp
  refine spec_mono (under_cl E W k0 hU 16 (y := some 0) (r₀ := 67) (by omega) (by simp) s5 (by rw [l4]; omega)
    (r4.imp fun _ _ q => ⟨q.1.imp fun _ _ z => ⟨g5.bits z.1, g5.bits z.2⟩, q.2.imp fun _ _ => g5.bits, q.3⟩) (.some r5)
    (fun t ht => ⟨m4 t ht, .inr rfl⟩) u4 (tk.symm ▸ fun l hl => g5.unused ((g3.trans g4).unused (r2 l hl).1 id) fun q => ?_) (tk.symm ▸ nd))
    fun ⟨r, b6⟩ ⟨s6, g6, a1, a2⟩ => ?_
  · have := (r2 l hl).1.choose_spec.1.1.1
    rw [q] at new; omega
  · rw [l4] at s6 a2
    exact ⟨s6.mono (by omega), ((((g1.trans g2).trans g3).trans g4).all.trans g5.all).trans g6.all, a1, a2.trans (by omega)⟩
theorem digits_cl (l : List (Table × ℕ)) : ∀ {lifts : List Lift} {b : Builder} {n : ℕ}, CSt v b n → n + l.length * (1400 * U) < 2 ^ 31 →
    (∀ x ∈ l, Tables.Fit x.1 x.2 ∧ x.2 ≤ 5 ∧ Lively x.1 x.2 (digitsOf x.2)) → (∀ x ∈ lifts, Unused b.program lanes x) → (drawns lifts).Nodup →
    Batch.digits lanes l lifts b ⦃ r b' => CSt v b' (n + l.length * (1400 * U)) ∧ CGo (· ∈ drawns lifts) b b' ∧ r.2 ≤ 68 ∧
      r.2 * 512 ≤ n + l.length * (1400 * U) ⦄ := by
  induction l with
  | nil => exact fun h _ _ _ _ => .ret ⟨by simpa using h, .refl _ _, by simp, by simp⟩
  | cons T l ih =>
    obtain ⟨T, w⟩ := T
    intro lifts b n h hn hx hl nd
    obtain ⟨fit, w5, live⟩ := hx (T, w) (by simp)
    have bits : T.bits.val ≤ 64 := fit.bits
    rw [List.length_cons, show n + (l.length + 1) * (1400 * U) = n + 1400 * U + l.length * (1400 * U) by ring] at *
    have c1 : (w + T.bits.val) * (2 * U) ≤ 138 * U := by nlinarith
    have c3 : w * ((1 + 5) * U) ≤ 30 * U := by nlinarith
    unfold Batch.digits
    refine then_spec (fair_cl E W k0 hU _ h (by omega)) fun x b1 ⟨s1, g1, r1⟩ => ?_
    refine then_spec (digitForms_cl (w := w) E W k0 hU fit w5 s1 (by omega) r1) fun forms b2 ⟨s2, g2, ⟨s, r2, u2⟩, len, small, named⟩ => ?_
    have g := g1.trans g2
    rw [← List.take_append_drop w lifts, drawns, List.map_append, List.nodup_append] at nd
    refine then_spec (under_cl E W k0 hU 1 (y := none) (r₀ := 67) (by omega) (by simp) s2 (by rw [len]; omega) r2 .none
      (fun t ht => ⟨small t ht, .inl (named live t ht)⟩) u2 (fun y hy => g.unused (hl y (List.mem_of_mem_take (List.mem_of_mem_take hy))) id)
      (nd.1.sublist ((List.take_sublist ..).map _))) fun these b3 ⟨s3, g3, t1, t2⟩ => ?_
    rw [len] at s3 t2
    refine then_spec (ih (s3.mono (m := n + 1400 * U) (by omega)) hn (fun y hy => hx y (by simp [hy]))
      (fun y hy => g3.unused (g.unused (hl y (List.mem_of_mem_drop hy)) id) fun q => nd.2.2 _ q _ (List.mem_map_of_mem hy) rfl) nd.2.1)
      fun rest b4 ⟨s4, g4, u1, u2⟩ => .ret ⟨s4, (g.any.trans (g3.weaken fun _ q => ((List.take_sublist ..).map _).subset q)).trans
        (g4.weaken fun _ q => ((List.drop_sublist ..).map _).subset q), max_le t1 u1, ?_⟩
    show max these.2 rest.2 * 512 ≤ _
    omega
theorem lows_cl : ∀ (l : List Lift) {b : Builder} {n : ℕ}, CSt v b n → n + l.length * 4 < 2 ^ 31 → (∀ x ∈ l, Unused b.program lanes x) →
    (drawns l).Nodup → l.mapM (fun x => call fun _ => Script.low x.drawn) b ⦃ out b' => CSt v b' (n + l.length * 4) ∧ CGo (· ∈ drawns l) b b' ∧
      List.Forall₂ (CBits lanes b') out (List.replicate l.length 0) ⦄
  | [], _, _, h, _, _, _ => .ret ⟨h, .refl _ _, .nil⟩
  | x :: l, b, n, h, hn, hl, nd => by
    obtain ⟨m, z1, -, z3, z4⟩ := hl x (by simp)
    obtain ⟨nd1, nd2⟩ := List.nodup_cons.1 nd
    rw [List.length_cons] at *
    rw [List.mapM_cons]
    refine then_spec (call_cl (f := fun _ => Script.low x.drawn) (J := (x.drawn = ·)) (P := fun w c => Live c w .Bit lanes 0 ∧ Near c w.val) h.2.2
      (spec_mono (low_cl E W h.1 h.2.1 z1 z3 k0 z4.2.1 (by omega)) fun ⟨_, _⟩ t => ⟨t.1.1, t.2.1, t.2.2.1, t.1.2.2.1, t.2.2.2⟩)) fun w b1 ⟨s1, g1, r1⟩ => ?_
    exact then_spec (lows_cl l s1 (by omega) (fun z hz => g1.unused (hl z (by simp [hz])) fun q => nd1 (List.mem_map.2 ⟨z, hz, q.symm⟩)) nd2)
      fun ws b2 ⟨s2, g2, r2⟩ => .ret ⟨s2.mono (by omega), (g1.weaken fun _ q => by simp [← q]).trans (g2.weaken fun _ q => by simp [q]),
        .cons (g2.bits r1) r2⟩
end
theorem outputs_cl : ∀ (l : List Wire) {b : Builder} {n : ℕ}, CSt v b n → n + l.length < 2 ^ 31 → (∀ w ∈ l, Has b.program w.val) →
    (l.forM fun w => call fun _ => Script.output w) b ⦃ _a b' => CSt v b' (n + l.length) ∧ SGo b b' ⦄
  | [], _, _, h, _, _ => .ret ⟨h, .refl _ _⟩
  | w :: l, b, n, h, hn, hw => by
    rw [List.length_cons] at *
    refine then_spec (x := call fun _ => Script.output w) (call_cl (f := fun _ => Script.output w) (J := fun _ => False) (P := fun _ _ => True) h.2.2
      (spec_mono (output_cl E W h.1 h.2.1 (hw w (by simp)) (by omega)) fun ⟨_, _⟩ t => ⟨t.1.1, t.2.1, t.2.2, trivial⟩))
      fun _ b1 ⟨s1, g1, _⟩ => spec_mono (outputs_cl l s1 (by omega) fun y hy => g1.1.goes.1.has _ (hw y (by simp [hy])))
        fun ⟨_, b2⟩ ⟨s2, g2⟩ => ⟨s2.mono (by omega), g1.trans g2⟩

variable (hk : frazil.tables.constants p.row = ok k)
include hk
theorem kits_cl {panel : ℕ} (k0 : 0 < lanes) (hv : 22 ≤ v) (h : CSt v b n) (hp : Sends b.program (.Z 22#usize) (Build.set panel) False)
    (hn : n + (32000 * (lanes + 1024) + 2 ^ 23) < 2 ^ 31) : Batch.kits p k lanes panel b ⦃ _x b' =>
      CSt v b' (n + (32000 * (lanes + 1024) + 2 ^ 23)) ∧ AGo b b' ∧ b'.program.plan.lines.val ≠ [] ⦄ := by
  generalize hU : lanes + 1024 = U at *
  obtain ⟨B, hB⟩ : ∃ B : ℕ, 4194304 = B := ⟨_, rfl⟩
  rw [show 2 ^ 23 = 2 * B by omega] at hn ⊢
  have S := Frazil.Batch.shaped hk
  obtain ⟨g7, g1, k1, d4, d5⟩ : Nat.log 2 (cells p) ≤ 7 ∧ 1 ≤ Nat.log 2 (cells p) ∧ (rowOf p).k₀ < 2 ^ Nat.log 2 (cells p) ∧
      (rowOf p).digits.length ≤ 4 ∧ ∀ d ∈ (rowOf p).digits, d.1 ≤ 5 := by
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
  have zl : z.length ≤ 4 := by rw [← hz]; simp; omega
  have big : 2 ^ g ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) g7
  have c1 : (22 - g) * (7 * U) ≤ 154 * U := by
    have : 22 - g ≤ 22 := by omega
    nlinarith
  have c2 : z.length * (1400 * U) ≤ 5600 * U := by nlinarith
  have c3 : (g + 44) * (2 * U) ≤ 102 * U := by nlinarith
  refine then_spec (newLifts_cl E W k0 hU (by omega) hv h (by omega)) fun circle b1 ⟨s1, e1, l1, r1, n1⟩ => ?_
  refine then_spec (newLifts_cl E W k0 hU (by omega) hv s1 (by omega)) fun lifts b2 ⟨s2, e2, l2, r2, n2⟩ => ?_
  refine then_spec (digits_cl E W k0 hU z (s2.mono (m := n + 308 * U) (by omega)) (by omega) ds
    (fun y hy => (r2 y (List.mem_of_mem_tail hy)).1) (n2.sublist ((List.tail_sublist _).map _))) fun x b3 ⟨s3, e3, x1, x2⟩ => ?_
  have pl : ¬ Build.Inner (.Z 22#usize) ∧ (∀ n, seed_engine.program.Ring.Z 22#usize = .Z n → n.val ≤ v) ∧ 0 < lanes :=
    ⟨by simp [Build.Inner], fun _ e => by cases e; exact hv, k0⟩
  refine then_spec (call_cl (f := fun _ => Script.given (.Z 22#usize) lanes x.2) (J := fun _ => False)
    (P := fun w c => (Live c w (.Z 22#usize) lanes x.2 ∧ IsOp c.plan w .Given) ∧ Near c w.val) s3.2.2
    (spec_mono (given_cl E W (s3.1.mono (m := n + 5908 * U) (by omega)) s3.2.1 (.inr (.inl ⟨_, .inl rfl, by decide⟩)) pl.1 k0 (by omega) (K := U + B)
      (by omega) (by omega) (by omega)) fun ⟨_, _⟩ t => ⟨t.1.1, t.2.1, t.2.2.1, And.intro t.1.2.2 t.2.2.2⟩)) fun covered b4 ⟨s4, e4, ⟨v4, o4⟩, n4⟩ => ?_
  have e04 : AGo b b4 := ((e1.trans e2).all.trans e3.all).trans e4.all
  have hp' : Sends b4.program (.Z 22#usize) (Build.set panel) False := by
    obtain ⟨a, d⟩ := e04.1.goes.1.fixed
    exact ⟨by unfold Build.Panel; rw [a, d]; exact hp.sets, by rw [a, d, slotOf_eq e04.1.slot, e04.1.goes.2.2.2]; exact hp.packed⟩
  refine then_spec (call_cl (f := fun _ => Script.opens (Script.linear covered) panel) (J := fun _ => False) s4.2.2
    (linear_cl E W s4.1 s4.2.1 v4 o4 n4 pl hp' (by omega) (K := 4 * U) (by rw [room_Z]; omega) (by omega))) fun shown b5 ⟨s5, e5, t5⟩ => ?_
  refine then_spec (fair_cl E W k0 hU _ s5 (by omega)) fun bits b6 ⟨s6, e6, r6⟩ => ?_
  have cl : (circle.drop (22 - g)).length = g := by simp [l1]; omega
  refine then_spec (lows_cl E W k0 hU (circle.drop (22 - g)) (s6.mono (m := n + 6020 * U + B) (by omega)) (by omega)
    (fun l hl => ((e4.trans e5).trans e6).unused (e3.unused (e2.unused (r1 l (List.mem_of_mem_drop hl)).1 id) fun q => ?_) id)
    (n1.sublist ((List.drop_sublist ..).map _))) fun cell b7 ⟨s7, e7, r7⟩ => ?_
  · obtain ⟨y, hy, q⟩ := List.mem_map.1 q
    have := (r2 y (List.mem_of_mem_tail hy)).2
    have := (r1 l (List.mem_of_mem_drop hl)).1.choose_spec.1.1.1
    have : y.drawn.val = l.drawn.val := congrArg (·.val) q
    omega
  rw [cl] at s7 r7
  have bl : bits.length = g + 44 := by simpa using r6.length_eq
  have tl : (bits.take g).length = g := by simp [bl]
  have r6' := r6.imp (S := CBits lanes b7) fun _ _ => e7.bits
  refine then_spec (verdicts_ok' (steady_cl (v := v) E W k0 hU) k.top _ (fun _ _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (s7.mono (m := n + 6021 * U + B) (by omega)) (by omega) r7 (List.forall₂_take g r6') (List.forall₂_drop g r6')
    (tl.symm ▸ top) (by simp [bl, S.top.2]) (by rw [tl, r7.length_eq]; simp) (tl.symm ▸ k1) (r := 0) (fun _ q => (List.eq_of_mem_replicate q).le)
    (upto_zero _ _).1 (upto_zero _ _).2 (by omega)) fun vs b8 ⟨s8, e8, r8, l8, _⟩ => ?_
  rw [tl] at l8
  refine then_spec (outputs_cl E W vs s8 (by omega) fun w hw => (live_mem (r8.imp fun _ _ t => t.1) hw).choose_spec.1) fun _ b9 ⟨s9, e9⟩ => ?_
  have e59 : AGo b5 b9 := (e6.all.trans e7.all).trans (e8.trans e9).all
  exact .ret ⟨s9.mono (by omega), (e04.trans e5.all).trans e59, e59.1.lines t5⟩

end Refine.Frazil.Joined
