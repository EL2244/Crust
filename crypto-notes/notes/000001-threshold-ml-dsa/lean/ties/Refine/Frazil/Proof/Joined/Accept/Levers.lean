import Refine.Frazil.Proof.Joined.Accept.Parts
import Refine.Frazil.Proof.Joined.Plan.Levers
/-! # The nonces of a slot break no rule, with and without levers -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
open frazil.batch (Builder Lift Nonces Kits)
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.tables (Constants Table)
open Refine.Frazil.Batch (part nonces call gates lanesOf fair sourcesOf magnitudes squared added anyPart newLift)
open Refine.Frazil.Tables (vector «alias» rows)
set_option maxRecDepth 8000
variable {p : Profile} {k : Constants} {o : Order} {b : Builder} {n v lanes U : ℕ}
theorem one_holder {m j : ℕ} (hm : m ≤ 31) (hj : j < m) : Build.Within (Script.set (2 ^ j)) (Build.set (2 ^ m - 1)) ∧ Build.card (Script.set (2 ^ j)) = 1 := by
  have lt : 2 ^ j < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hj
  have le : 2 ^ m ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hm
  have v : (Script.set (2 ^ j)).val = 2 ^ j := Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
  have u : (Build.set (2 ^ m - 1)).val = 2 ^ m - 1 := Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
  refine ⟨by rw [Build.Within, v, u, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt lt], ?_⟩
  rw [Build.card, v, Finset.card_eq_one]
  exact ⟨j, Finset.ext fun i => by simp [members, Nat.testBit_two_pow]; omega⟩

variable (E : Engine) (W : Words64)
include E W
theorem lanes_cl {M N : ℕ} (hU : M + 1024 = U) (hn : n + N * U < 2 ^ 31) :
    Depth.Lanes lanesOf (fun b j => CSt v b (n + j * U)) SGo CBits (fun k b e => Opn b.program e k) M N 180 := by
  have room {a b : ℕ} (e : a + b ≤ N) : n + a * U + b * U < 2 ^ 31 ∧ n + a * U + b * U = n + (a + b) * U := by
    have := Nat.mul_le_mul_right U e
    rw [Nat.add_mul] at *; omega
  refine ⟨fun k k0 kM => law (U := U) ?_ n N hn, fun g => g.1.goes.opn, fun {k b j l s} h e k0 kM len sum hl => ?_,
    fun {k b j x r} h e k0 kM hx d => ?_, fun {k b j x r e u} h a k0 kM hx he => ?_⟩
  · have S := steady_cl (v := v) E W k0 rfl
    exact ⟨S.refl, S.trans, S.mono, S.lasts, fun one h hn a b d => spec_mono (S.sum one h (by omega) a b d) fun ⟨_, _⟩ t => ⟨t.1.mono (by omega), t.2⟩,
      fun {_ _ p _ _ _} h hn a b d z => have := Nat.mul_le_mul_left (p.length + 4) (show k + 1024 ≤ U by omega)
        spec_mono (S.keep h (by omega) a b d z) fun ⟨_, _⟩ t => ⟨t.1.mono (by omega), t.2⟩⟩
  · obtain ⟨r1, r2⟩ := room e
    have hl' := hl.imp (S := fun x y => ∃ j ≤ M, Live b.program x.1 .Bit j y.1 ∧ x.2.1 + x.2.2 ≤ j) fun _ _ ⟨j, a, t, u⟩ => ⟨j, a, t.1, u⟩
    obtain ⟨q, ⟨y, A, rd, ⟨z, op⟩, ring, sl⟩, s', g, lv, ew⟩ := concat_eq E W h.1 (by omega) hl' len sum (K := 2 * U) (by omega) r1
    obtain ⟨f1, f2, f3⟩ := joined_facts (by omega) hl'
    have near : ∀ x ∈ joined l, Near b.program x.1.val := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact Depth.left_of hl (P := fun w => Near b.program w.1.val) (fun _ _ ⟨_, _, t, _⟩ => t.2) w hw
    have up : Id.run (Depth.wdepth.join s) ≤ 180 := (congrArg Build.most f3).symm.trans_le (most_le fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact h.2.1.ready (f1 w hw).1.1.1)
    obtain ⟨a, d, nr, -⟩ := h.2.1.node (j := none) h.1 (by omega) g.goes A rfl rfl
      (need_ok.2 ⟨need_ok.2 ⟨h.2.1.ok, fun x hx => ⟨⟨(f1 x hx).2.1, rfl, (near x hx).here⟩, (f1 x hx).2.2⟩⟩, by rw [f2, sum, wval (by omega)]; exact k0⟩) rfl
      ⟨.same rfl, fun _ _ _ c => by rw [op] at c; cases c⟩ ⟨rd.trans_le up, by simp [op]⟩ (by simp [op]) (by simp) ⟨ring ▸ sl.1, sl.2⟩
    exact spec_mono (call_cl (f := fun _ c => Program.concat c (Tables.slice (joined l))) (J := fun _ => False) (P := fun w c => Live c w .Bit k _ ∧ Near c w.val)
      h.2.2 (of_eq q ⟨s', a, none_still d, lv, ew ▸ nr⟩)) fun ⟨_, _⟩ t => ⟨t.1.mono r2.le, t.2⟩
  · obtain ⟨r1, r2⟩ := room e
    obtain ⟨f1, f2, f3⟩ := bits_fair (v := v) (b := b) (u := Script.vec []) (q := []) (x := some x) (y := some r) k0 (.inr rfl) (by rw [nil_val]; exact .nil) (.some hx)
    obtain ⟨y, ey, t⟩ := spec_imp_exists (open_bits E W h.1 hx.1 b.all.val (K := 5 * U) (by omega) r1)
    have t' := opens_cl E W h.1 h.2.1 f1 (h.2.2.sends (.inl rfl) _) (fun w hw o => absurd o (f3 w hw)) (t := 0) (by rw [Nat.max_zero, f2]; simpa [depth, most] using d)
      (K := 5 * U) (by simp [price, nil_val, starWires, Build.room]; omega) r1
    rw [show Script.opens ⟨Script.vec [], some x, none⟩ _ 0 b.program = _ from ey, spec_ok] at t'
    exact spec_mono (call_cl (f := fun all => Script.opens (Script.linear x) all) (J := fun _ => False) (P := fun u c => Opn c u k _) h.2.2
      (of_eq ey ⟨t.1, t'.2.1, t'.2.2.1, t.2.2⟩)) fun ⟨_, _⟩ t => ⟨t.1.mono r2.le, t.2⟩
  · obtain ⟨r1, r2⟩ := room a
    obtain ⟨q, ⟨y, A, rd, op, ring, sl⟩, s', g, lv, ew⟩ := times_eq E W h.1 hx.1 he (K := 1 * U) (by omega) r1
    have cnt := he.1.1.2.2.1
    have ur : u ≤ 180 := let ⟨s, a, e⟩ := he.2.2; e ▸ (h.2.1.rounds.1 s a).1
    obtain ⟨a, d, nr, -⟩ := h.2.1.node (j := none) h.1 (by omega) g.goes A rfl rfl
      (need_ok.2 ⟨need_ok.2 ⟨h.2.1.ok, ⟨hx.1.2.1.2.1, UScalar.eq_of_val_eq (hx.1.2.1.2.2.trans cnt.symm), hx.2.here⟩, he.1.1.2.1⟩, cnt ▸ k0⟩) rfl
      ⟨.same rfl, fun _ _ _ c => by rw [op] at c; cases c⟩ ⟨rd.trans_le (max_le (hx.1.2.2 ▸ h.2.1.ready hx.1.1.1) ur), by simp [op]⟩ (by simp [op]) (by simp)
      ⟨ring ▸ sl.1, sl.2⟩
    exact spec_mono (call_cl (f := fun _ c => Program.and c x e) (J := fun _ => False) (P := fun w c => Live c w .Bit k _ ∧ Near c w.val) h.2.2
      (of_eq q ⟨s', a, none_still d, lv, ew ▸ nr⟩)) fun ⟨_, _⟩ t => ⟨t.1.mono r2.le, t.2⟩
theorem piece_cl {j : ℕ} (k0 : 0 < lanes) (hU : lanes + 1024 = U) (h : CSt v b n) (hj : j < b.program.plan.terms.n.val ∧ b.program.plan.terms.f.val = 1)
    (hn : n + 2 * U < 2 ^ 31) : (call fun _ P => Program.source P (.One (Script.set (2 ^ j))) .Bit (Script.word lanes)) b ⦃ w b' =>
      CSt v b' (n + 2 * U) ∧ SGo b b' ∧ CBits lanes b' w 0 ⦄ := by
  obtain ⟨_, -, bt⟩ := h.1.built
  have n31 := bt.sound.terms.2.2.1
  obtain ⟨q, s, g, t⟩ := piece_eq E W h.1 (k := lanes) (j := j) (K := 2 * U) (by omega) (by omega) hn
  have A : Adds b.program (Build.source (.One (Script.set (2 ^ j))) .Bit (word lanes) b.program).2 [_] [] [] :=
    ⟨snoc_val (v := b.program.plan.nodes) (by have := h.1.lengths; omega), by simp; rfl, by simp; rfl,
      (drawn_on h.1 (by omega) .Source _ .Bit (word lanes) false (¬ Build.Inner .Bit)).2.choose_spec.choose_spec.choose_spec.1.regions, rfl, rfl, rfl⟩
  obtain ⟨a, d, e, -⟩ := h.2.1.node (j := none) h.1 (by omega) g.goes A rfl rfl
    (need_ok.2 ⟨need_ok.2 ⟨need_ok.2 ⟨h.2.1.ok, by simp [Build.Inner]⟩, ⟨(one_holder n31 hj.1).1, (one_holder n31 hj.1).2.trans hj.2.symm⟩,
      .inr ⟨by simp [Build.Binary], by simp [Build.unitOf]⟩⟩, by rw [wval (by omega)]; exact k0⟩) rfl
    ((drawn_units h.1 (by omega) .Source .Bit (word lanes) false (¬ Build.Inner .Bit) _).imp_right (· _ A.nodes)) (by simp) (by simp) (by simp) ⟨rfl, rfl⟩
  exact call_cl (f := fun _ P => Program.source P (.One (Script.set (2 ^ j))) .Bit (Script.word lanes)) (J := fun _ => False)
    (P := fun w c => Live c w .Bit lanes 0 ∧ Near c w.val) h.2.2 (of_eq q ⟨s, a, none_still d, t.1, e⟩)

variable (hk : frazil.tables.constants p.row = ok k)
include hk
section
variable {a g : ℕ} (ha : a < 2) (g0 : 0 < g) (e : lanes = 64 * g) (hU : lanes + 1024 = U) (hv : ringBits p 0 ≤ v) (h : CSt v b n)
include ha g0 e hU h
theorem sources_cl (short) (hn : n + 144 * U < 2 ^ 31) : sourcesOf p k short a lanes b ⦃ x b' => CSt v b' (n + 144 * U) ∧ SGo b b' ∧
    List.Forall₂ (CBits (64 * g) b') x.1 (List.replicate (sourceCounts p k short a).1 0) ∧
    List.Forall₂ (CBits (5 * g) b') x.2 (List.replicate (sourceCounts p k short a).2 0) ⦄ := by
  have le := counts_le hk short ha
  rcases sources_eq p k short a lanes with ⟨q, z⟩ | q <;> rw [q] <;> generalize sourceCounts p k short a = x at *
  · have : x.1 * (2 * U) ≤ 144 * U := by nlinarith
    exact map_spec (fair_cl E W (by omega) hU _ h (by omega)) fun _ _ t => ⟨t.1.mono (by omega), t.2.1, e ▸ t.2.2, by rw [z]; exact .nil⟩
  · have : x.1 * (2 * U) + x.2 * (2 * (5 * g + 1024)) ≤ 144 * U := by nlinarith
    rw [show 5 * lanes / 64 = 5 * g by omega]
    exact then_spec (fair_cl E W (by omega) hU _ h (by omega)) fun own b1 ⟨s1, g1, r1⟩ => map_spec (fair_cl E W (by omega) rfl _ s1 (by omega))
      fun _ _ t => ⟨t.1.mono (by omega), g1.trans t.2.1, e ▸ r1.imp fun _ _ => t.2.1.bits, t.2.2⟩
include hv
theorem squared_cl (hn : n + 2700 * U < 2 ^ 31) : squared p k o a lanes b ⦃ r b' => CSt v b' (n + 2700 * U) ∧ AGo b b' ∧ r.1.2 ≤ 87 ∧ r.1.2 * 512 ≤ n + 2700 * U ⦄ := by
  obtain ⟨r0, r1, r2, r3⟩ := ring_facts p ha
  have hw : half p * (4 + a) ≤ 5 := by nlinarith
  have k0 : 0 < lanes := by omega
  have c2 : (4 + a) * (7 * U) ≤ 35 * U := by nlinarith
  have c3 : (4 + a) * ((16 + 5) * U) ≤ 105 * U := by nlinarith
  unfold squared
  dsimp only
  refine then_spec (sources_cl E W hk ha g0 e hU h _ (by omega)) fun bits b1 ⟨s1, g1, x1, y1⟩ => ?_
  refine then_spec (newLifts_cl E W k0 hU (by omega) (by omega) s1 (by omega)) fun lifts b2 ⟨s2, g2, l2, r2, nd⟩ => ?_
  refine then_spec (newLift_cl E W k0 hU (by omega) (by omega) s2 (by omega)) fun sign b3 ⟨s3, g3, r3, new⟩ => ?_
  refine then_spec (tr_spec (magnitudes_tr (lanes_cl E W (n := n + 186 * U) (N := 1900) (e ▸ hU) (by omega)) g0 (fun _ t => count_ok E W t.1) hk ha
    (m := 0) (s3.mono (by omega)) o.short le_rfl (x1.imp fun _ _ => (g2.trans g3).bits) (y1.imp fun _ _ => (g2.trans g3).bits)))
    fun forms b4 ⟨s4, g4, r4, l4, m4, u4, _⟩ => ?_
  rw [← e] at r4
  obtain ⟨m, z1, -, z3, z4⟩ := g4.unused r3 id
  refine then_spec (call_cl (f := fun _ => Script.low sign.drawn) (J := (sign.drawn = ·)) (P := fun w c => Live c w .Bit lanes 0 ∧ Near c w.val) s4.2.2
    (spec_mono (low_cl E W s4.1 s4.2.1 z1 z3 k0 z4.2.1 (by omega)) fun ⟨_, _⟩ t => ⟨t.1.1, t.2.1, t.2.2.1, t.1.2.2.1, t.2.2.2⟩))
    fun w b5 ⟨s5, g5, r5⟩ => ?_
  have tk : (lifts ++ [sign]).take forms.length = lifts := by rw [l4, ← l2]; simp
  refine map_spec (under_cl E W k0 hU 16 (y := some 0) (r₀ := 79) (by omega) (by simp) s5 (by rw [l4]; omega)
    (r4.imp fun _ _ q => ⟨q.1.imp fun _ _ z => ⟨g5.bits z.1, g5.bits z.2⟩, q.2.imp fun _ _ => g5.bits, q.3⟩) (.some r5)
    (fun t ht => ⟨m4 t ht, .inr rfl⟩) u4 (tk.symm ▸ fun l hl => g5.unused ((g3.trans g4).unused (r2 l hl).1 id) fun q => ?_) (tk.symm ▸ nd))
    fun r b6 ⟨s6, g6, a1, a2⟩ => ?_
  · have := (r2 l hl).1.choose_spec.1.1.1
    rw [q] at new; omega
  · rw [l4] at s6 a2
    exact ⟨s6.mono (by omega), ((((g1.trans g2).trans g3).trans g4).all.trans g5.all).trans g6.all, a1.trans (by omega), a2.trans (by omega)⟩
theorem added_cl (hp : 1 ≤ p.n.val ∧ p.n.val ≤ 4 ∧ p.f.val = 1) (tn : Serves b.program.plan.terms p) (hn : n + 2700 * U < 2 ^ 31) :
    added p k a lanes b ⦃ r b' => CSt v b' (n + 2700 * U) ∧ AGo b b' ∧ r.1.2 ≤ 87 ∧ r.1.2 * 512 ≤ n + 2700 * U ⦄ := by
  obtain ⟨r0, r1, r2, r3⟩ := ring_facts p ha
  have k0 : 0 < lanes := by omega
  have c1 : (4 + a + 1) * p.n.val * (2 * U) ≤ 48 * U := by
    have : (4 + a + 1) * p.n.val ≤ 24 := by nlinarith
    nlinarith
  rw [added_eq]
  generalize hm : ringBits p a - half p - (4 + a) - 1 = m
  refine then_spec (sources_cl E W hk ha g0 e hU h _ (by omega)) fun bits b1 ⟨s1, g1, x1, y1⟩ => ?_
  refine then_spec (fair_cl E W k0 hU 1 s1 (by omega)) fun sign b2 ⟨s2, g2, r2⟩ => ?_
  have t2 : b2.program.plan.terms = b.program.plan.terms := (g1.trans g2).1.goes.1.fixed.1
  refine then_spec (list_from _ (2 * U) _ (fun w d => CBits lanes d w 0) s2 (by rw [List.length_range]; omega) CGo.bits fun c _ d m g s hm =>
    piece_cl E W k0 hU s (by rw [g.1.goes.1.fixed.1, t2, tn.1, tn.2.1]; exact ⟨Nat.mod_lt _ (by omega), hp.2.2⟩) hm) fun pieces b3 ⟨s3, g3, l3, r3⟩ => ?_
  rw [List.length_range] at s3 l3
  refine then_spec (tr_spec (columns_tr (lanes_cl E W (n := n + 200 * U) (N := 2400) (e ▸ hU) (by omega)) g0 (fun _ t => count_ok E W t.1) hk ha
    (m := 0) (s3.mono (by omega)) le_rfl ⟨hp.1, hp.2.1⟩ (x1.imp fun _ _ => (g2.trans g3).bits) (y1.imp fun _ _ => (g2.trans g3).bits)
    (e ▸ r2.imp fun _ _ => g3.bits) (List.forall₂_iff_get.2 ⟨by simpa, fun i h1 _ => by simpa [← e] using r3 _ (List.getElem_mem h1)⟩)))
    fun y b4 ⟨s4, g4, _, _, q3, q4, _⟩ => ?_
  rw [← e] at q3
  refine then_spec (newLift_cl E W k0 hU (by omega) (by omega) s4 (by omega)) fun first b5 ⟨s5, g5, r5, _⟩ => ?_
  have lt : (y.2.tail.map fun _ => 1).length ≤ 2 := by rw [List.length_map, List.length_tail]; omega
  have c2 : (y.2.tail.map fun _ => 1).length * (7 * U) ≤ 14 * U := by nlinarith
  have c3 : y.2.length * ((1 + 5) * U) ≤ 18 * U := by nlinarith
  rw [show (y.2.tail.mapM fun _ => newLift (m - 1) lanes) = (y.2.tail.map fun _ => 1).mapM fun i => newLift (m - i) lanes by rw [List.mapM_map]; rfl]
  refine then_spec (lifts_cl E W k0 hU (m := m) (by omega) (by omega) _ (fun i hi => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hi; omega) s5 (by omega))
    fun rest b6 ⟨s6, g6, _, r6, nd⟩ => ?_
  have g46 := g5.trans g6
  refine map_spec (under_cl E W k0 hU 1 (y := none) (r₀ := 86) (by omega) (by simp) s6 (by omega)
    (q3.imp fun _ _ q => ⟨q.1.1.1.imp fun _ _ z => ⟨g46.bits z.1, g46.bits z.2⟩, q.1.1.2.imp fun _ _ => g46.bits, q.1.1.3⟩) .none
    (Depth.left_of q3 fun _ _ q => ⟨q.2.1, .inl q.2.2⟩) (Depth.right_of q3 fun _ _ q => q.1.2)
    (fun l hl => (List.mem_cons.1 (List.mem_of_mem_take hl)).elim (· ▸ g6.unused r5 id) fun hl => (r6 l hl).1)
    ((List.nodup_cons.2 ⟨fun q => ?_, nd⟩ : (drawns (first :: rest)).Nodup).sublist ((List.take_sublist ..).map _))) fun r b7 ⟨s7, g7, a1, a2⟩ =>
      ⟨s7.mono (by omega), ((((g1.trans g2).trans g3).trans g4).trans g46).all.trans g7.all, a1, a2.trans (by omega)⟩
  obtain ⟨z, hz, q⟩ := List.mem_map.1 q
  have := (r6 z hz).2; have := r5.choose_spec.1.1.1
  have : z.drawn.val = first.drawn.val := congrArg (·.val) q
  omega
end
theorem anyPart_cl (hp : Eleven p) (tn : Serves b.program.plan.terms p) {a g : ℕ} (ha : a < 2) (g0 : 0 < g) (e : lanes = 64 * g) (hU : lanes + 1024 = U)
    (hv : ringBits p 0 ≤ v) (h : CSt v b n) (hn : n + 2700 * U < 2 ^ 31) :
    anyPart p k o a lanes b ⦃ r b' => CSt v b' (n + 2700 * U) ∧ AGo b b' ∧ r.1.2 ≤ 87 ∧ r.1.2 * 512 ≤ n + 2700 * U ⦄ := by
  unfold anyPart
  split
  · exact map_spec (part_cl E W (by omega) hU hk ha hv h (by omega)) fun r d ⟨s, g, x, y⟩ => ⟨s.mono (by omega), g, x.trans (by omega), y.trans (by omega)⟩
  split
  · rename_i c
    have := hp.sizes
    have := (hp.levers fun z => by simp [Pulls, z] at c).2.2.2.2.2.2 c.1
    exact added_cl E W hk ha g0 e hU hv h (by omega) tn hn
  · exact squared_cl E W hk ha g0 e hU hv h hn
theorem nonces_cl (hp : Eleven p) (tn : Serves b.program.plan.terms p) {count : ℕ} (c0 : 0 < count) (hv : ringBits p 0 ≤ v) (h : CSt v b n) (hn : n + (5420 * (1536 * count + 1024) + 2 ^ 23) < 2 ^ 31) :
    nonces p k o count b ⦃ _x b' => CSt v b' (n + (5420 * (1536 * count + 1024) + 2 ^ 23)) ∧ AGo b b' ∧ b'.program.plan.lines.val ≠ [] ⦄ := by
  have rb := Proof.ringBits_le p
  have ok := ring_ok (m := ringBits p 0) (by omega)
  have ni : ¬ Build.Inner (.Z (Script.word (ringBits p 0))) := by simp [Build.Inner]
  generalize hT : n + (5420 * (1536 * count + 1024) + 2 ^ 23) = T at *
  unfold nonces
  refine then_spec (anyPart_cl E W hk hp tn (a := 0) (g := 20 * count) (by omega) (by omega) (by omega) rfl hv h (by omega)) fun ⟨first, a₁⟩ b1 ⟨s1, g1, d1, t1⟩ => ?_
  refine then_spec (anyPart_cl E W hk hp (g1.1.goes.1.fixed.1 ▸ tn) (a := 1) (g := 24 * count) (by omega) (by omega) (by omega) rfl hv s1 (by omega))
    fun ⟨second, a₂⟩ b2 ⟨s2, g2, d2, t2⟩ => ?_
  dsimp only at *
  suffices q : _ ⦃ _x b' => CSt v b' T ∧ SGo b2 b' ∧ b'.program.plan.lines.val ≠ [] ⦄ from
    spec_mono q fun ⟨_, _⟩ t => ⟨t.1, (g1.trans g2).trans t.2.1.all, t.2.2⟩
  refine call_cl (P := fun _ c => c.plan.lines.val ≠ []) s2.2.2 ?_
  generalize hD : max first.2 second.2 = D
  obtain ⟨m, hm, s2⟩ : ∃ m, (D * 512 ≤ m ∧ m + 20 * (1536 * count + 1024) ≤ T) ∧ CSt v b2 m := ⟨_, by omega, s2⟩
  have d : D ≤ 87 := by omega
  clear t1 t2 s1 hT h
  refine then_spec (given_cl E W s2.1 s2.2.1 ok ni (k := 2816 * count) (r := D) (K := 2816 * count + 200) (by omega) (by omega) (by omega)
    (by omega) (by omega)) fun x c1 ⟨⟨u1, h1, x1, y1⟩, k1, q1, n1⟩ => ?_
  refine then_spec (given_cl E W u1 k1 ok ni (k := 2816) (r := 0) (K := 2820) (by omega) (by omega) (by omega) (by omega) (by omega))
    fun key c2 ⟨⟨u2, h2, x2, y2⟩, k2, q2, n2⟩ => ?_
  refine then_spec (given_cl E W u2 k2 ok ni (k := 256 * count) (r := 0) (K := 256 * count + 4) (by omega) (by omega) (by omega) (by omega) (by omega))
    fun minus c3 ⟨⟨u3, h3, x3, y3⟩, k3, q3, n3⟩ => ?_
  have x1' := (h2.trans h3).live x1
  have x2' := h3.live x2
  have fw : formWires (Script.star x key minus) = [minus.val] := by simp [formWires, Script.star, nil_val]
  have rd : reads (Script.star x key minus) = [minus.val, x.val, key.val] := by rw [reads, fw]; simp [starWires, Script.star]
  have nm : Names c3 (Script.star x key minus) (.Z (Script.word (ringBits p 0))) (256 * count) :=
    ⟨by simp [fw], by simp [rd, x3.1, x1'.1, x2'.1], by simpa [fw] using x3.2.1⟩
  have q := (q1.trans q2).trans q3
  have sf : Staffed { b2 with program := c3 } := CGo.staffed (J := fun _ => False) ⟨q, rfl⟩ s2.2.2
  refine then_spec (opens_cl E W u3 k3 ⟨nm, by simp [rd, n3, (q2.trans q3).near n1, q3.near n2], ⟨ni, fun m e => ?_, by omega⟩, fun a ha => ?_⟩
    (sf.sends (.inr ⟨_, rfl⟩) _) (by simp [rd, not_own y3, not_own (h3.grows.isOp y2), not_own ((h2.trans h3).grows.isOp y1)])
    (by simp [readyOf, rd, Build.most, x3.2.2, x1'.2.2, x2'.2.2]; omega) (K := 3600 * count + 4000)
    (by simp [price, room_Z, starWires, Script.star, nil_val, x1'.2.1.2.2, x2'.2.1.2.2]; omega) (by omega))
    fun shown c4 ⟨⟨u4, _⟩, k4, q4, l4⟩ => .ret ⟨u4.mono (by omega), k4, q.trans q4, l4⟩
  · cases e; exact (wval (by omega)).trans_le hv
  · cases ha
    exact ⟨11, x2'.2.1, .inl ⟨⟨_, rfl⟩, Nat.dvd_mul_right .., by rw [show 11 * (256 * count) = 2816 * count by omega]; exact x1'.2.1⟩⟩

end Refine.Frazil.Joined
