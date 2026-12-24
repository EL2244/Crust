import Refine.MoulinUnaided.Proof.Program.BatchLoops
/-! # src/batch/program.rs: the loops that let rows carry values, and keep -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Bat
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable {V : View} {R : Run} {p p' : program.Program} {ls ms : List Lab} {h c d n nb : ℕ}

theorem cell_at {α : Type} [Inhabited α] (v : alloc.vec.Vec α) {i : Usize} (hi : i.val < v.val.length) :
    v.index_mut_usize i ⦃ r => r.1 = v.val[i.val]! ∧ ∀ x, (r.2 x).val = v.val.set i.val x ⦄ :=
  alloc.vec.Vec.index_mut_slice_index v i ▸ vec_cell v hi
theorem own_row {ρ : RowId} {m : ℕ} (i : ℕ → ℕ) : ∀ l ∈ ties m fun k => maskAt ρ (i k), ∃ r < 1, ∃ j, l = .tie (maskAt ρ j) :=
  fun _ hl => let ⟨_, _, e⟩ := mem_ties.1 hl; ⟨0, one_pos, _, e.symm⟩
variable [Ext] (T : Told V R) (s : St V R p ls h c) (hV : V.k = .batch nb) (hc : c + 2 ^ 22 < 2 ^ 31)
include T s hV hc
theorem gram_loop {v} {b : Usize} (hb : b.val = 4 * nb) (a : AllCarried V v.val ls) {m : program.Wires}
    (hm : Means V R p m 2946 fun i => atom (.cell (mName i))) (rdy : Rdys p m)
    (hp : ls ++ each (4 * nb) (fun a => ties 128 fun i => maskAt (.gate (tn a)) (3072 + i)) <+: plan V) :
    batch.program.BatchProgram.round_1_loop1 ⟨0#usize, b⟩ v p m ⦃ y =>
      let ms := each (4 * nb) fun a => ties 128 fun i => maskAt (.gate (tn a)) (3072 + i)
      Go V R p y.2 ls ms h c (2 ^ 19) ∧ AllCarried V y.1.val (ls ++ ms) ⦄ := by
  obtain ⟨h8, -, -⟩ := eight T hV
  refine spec_mono (sweep _ (fun i v _ => AllCarried V v.val (ls ++ each i fun a => ties 128 fun i => maskAt (.gate (tn a)) (3072 + i)))
    _ 389 hb s (by simpa [each_zero] using a) ?_ fun _ _ _ _ e => ?_) fun y ⟨g, w⟩ => ⟨g.weaken (by omega), w⟩
  · intro i it it' v q hi e st l w
    simp only [batch.program.BatchProgram.round_1_loop1.body, e, bind_tc_ok]
    unfold batch.program.GRAM_AT batch.program.U_AT moulin_core.dist.COORDINATES placement.GRAM placement.SLOTS_OF_U
    step as ⟨k, ek⟩
    step as ⟨k1, e1⟩
    have hj := set_gate hV hi (j := k1.val) (by scalar_tac)
    obtain ⟨lt, gate⟩ := w.get hj
    refine spec_bind (cell_at v lt) ?_
    rintro ⟨_, back⟩ ⟨rfl, eb⟩
    dsimp only at eb
    step as ⟨k2, e2⟩
    refine spec_bind (m_slice st.good.toFormed (hm.mono l) (s := 2816#usize) (e := k2) (by scalar_tac) (by scalar_tac)) fun u hu => ?_
    rw [show k2.val - (2816#usize).val = 128 by scalar_tac] at hu
    step as ⟨k3, e3⟩
    have e3 : k3.val = 3072 := by scalar_tac
    refine spec_bind (carry_in_row_spec T st gate one_pos (first := k3) (by omega) hu.1 (hu.2 (rdy.mono hm.valid l))
      (fun t ht => e3 ▸ gram_masked _ ht) (by rw [e3]; exact pre_each hp hi) (by omega)) ?_
    rintro ⟨S, q'⟩ ⟨g, cr⟩
    dsimp only at g cr
    rw [e3] at g cr
    exact spec.ret ⟨_, _, rfl, g, by rw [eb, each_succ, ← List.append_assoc]; exact w.set T.valid hj cr (own_row (3072 + ·))⟩
  · simp only [batch.program.BatchProgram.round_1_loop1.body, e, bind_tc_ok]; rfl
theorem cover_loop {v} {b : Usize} (hb : b.val = 4 * nb) (a : AllCarried V v.val ls)
    (hp : ls ++ each (4 * nb) (fun a => ties 426 fun i => maskAt (.cover (tn a) (.ofNat _ (3 + i))) 0) <+: plan V) :
    batch.program.BatchProgram.round_1_loop2 ⟨0#usize, b⟩ v p b ⦃ y =>
      let ms := each (4 * nb) fun a => ties 426 fun i => maskAt (.cover (tn a) (.ofNat _ (3 + i))) 0
      Go V R p y.2 ls ms h c (2 ^ 19) ∧ AllCarried V y.1.val (ls ++ ms) ⦄ := by
  obtain ⟨h8, -, -⟩ := eight T hV
  refine spec_mono (sweep _ (fun i v _ => AllCarried V v.val
    (ls ++ each i fun a => ties 426 fun i => maskAt (.cover (tn a) (.ofNat _ (3 + i))) 0))
    _ (2 ^ 13) hb s (by simpa [each_zero] using a) ?_ fun _ _ _ _ e => ?_) fun y ⟨g, w⟩ => ⟨g.weaken (by omega), w⟩
  · intro i it it' v q hi e st l w
    simp only [batch.program.BatchProgram.round_1_loop2.body, e, bind_tc_ok]
    step as ⟨k, ek⟩
    step as ⟨k1, e1⟩
    step as ⟨k2, e2⟩
    have hj := set_cover hV hi (j := k2.val) (by scalar_tac)
    obtain ⟨lt, cover⟩ := w.get hj
    refine spec_bind (cell_at v lt) ?_
    rintro ⟨_, back⟩ ⟨rfl, eb⟩
    dsimp only at eb
    refine spec_bind (extension_carried T st cover (pre_each hp hi) (by omega)) ?_
    rintro ⟨q', S⟩ ⟨g, cr⟩
    dsimp only at g cr
    refine spec.ret ⟨_, _, rfl, g, ?_⟩
    rw [eb, each_succ, ← List.append_assoc]
    refine w.set T.valid hj cr fun l hl => ?_
    obtain ⟨t, ht, rfl⟩ := mem_ties.1 hl
    exact ⟨3 + t, by omega, 0, rfl⟩
  · simp only [batch.program.BatchProgram.round_1_loop2.body, e, bind_tc_ok]; rfl
variable {x : batch.program.BatchProgram} {b : Usize} (hb : b.val = 4 * nb) (a : AllCarried V x.sets.val ls)
include hb a
theorem nonce_loop (bl : Blocks V R nb p x.blocks.val 2 True)
    (hp : ls ++ each (4 * nb) (fun a => ties 2816 (maskAt (.gate (tn a)))) <+: plan V) :
    batch.program.BatchProgram.round_3_loop0 ⟨0#usize, b⟩ x p ⦃ y => ∃ v, y.1 = { x with sets := v } ∧
      let ms := each (4 * nb) fun a => ties 2816 (maskAt (.gate (tn a)))
      Go V R p y.2 ls ms h c (2 ^ 19) ∧ AllCarried V v.val (ls ++ ms) ⦄ := by
  obtain ⟨h8, -, -⟩ := eight T hV
  refine spec_mono (sweep _ (fun i y _ => ∃ v, y = { x with sets := v } ∧
    AllCarried V v.val (ls ++ each i fun a => ties 2816 (maskAt (.gate (tn a))))) _ (2 ^ 14) hb s
    ⟨_, rfl, by simpa [each_zero] using a⟩ ?_ fun _ _ _ _ e => ?_) fun y ⟨g, v, e, w⟩ => ⟨v, e, g.weaken (by omega), w⟩
  · rintro i it it' _ q hi e st l ⟨v, rfl, w⟩
    simp only [batch.program.BatchProgram.round_3_loop0.body, e, bind_tc_ok, gadgets.NonceBlock.impl.nonces]
    unfold moulin_core.dist.COORDINATES
    refine spec_bind attempts_four fun f ef => ?_
    step as ⟨k, ek⟩
    step as ⟨k1, e1⟩
    refine spec_bind attempts_four fun f' ef' => ?_
    step as ⟨k2, e2⟩
    have e1 : k1.val = 2816 * (i.val % 4) := by rw [e1, ek, ef]
    have e2 : k2.val = i.val / 4 := by rw [e2, ef']
    have lt2 : k2.val < nb := by omega
    refine spec_bind (vec_read x.blocks (bl.1 ▸ lt2)) ?_
    rintro _ rfl
    obtain ⟨hn, rn⟩ := ((bl.2 k2 lt2).mono l).nonces le_rfl
    step as ⟨k3, e3⟩
    refine spec_bind (m_slice st.good.toFormed hn (s := k1) (e := k3) (by scalar_tac) (by scalar_tac)) fun u hu => ?_
    have ru := hu.2 (rn trivial)
    have hu := hu.1
    rw [show k3.val - k1.val = 2816 by scalar_tac, e1, e2] at hu
    refine spec_bind (m_map st hu (m := .Ntt) ⟨11, rfl⟩ (by omega)) ?_
    rintro ⟨sl, q1⟩ ⟨g1, hs, rs⟩
    dsimp only at g1 hs rs
    step as ⟨k4, e4⟩
    step as ⟨k5, e5⟩
    have hj := set_gate hV hi (j := k5.val) (by scalar_tac)
    obtain ⟨lt, gate⟩ := w.get hj
    refine spec_bind (cell_at v lt) ?_
    rintro ⟨_, back⟩ ⟨rfl, eb⟩
    dsimp only at eb
    have z : (fun t => maskAt (.gate (tn i)) ((0#usize).val + t)) = maskAt (.gate (tn i)) := funext fun t => by simp
    refine spec_bind (carry_in_row_spec T g1.st0 gate one_pos (first := 0#usize) (by simp) hs (rs ru)
      (fun t ht => nonce_masked (by omega) ht) (by rw [z]; exact pre_each hp hi) (by omega)) ?_
    rintro ⟨S, q'⟩ ⟨g, cr⟩
    dsimp only at g cr
    rw [z] at g cr
    exact spec.ret ⟨_, _, rfl, (g1.ahead g).weaken (by norm_num), _, rfl,
      by rw [eb, each_succ, ← List.append_assoc]; exact w.set T.valid hj cr (own_row id)⟩
  · simp only [batch.program.BatchProgram.round_3_loop0.body, e, bind_tc_ok]; rfl
theorem cross_loop (f : Fixed V nb p x) (hh : ls.length = h) {pre pre' : List Lab}
    (hx : pre ++ each (4 * nb) (fun a => ties 2816 (maskAt (.gate (tn a)))) <+: ls) (hy : pre' ++ copyLabs V.k <+: ls)
    (hz : x.copied.first.val = next V pre')
    (hp : ls ++ each (4 * nb) (fun a => ties 256 fun i => maskAt (.gate (tn a)) (2816 + i)) <+: plan V) :
    batch.program.BatchProgram.round_4_loop ⟨0#usize, b⟩ x p ⦃ y => ∃ v, y.1 = { x with sets := v } ∧
      let ms := each (4 * nb) fun a => ties 256 fun i => maskAt (.gate (tn a)) (2816 + i)
      Go V R p y.2 ls ms h c (2 ^ 20) ∧ AllCarried V v.val (ls ++ ms) ⦄ := by
  obtain ⟨h8, -, -⟩ := eight T hV
  refine spec_mono (sweep _ (fun i y _ => ∃ v, y = { x with sets := v } ∧
    AllCarried V v.val (ls ++ each i fun a => ties 256 fun i => maskAt (.gate (tn a)) (2816 + i))) _ (2 ^ 15) hb s
    ⟨_, rfl, by simpa [each_zero] using a⟩ ?_ fun _ _ _ _ e => ?_) fun y ⟨g, v, e, w⟩ => ⟨v, e, g.weaken (by omega), w⟩
  · rintro i it it' _ q hi e st l ⟨v, rfl, w⟩
    simp only [batch.program.BatchProgram.round_4_loop.body, e, bind_tc_ok]
    rw [show batch.program.U_AT = 2816#usize by unfold batch.program.U_AT moulin_core.dist.COORDINATES; rfl]
    have hx' := pre_each hx hi
    refine spec_bind (masked_u_spec T st hV (x := { x with sets := v }) (f.mono l).set w hi (List.prefix_append _ _) hh
      (pre_left (pre_each hp hi)) hx' hy hz (by omega)) ?_
    rintro ⟨u, q1⟩ ⟨g1, ru, hu⟩
    dsimp only at g1 ru hu
    clear hx' hx hy hh hz
    step as ⟨k, ek⟩
    step as ⟨k1, e1⟩
    have hj := set_gate hV hi (j := k1.val) (by scalar_tac)
    obtain ⟨lt, gate⟩ := w.get hj
    refine spec_bind (cell_at v lt) ?_
    rintro ⟨_, back⟩ ⟨rfl, eb⟩
    dsimp only at eb
    refine spec_bind (carry_in_row_spec T g1.st0 gate one_pos (first := 2816#usize) (by simp) hu ru (fun _ _ => rfl)
      (pre_each hp hi) (by omega)) ?_
    rintro ⟨S, q'⟩ ⟨g, cr⟩
    dsimp only at g cr
    exact spec.ret ⟨_, _, rfl, (g1.ahead g).weaken (by norm_num), _, rfl,
      by rw [eb, each_succ, ← List.append_assoc]; exact w.set T.valid hj cr (own_row (2816 + ·))⟩
  · simp only [batch.program.BatchProgram.round_4_loop.body, e, bind_tc_ok]; rfl
variable (ch : Chosen V nb x.chosen.val) (no : Noises V R nb p x.noise.val true cmpsOf 5 2 True True (plan V))
  (heard : ∀ a < 4 * nb, ∀ j, Lab.good (.try (tn a) j) ∈ ls)
include ch no heard
theorem sum_loop' (hp : ls ++ each (4 * nb)
      (fun a => if (V.taken (tn a)).isSome then ties 1 fun _ => maskAt (.gate (tn a)) 3200 else []) <+: plan V) :
    batch.program.BatchProgram.round_8_loop1 ⟨0#usize, b⟩ x p ⦃ y => ∃ v, y.1 = { x with sets := v } ∧
      let ms := each (4 * nb) fun a => if (V.taken (tn a)).isSome then ties 1 fun _ => maskAt (.gate (tn a)) 3200 else []
      Go V R p y.2 ls ms h c (2 ^ 20) ∧ AllCarried V v.val (ls ++ ms) ⦄ := by
  obtain ⟨h8, eb', -⟩ := eight T hV
  refine spec_mono (sweep _ (fun i y _ => ∃ v, y = { x with sets := v } ∧ AllCarried V v.val
    (ls ++ each i fun a => if (V.taken (tn a)).isSome then ties 1 fun _ => maskAt (.gate (tn a)) 3200 else [])) _ (2 ^ 15) hb s
    ⟨_, rfl, by simpa [each_zero] using a⟩ ?_ fun _ _ _ _ e => ?_) fun y ⟨g, v, e, w⟩ => ⟨v, e, g.weaken (by omega), w⟩
  · rintro i it it' _ q hi e st l ⟨v, rfl, w⟩
    simp only [batch.program.BatchProgram.round_8_loop1.body, e, bind_tc_ok]
    refine spec_bind (vec_read x.chosen (ch.1 ▸ hi)) fun j ej => ?_
    obtain ⟨t1, t2⟩ := taken_lt (ej ▸ ch.2 i hi : j.val = _)
    have pre := pre_each hp hi
    rw [each_succ]
    by_cases tk : (V.taken (tn i)).isSome
    · have lt2 : j.val < 2 := by have := t1.2 tk; unfold moulin_core.dist.CANDIDATES at this; scalar_tac
      rw [if_pos (t1.2 tk)]
      simp only [if_pos tk] at pre ⊢
      refine spec_bind (vec_read x.noise (no.1 ▸ hi)) ?_
      rintro _ rfl
      refine spec_bind (vec_read x.chosen (ch.1 ▸ hi)) fun j' ej' => ?_
      obtain rfl : j' = j := ej'.trans ej.symm
      refine spec_bind (masked_noise_spec T st (eb' ▸ hi) (by omega) (((no.2 i hi).mono l).shorter (pre_left pre)
        fun j => List.mem_append_left _ (heard i hi j)) lt2) ?_
      rintro ⟨u, q1⟩ ⟨g1, ru, hu⟩
      dsimp only at g1 ru hu
      step as ⟨k, ek⟩
      step as ⟨k1, e1⟩
      have hj := set_gate hV hi (j := k1.val) (by scalar_tac)
      obtain ⟨lt, gate⟩ := w.get hj
      refine spec_bind (cell_at v lt) ?_
      rintro ⟨_, back⟩ ⟨rfl, eb⟩
      dsimp only at eb
      refine spec_bind (run_spec g1.st0.good.toFormed (w := u) (len := 1#usize) hu.1) fun r hr => ?_
      obtain ⟨mr, rr⟩ := hr.wired (V := V) (R := R) (l := [u]) (X := fun _ => V.masked (.gate (tn i)) 3200) (rdy := True)
        (Wired.nil.push ⟨by rw [View.masked, if_neg (by omega), if_neg (by omega), if_neg (by omega), t2 lt2]; exact hu, fun _ => ru⟩)
        fun t ht => by obtain rfl : t = 0 := by scalar_tac
                       rfl
      unfold batch.program.NOISE_AT placement.TEST_ROW_MASKS moulin_core.dist.COORDINATES placement.GRAM placement.SLOTS_OF_U
      simp only [bind_assoc_eq]
      step as ⟨n0, f0⟩
      step as ⟨n1, f1⟩
      step as ⟨n2, f2⟩
      step as ⟨n3, f3⟩
      have f3 : n3.val = 3200 := by scalar_tac
      have z : (ties 1 fun t => maskAt (.gate (tn i)) (n3.val + t)) = ties 1 fun _ => maskAt (.gate (tn i)) 3200 := by rw [f3]; rfl
      refine spec_bind (carry_in_row_spec T g1.st0 gate one_pos (first := n3) (m := 1) (by omega) mr (rr trivial)
        (fun t ht => by rw [f3, show t = 0 by omega]) (z ▸ pre) (by omega)) ?_
      rintro ⟨S, q'⟩ ⟨g, cr⟩
      dsimp only at g cr
      rw [z] at g cr
      exact spec.ret ⟨_, _, rfl, (g1.ahead g).weaken (by norm_num), _, rfl,
        by rw [eb, ← List.append_assoc]; exact w.set T.valid hj cr (own_row fun _ => 3200)⟩
    · rw [if_neg fun z => tk (t1.1 z)]
      simp only [if_neg tk, List.append_nil]
      exact spec.ret ⟨_, _, rfl, (Go.refl st).weaken (by omega), _, rfl, w⟩
  · simp only [batch.program.BatchProgram.round_8_loop1.body, e, bind_tc_ok]; rfl
theorem cell_loop (hp : ls ++ each (4 * nb)
      (fun a => if (V.taken (tn a)).isSome then ties 120 (maskAt (.cell (tn a))) else []) <+: plan V) :
    batch.program.BatchProgram.round_8_loop2 ⟨0#usize, b⟩ x p ⦃ y => ∃ v, y.1 = { x with sets := v } ∧
      let ms := each (4 * nb) fun a => if (V.taken (tn a)).isSome then ties 120 (maskAt (.cell (tn a))) else []
      Go V R p y.2 ls ms h c (2 ^ 20) ∧ AllCarried V v.val (ls ++ ms) ⦄ := by
  obtain ⟨h8, eb', -⟩ := eight T hV
  refine spec_mono (sweep _ (fun i y _ => ∃ v, y = { x with sets := v } ∧ AllCarried V v.val
    (ls ++ each i fun a => if (V.taken (tn a)).isSome then ties 120 (maskAt (.cell (tn a))) else [])) _ (2 ^ 15) hb s
    ⟨_, rfl, by simpa [each_zero] using a⟩ ?_ fun _ _ _ _ e => ?_) fun y ⟨g, v, e, w⟩ => ⟨v, e, g.weaken (by omega), w⟩
  · rintro i it it' _ q hi e st l ⟨v, rfl, w⟩
    simp only [batch.program.BatchProgram.round_8_loop2.body, e, bind_tc_ok]
    refine spec_bind (vec_read x.chosen (ch.1 ▸ hi)) fun j ej => ?_
    obtain ⟨t1, t2⟩ := taken_lt (ej ▸ ch.2 i hi : j.val = _)
    have pre := pre_each hp hi
    rw [each_succ]
    by_cases tk : (V.taken (tn i)).isSome
    · have lt2 : j.val < 2 := by have := t1.2 tk; unfold moulin_core.dist.CANDIDATES at this; scalar_tac
      rw [if_pos (t1.2 tk)]
      simp only [if_pos tk] at pre ⊢
      refine spec_bind (vec_read x.noise (no.1 ▸ hi)) ?_
      rintro _ rfl
      refine spec_bind (vec_read x.chosen (ch.1 ▸ hi)) fun j' ej' => ?_
      obtain rfl : j' = j := ej'.trans ej.symm
      refine spec_bind (cell_bits_spec T st (eb' ▸ hi) (by omega) (((no.2 i hi).mono l).shorter (pre_left pre)
        fun j => List.mem_append_left _ (heard i hi j)) lt2) ?_
      rintro ⟨u, q1⟩ ⟨g1, ru, hu⟩
      dsimp only at g1 ru hu
      step as ⟨k, ek⟩
      step as ⟨k1, e1⟩
      have hj := set_cell hV hi (j := k1.val) (by scalar_tac)
      obtain ⟨lt, row⟩ := w.get hj
      refine spec_bind (cell_at v lt) ?_
      rintro ⟨_, back⟩ ⟨rfl, eb⟩
      dsimp only at eb
      have z : (fun t => maskAt (.cell (tn i)) ((0#usize).val + t)) = maskAt (.cell (tn i)) := funext fun t => by simp
      refine spec_bind (carry_in_row_spec T g1.st0 row one_pos (first := 0#usize) (by simp) hu ru (fun t ht => ?_) (z ▸ pre)
        (by omega)) ?_
      · rw [View.masked, t2 lt2, show (0#usize).val + t = t by simp, MoulinUnaided.Box.nth, dif_pos ht]
        exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt ht).symm)
      rintro ⟨S, q'⟩ ⟨g, cr⟩
      dsimp only at g cr
      rw [z] at g cr
      exact spec.ret ⟨_, _, rfl, (g1.ahead g).weaken (by norm_num), _, rfl,
        by rw [eb, ← List.append_assoc]; exact w.set T.valid hj cr (own_row id)⟩
    · rw [if_neg fun z => tk (t1.1 z)]
      simp only [if_neg tk, List.append_nil]
      exact spec.ret ⟨_, _, rfl, (Go.refl st).weaken (by omega), _, rfl, w⟩
  · simp only [batch.program.BatchProgram.round_8_loop2.body, e, bind_tc_ok]; rfl
end Refine.MoulinUnaided.Prog.Bat
