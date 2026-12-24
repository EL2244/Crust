import Refine.GyreHelpedBatch.Proof.Circuit.BuildFirst
import Refine.GyreHelpedBatch.Proof.Circuit.BuildValues
/-! # The opening of `D`, and the shows of each round -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq} {an : Ans κ} {r ph : ℕ} {x : circuit.Attempts}

omit [Wide] in
theorem smul_bit (c a : Fq) (δ : Fin κ → Fq) (w : Fin κ → Fq) (v : Fq) (h : ∀ s, c * w s = v) :
    c • bitLin a δ w = bitLin a δ fun _ => v := by
  show Lin.mk _ _ _ = _
  simp only [bitLin, List.map_cons, List.map_nil, smul_zero]
  congr 1
  · congr 2; funext s; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← h s]; ring
  · funext s; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← h s]; ring
omit [Wide] in
theorem smul_trit (c a b : Fq) (r : Fin κ → Fq) (w : Fin κ → Fq) (v : Fq) (h : ∀ s, c * w s = v) :
    c • tritLin a b r w = tritLin a b r fun _ => v := by
  show Lin.mk _ _ _ = _
  simp only [tritLin, List.map_cons, List.map_nil, smul_zero]
  congr 2
  · congr 1; funext s; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← h s]; ring
  · congr 2; funext s; simp only [Pi.mul_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, ← h s]; ring
omit [Wide] in
theorem IsLin.opened {s n} {y R g : Fq} {P Q B U : Lin κ Fq} {C D : Fin κ → Fq} (e : g = 16 * At κ t C + At κ t D)
    (h : IsLin t s (0 + Lin.ofHeld (16 * y + g) + Lin.ofHeld (-R) + (16 : Fq) • P + (16 : Fq) • Q + (16 : Fq) • B + U) n) :
    IsLin t s (Lin.ofHeld ((16 : Fq) • y - R) + (16 : Fq) • (P + Q + B + Lin.ofPub C) + U + Lin.ofPub D) n :=
  h.to (by simp) (by simp [e]; ring) le_rfl
theorem open_d_spec (h : Inv t A kid τ an 5 0 x) (hd : x.dests.val = []) : x.open_d ⦃ Made t A kid τ an 5 ⦄ := by
  have := n1_val; have := n2_val
  unfold circuit.Attempts.open_d
  refine room_spec h.fix _ _ n2_val (by norm_num) _ _ fun o ho => ?_
  refine spec_bind (apply_spec h.fix.mat _ (shortH (At κ t) τ an) (by
    rw [deref_val]; exact holds_ofFn (h.fix.sizes .short) fun i => h.kept (.short i) ⟨.inl (by simp [rndK]), by simp [slot]⟩))
    fun ay hay => ?_
  refine spec_bind (mul_is (is_lit (n := 16) rfl (by norm_num [q])) (is_lit (n := 261888) (by simp [circuit.GAMMA2]) (by norm_num [q])))
    fun c1 h1 => spec_bind (neg_is (is_lit (n := 80) rfl (by norm_num [q]))) fun c2 h2 => spec_bind (add_is h1 h2) fun cst hc => ?_
  have h₀ := h.reopen o x.dests
  replace hd : ({ x with opened := o } : circuit.Attempts).dests.val = [] := hd
  replace ho : ({ x with opened := o } : circuit.Attempts).opened.val.length = _ := ho
  generalize ({ x with opened := o } : circuit.Attempts) = x₀ at h₀ hd ho ⊢
  refine spec_bind (Pₘ := fun (z : circuit.Attempts × alloc.vec.Vec shows.Show) => Acc t A τ an x₀ z.1 z.2.val (names 5)) ?_ ?_
  · unfold circuit.Attempts.open_d_loop0
    refine list_loop _ lK Fin.val _ _ (by simp) (range0 map_lK n2_val)
      (fun p (s : circuit.Attempts × _) => Acc t A τ an x₀ s.1 s.2.val (p.map (.inr <| .d ·))) _ _ (acc_nil hd) ?_ ?_
    · rintro j it it' ⟨y, v⟩ p c hp hj e ha
      have hl : p.map (.inr <| .d ·) ++ [.inr (.d c)] <+: names 5 := by simpa [names] using hp.map (Sum.inr <| Opn.d ·)
      have hy := ha.inv h₀ ((List.prefix_append ..).trans hl)
      have := c.2
      simp only [circuit.Attempts.open_d_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (lin_new (κ := κ) (t := t) _) fun s0 hs0 => ?_
      refine spec_bind (at_spec ay j (by rw [hay.length, List.length_ofFn]; omega)) fun u hu => ?_
      have hu : Is u (Gyre.Circuit.matAct A (shortH (At κ t) τ an) c) := by rw [hu, hj]; exact hay.ofFn_get c
      refine spec_bind (mul_is (is_lit (n := 16) rfl (by norm_num [q])) hu) fun m hm => spec_bind (add_is hm hc) fun m' hm' => ?_
      refine spec_bind (lin_plus hs0.1 hm') fun s1 hs1 => ?_
      refine spec_bind (hy.read (.r c) (by simp [rndK]) (by simp [slot]) _ rfl j hj) fun w hw => spec_bind (neg_is hw) fun w' hw' => ?_
      refine spec_bind (lin_plus hs1.1 hw') fun s2 hs2 => ?_
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      refine spec_bind (add_trit_spec hy (by omega) hs2.1 (by omega) (.m' c 1) i7 (by have := n1_val; simp only [ti, Fin.val_one]; omega)
        (is_lit (n := 48) rfl (by norm_num [q]))) fun s3 hs3 => ?_
      step as ⟨i8, e8⟩
      step as ⟨i9, e9⟩
      step as ⟨i10, e10⟩
      step as ⟨i11, e11⟩
      refine spec_bind (add_trit_spec hy (by omega) hs3.1 (by omega) (.m' c 0) i11 (by have := n1_val; simp only [ti, Fin.val_zero]; omega)
        (is_lit (n := 16) rfl (by norm_num [q]))) fun s4 hs4 => ?_
      step as ⟨i12, e12⟩
      step as ⟨i13, e13⟩
      refine spec_bind (add_bit_spec hy (by omega) hs4.1 (by omega) (.m' c) i13 (by simp only [bi]; omega)
        (is_lit (n := 144) rfl (by norm_num [q]))) fun s5 hs5 => ?_
      generalize hL : (0 : Lin κ Fq) + _ + _ + _ + _ + _ = L at hs5
      refine spec_bind (Pₘ := fun z => z.kind = .Open ∧ IsLin t z (L + uLin τ an c) 9) ?_ fun s6 hs6 => ?_
      · unfold circuit.Attempts.open_d_loop0_loop0
        refine list_loop _ (List.finRange 4) Fin.val _ _ (by simp) rfl (fun p u => u.kind = .Open ∧
          IsLin t u (L + Lin.total (p.map fun b => bitL τ an (.u c b) (2 ^ b.val))) (5 + p.length)) _ _
          ⟨hs5.2.trans (hs4.2.trans (hs3.2.trans (hs2.2.trans (hs1.2.trans hs0.2)))), hs5.1.to (by simp) (by simp) (by simp)⟩ ?_ ?_
        · rintro i it it' u q d hq hi e ⟨k1, g1⟩
          have hl : q.length < 4 := by simpa using hq.length_le
          have := d.2
          simp only [circuit.Attempts.open_d_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
          step as ⟨i2, f2⟩
          step as ⟨i3, f3⟩
          step as ⟨i4, f4⟩
          step as ⟨i5, f5⟩
          refine spec_bind (pow_is i (by omega)) fun w hw => ?_
          refine spec_bind (add_bit_spec hy (by omega) g1 (by omega) (.u c d) i5 (by simp only [bi]; omega) hw) fun u2 hu2 => ?_
          rw [hi] at hu2
          exact (spec_ok _).2 ⟨_, rfl, hu2.2.trans k1, (IsLin.snoc (x := d) hu2.1).to rfl rfl (by simp)⟩
        · rintro it it' u e ⟨k1, g1⟩
          simp only [circuit.Attempts.open_d_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
          exact (spec_ok _).2 ⟨_, rfl, k1, g1⟩
      have fin : IsLin t s6 (dLin (At κ t) τ an A c) 9 := by
        have hs := hs6.2
        rw [← hL, tritL, tritL, ← smul_trit 16 _ _ _ 3 _ fun _ => by norm_num, ← smul_trit 16 _ _ _ 1 ((16 : ℕ) : Fq) fun _ => by norm_num,
          ← smul_bit 16 _ _ 9 _ fun _ => by norm_num] at hs
        refine IsLin.opened (g := (16 : ℕ) * (261888 : ℕ) + -(80 : ℕ)) ?_ hs
        rw [map_neg, at_nat h₀.fix, show (16 * 261888 : Fin κ → Fq) = fun _ : Fin κ => ((16 : ℕ) : Fq) * ((261888 : ℕ) : Fq) from rfl,
          at_const h₀.fix.range.1 h₀.fix.range.2]
        push_cast; ring
      refine spec_bind (push_acc ha _ hl rfl fin.1 (by have := fin.2; simp only [ush, GyreHelped.Small, Lin.toShow, List.length_map]; omega)
        (by simp [hs6.1]) (.D j) (congrArg Sum.inr hj)) ?_
      rintro ⟨y', v'⟩ h'
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h'⟩
    · rintro it it' ⟨y, v⟩ e ha
      simp only [circuit.Attempts.open_d_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ha⟩
  rintro ⟨y, v⟩ ha
  simp only [Std.uncurry_apply_pair]
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, each_ok (f := (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes).zeroize)
    (d := 0#u32) fun _ => rfl, bind_tc_ok]
  refine (spec_ok _).2 ?_
  exact ha.done h₀ (h₀.drawn (by omega)) fun _ => ho

theorem builds (κ r : ℕ) (hr : r < 13) : Builds κ r := by
  intro t A kid τ an x f h hd hf
  have e := h.round
  have done {m : Result (alloc.vec.Vec shows.Show × circuit.Attempts)} (hm : m ⦃ Made t A kid τ an r ⦄) :
      (do let (v, y) ← m; ok (v, y, f)) ⦃ v x' f' => Inv t A kid τ an r 1 x' ∧ Built t A τ an v.val x'.dests.val (shown κ r) ∧
        f'.values = f.values ∧ f'.next.val = f.next.val + 0 ⦄ :=
    spec_bind hm fun ⟨v, y⟩ hy => (spec_ok _).2 ⟨hy.1, hy.2, rfl, rfl⟩
  have is (c : Usize) : x.round = c ↔ r = c.val := by rw [← e]; exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  have lt : x.round < circuit.DIGITS ↔ r < 12 := by rw [← e]; simp only [circuit.DIGITS]; scalar_tac
  have six : circuit.FORMS.val = 6 := by simp [circuit.FORMS]
  unfold circuit.Attempts.build
  simp only [lt]
  simp only [is, circuit.SQUARES, circuit.CUBES, circuit.TIMES, circuit.RANGE, circuit.VALUES, circuit.OPEN_D, circuit.DIGITS,
    UScalar.ofNatCore_val_eq]
  split_ifs with r0 r1 r2 r3 r4 r5 r6 r7
  · subst r0
    exact spec_mono (squares_spec h hd f (hf rfl)) fun ⟨v, y, g⟩ hy => ⟨hy.1.1, hy.1.2, hy.2⟩
  · subst r1; exact done (cubes_spec h hd)
  · subst r2; exact done (times_spec' h hd)
  · subst r3; exact done (range_spec h hd)
  · subst r4; exact done (values_spec' h hd)
  · subst r5; exact done (open_d_spec h hd)
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    split
    · step as ⟨i2, hi2⟩
      step as ⟨g, hg⟩
      have : i1.val = 0 := by scalar_tac
      obtain ⟨j, rfl, hj⟩ : ∃ j : Fin 3, r = 6 + 2 * j.val ∧ g.val = j := ⟨⟨g.val, by omega⟩, by simp only; omega, rfl⟩
      exact done (forms_spec j h hd g hj)
    · step as ⟨i2, hi2⟩
      step as ⟨g, hg⟩
      have : i1.val ≠ 0 := by scalar_tac
      obtain ⟨j, rfl, hj⟩ : ∃ j : Fin 3, r = 7 + 2 * j.val ∧ g.val = j := ⟨⟨g.val, by omega⟩, by simp only; omega, rfl⟩
      exact done (tests_spec' j h hd g hj)
  · subst r7; exact done (digits_spec' h hd)
  · omega
end Refine.GyreHelpedBatch.Attempt
