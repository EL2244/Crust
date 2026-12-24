import Refine.RimeStamped.Proof.SessionLinks
/-! # The accept bit, the response and the label of the challenges -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess Finset
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
namespace Sess
omit X in
theorem chal_of {p : rime.steer.Pick} {C mu y} (h : IsPick (ρ := ρ) p C mu y) : Chal 60 p.c := by
  have := h.c.2
  rw [← h.c.1] at this
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2.le⟩
omit X in
theorem rows_small : ∀ ρ ∈ served, ρ.L ≤ 12 ∧ ρ.lnMZ < 2 ^ 40 := by decide +kernel
theorem pair_number_at {b c : U16} {i j : Fin ρ.n} (hb : IsParty b i) (hc : IsParty c j) (hn : ρ.n ≤ 16) :
    frame.pair_number b c ⦃ r => r.val = 256 * pairNumber (G := G φ κ) i j ⦄ := by
  unfold IsParty at hb hc
  have := i.isLt; have := j.isLt
  refine spec_mono (pair_number_spec b c (by omega) (by omega)) fun r e => ?_
  rw [e, hb, hc]; rfl
theorem accept_at (hX : Computes φ O) (h : Ready O x g a) {S : SignerSet (G φ κ)} (rest : arith.Pair)
    (hr : IsPair 512 rest (shareOf a.E a.i S)) (tk lb : Array U8 64#usize) (k : Usize) (hk : k.val < ρ.K) (p : rime.steer.Pick)
    (hp : Chal 60 p.c) (y : arith.Pair) {Y : Pair} (hy : IsPair (2 ^ 21) y Y) : session.Signer.accept x rest tk lb k p y
    ⦃ r => r.val = (acceptsAt O a S (dig tk) (dig lb) ⟨k.val, hk⟩ (pz p.c) Y).toNat ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem; have tame := rows_small ρ h.keyed.row.mem
  obtain ⟨pl, e1, -, e2, -⟩ := h.keyed.row.places
  obtain ⟨t, e3, ht⟩ := h.keyed.trials
  unfold session.Signer.accept
  refine spec_bind (times_spec h.keyed.row.level p.c rest hp hr (by norm_num) (by norm_num)) fun w hw => ?_
  step as ⟨pl', e⟩
  obtain rfl : pl' = pl := by simpa [e1] using e
  refine spec_bind (energy_spec w hw.1 hw.2.1 (both_of hw (by norm_num))) fun q ⟨q1, q2, q3⟩ => ?_
  refine spec_bind (exponent_spec _ _ y w q hw.1 hy.1 hw.2.1 (both_of hw (by norm_num)) (both_of hy (by norm_num))
    (by rw [h.keyed.row.d]; exact tame.1) (by rw [e2]; exact tame.2) q1 (by omega)) fun E ⟨hE, _⟩ => ?_
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (h_frame "coin" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at l1 ⊢; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (word_frame a2 _ (by simp at l1 l2; omega)) fun f ⟨a3, _⟩ => ?_
  refine spec_bind (public_frame hX a3 _) fun lab e4 => ?_
  rw [to_slice_val, to_slice_val, ← dig_bytes tk, ← dig_bytes lb, cast16 (by omega)] at e4
  have e5 : dig lab = hs O (.coin (dig tk) (dig lb) ⟨k.val, hk⟩) := dig_of e4
  refine spec_bind (coins_spec hX _ lab _ (by simp)) fun ws hws => spec_bind (wiped_spec _ _) fun u hu => ?_
  have lw : ws.val.length = 64 := by simpa using congrArg List.length hws
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [lw])) fun s5 e6 => ?_
  step as ⟨t', e7⟩
  obtain rfl : t' = t := by simpa [e3] using e7
  refine spec_bind (accept_spec t' _ E (Prf.use φ.F a.rootKey (.coins (hs O (.coin (dig tk) (dig lb) ⟨k.val, hk⟩)))) ht
    (fun j => ?_) (by rw [hE, h.keyed.row.d, e2, hy.2.1])) fun b hb => (spec_ok _).2 ?_
  · have := congrArg (·[j.val]?) hws
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show j.val < ws.val.length by omega), Option.map_some,
      List.getElem?_range (show j.val < (64#usize).val by simp)] at this
    rw [Array.from_slice_val _ _ (by rw [e6]; simpa using lw), e6, deref_val, getElem!_pos _ _ (by omega), Option.some.inj this, h.root, e5]
    congr 1; funext i
    have := i.isLt; have := j.isLt
    simp only [Prf.use, B.take, B.slice, Block.cut, Fin.val_ofNat, Nat.mod_eq_of_lt (show j.val < 64 by omega)]
    rw [dif_pos (by omega)]
    congr 1; exact Fin.ext (by simp; omega)
  · rw [hb, acceptsAt]
    generalize accept _ _ _ _ _ _ _ = z
    cases z <;> rfl

/-! ## Masks and responses -/
theorem mask_with_spec (hX : Computes φ O) (h : Ready O x g a) {S : Finset (Fin ρ.n)} (s : U16) (hs : IsSet s S) {j : Fin ρ.n} (b : U16)
    (hb : IsParty b j) (lab : Array U8 64#usize) (z : Slice Poly) {Z : Vec 7 Fq} (hz : IsVq 7 z.val Z) :
    session.Signer.mask_with x s b lab z
      ⦃ r => IsVq 7 r.val (Z + if a.i < j then maskAt a S (dig lab) j else -maskAt a S (dig lab) j) ⦄ := by
  have := sizes ρ h.keyed.row.mem; have hi := h.party
  have ne : (b != x.share.i) = true ↔ j ≠ a.i := by
    rw [bne_iff_ne, Ne, Ne, UScalar.eq_equiv, hb, hi, Fin.ext_iff]; omega
  unfold session.Signer.mask_with
  refine spec_bind (has_model hs hb) fun c hc => spec_ite (fun d => ?_) fun d => (spec_ok _).2 ?_
  swap
  · rw [Bool.and_eq_true, ne, hc, decide_eq_true_eq] at d
    rw [show maskAt a S (dig lab) j = 0 from if_neg (by rw [mem_erase]; exact d)]; simpa using hz
  rw [Bool.and_eq_true, ne, hc, decide_eq_true_eq] at d
  refine spec_bind (h.pair j b hb d.1) fun k hk => ?_
  refine spec_bind (pair_number_at (φ := φ) (κ := κ) hi hb (by omega)) fun n hn => ?_
  have hn' : n.val + 138 ≤ 2 ^ 32 := by
    have : j.val < ρ.n := j.isLt
    have : a.i.val < ρ.n := a.i.isLt
    rw [hn, pairNumber, number, number]; omega
  have lt : x.share.i < b ↔ a.i < j := by rw [UScalar.lt_equiv, hb, hi, Fin.lt_def]; omega
  rw [maskAt, if_pos (mem_erase.2 d), ← hk]
  by_cases c : a.i < j
  · rw [if_pos (lt.2 c), bind_tc_ok, if_pos c]
    exact spec_mono (add_mask_spec hX k n lab _ z (.inl rfl) hz hn') fun r hr => by simpa [hn, Prf.use] using hr
  · rw [if_neg (mt lt.1 c), bind_tc_ok, if_neg c]
    exact spec_mono (add_mask_spec hX k n lab _ z (.inr rfl) hz hn') fun r hr => by simpa [hn, Prf.use] using hr
theorem add_masks_spec (hX : Computes φ O) (h : Ready O x g a) {S : Finset (Fin ρ.n)} (s : U16) (hs : IsSet s S) (n : U16)
    (hn : n.val = ρ.n) (lab : Array U8 64#usize) (z : Slice Poly) {Z : Vec 7 Fq} (hz : IsVq 7 z.val Z) :
    session.Signer.add_masks x s n lab z ⦃ r => IsVq 7 r.val (Z + masksAt a S (dig lab)) ⦄ := by
  have := sizes ρ h.keyed.row.mem
  unfold session.Signer.add_masks session.Signer.add_masks_loop
  step as ⟨m, hm⟩
  refine span_loop steps16 _ (fun k (r : Slice Poly) => IsVq 7 r.val (Z + ∑ j : Fin ρ.n with j.val + 1 < k,
    if a.i < j then maskAt a S (dig lab) j else -maskAt a S (dig lab) j)) _ _ _ _ (by simpa using hz) ?_ ?_
  · intro b it it' r h1 h2 e hr
    have h1' : 1 ≤ b.val := by simpa using h1
    unfold session.Signer.add_masks_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (mask_with_spec hX h s hs (j := ⟨b.val - 1, by omega⟩) b (by unfold IsParty; dsimp only; omega) lab r hr)
      fun r' hr' => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    rw [show (univ.filter fun j : Fin ρ.n => j.val + 1 < b.val + 1) =
      insert ⟨b.val - 1, by omega⟩ (univ.filter fun j : Fin ρ.n => j.val + 1 < b.val) from
        Finset.ext fun j => by simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
      sum_insert (by simp; omega), add_comm (ite _ _ _), ← add_assoc]
    exact hr'
  · intro it it' r e hr
    unfold session.Signer.add_masks_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [filter_true_of_mem fun j _ => by have := j.isLt; simp; omega] at hr
theorem respond_at (hX : Computes φ O) (h : Ready O x g a) {S : SignerSet (G φ κ)} (sh : arith.Pair)
    (hr : IsPair 512 sh (shareOf a.E a.i S)) (s : U16) (hs : IsSet s S.1) (lb : Array U8 64#usize) (k : Usize) (hk : k.val < ρ.K)
    (c : Poly) (hc : Chal 60 c) (y : arith.Pair) {Y : Vec 7 Fq} (hy : y.one.val.length = 7 ∧ In (-(2 ^ 30)) (2 ^ 30) y.one.val ∧ vq 7 y.one.val = Y) (out : alloc.vec.Vec U8)
    (ho : out.val.length + 5152 ≤ Usize.max) : session.Signer.respond x sh s lb k c y out
    ⦃ r => bytes r.val = bytes out.val ++ responseBytes (Y + scale (pz c) ((ρ.L : Fq)⁻¹ • modq (shareOf a.E a.i S).1) +
      masksAt a S.1 (StampedTie.hs O (.mask (dig lb) ⟨k.val, hk⟩))) ⦄ := by
  have := big; have sz := sizes ρ h.keyed.row.mem; have h5 := h.keyed.row.level.l'
  have hq : (q : ℤ) = 8380417 := rfl
  unfold session.Signer.respond arith.zeros
  refine spec_bind (Steer.rows_spec _ (fun _ => rfl) _ _) fun v hv => spec_bind (wiped_spec _ _) fun w hw => ?_
  subst hw
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (scale_spec c _ w.slice (B := 512) hc (by rw [deref_val]; exact hr.2.2.1) (by norm_num) (by norm_num)
    (by simpa [hr.1.1] using (show w.slice.val.length = 7 from hv.trans h5).symm)) fun u ⟨u1, u2, u3⟩ => ?_
  have lu : u.val.length = 7 := u1.trans (hv.trans h5)
  refine spec_bind (inverse_spec _ (by rw [h.keyed.row.d]; simp; omega)) fun inv ⟨i1, i2, i3⟩ => ?_
  refine spec_bind (respond_spec _ _ inv (by simp [hy.1, lu]) (fun p hp k hk => ?_) (fun i hi => ?_)) fun z hz => ?_
  · exact hy.2.1 p (by simpa using hp) k hk
  · have := MaskedForm.Tie.Sess.In.coef u3 (i := i) (by simpa [hy.1, lu] using hi)
    rw [deref_val, vec_mk_val, abs_mul, abs_of_nonneg i1]
    have : |coef u.val i| ≤ 30720 := by rw [abs_le]; push_cast at this; omega
    nlinarith
  have hz' : IsVq 7 z.val (Y + scale (pz c) ((ρ.L : Fq)⁻¹ • modq (shareOf a.E a.i S).1)) := by
    have l5 : (alloc.vec.Vec.deref y.one).length = 7 := by simp [hy.1]
    have e := u2 7 (by simp [hr.1.1])
    rw [deref_val, show vz 7 sh.one.val = _ from congrArg Prod.fst hr.2.1] at e
    refine ⟨hz.1.trans l5, hz.2.1, funext fun i => ?_⟩
    have := congrFun hz.2.2 (i.cast (by rw [l5]))
    simp only [vq, Fin.val_cast, deref_val, vec_mk_val] at this
    rw [vq, this, scale_smul, ← modq_scale, ← e, ← hy.2.2, ← h.keyed.row.d, ← i3]
    simp [modq, vz, vq, pair, mul_comm]
  refine spec_bind (h_frame "mask" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, _⟩ => ?_
  refine spec_bind (public_frame hX a2 _) fun lab e4 => ?_
  rw [to_slice_val, ← dig_bytes lb, cast16 (by omega)] at e4
  have e5 : dig lab = StampedTie.hs O (.mask (dig lb) ⟨k.val, hk⟩) := dig_of e4
  refine spec_bind (add_masks_spec hX h s hs _ h.keyed.row.n lab z.slice hz') fun r hr' => ?_
  exact put_response out _ (by rw [← e5]; simpa using hr') ho
section
variable {y : group.Group} {S : SignerSet (G φ κ)} {c : Stamped.Batch ρ} {q : Asked ρ} {picks : Slice (Option rime.steer.Pick)}
omit X in
theorem hashes_spec (h : ArePicks O g S c q picks.val) (hK : ρ.K ≤ 256) (len : Usize) (hl : len.val = 64) : session.hashes picks len
    ⦃ r => bytes r.val = (List.ofFn fun k => (pickAt O g S c q k).elim (List.replicate 64 0) (·.ctilde)).flatten ∧ r.val.length = 64 * ρ.K ⦄ := by
  have := big
  unfold session.hashes session.hashes_loop
  refine index_loop _ (fun m (v : alloc.vec.Vec U8) => v.val.length = 64 * m ∧
    bytes v.val = ((List.ofFn fun k => (pickAt O g S c q k).elim (List.replicate 64 0) (·.ctilde)).take m).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' v hm e ⟨h1, h2⟩
    have hm' : m.val < ρ.K := by simpa [h.1] using hm
    unfold session.hashes_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index picks m (by rw [h.1]; exact hm')) fun o ho => ?_
    have c := h.2 ⟨m.val, hm'⟩
    rw [← ho] at c
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hm'), List.flatten_append, ← h2, List.getElem_ofFn]
    generalize pickAt O g S _ q ⟨m.val, _⟩ = z at c ⊢
    cases c with
    | none =>
      unfold session.put_hash
      simp only [bind_assoc_eq]
      refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun u hu => ?_
      step as ⟨v', hv⟩
      · simp [hu.1]; omega
      refine ⟨_, rfl, by simp [hv, hu.1]; omega, ?_⟩
      rw [hv, bytes_append, deref_val, hu.1, hl]; rfl
    | some c =>
      unfold session.put_hash
      have := c.ctilde.2
      step as ⟨v', hv⟩
      · simp; omega
      exact ⟨_, rfl, by simp [hv]; omega, by simp [hv, c.ctilde.1]⟩
  · rintro it it' v e ⟨h1, h2⟩
    unfold session.hashes_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h.1, List.take_of_length_le] using h2, by simpa [h.1] using h1⟩
theorem challenges_spec (hX : Computes φ O) (h : Keyed O y g) (ssid : Array U8 64#usize) (hp : ArePicks O g S c q picks.val) :
    session.challenges y ssid picks ⦃ r => dig r = labelAt O (dig ssid) (pickAt O g S c q) ⦄ := by
  have := sizes ρ h.row.mem; have := big
  unfold session.challenges
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "challenges" h.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (hashes_spec hp (by omega) _ h.row.level.hash) fun v ⟨v1, v2⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at l1 ⊢; omega)) fun f ⟨a2, _⟩ => ?_
  refine spec_mono (public_frame hX a2 _) fun r hr => dig_of ?_
  rw [hr, deref_val, v1, to_slice_val, ← dig_bytes]
  rfl
end
end Sess
end Rime.Mldsa87.StampedTie
