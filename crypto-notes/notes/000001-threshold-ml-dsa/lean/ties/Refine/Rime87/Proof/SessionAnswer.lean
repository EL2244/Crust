import Refine.Rime87.Proof.SessionReveal
import Refine.Rime87.Proof.Coordinator.Bytes
/-! # session.rs: the accept bits and the responses -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess Finset
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
namespace Sess

section
omit X
theorem small_of {n b B : ℕ} {v : List Poly} (hl : v.length = n) (h : In (-b) (b + 1) v) (hb : b ≤ B) : Small B (vz n v) := fun i => by
  have := In.coef h (i := i) (by have := i.isLt; omega)
  unfold vz; omega
theorem both_of {b B : ℕ} {y : arith.Pair} {N : Pair} (h : IsPair b y N) (hb : b ≤ B) : Both B (pair y) :=
  ⟨small_of h.1.1 h.2.2.1 hb, small_of h.1.2 h.2.2.2 hb⟩
theorem chal_of {p : rime.steer.Pick} {C mu y} (h : IsPick p C mu y) : Chal 60 p.c := by
  have := h.c.2
  rw [← h.c.1, admissible, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2.le⟩
end

theorem accept_at (hX : Computes φ O) (h : Ready O x g a) {S : SignerSet (G φ κ)} (rest : arith.Pair)
    (hr : IsPair 512 rest (shareOf a.E a.i S)) (tk lb : Array U8 64#usize) (k : Usize) (hk : k.val < ρ.K) (p : rime.steer.Pick)
    (hp : Chal 60 p.c) (y : arith.Pair) {Y : Pair} (hy : IsPair (2 ^ 21) y Y) : session.Signer.accept x rest tk lb k p y
    ⦃ r => r.val = (acceptsAt O a S (dig tk) (dig lb) ⟨k.val, hk⟩ (pz p.c) Y).toNat ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem; have tame := rows_tame ρ (in_rows h.keyed.row.mem)
  obtain ⟨pl, e1, -, e2, -⟩ := h.keyed.row.places
  obtain ⟨t, e3, ht⟩ := h.keyed.trials
  unfold session.Signer.accept
  refine spec_bind (times_spec h.keyed.row.level p.c rest hp hr (by norm_num) (by norm_num)) fun w hw => ?_
  step as ⟨pl', e⟩
  obtain rfl : pl' = pl := by simpa [e1] using e
  refine spec_bind (energy_spec w hw.1 hw.2.1 (both_of hw (by norm_num))) fun q ⟨q1, q2, q3⟩ => ?_
  refine spec_bind (exponent_spec _ _ y w q hw.1 hy.1 hw.2.1 (both_of hw (by norm_num)) (both_of hy (by norm_num))
    (by rw [h.keyed.row.d]; exact tame.2.2.2.1) (by rw [e2]; exact tame.2.2.2.2) q1 (by omega)) fun E ⟨hE, _⟩ => ?_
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
  refine spec_bind (accept_spec t' _ E (fun j => Prf.use φ.F a.rootKey (.coins (hs O (.coin (dig tk) (dig lb) ⟨k.val, hk⟩))) (.ofNat _ j)) ht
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
  refine spec_bind (pair_number_parties (φ := φ) (κ := κ) hi hb (by omega)) fun n hn => ?_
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
omit X in
theorem put_response (out : alloc.vec.Vec U8) (v : Slice Poly) {Z : Vec 7 Fq} (hv : IsVq 7 v.val Z)
    (ho : out.val.length + 5152 ≤ Usize.max) : pack.put out v 23#u32 ⦃ r => bytes r.val = bytes out.val ++ responseBytes Z ⦄ := by
  refine spec_mono (pack_put_spec out v 23#u32 (by simp) (by simp [hv.1]; omega)) fun o e => ?_
  have l5 : v.length = 7 := hv.1
  simp only [show (23#u32).val = 23 from rfl] at e
  generalize v.length = n at l5 e
  subst l5
  rw [e]
  refine congrArg (bytes out.val ++ bitPack 23 ·) (funext fun i => ?_)
  have := ZMod.val_lt (Z i)
  rw [vq_val hv i, Int.emod_eq_of_lt (by omega) (by unfold q at this; omega), Int.toNat_natCast]
theorem respond_at (hX : Computes φ O) (h : Ready O x g a) {S : SignerSet (G φ κ)} (sh : arith.Pair)
    (hr : IsPair 512 sh (shareOf a.E a.i S)) (s : U16) (hs : IsSet s S.1) (lb : Array U8 64#usize) (k : Usize) (hk : k.val < ρ.K)
    (c : Poly) (hc : Chal 60 c) (y : arith.Pair) {Y : Pair} (hy : IsPair (2 ^ 21) y Y) (out : alloc.vec.Vec U8)
    (ho : out.val.length + 5152 ≤ Usize.max) : session.Signer.respond x sh s lb k c y out
    ⦃ r => bytes r.val = bytes out.val ++ responseBytes (responseAt O a S (dig lb) ⟨k.val, hk⟩ (pz c) Y) ⦄ := by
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
  refine spec_bind (respond_spec _ _ inv (by simp [hy.1.1, lu]) (fun p hp k hk => ?_) (fun i hi => ?_)) fun z hz => ?_
  · have := hy.2.2.1 p (by simpa using hp) k hk
    push_cast at this; omega
  · have := In.coef u3 (i := i) (by simpa [hy.1.1, lu] using hi)
    rw [deref_val, vec_mk_val, abs_mul, abs_of_nonneg i1]
    have : |coef u.val i| ≤ 30720 := by rw [abs_le]; push_cast at this; omega
    nlinarith
  have hz' : IsVq 7 z.val (modq Y.1 + scale (pz c) ((ρ.L : Fq)⁻¹ • modq (shareOf a.E a.i S).1)) := by
    have l5 : (alloc.vec.Vec.deref y.one).length = 7 := by simp [hy.1.1]
    have e := u2 7 (by simp [hr.1.1])
    rw [deref_val, show vz 7 sh.one.val = _ from congrArg Prod.fst hr.2.1] at e
    refine ⟨hz.1.trans l5, hz.2.1, funext fun i => ?_⟩
    have := congrFun hz.2.2 (i.cast (by rw [l5]))
    simp only [vq, Fin.val_cast, deref_val, vec_mk_val] at this
    rw [vq, this, scale_smul, ← modq_scale, ← e, ← hy.2.1, ← h.keyed.row.d, ← i3]
    simp [modq, vz, pair, mul_comm]
  refine spec_bind (h_frame "mask" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, _⟩ => ?_
  refine spec_bind (public_frame hX a2 _) fun lab e4 => ?_
  rw [to_slice_val, ← dig_bytes lb, cast16 (by omega)] at e4
  have e5 : dig lab = Tie.hs O (.mask (dig lb) ⟨k.val, hk⟩) := dig_of e4
  refine spec_bind (add_masks_spec hX h s hs _ h.keyed.row.n lab z.slice hz') fun r hr' => ?_
  exact put_response out _ (by rw [responseAt, ← e5]; simpa using hr') ho
end Sess
end Rime.Mldsa87.MaskedForm.Tie
