import Refine.RimeOpen.Proof.Outcomes
/-! # open.rs: what Sign sends -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open ControlFlow Sess
attribute [local irreducible] valuesAt gaussianSample floorOn short Rime.le outcome sumTest steerAt
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}
variable {r : open.OpenRevealed} {k : Token ℓ (φ.world κ)} {c : Content ℓ}
omit X in
theorem code_lt (o : Outcome) : codeOf o < 4 := by cases o <;> simp [codeOf]
omit X in
theorem settle_excuse (t : Verdict) (sb : Bool) (z res cs) (h : codeOf (settle t sb z res cs).1 = 2) : outcomeBytes (settle t sb z res cs).1 = cs.bytes := by
  cases t <;> cases sb <;> simp [settle, codeOf] at h <;> rfl
omit X in
theorem excuse_seed {w : Values ℓ} {p : Fin ℓ.K → Option Pick} (m : Fin ℓ.K) (h : codeOf (resultAt O g a k.S c w p m).1 = 2) :
    outcomeBytes (resultAt O g a k.S c w p m).1 = (w.seed (live ℓ.K c.pick m)).2.bytes := by
  have er := resultAt.eq_1 O g a k.S c w p m
  cases ep : p m with
  | none =>
    rw [ep, Option.elim_none] at er
    rw [er] at h; simp [codeOf] at h
  | some y =>
    rw [ep, Option.elim_some] at er
    dsimp only at er
    rw [outcome_eq _ _ _ _ _ _ rfl rfl] at er
    rw [er] at h ⊢
    exact settle_excuse _ _ _ _ _ h
theorem release_spec (h : Ready O x g a) (hr : IsRevealed O g a r k c) (o : open.Outcomes) {p : Fin ℓ.K → Option Pick}
    (ho : Noted (fun m => (resultAt O g a k.S c (valuesAt O g a k) p m).1) ℓ.K o) : open.Signer.release x r o ⦃ out =>
      bytes out.val = signBytes (fun m => (resultAt O g a k.S c (valuesAt O g a k) p m).1) ∧ out.val.length ≤ 2 ^ 20 ⦄ := by
  have := big; have := line_sizes ℓ h.keyed.row.mem; have h5 := h.keyed.row.level.l'
  have ex := fun m => excuse_seed (O := O) (g := g) (a := a) (k := k) (c := c) (w := valuesAt O g a k) (p := p) m
  have sds := hr.c'.seeds
  generalize hR : (fun m => (resultAt O g a k.S c (valuesAt O g a k) p m).1) = R at ho ⊢
  replace ex : ∀ m, codeOf (R m) = 2 → outcomeBytes (R m) = ((valuesAt O g a k).seed (live ℓ.K c.pick m)).2.bytes := by
    subst hR; exact ex
  obtain ⟨n1, n2, n3⟩ := ho
  have ll := (live_at hr.live ⟨0, by omega⟩).1
  unfold open.Signer.release
  refine spec_bind (ct.open_slice_spec _ _) fun _ _ => ?_
  step as ⟨len, hl⟩
  rw [h5] at hl
  refine spec_bind (pack_put_codes_spec _ _ (.inr rfl) (fun d hd => ?_) (by simp; omega)) fun out e0 => ?_
  · rw [deref_val] at hd
    obtain ⟨j, hj, rfl⟩ := mem_get hd
    have hj' : j < ℓ.K := by omega
    exact (n3 ⟨j, hj'⟩ hj').1.trans_lt (code_lt _)
  have e1 : bytes out.val = codesBytes fun m => codeOf (R m) := by
    rw [e0, codesBytes, Slice.length, deref_val, n1, show (2#usize).val = 2 from rfl, Nat.Iio_eq_range, Finset.sum_range]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [(n3 j j.isLt).1, pow_mul]; rfl)
  have lo : out.val.length ≤ 64 := by have := of_bytes e0; simp [n1] at this; omega
  unfold open.Signer.release_loop
  refine index_loop _ (fun m (z : alloc.vec.Vec U8 × alloc.vec.Vec U8) => z.1 = o.responses ∧ z.2.val.length ≤ 64 + 3200 * m ∧
    bytes z.2.val = bytes out.val ++ ((List.finRange ℓ.K).take m).flatMap fun j => outcomeBytes (R j)) _ _ _ _ (by simp) ⟨rfl, by simpa, by simp⟩ ?_ ?_
  · rintro m it it' ⟨w, y⟩ hm e ⟨h1, h2, h3⟩
    have hk : m.val < ℓ.K := by simp at hm; omega
    dsimp only at h1 h2 h3
    subst h1
    obtain ⟨c1, c2⟩ := n3 ⟨m, hk⟩ hk
    have more : ∀ {y' : alloc.vec.Vec U8} {s : List U8}, y'.val = y.val ++ s → s.length ≤ 3200 → bytes s = outcomeBytes (R ⟨m, hk⟩) →
        y'.val.length ≤ 64 + 3200 * (m.val + 1) ∧ bytes y'.val = bytes out.val ++ ((List.finRange ℓ.K).take (m.val + 1)).flatMap fun j => outcomeBytes (R j) :=
      fun u1 u2 u3 => ⟨by rw [u1, List.length_append]; omega, by
        rw [u1, bytes_append, h3, take_next hk, List.flatMap_append, List.flatMap_singleton, u3, List.append_assoc]⟩
    unfold open.Signer.release_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index _ m (by omega)) fun d hd => spec_ite (fun u => ?_) fun u => ?_
    · step as ⟨i1, f1⟩
      step as ⟨i2, f2⟩
      have : len.val * i2.val ≤ Usize.max := by rw [hl, f2]; omega
      step as ⟨i3, f3⟩
      rw [hl] at f1 f3
      step as ⟨s, hs', ls⟩
      refine spec_bind (extend_spec _ _ (by simp only [Slice.length] at ls ⊢; omega)) fun y' hy => (spec_ok _).2 ⟨_, rfl, rfl, more hy (by simp only [Slice.length] at ls; omega) ?_⟩
      rw [hs', List.slice, bytes_take, bytes_drop, f1, show i3.val - 640 * 5 * m.val = 3200 by omega, ← c2 (by rw [← c1, ← hd, u]; rfl)]
    refine spec_bind (vec_index _ m (by omega)) fun d' hd' => spec_ite (fun u' => ?_) fun u' => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    · refine spec_bind (vec_index _ m (by omega)) fun j hj => ?_
      rw [show j = r.live.val[(⟨m.val, hk⟩ : Fin ℓ.K).val]! from hj] 
      have l2 := (live_at hr.live ⟨m, hk⟩).2
      refine spec_bind (vec_index _ _ (by rw [l2, sds.1]; exact Fin.is_lt _)) fun b hb => spec_bind (coin_part b) fun s hs' => ?_
      refine spec_bind (extend_spec _ _ (by simp [hs']; omega)) fun y' hy => (spec_ok _).2 ⟨_, rfl, rfl, more hy (by simp [hs']) ?_⟩
      rw [hs', hb, l2, (sds.2 _).2, ex _ (by rw [← c1, ← hd', u']; rfl)]
    · have n1' : codeOf (R ⟨m, hk⟩) ≠ 1 := fun w => u (UScalar.eq_of_val_eq (by rw [hd, c1, w]; rfl))
      have n2' : codeOf (R ⟨m, hk⟩) ≠ 2 := fun w => u' (UScalar.eq_of_val_eq (by rw [hd', c1, w]; rfl))
      refine more (s := []) (by simp) (by simp) ?_
      generalize R ⟨m, hk⟩ = z at n1' n2'
      cases z <;> simp only [codeOf, ne_eq, not_true_eq_false] at n1' n2' <;> rfl
  · rintro it it' ⟨w, y⟩ e ⟨-, h2, h3⟩
    unfold open.Signer.release_loop.body
    simp only [e, bind_tc_ok]
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ll] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, by rw [h3, e1, signBytes, List.take_of_length_le (by simp)], by omega⟩
end Rime.Tie.OpenTie
