import Refine.SeedEngine.Proof.Setup.Seal
/-! # The set-up: the name and the ciphertexts -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)

theorem full_index {N : Usize} (a : Array U8 N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
theorem full_index_mut {N : Usize} (a : Array U8 N) : core.array.Array.index_mut
    (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok (a.to_slice, a.from_slice) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut]
theorem bytes_slice (a b : ℕ) (l : List U8) : bytes (l.slice a b) = ((bytes l).drop a).take (b - a) := by
  rw [List.slice, bytes_take, bytes_drop]

/-- The state once the holders with p have their secrets and digests. -/
def sentTo (h : Holder) (E : ℕ → Option (Bytes × Bytes)) (p : ℕ → Prop) : Holder :=
  { h with held := fun l => if p l then ((E l).getD default).2 else h.held l, sealing := keptAt h p fun l => sentOf ((E l).getD default).1 }
theorem sentTo_congr {s h E p p'} (H : Is s (sentTo h E p)) (c : ∀ l < h.n, p l ↔ p' l) : Is s (sentTo h E p') :=
  (H.rekept (g := h) rfl fun l hl => ⟨c l hl, fun _ => rfl⟩).congr (fun _ _ => rfl) (fun _ _ => rfl) fun l hl => if_congr (c l hl) rfl rfl
theorem setHeld {s h} (H : Is s h) (l : Usize) (a : Array U8 32#usize) :
    Is { s with held := ⟨s.held.val.set l a⟩ } { h with held := Function.update h.held l.val (bytes a.val) } :=
  ⟨H.keys, H.round, H.kems, H.count, H.sized, H.own, H.fresh, H.salt, keyList_set H.held l a, H.without, H.sealing⟩
theorem encapsulate_loop [Ext] {κ : Kem} (K : κ.Serves) (W : Words64) {s h} (H : Is s h) (one : h.round = 1) (n me : Usize)
    (en : n.val = h.n) (em : me.val = h.me) (out : alloc.vec.Vec U8)
    (ho : out.val = []) (E : ℕ → Option (Bytes × Bytes)) (hE : ∀ l, E l = κ.encaps h.kems[l]! (coinsOf h.own h.fresh h.sid h.me l)) :
    setup.Setup.encapsulate_loop ⟨0#usize, n⟩ s me out true ⦃ s' o good =>
      (good = true ↔ ∀ l ∈ others h.n h.me, E l ≠ none) ∧ (good = true → Is s' (sentTo h E (· ≠ h.me)) ∧
        bytes o.val = (others h.n h.me).flatMap fun l => ((E l).getD default).1) ⦄ := by
  have hn := H.keys.n_le
  have big := usize_max W
  unfold setup.Setup.encapsulate_loop
  refine index_loop _ (fun k (x : setup.Setup × alloc.vec.Vec U8 × Bool) => Is x.1 (sentTo h E fun l => l < k ∧ l ≠ h.me ∧ E l ≠ none) ∧
    x.2.1.val.length ≤ 1568 * k ∧ (x.2.2 = true ↔ ∀ l ∈ others k h.me, E l ≠ none) ∧ (x.2.2 = true →
      bytes x.2.1.val = (others k h.me).flatMap fun l => ((E l).getD default).1)) _ _ _ _ (by simp)
    ⟨by simpa [sentTo, keptAt_none] using H, by simp [ho], by simp, fun _ => by simp [ho]⟩ ?_ ?_
  · rintro i it it' ⟨x, o, good⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [setup.Setup.encapsulate_loop.body, e, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, uncurry_apply_pair, full_index, full_index_mut]
    split
    · rename_i c
      have c : i.val ≠ h.me := fun e => by simp [UScalar.eq_of_val_eq (e.trans em.symm)] at c
      step with oracle_spec _ _ label_coins as ⟨st, G⟩
      step with Refine.Mldsa.squeeze_spec st _ G as ⟨st', y, y1, y2, _⟩
      have kb : ext.KEY_BYTES.val = 1568 := by simp [ext.KEY_BYTES]
      have xk : bytes x.kems.val = h.kems.flatten := h1.kems
      have lk : x.kems.val.length = 1568 * h.n := by
        rw [← bytes_length, xk, ← List.flatMap_id, flatMap_const_length id 1568 _ (H.sized one), H.count one]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨ek, hek, _⟩
      have e1 : bytes ek.val = h.kems[i.val]! := by
        have hl : i.val < h.kems.length := by rw [H.count one]; omega
        rw [hek, bytes_slice, xk, ← List.flatMap_id, getElem!_pos h.kems _ hl, show i4.val - i2.val = 1568 by rw [hi4, hi3, hi2, kb]; omega,
          hi2, kb, flatMap_piece id 1568 _ (H.sized one) _ hl]
        rfl
      have e2 : bytes ((Array.repeat 32#usize 0#u8).from_slice y).val = coinsOf h.own h.fresh h.sid h.me i.val := by
        rw [filled _ _ (by simpa using y1), y2, coinsOf, ← show _ = h.own from h1.own, ← show _ = h.fresh from h1.fresh, ← em,
          ← show _ = h.sid from h1.keys.sid]
        simp [joined, parts, ← byte_cast, Array.make]
      step with Kem.Serves.encaps K as ⟨r, hr⟩
      rw [e1, e2, ← hE] at hr
      have so : others (i.val + 1) h.me = others i.val h.me ++ [i.val] := by rw [others_succ, if_neg c]
      rcases r with _ | ⟨ct, sec⟩
      · simp only [spec_ok]
        refine ⟨_, rfl, sentTo_congr h1 fun l _ => ?_, by dsimp only; omega, by simp [so, ← hr], by simp⟩
        by_cases d : l = i.val
        · simp [d, ← hr]
        · simp [show l < i.val + 1 ↔ l < i.val by omega]
      · have lc : ct.val.length = 1568 := (bytes_length _).symm.trans (K.sized.2 _ _ _ (hE _ ▸ hr.symm))
        simp only [uncurry_apply_pair]
        have : o.val.length + ct.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
        step as ⟨o', ho'⟩
        have up : ∀ l, (l < i.val + 1 ∧ l ≠ h.me ∧ E l ≠ none) ↔ (l < i.val ∧ l ≠ h.me ∧ E l ≠ none) ∨ l = i.val := fun l => by
          by_cases d : l = i.val
          · simp [d, c, ← hr]
          · simp [d, show l < i.val + 1 ↔ l < i.val by omega]
        step with sends_spec h1 (g := h) rfl i (en ▸ hi) c ct.deref (by simp [← hr]) fun l _ => up l as ⟨x1, I⟩
        have := I.held_length
        have : i.val < x1.held.val.val.length := this ▸ en ▸ hi
        step as ⟨_, back, _, hb⟩
        refine ⟨_, rfl, ?_, by simp [ho', lc]; omega, by simp [so, ← hr, h3, or_imp, forall_and], fun g => by simp [so, ← hr, ho', h4 g]⟩
        subst hb
        refine (setHeld I i sec.val).congr (fun _ _ => rfl) (fun _ _ => rfl) fun l _ => ?_
        by_cases d : l = i.val
        · simp [d, c, ← hr]
        · simp [d, sentTo, show l < i.val + 1 ↔ l < i.val by omega]
    · rename_i c
      have c : i.val = h.me := by rw [← em]; simpa using c
      have so : others (i.val + 1) h.me = others i.val h.me := by rw [others_succ, if_pos c, List.append_nil]
      simp only [spec_ok]
      exact ⟨_, rfl, sentTo_congr h1 fun l _ => ⟨fun a => ⟨by omega, a.2⟩, fun a => ⟨by omega, a.2⟩⟩, by dsimp only; omega,
        by rw [so]; exact h3, fun g => by rw [so]; exact h4 g⟩
  · rintro it it' ⟨x, o, good⟩ e ⟨h1, -, h3, h4⟩
    simp only [setup.Setup.encapsulate_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [en] at h1 h3 h4
    exact ⟨_, rfl, h3, fun g => ⟨sentTo_congr h1 fun l hl => ⟨fun a => a.2.1, fun a => ⟨hl, a, h3.1 g l (mem_others.2 ⟨hl, a⟩)⟩⟩, h4 g⟩⟩

theorem name_spec (t : keys.Terms) (V : Valid t) (a b c : Slice U8) : setup.name t a b c ⦃ r =>
    bytes r.val = digest "seed-engine/setup-name" (termBytes t ++ bytes a.val ++ bytes b.val ++ bytes c.val) ⦄ := by
  unfold setup.name
  step as ⟨v, hv⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ label_name) fun r hr => ?_
  simpa [joined, parts, Array.make, hv] using hr

theorem named_spec (W : Words64) {s h} (H : Is s h) (b : Slice U8) : setup.Setup.named s b ⦃ r s' =>
    match h.named (bytes b.val) with
    | .ok g => r = .Ok () ∧ Is s' g ∧ ∃ a, g = { h with sid := a }
    | .error e => r = .Err e ⦄ := by
  have hn := H.keys.n_le
  have en := H.keys.n
  have em := H.keys.me
  have lt := H.keys.me_lt
  have big := usize_max W
  unfold setup.Setup.named Holder.named
  dsimp only
  rw [bytes_length]
  step as ⟨i1, hi1⟩
  split
  · rename_i c
    simp only [spec_ok, uncurry'_pair]
    rw [if_pos (by rw [← en, ← hi1]; simpa using c)]
  rename_i c
  have c : b.val.length = 64 * h.n := by rw [← en, ← hi1]; simpa using c
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨x, hx, _⟩
  have ex : bytes x.val = ((bytes b.val).drop (64 * h.me)).take 64 := by
    rw [hx, bytes_slice, hi4, hi3, hi2, em, Nat.add_sub_cancel_left]
  have ne : Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 x s.salt = ok (decide (x.val ≠ s.salt.val)) := by
    unfold Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.sameList
    rw [core.cmp.listEq_lawful _ fun _ _ => by simp]
    by_cases d : x.val = s.salt.val <;> simp [d, Functor.map]
  rw [ne, bind_tc_ok, ← ex, ← H.salt]
  split
  · rename_i d
    simp only [rule.OWN_SALT, rule.off]
    step
    simp only [Bool.false_eq_true, if_false, spec_ok, uncurry'_pair]
    rw [if_neg (by simp [c]), if_pos (by simpa using d)]
  rename_i d
  step with name_spec _ H.keys.fit.valid as ⟨a, ha⟩
  have F := H.keys.fit
  have ha : bytes a.val = nameOf h.terms h.kems (bytes b.val) := by
    rw [ha, nameOf, H.keys.terms, deref_val, H.kems, deref_val, F.tag.1]
  rw [if_neg (by simp [c]), if_neg (by simpa using d)]
  step with rename_spec (H.renamed a) as ⟨r, s', G⟩
  rw [ha] at G
  generalize (if h.sealing.isSome then sealedName else id) (nameOf h.terms h.kems (bytes b.val)) = sid at G ⊢
  split at G
  · rw [if_pos ‹_›, G]
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · rw [if_neg ‹_›, G.1, H.salt]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, uncurry'_pair]
    exact ⟨trivial, G.2, _, rfl⟩

theorem encapsulate_spec [Ext] {κ : Kem} (K : κ.Serves) (W : Words64) {s h} (H : Is s h) (one : h.round = 1) (b : Slice U8) :
    setup.Setup.encapsulate s b ⦃ r s' => Gave r s' (h.encapsulate κ (bytes b.val)) ⦄ := by
  have hn := H.keys.n_le
  have en := H.keys.n
  have em := H.keys.me
  have big := usize_max W
  unfold setup.Setup.encapsulate Holder.encapsulate
  dsimp only
  step with named_spec W H b as ⟨r, s1, G⟩
  generalize h.named (bytes b.val) = y at G
  rcases y with err | g
  · subst G
    simp [Gave, Except.bind, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨rfl, H1, a, rfl⟩ := G
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Except.bind]
  have cb : ext.CIPHERTEXT_BYTES.val = 1568 := by simp [ext.CIPHERTEXT_BYTES]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step with encapsulate_loop K W H1 one _ _ en em _ (with_capacity_val i6) _ fun _ => rfl as ⟨s2, o, good, g1, g2⟩
  step with wipe64 as ⟨z1, hz⟩
  split
  · rename_i g
    rw [if_neg (by simpa using g1.1 g), keeps_eq]
    simp only [spec_ok]
    have I := (g2 g).1
    exact ⟨_, rfl, ⟨I.keys, I.round, I.kems, I.count, I.sized, I.own, hz, I.salt,
      I.held.trans (List.map_congr_left fun l _ => by simp [sentTo]), I.without, I.sealing⟩, (g2 g).2⟩
  · rename_i g
    rw [if_pos (by simpa [g1] using g)]
    simp [Gave]

end Refine.SeedEngine.Proof.Setup
