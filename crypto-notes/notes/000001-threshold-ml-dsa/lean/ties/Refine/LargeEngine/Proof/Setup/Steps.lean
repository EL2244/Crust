import Refine.LargeEngine.Proof.Setup.Start
/-! # The second step of the run of pair keys -/
noncomputable section
namespace Refine.LargeEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Calls Pairs
set_option linter.unusedSimpArgs false
variable {s : setup.Setup} {x : Pairing} [W : Fact Words64]

theorem encapsulate_loop [Ext] {κ : Kem} (K : Encapsulates κ) (H : IsPairing s x) (a : Digest) (out : alloc.vec.Vec U8) (ho : out.val = [])
    (E : ℕ → Option (Bytes × Bytes)) (hE : ∀ l, E l = κ.encaps x.kems[l]!
      (read (oracle "large-engine/setup-coins" (x.own ++ x.fresh ++ bytes a.val ++ two x.me l)) 0 32)) :
    setup.Setup.encapsulate_loop ⟨0#usize, s.keys.terms.n⟩ s.keys.me a s.kems s.own s.fresh s.held out true ⦃ v o good =>
      (good = true ↔ ∀ l ∈ x.rest, E l ≠ none) ∧ (good = true →
        keyList v.val = (List.range x.n).map (fun l => if l = x.me then x.held l else ((E l).getD default).2) ∧
        bytes o.val = x.rest.flatMap fun l => ((E l).getD default).1) ⦄ := by
  have big := umax; obtain ⟨n, em, lt, -, le, -⟩ := H.keys.count
  have kb := kem_val
  unfold setup.Setup.encapsulate_loop Ring3.rest
  refine index_loop _ (fun k (y : zeroize.Zeroizing (alloc.vec.Vec (Array U8 32#usize)) × alloc.vec.Vec U8 × Bool) =>
    y.1.val.val.length = x.n ∧ y.2.1.val.length ≤ 1568 * k ∧ (y.2.2 = true ↔ ∀ l ∈ others k x.me, E l ≠ none) ∧ (y.2.2 = true →
      keyList y.1.val = (List.range x.n).map (fun l => if l = x.me ∨ k ≤ l then x.held l else ((E l).getD default).2) ∧
      bytes y.2.1.val = (others k x.me).flatMap fun l => ((E l).getD default).1)) _ _ _ _ (by simp)
    ⟨keys_count H.held, by simp [ho], by simp, fun _ => ⟨by simpa using H.held, by simp [ho]⟩⟩ ?_ ?_
  · rintro i it it' ⟨z, o, good⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < x.n := n ▸ hi
    dsimp only at h1 h2 h3 h4
    simp only [setup.Setup.encapsulate_loop.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice, full_index_mut]
    split
    · rename_i c
      have c : i.val ≠ x.me := fun e => by simp [UScalar.eq_of_val_eq (e.trans em.symm)] at c
      step with oracle_spec "large-engine/setup-coins" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨st, G⟩
      step with Refine.Mldsa.squeeze_spec st _ G as ⟨st', y, y1, y2, _⟩
      have lk : s.kems.val.length = 1568 * x.n := by
        rw [← bytes_length, H.kems.1, ← List.flatMap_id, flat_length (f := id) H.kems.2.2, H.kems.2.1]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨ek, hek, _⟩
      have e1 : bytes ek.val = x.kems[i.val]! := by
        have hl : i.val < x.kems.length := by rw [H.kems.2.1]; omega
        rw [hek, bytes_slice, H.kems.1, ← List.flatMap_id, getElem!_pos x.kems _ hl,
          show i4.val - i2.val = 1568 by rw [hi4, hi3, hi2, kb]; omega, hi2, kb, flat_piece id 1568 _ H.kems.2.2 _ hl]
        rfl
      have e2 : bytes ((Array.repeat 32#usize 0#u8).from_slice y).val =
          read (oracle "large-engine/setup-coins" (x.own ++ x.fresh ++ bytes a.val ++ two x.me i.val)) 0 32 := by
        rw [filled _ _ (by simpa using y1), y2, ← H.secrets.1, ← H.secrets.2.1, ← em, ← two_cast]
        simp [joined, parts, Array.make]
      step with Encapsulates.encaps K as ⟨r, hr⟩
      rw [e1, e2, ← hE] at hr
      have so : others (i.val + 1) x.me = others i.val x.me ++ [i.val] := by rw [others_succ, if_neg c]
      rcases r with _ | ⟨ct, sec⟩
      · simp only [spec_ok]
        exact ⟨_, rfl, h1, by dsimp only; omega, by simp [so, ← hr], by simp⟩
      · have lc : ct.val.length = 1568 := (bytes_length _).symm.trans (K.sized.2 _ _ _ (hE _ ▸ hr.symm))
        simp only [uncurry_apply_pair]
        have : o.val.length + ct.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
        step as ⟨o', ho'⟩
        step as ⟨_, back, _, hb⟩
        refine ⟨_, rfl, by simp [hb, h1], by simp [ho', lc]; omega, by simp [so, ← hr, h3, or_imp, forall_and], fun g => ?_⟩
        obtain ⟨g1, g2⟩ := h4 g
        refine ⟨?_, by simp [so, ← hr, ho', g2]⟩
        dsimp only
        rw [hb, keyList_set g1]
        refine List.map_congr_left fun l _ => ?_
        by_cases d : l = i.val
        · simp [d, c, ← hr]
        · simp [d, show i.val + 1 ≤ l ↔ i.val ≤ l by omega]
    · rename_i c
      have c : i.val = x.me := by rw [← em]; simpa using c
      have so : others (i.val + 1) x.me = others i.val x.me := by rw [others_succ, if_pos c, List.append_nil]
      simp only [spec_ok]
      refine ⟨_, rfl, h1, by dsimp only; omega, by rw [so]; exact h3, fun g => ⟨(h4 g).1.trans ?_, by rw [so]; exact (h4 g).2⟩⟩
      exact List.map_congr_left fun l _ => if_congr (by omega) rfl rfl
  · rintro it it' ⟨_, o, good⟩ e ⟨-, -, h3, h4⟩
    simp only [setup.Setup.encapsulate_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [n] at h3 h4
    refine ⟨_, rfl, h3, fun g => ⟨(h4 g).1.trans (List.map_congr_left fun l hl => if_congr ?_ rfl rfl), (h4 g).2⟩⟩
    have := List.mem_range.1 hl
    omega
theorem encapsulate_spec [Ext] {κ : Kem} (K : Encapsulates κ) (H : IsPairing s x) (b : Slice U8) :
    setup.Setup.encapsulate s b ⦃ r s' => Gave IsPairing r s' (x.encapsulate κ (bytes b.val)) ⦄ := by
  have big := umax; obtain ⟨n, em, lt, _, le, -⟩ := H.keys.count
  have kb := kem_val
  unfold setup.Setup.encapsulate Pairing.encapsulate
  dsimp only
  step as ⟨i1, hi1⟩
  rw [n] at hi1
  split
  · rw [if_pos (by rw [bytes_length]; scalar_tac)]; simp [Gave]
  have c : b.val.length = 64 * x.n := by scalar_tac
  rw [if_neg (by simp [c])]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨t, ht, _⟩
  have et : bytes t.val = ((bytes b.val).drop (64 * x.me)).take 64 := by rw [ht, bytes_slice, hi4, hi3, hi2, em, Nat.add_sub_cancel_left]
  rw [slice_ne, bind_tc_ok, ← et, ← H.secrets.2.2]
  split <;> rename_i d
  · rw [if_pos (.inl (by simpa using d))]; simp [Gave]
  step as ⟨tb, htb⟩
  simp only [lift, bind_tc_ok]
  step with digest_spec "large-engine/setup-name" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
  have ha : bytes a.val = digest "large-engine/setup-name" (termBytes x.terms ++ x.kems.flatten ++ bytes b.val) := by
    rw [ha, ← H.keys.names.1, ← htb, ← H.kems.1]; simp [joined, parts, Array.make]
  rw [← ha]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step with encapsulate_loop K H a _ (with_capacity_val i6) _ fun _ => rfl as ⟨v, o, good, g1, g2⟩
  step with wipe as ⟨z, hz⟩
  have F := H.keys.fit; have N := H.keys.names
  split <;> rename_i g
  · rw [if_neg (not_or.2 ⟨by simpa using d, by simpa using g1.1 g⟩)]
    simp only [spec_ok]
    exact ⟨_, rfl, ⟨⟨⟨⟨F.1.terms, F.1.me, F.1.pairs, F.1.groups, F.1.tail⟩, F.2⟩, ⟨N.1, N.2.1, rfl, N.2.2.2⟩, H.keys.keys⟩, H.round, H.kems,
      ⟨H.secrets.1, hz, rfl⟩, (g2 g).1⟩, (g2 g).2⟩
  · rw [if_pos (.inr (by simpa [g1] using g))]
    simp [Gave]

end Refine.LargeEngine.Proof.Setup
