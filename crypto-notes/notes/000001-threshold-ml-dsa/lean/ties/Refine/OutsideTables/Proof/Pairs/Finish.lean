import Refine.OutsideTables.Proof.Pairs.Steps
/-! # Pair keys, and the end of the run -/
noncomputable section
namespace Refine.OutsideTables.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.pairs (Pairing)
open Refine.SeedEngine.Proof.Setup
set_option linter.unusedSimpArgs false
variable {s : Pairing} {x : Party}

/-- The pair key with l, from the secret e that l sent. -/
def pairWith (x : Party) (l : ℕ) (e : Bytes) : Bytes := if l = x.me then x.key l else
  read (oracle "frazil-outside/pair" (x.run ++ ends x.me l ++ if x.me < l then x.key l ++ e else e ++ x.key l)) 0 32
theorem pair_loop [Ext] {κ : Kem} (K : Encapsulates κ) (W : Words64) (H : IsParty s x) (b : Slice U8) (hb : b.val.length = (parties x.profile - 1) * 1568)
    (D : ℕ → Option Bytes) (hD : ∀ l, D l = κ.decaps x.own (part x.me (fun _ => 1568) (bytes b.val) l)) :
    Pairing.pair_loop ⟨0#usize, s.pairs.keys.len⟩ s.pairs.me s.pairs.«name» s.pairs.keys s.own b 1#usize ⦃ v formed =>
      (formed.val = parties x.profile ↔ ∀ l ∈ x.rest, D l ≠ none) ∧
      (formed.val = parties x.profile → keyList v = (List.range (parties x.profile)).map fun l => pairWith x l ((D l).getD [])) ⦄ := by
  have big := umax W; obtain ⟨n, lt, le⟩ := H.pairs.count
  have em := H.pairs.names.2.1; have cb := bytes_val
  unfold Pairing.pair_loop Party.rest
  refine index_loop _ (fun k (y : alloc.vec.Vec (Array U8 32#usize) × Usize) => ∃ f : ℕ → Bytes,
    keyList y.1 = (List.range (parties x.profile)).map f ∧ (∀ l, k ≤ l → f l = x.key l) ∧ y.2.val ≤ (others k x.me).length + 1 ∧
      (y.2.val = (others k x.me).length + 1 ↔ ∀ l ∈ others k x.me, D l ≠ none) ∧
      ((∀ l ∈ others k x.me, D l ≠ none) → ∀ l < k, f l = pairWith x l ((D l).getD []))) _ _ _ _ (by simp)
    ⟨_, H.pairs.keys, fun _ _ => rfl, by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨v, formed⟩ hi e ⟨f, h1, h0, h2, h3, h4⟩
    have hi : i.val < parties x.profile := by simpa [n] using hi
    dsimp only at h1 h2 h3 h4
    have lv := keys_count h1
    simp only [Pairing.pair_loop.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_index, Array.to_slice_mut]
    have flag : (UScalar.cast_fromBool .Usize (decide (i > s.pairs.me))).val = if x.me < i.val then 1 else 0 := by
      rw [← em]; by_cases c : s.pairs.me.val < i.val <;> simp [c]
    have ol := others_length i.val x.me
    step as ⟨i1, hi1⟩
    · rw [flag]; split <;> omega
    rw [flag] at hi1
    have : i1.val ≤ 89 := by omega
    step as ⟨p, hp⟩
    split
    · rename_i c
      have c : i.val ≠ x.me := fun e => by simp [UScalar.eq_of_val_eq (e.trans em.symm)] at c
      have so : others (i.val + 1) x.me = others i.val x.me ++ [i.val] := by rw [others_succ, if_neg c]
      have e0 : i1.val + 1 ≤ parties x.profile - 1 := by split at hi1 <;> omega
      rw [cb] at hp
      step as ⟨i2, hi2⟩
      rw [cb] at hi2
      step as ⟨ct, hct, _⟩
      have e1 : bytes ct.val = part x.me (fun _ => 1568) (bytes b.val) i.val := by
        rw [hct, bytes_slice, part, total_const, hi2, Nat.add_sub_cancel_left, hp, hi1]
        split <;> rfl
      step with Encapsulates.decaps K as ⟨r, hr⟩
      rw [e1, H.secrets.1, ← hD] at hr
      rcases r with _ | sec
      · simp only [spec_ok]
        exact ⟨_, rfl, f, h1, fun l hl => h0 l (by omega), by simp [so]; omega,
          ⟨fun e => by simp [so] at e; omega, fun g => absurd hr.symm (g _ (by simp [so]))⟩, by simp [so, ← hr]⟩
      · dsimp only
        step as ⟨mine, hm⟩
        have e2 : bytes mine.val = x.key i.val := by rw [hm, key_at h1, h0 _ le_rfl]
        refine spec_bind (Pₘ := fun (t : Slice U8 × Slice U8) => bytes t.1.val ++ bytes t.2.val =
          if x.me < i.val then x.key i.val ++ bytes sec.val.val else bytes sec.val.val ++ x.key i.val) ?_ ?_
        · rw [← em, ← e2]; split <;> rename_i d
          · rw [if_pos (show s.pairs.me.val < i.val from d)]; simp
          · rw [if_neg (show ¬ s.pairs.me.val < i.val from d)]; simp
        rintro ⟨s1, s2⟩ ht
        simp only [uncurry_apply_pair]
        step with ends_spec as ⟨t, et⟩
        step with oracle_spec "frazil-outside/pair" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨st, G⟩
        step as ⟨u, back, _, hback⟩
        step with Refine.Mldsa.squeeze_spec st _ G as ⟨st', y, y1, y2, _⟩
        have : formed.val ≤ 90 := by split at ol <;> omega
        step as ⟨f1, hf⟩
        have l1 : u.to_slice.val.length = 32 := by simp
        have e3 : bytes (u.from_slice y).val = pairWith x i.val (bytes sec.val.val) := by
          rw [filled u _ (y1.trans l1), y2, l1, pairWith, if_neg c, ← ht, ← H.pairs.names.2.2.2.2, ← em, ← et]
          simp [joined, parts, Array.make]
        refine ⟨_, rfl, _, by rw [hback]; exact keyList_set h1 _ _, fun l hl => by rw [Function.update_of_ne (by omega), h0 l (by omega)], by simp [so]; omega,
          by simp [so, ← hr, hf, h3, or_imp, forall_and], fun g l hl => ?_⟩
        by_cases d : l = i.val
        · rw [d, Function.update_self, e3, ← hr]; rfl
        · rw [Function.update_of_ne d]; exact h4 (fun l hl => g l (by simp [so, hl])) l (by omega)
    · rename_i c
      have c : i.val = x.me := by rw [← em]; simpa using c
      have so : others (i.val + 1) x.me = others i.val x.me := by rw [others_succ, if_pos c, List.append_nil]
      simp only [spec_ok]
      refine ⟨_, rfl, f, h1, fun l hl => h0 l (by omega), by rw [so]; exact h2, by rw [so]; exact h3, fun g l hl => ?_⟩
      by_cases d : l = i.val
      · rw [d, h0 _ le_rfl, pairWith, if_pos c]
      · exact h4 (so ▸ g) l (by omega)
  · rintro it it' ⟨v, formed⟩ e ⟨f, h1, -, -, h3, h4⟩
    simp only [Pairing.pair_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [vec_len_val, n] at h3 h4
    rw [others_length, if_pos lt, show parties x.profile - 1 + 1 = parties x.profile by omega] at h3
    exact ⟨_, rfl, h3, fun g => h1.trans (List.map_congr_left fun l hl => h4 (h3.1 g) l (List.mem_range.1 hl))⟩
theorem pair_spec [Ext] {κ : Kem} (K : Encapsulates κ) (W : Words64) (H : IsParty s x) (b : Slice U8) :
    Pairing.pair s b ⦃ r s' => Gave r s' (x.pair κ (bytes b.val)) ⦄ := by
  have big := umax W; obtain ⟨n, lt, le⟩ := H.pairs.count
  have cb := bytes_val
  unfold Pairing.pair Party.pair
  dsimp only
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [cb, hi1, vec_len_val, n] at hi2
  split
  · rw [if_pos (.inl (by rw [bytes_length]; scalar_tac))]; simp [Gave]
  have c : b.val.length = (parties x.profile - 1) * 1568 := by scalar_tac
  step with pair_loop K W H b c _ fun _ => rfl as ⟨v, formed, g1, g2⟩
  step with wipe as ⟨z, hz⟩
  have F := H.pairs.fit; have N := H.pairs.names
  split <;> rename_i g
  · have g : formed.val = parties x.profile := by rw [g, vec_len_val, n]
    rw [if_neg (not_or.2 ⟨by simp [c], by simpa using g1.1 g⟩)]
    have S : Stores { s.pairs with keys := v } { x with key := fun l => pairWith x l ((κ.decaps x.own (part x.me (fun _ => 1568) (bytes b.val) l)).getD []) } :=
      ⟨⟨F.row, F.me, by rw [keys_count (g2 g), N.1]⟩, N, g2 g⟩
    refine spec_bind (echo_spec (s := { s with pairs := _, own := z }) W S true) fun o ho => (spec_ok _).2 ?_
    exact ⟨_, rfl, ⟨⟨S.fit, S.names, S.keys⟩, H.round, H.kems, hz, H.secrets.2⟩, ho⟩
  · have g : ¬ formed.val = parties x.profile := fun c => g (UScalar.eq_of_val_eq (by rw [c, vec_len_val, n]))
    rw [if_pos (.inr (by simpa [g1] using g))]
    simp [Gave]
theorem step_spec [Ext] {κ : Kem} (K : Encapsulates κ) (W : Words64) (H : IsParty s x) (b : Slice U8) :
    Pairing.step s b ⦃ r => Matches Sends r (x.step κ (bytes b.val)) ⦄ := by
  have big := umax W
  have after : ∀ (f : Result (core.result.Result (alloc.vec.Vec U8) Abort × Pairing)) (y : Except Abort (Party × Bytes)),
      (∀ z, y = .ok z → z.1.round ≤ 2) → f ⦃ r s' => Gave r s' y ⦄ → (do
        let (r, self1) ← f
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
          let s := alloc.vec.Vec.deref val
          ct.open_slice core.marker.CopyU8 s
          let i ← self1.round + 1#usize
          ok (core.result.Result.Ok ({ self1 with round := i }, val))
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Pairing × alloc.vec.Vec U8) (core.convert.FromSame Abort) residual : Result (core.result.Result (Pairing × alloc.vec.Vec U8) Abort)) ⦃ r =>
        Matches Sends r (y.map fun y : Party × Bytes => ({ y.1 with round := y.1.round + 1 }, y.2)) ⦄ := by
    intro f y hy hf
    refine spec_bind hf ?_
    rintro ⟨r, s'⟩ G
    rcases y with e | y
    · obtain rfl : r = _ := G
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Matches, Except.map]
    · obtain ⟨m, rfl, I, em⟩ := G
      have := hy y rfl; have := I.round
      simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, ct.open_slice, bind_tc_ok]
      step as ⟨i, hi⟩
      exact ⟨⟨⟨I.pairs.fit, I.pairs.names, I.pairs.keys⟩, hi.trans (congrArg (· + 1) I.round), I.kems, I.secrets⟩, em⟩
  unfold Pairing.step Party.step
  rw [← H.round]
  split <;> rename_i c
  · rw [if_pos c]
    refine after _ _ (fun z e => ?_) (encapsulate_spec K W H b)
    unfold Party.encapsulate at e
    dsimp only at e
    split_ifs at e; cases e; exact (H.round.symm.trans c).le.trans (by omega)
  · rw [if_neg (by omega), if_pos c]
    refine after _ _ (fun z e => ?_) (pair_spec K W H b)
    unfold Party.pair at e
    dsimp only at e
    split_ifs at e; cases e; exact (H.round.symm.trans c).le
  · rw [if_neg ‹_›, if_neg c]; exact (spec_ok _).2 rfl
theorem finish_spec (W : Words64) (H : IsParty s x) (b : Slice U8) : Pairing.finish s b ⦃ r => Matches Stores r (x.finish (bytes b.val)) ⦄ := by
  have three : pairs.ROUNDS.val = 3 := by simp [pairs.ROUNDS]
  have := H.round
  unfold Pairing.finish Party.finish
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
  rw [if_neg (by scalar_tac)]
  step with echo_spec W H.pairs false as ⟨v, hv⟩
  have l := echoes_length x H.pairs.count.2.1 false
  rw [← hv, bytes_length] at l
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  split
  · rw [if_pos (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  rw [if_neg (by rw [bytes_length]; scalar_tac)]
  step as ⟨c, hc⟩
  rw [← hv]
  split
  · rw [if_pos (by rw [← hc.1 ‹_›, deref_val])]; exact (spec_ok _).2 H.pairs
  · rw [if_neg fun e => ‹¬ _› (hc.2 (by rw [deref_val]; exact (bytes_injective e).symm))]; exact (spec_ok _).2 rfl

end Refine.OutsideTables.Proof.Pairs
