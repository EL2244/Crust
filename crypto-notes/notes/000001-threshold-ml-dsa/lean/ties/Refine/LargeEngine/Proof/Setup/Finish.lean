import Refine.LargeEngine.Proof.Setup.Steps
/-! # Pair keys, and the end of the run -/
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

/-- The pair key with l, from the secret e that l sent, and the MAC from a to b under a key. -/
def pairWith (x : Pairing) (l : ℕ) (e : Bytes) : Bytes := if l = x.me then x.pair l else read (oracle "large-engine/setup-pair"
  (x.sid ++ two (min x.me l) (max x.me l) ++ if x.me < l then x.held l ++ e else e ++ x.held l)) 0 32
def echoOf (x : Pairing) (key : Bytes) (a b : ℕ) : Bytes := short key "large-engine/setup-echo" (x.sid ++ two a b)
theorem confirm_loop [Ext] {κ : Kem} (K : Encapsulates κ) (H : IsPairing s x) (b : Slice U8) (hb : b.val.length = (x.n - 1) * 1568)
    (out : alloc.vec.Vec U8) (ho : out.val = []) (D : ℕ → Option Bytes)
    (hD : ∀ l, D l = κ.decaps x.own (part x.me (fun _ => 1568) (bytes b.val) l)) :
    setup.Setup.confirm_loop ⟨0#usize, s.keys.terms.n⟩ s.keys.me s.keys.«name» s.keys.pairs s.own s.held b 1#usize out ⦃ v z formed o =>
      (formed.val = x.n ↔ ∀ l ∈ x.rest, D l ≠ none) ∧ (formed.val = x.n →
        keyList v = (List.range x.n).map (fun l => pairWith x l ((D l).getD [])) ∧
        keyList z.val = (List.range x.n).map (fun l => if l = x.me then x.held l else echoOf x (pairWith x l ((D l).getD [])) l x.me) ∧
        bytes o.val = x.rest.flatMap fun l => echoOf x (pairWith x l ((D l).getD [])) x.me l) ⦄ := by
  have big := umax; obtain ⟨n, em, lt, -, le, -⟩ := H.keys.count
  have cb := kem_val
  unfold setup.Setup.confirm_loop Ring3.rest
  refine index_loop _ (fun k (y : alloc.vec.Vec (Array U8 32#usize) × zeroize.Zeroizing (alloc.vec.Vec (Array U8 32#usize)) × Usize ×
      alloc.vec.Vec U8) => ∃ f g : ℕ → Bytes, keyList y.1 = (List.range x.n).map f ∧ keyList y.2.1.val = (List.range x.n).map g ∧
      (∀ l, k ≤ l ∨ l = x.me → f l = x.pair l ∧ g l = x.held l) ∧ y.2.2.2.val.length ≤ 32 * k ∧
      y.2.2.1.val ≤ (others k x.me).length + 1 ∧ (y.2.2.1.val = (others k x.me).length + 1 ↔ ∀ l ∈ others k x.me, D l ≠ none) ∧
      ((∀ l ∈ others k x.me, D l ≠ none) → (∀ l ∈ others k x.me, f l = pairWith x l ((D l).getD []) ∧ g l = echoOf x (f l) l x.me) ∧
        bytes y.2.2.2.val = (others k x.me).flatMap fun l => echoOf x (pairWith x l ((D l).getD [])) x.me l)) _ _ _ _ (by simp)
    ⟨_, _, H.keys.keys.1, H.held, fun _ _ => ⟨rfl, rfl⟩, by simp [ho], by simp, by simp, by simp [ho]⟩ ?_ ?_
  · rintro i it it' ⟨v, z, formed, o⟩ hi e ⟨f, g, h1, h1', h0, hl, h2, h3, h4⟩
    have hi : i.val < x.n := n ▸ hi
    dsimp only at h1 h1' hl h2 h3 h4
    have lv := keys_count h1
    have lz := keys_count h1'
    simp only [setup.Setup.confirm_loop.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok, uncurry_apply_pair, full_slice, Array.to_slice_mut]
    have flag := flag_val i s.keys.me
    rw [em] at flag
    have ol := others_length i.val x.me
    step as ⟨i1, hi1⟩
    · rw [flag]; split <;> omega
    rw [flag] at hi1
    have : i1.val ≤ 256 := by omega
    step as ⟨p, hp⟩
    split
    · rename_i c
      have c : i.val ≠ x.me := fun e => by simp [UScalar.eq_of_val_eq (e.trans em.symm)] at c
      have so : others (i.val + 1) x.me = others i.val x.me ++ [i.val] := by rw [others_succ, if_neg c]
      have e0 : i1.val + 1 ≤ x.n - 1 := by split at hi1 <;> omega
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
        exact ⟨_, rfl, f, g, h1, h1', fun l hl => h0 l (by omega), by dsimp only; omega, by simp [so]; omega,
          ⟨fun e => by simp [so] at e; omega, fun g => absurd hr.symm (g _ (by simp [so]))⟩, by simp [so, ← hr]⟩
      · dsimp only
        step as ⟨mine, hm⟩
        have e2 : bytes mine.val = x.held i.val := by rw [hm, key_at h1', (h0 _ (.inl le_rfl)).2]
        step as ⟨lo, hlo⟩
        step as ⟨hi', hhi⟩
        have ends : two lo.val hi'.val = two (min x.me i.val) (max x.me i.val) := by rw [hlo, hhi, ← em]; simp
        refine spec_bind (Pₘ := fun (t : Slice U8 × Slice U8) => bytes t.1.val ++ bytes t.2.val =
          if x.me < i.val then x.held i.val ++ bytes sec.val.val else bytes sec.val.val ++ x.held i.val) ?_ ?_
        · rw [← em, ← e2]; split <;> rename_i d
          · rw [if_pos (show s.keys.me.val < i.val from d)]; simp
          · rw [if_neg (show ¬ s.keys.me.val < i.val from d)]; simp
        rintro ⟨s1, s2⟩ ht
        simp only [uncurry_apply_pair]
        step with oracle_spec "large-engine/setup-pair" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨st, G⟩
        step as ⟨u, back, _, hback⟩
        step with Refine.Mldsa.squeeze_spec st _ G as ⟨st', y, y1, y2, _⟩
        have l1 : u.to_slice.val.length = 32 := by simp
        have e3 : bytes (u.from_slice y).val = pairWith x i.val (bytes sec.val.val) := by
          rw [filled u _ (y1.trans l1), y2, l1, pairWith, if_neg c, ← ht, ← H.keys.names.2.2.1, ← ends, ← two_cast]
          simp [joined, parts, Array.make]
        subst hback
        have k1 := keyList_set h1 i (u.from_slice y)
        rw [e3] at k1
        step as ⟨key, hkey⟩
        have e4 : bytes key.val = pairWith x i.val (bytes sec.val.val) := by rw [hkey, key_at k1, Function.update_self]
        step with short_spec key "large-engine/setup-echo" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨m1, hm1⟩
        have e5 : bytes m1.val = echoOf x (pairWith x i.val (bytes sec.val.val)) x.me i.val := by
          rw [hm1, e4, echoOf, ← H.keys.names.2.2.1, ← em, ← two_cast]; simp [joined, parts, Array.make]
        step with extend_spec o m1.to_slice (by simp; omega) as ⟨o', ho'⟩
        step with short_spec key "large-engine/setup-echo" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨m2, hm2⟩
        have e6 : bytes m2.val = echoOf x (pairWith x i.val (bytes sec.val.val)) i.val x.me := by
          rw [hm2, e4, echoOf, ← H.keys.names.2.2.1, ← em, ← two_cast]; simp [joined, parts, Array.make]
        step as ⟨_, back', _, hback'⟩
        have : formed.val ≤ 257 := by split at ol <;> omega
        step as ⟨f1, hf⟩
        have e7 : (D i.val).getD [] = bytes sec.val.val := by rw [← hr]; rfl
        refine ⟨_, rfl, _, _, k1, by rw [hback']; exact keyList_set h1' _ _, fun l hl => ?_, by simp [ho']; omega, by simp [so]; omega,
          by simp [so, ← hr, hf, h3, or_imp, forall_and], fun a => ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h0 l (by omega)
        · obtain ⟨a1, a2⟩ := h4 fun l hl => a l (by simp [so, hl])
          refine ⟨fun l hl => ?_, by rw [so, List.flatMap_append, List.flatMap_singleton, ← a2, e7, ← e5, ho']; simp⟩
          by_cases d : l = i.val
          · rw [d, Function.update_self, Function.update_self, e7, e6]; exact ⟨rfl, rfl⟩
          · rw [Function.update_of_ne d, Function.update_of_ne d]; exact a1 l (by rw [mem_others] at hl ⊢; omega)
    · rename_i c
      have c : i.val = x.me := by rw [← em]; simpa using c
      have so : others (i.val + 1) x.me = others i.val x.me := by rw [others_succ, if_pos c, List.append_nil]
      simp only [spec_ok]
      exact ⟨_, rfl, f, g, h1, h1', fun l hl => h0 l (by omega), by dsimp only; omega, by rw [so]; exact h2, by rw [so]; exact h3,
        by rw [so]; exact h4⟩
  · rintro it it' ⟨v, z, formed, o⟩ e ⟨f, g, h1, h1', h0, -, -, h3, h4⟩
    simp only [setup.Setup.confirm_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [n] at h3 h4
    rw [others_length, if_pos lt, show x.n - 1 + 1 = x.n by omega] at h3
    refine ⟨_, rfl, h3, fun a => ?_⟩
    obtain ⟨a1, a2⟩ := h4 (h3.1 a)
    refine ⟨h1.trans (List.map_congr_left fun l hl => ?_), h1'.trans (List.map_congr_left fun l hl => ?_), a2⟩ <;> by_cases d : l = x.me
    · rw [(h0 l (.inr d)).1, pairWith, if_pos d]
    · exact (a1 l (mem_others.2 ⟨List.mem_range.1 hl, d⟩)).1
    · rw [(h0 l (.inr d)).2, if_pos d]
    · have := a1 l (mem_others.2 ⟨List.mem_range.1 hl, d⟩)
      rw [this.2, this.1, if_neg d]
theorem confirm_spec [Ext] {κ : Kem} (K : Encapsulates κ) (H : IsPairing s x) (b : Slice U8) :
    setup.Setup.confirm s b ⦃ r s' => Gave IsPairing r s' (x.confirm κ (bytes b.val)) ⦄ := by
  have big := umax; obtain ⟨n, em, lt, _, le, -⟩ := H.keys.count
  have cb := kem_val
  unfold setup.Setup.confirm Pairing.confirm
  dsimp only
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [cb, hi1, n] at hi2
  split
  · rw [if_pos (.inl (by rw [bytes_length]; scalar_tac))]; simp [Gave]
  have c : b.val.length = (x.n - 1) * 1568 := by scalar_tac
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with confirm_loop K H b c _ (with_capacity_val i4) _ fun _ => rfl as ⟨v, z, formed, o, g1, g2⟩
  step with wipe as ⟨z', hz⟩
  have F := H.keys.fit; have N := H.keys.names
  split <;> rename_i g
  · have g : formed.val = x.n := by rw [g, n]
    obtain ⟨a1, a2, a3⟩ := g2 g
    rw [if_neg (not_or.2 ⟨by simp [c, Nat.mul_comm], by simpa using g1.1 g⟩)]
    simp only [spec_ok]
    refine ⟨_, rfl, ⟨⟨⟨⟨F.1.terms, F.1.me, (keys_count a1).trans n.symm, F.1.groups, F.1.tail⟩, F.2⟩, N, a1, H.keys.keys.2⟩, H.round, H.kems,
      ⟨hz, H.secrets.2⟩, a2.trans (List.map_congr_left fun l _ => ?_)⟩, a3.trans (List.flatMap_congr fun l _ => ?_)⟩
    · dsimp only; rw [Nat.add_sub_cancel]; rfl
    · rw [Nat.add_sub_cancel_left]; rfl
  · have g : ¬ formed.val = x.n := fun c => g (UScalar.eq_of_val_eq (by rw [c, n]))
    rw [if_pos (.inr (by simpa [g1] using g))]
    simp [Gave]
theorem step_spec [Ext] {κ : Kem} (K : Encapsulates κ) (H : IsPairing s x) (b : Slice U8) :
    setup.Setup.step s b ⦃ r => Matches Sends r (x.step κ (bytes b.val)) ⦄ := by
  have big := umax
  have after : ∀ (f : Result (core.result.Result (alloc.vec.Vec U8) Abort × setup.Setup)) (y : Except Abort (Pairing × Bytes)),
      (∀ z, y = .ok z → z.1.round ≤ 2) → f ⦃ r s' => Gave IsPairing r s' y ⦄ → (do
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
            (setup.Setup × alloc.vec.Vec U8) (core.convert.FromSame Abort) residual :
          Result (core.result.Result (setup.Setup × alloc.vec.Vec U8) Abort)) ⦃ r =>
        Matches Sends r (y.map fun y : Pairing × Bytes => ({ y.1 with round := y.1.round + 1 }, y.2)) ⦄ := by
    intro f y hy hf
    refine spec_bind hf ?_
    rintro ⟨r, s'⟩ G
    rcases y with e | y
    · obtain rfl : r = _ := G
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        Matches, Except.map]
    · obtain ⟨m, rfl, I, em⟩ := G
      have := hy y rfl; have := I.round
      simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, ct.open_slice, bind_tc_ok]
      step as ⟨i, hi⟩
      exact ⟨⟨I.keys, hi.trans (congrArg (· + 1) I.round), I.kems, I.secrets, I.held⟩, em⟩
  unfold setup.Setup.step Pairing.step
  rw [← H.round]
  split <;> rename_i c
  · rw [if_pos c]
    refine after _ _ (fun z e => ?_) (encapsulate_spec K H b)
    unfold Pairing.encapsulate at e
    dsimp only at e
    split_ifs at e; cases e; exact (H.round.symm.trans c).le.trans (by omega)
  · rw [if_neg (by omega), if_pos c]
    refine after _ _ (fun z e => ?_) (confirm_spec K H b)
    unfold Pairing.confirm at e
    dsimp only at e
    split_ifs at e; cases e; exact (H.round.symm.trans c).le
  · rw [if_neg ‹_›, if_neg c]; exact (spec_ok _).2 rfl
omit W in
theorem others_split {n j : ℕ} (h : j < n) : others n j = (List.range n).take j ++ (List.range n).drop (j + 1) := by
  conv_lhs => rw [others, ← List.take_append_drop j (List.range n), List.drop_eq_getElem_cons (by simpa using h)]
  rw [List.filter_append, List.filter_cons_of_neg (by simp), List.filter_eq_self.2, List.filter_eq_self.2]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp; omega
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp at hi ⊢; omega
theorem finish_spec (H : IsPairing s x) (b : Slice U8) : setup.Setup.finish s b ⦃ r => Matches Stores r (x.finish (bytes b.val)) ⦄ := by
  have big := umax; obtain ⟨n, em, lt, _, le, -⟩ := H.keys.count
  have three : setup.ROUNDS.val = 3 := by simp [setup.ROUNDS]
  have := H.round
  have lh := keys_count H.held
  unfold setup.Setup.finish Pairing.finish
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
  rw [if_neg (by scalar_tac)]
  dsimp only
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [hi1, n] at hi2
  split
  · rw [if_pos (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  have c : b.val.length = 32 * (x.n - 1) := by scalar_tac
  rw [if_neg (by simp [c])]
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with flattened s.held.val.deref (by simp [lh]; omega) as ⟨all, ha⟩
  have ea : bytes all.val = (List.range x.n).flatMap x.held := by rw [ha, flat_bytes, deref_val, List.flatMap_def, ← H.held]; rfl
  have sized : ∀ l ∈ List.range x.n, (x.held l).length = 32 := fun l hl => by
    rw [← key_at H.held (lh ▸ List.mem_range.1 hl)]; simp
  have la : all.val.length = 32 * x.n := by rw [← bytes_length, ea, flat_length sized, List.length_range]
  step as ⟨i3, hi3⟩
  step as ⟨s1, hs1, _⟩
  step as ⟨i4, hi4⟩
  step as ⟨s2, hs2, _⟩
  step as ⟨g1, hg1⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨s3, hs3, _⟩
  step as ⟨i7, hi7⟩
  step as ⟨s4, hs4, _⟩
  step as ⟨g2, hg2⟩
  have cut (k : ℕ) (hk : k ≤ x.n) : ((List.range x.n).take k).flatMap x.held = bytes (all.val.take (32 * k)) ∧
      ((List.range x.n).drop k).flatMap x.held = bytes (all.val.drop (32 * k)) := by
    refine List.append_inj (by rw [← List.flatMap_append, ← bytes_append, List.take_append_drop, List.take_append_drop, ea]) ?_
    rw [flat_length fun l hl => sized l (List.mem_of_mem_take hl)]; simp; omega
  have key : (g1 && g2) = true ↔ bytes b.val = x.rest.flatMap x.held := by
    rw [Ring3.rest, others_split lt, List.flatMap_append, (cut _ lt.le).1, (cut _ lt).2, ← bytes_append, bytes_inj, Bool.and_eq_true, hg1, hg2,
      hs1, hs2, hs3, hs4, hi3, hi4, hi6, hi5, hi7, em]
    simp only [List.slice, List.drop_zero, Nat.sub_zero]
    exact ⟨fun h => by rw [h.1, h.2, List.take_append_drop], fun h =>
      (List.append_inj ((List.take_append_drop _ _).trans h).symm (by simp; omega))⟩
  split
  · rw [if_pos (key.1 ‹_›)]; exact (spec_ok _).2 H.keys
  · rw [if_neg (mt key.2 ‹_›)]; exact (spec_ok _).2 rfl

end Refine.LargeEngine.Proof.Setup
