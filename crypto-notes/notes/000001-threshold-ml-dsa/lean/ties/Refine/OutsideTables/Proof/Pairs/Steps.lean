import Refine.OutsideTables.Proof.Pairs.Start
/-! # The later steps of a run for pair keys -/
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

theorem _root_.Refine.OutsideTables.Stores.count {k : Pairs} (H : Stores k x) : k.keys.val.length = parties x.profile ∧ x.me < parties x.profile ∧
    parties x.profile ≤ 89 := by
  have := H.fit.keys; have := H.fit.me; have := H.fit.small; have a := H.names.1; have := H.names.2.1
  rw [← a]; omega
theorem key_at {v : alloc.vec.Vec (Array U8 32#usize)} {n : ℕ} {f : ℕ → Bytes} (e : keyList v = (List.range n).map f) {l : ℕ} (hl : l < v.val.length) :
    bytes (v.val[l]).val = f l := by
  have n : v.val.length = n := by simpa [keyList] using congrArg List.length e
  have := congrArg (·[l]?) e
  simpa [keyList, hl, n ▸ hl] using this
theorem echoes_length (x : Party) (h : x.me < parties x.profile) (sends) : (x.echoes sends).length = 32 * (parties x.profile - 1) := by
  rw [Party.echoes, Party.rest, flatMap_length (len := fun _ => 32) fun l _ => by simp [short, Mldsa.read], total_const, if_pos h]
theorem echo_spec (W : Words64) (H : Stores s.pairs x) (sends : Bool) : Pairing.echo s sends ⦃ r => bytes r.val = x.echoes sends ⦄ := by
  have big := umax W; obtain ⟨n, lt, le⟩ := H.count
  have em := H.names.2.1
  unfold Pairing.echo Pairing.echo_loop Party.echoes Party.rest
  step as ⟨c, hc⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length ≤ 32 * k ∧ bytes o.val = (others k x.me).flatMap fun l =>
    short (x.key l) "frazil-outside/pairs-echo" (x.run ++ if sends then Rust.le 1 x.me ++ Rust.le 1 l else Rust.le 1 l ++ Rust.le 1 x.me))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' o hl e ⟨h1, h2⟩
    have hl : l.val < s.pairs.keys.val.length := by simpa using hl
    simp only [Pairing.echo_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    by_cases c : (l != s.pairs.me) = true <;> [rw [if_pos c]; rw [if_neg c]]
    · have c : l.val ≠ x.me := fun e => by simp [UScalar.eq_of_val_eq (e.trans em.symm)] at c
      refine spec_bind (Pₘ := fun (w : Array U8 2#usize) => bytes w.val = if sends then Rust.le 1 x.me ++ Rust.le 1 l.val else Rust.le 1 l.val ++ Rust.le 1 x.me)
        (by cases sends <;> simp only [if_true, Bool.false_eq_true, if_false, spec_ok, ← em, ← byte_cast] <;> rfl) fun w hw => ?_
      step as ⟨k, hk⟩
      step with short_spec k "frazil-outside/pairs-echo" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨z, hz⟩
      step with extend_spec o z.to_slice (by simp; omega) as ⟨y, hy⟩
      refine ⟨_, rfl, by simp [hy]; omega, ?_⟩
      rw [hy, bytes_append, h2, others_succ, if_neg c, List.flatMap_append, to_slice_val, hz, hk, key_at H.keys, List.flatMap_singleton, ← hw, ← H.names.2.2.2.2]
      simp [joined, parts, Array.make]
    · have c : l.val = x.me := by rw [← em]; simpa using c
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [others_succ, if_pos c, List.append_nil]; exact h2⟩
  · rintro it it' o e ⟨-, h2⟩
    simp only [Pairing.echo_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [n] using h2⟩

theorem encapsulate_loop [Ext] {κ : Kem} (K : Encapsulates κ) (W : Words64) (H : IsParty s x) (a : Digest) (out : alloc.vec.Vec U8) (ho : out.val = [])
    (E : ℕ → Option (Bytes × Bytes)) (hE : ∀ l, E l = κ.encaps x.kems[l]! (pairCoins x.own x.fresh (bytes a.val) x.me l)) :
    Pairing.encapsulate_loop ⟨0#usize, s.pairs.keys.len⟩ s.pairs.me a s.pairs.keys s.kems s.own s.fresh out true ⦃ v o good =>
      (good = true ↔ ∀ l ∈ x.rest, E l ≠ none) ∧ (good = true →
        keyList v = (List.range (parties x.profile)).map (fun l => if l = x.me then x.key l else ((E l).getD default).2) ∧
        bytes o.val = x.rest.flatMap fun l => ((E l).getD default).1) ⦄ := by
  have big := umax W; obtain ⟨n, lt, le⟩ := H.pairs.count
  have em := H.pairs.names.2.1; have kb := bytes_val
  unfold Pairing.encapsulate_loop Party.rest
  refine index_loop _ (fun k (y : alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec U8 × Bool) =>
    y.1.val.length = parties x.profile ∧ y.2.1.val.length ≤ 1568 * k ∧ (y.2.2 = true ↔ ∀ l ∈ others k x.me, E l ≠ none) ∧ (y.2.2 = true →
      keyList y.1 = (List.range (parties x.profile)).map (fun l => if l = x.me ∨ k ≤ l then x.key l else ((E l).getD default).2) ∧
      bytes y.2.1.val = (others k x.me).flatMap fun l => ((E l).getD default).1)) _ _ _ _ (by simp)
    ⟨n, by simp [ho], by simp, fun _ => ⟨by simpa using H.pairs.keys, by simp [ho]⟩⟩ ?_ ?_
  · rintro i it it' ⟨z, o, good⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < parties x.profile := by simpa [n] using hi
    dsimp only at h1 h2 h3 h4
    simp only [Pairing.encapsulate_loop.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_index, full_index_mut]
    split
    · rename_i c
      have c : i.val ≠ x.me := fun e => by simp [UScalar.eq_of_val_eq (e.trans em.symm)] at c
      step with oracle_spec "frazil-outside/pairs-coins" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨st, G⟩
      step with Refine.Mldsa.squeeze_spec st _ G as ⟨st', y, y1, y2, _⟩
      have lk : s.kems.val.length = 1568 * parties x.profile := by
        rw [← bytes_length, H.kems.1, ← List.flatMap_id, flatMap_const_length id 1568 _ H.kems.2.2, H.kems.2.1]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨ek, hek, _⟩
      have e1 : bytes ek.val = x.kems[i.val]! := by
        have hl : i.val < x.kems.length := by rw [H.kems.2.1]; omega
        rw [hek, bytes_slice, H.kems.1, ← List.flatMap_id, getElem!_pos x.kems _ hl, show i4.val - i2.val = 1568 by rw [hi4, hi3, hi2, kb]; omega,
          hi2, kb, flatMap_piece id 1568 _ H.kems.2.2 _ hl]
        rfl
      have e2 : bytes ((Array.repeat 32#usize 0#u8).from_slice y).val = pairCoins x.own x.fresh (bytes a.val) x.me i.val := by
        rw [filled _ _ (by simpa using y1), y2, pairCoins, ← H.secrets.1, ← H.secrets.2.1, ← em]
        simp [joined, parts, ← byte_cast, Array.make]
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
    simp only [Pairing.encapsulate_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [vec_len_val, n] at h3 h4
    refine ⟨_, rfl, h3, fun g => ⟨(h4 g).1.trans (List.map_congr_left fun l hl => if_congr ?_ rfl rfl), (h4 g).2⟩⟩
    have := List.mem_range.1 hl
    omega
/-- What a step of the code gives, before the count of rounds moves. -/
def Gave (r : core.result.Result (alloc.vec.Vec U8) Abort) (s : Pairing) : Except Abort (Party × Bytes) → Prop
  | .ok x => ∃ m, r = .Ok m ∧ IsParty s x.1 ∧ bytes m.val = x.2
  | .error e => r = .Err e
theorem wipe (z : zeroize.Zeroizing (Array U8 64#usize)) : zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
    (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z ⦃ r => bytes r.val.val = zeros 64 ⦄ := wipe64 z
theorem keys_count {v : alloc.vec.Vec (Array U8 32#usize)} {n : ℕ} {f : ℕ → Bytes} (e : keyList v = (List.range n).map f) : v.val.length = n := by
  simpa [keyList] using congrArg List.length e
theorem encapsulate_spec [Ext] {κ : Kem} (K : Encapsulates κ) (W : Words64) (H : IsParty s x) (b : Slice U8) :
    Pairing.encapsulate s b ⦃ r s' => Gave r s' (x.encapsulate κ (bytes b.val)) ⦄ := by
  have big := umax W; obtain ⟨n, lt, le⟩ := H.pairs.count
  have em := H.pairs.names.2.1; have kb := bytes_val
  unfold Pairing.encapsulate Party.encapsulate
  dsimp only
  step as ⟨i1, hi1⟩
  rw [vec_len_val, n] at hi1
  split
  · rw [if_pos (by rw [bytes_length]; scalar_tac)]; simp [Gave]
  have c : b.val.length = 64 * parties x.profile := by scalar_tac
  rw [if_neg (by simp [c])]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨t, ht, _⟩
  have et : bytes t.val = ((bytes b.val).drop (64 * x.me)).take 64 := by rw [ht, bytes_slice, hi4, hi3, hi2, em, Nat.add_sub_cancel_left]
  have ne : Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 t s.salt = ok (decide (t.val ≠ s.salt.val)) := by
    unfold Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.sameList
    rw [core.cmp.listEq_lawful _ fun _ _ => by simp]
    by_cases d : t.val = s.salt.val <;> simp [d, Functor.map]
  rw [ne, bind_tc_ok, ← et, ← H.secrets.2.2]
  split <;> rename_i d
  · rw [if_pos (.inl (by simpa using d))]; simp [Gave]
  simp only [lift, bind_tc_ok]
  step with digest_spec "frazil-outside/pairs-name" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
  have ha : bytes a.val = runOf x.lists (bytes b.val) := by rw [ha, runOf, ← H.pairs.names.2.2.2.1]; simp [joined, parts, Array.make]
  rw [← ha]
  step as ⟨i5, hi5⟩
  step with encapsulate_loop K W H a _ (with_capacity_val i5) _ fun _ => rfl as ⟨v, o, good, g1, g2⟩
  step with wipe as ⟨z, hz⟩
  have F := H.pairs.fit; have N := H.pairs.names
  split <;> rename_i g
  · rw [if_neg (not_or.2 ⟨by simpa using d, by simpa using g1.1 g⟩)]
    simp only [spec_ok]
    exact ⟨_, rfl, ⟨⟨⟨F.row, F.me, by rw [keys_count (g2 g).1, N.1]⟩, ⟨N.1, N.2.1, N.2.2.1, N.2.2.2.1, rfl⟩, (g2 g).1⟩, H.round, H.kems,
      H.secrets.1, hz, rfl⟩, (g2 g).2⟩
  · rw [if_pos (.inr (by simpa [g1] using g))]
    simp [Gave]

end Refine.OutsideTables.Proof.Pairs
