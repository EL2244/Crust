-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Keys
import Refine.FlatRegistered.Proof.Same.RegRows
import Refine.Flat203.Proof.Pushes
import Rust.FlatVerifyRegistered.Funs.RegisteredColumnsPlain
/-! # The registered columns -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Refine.Flat203.Reg (valueAt packRow modOf)
open Common (Bytes)
open Aggregate.Flat (Addr addr)
open Aggregate.Flat.Ring (Stream)
open Refine.Mldsa (Poly Red rq)
open Refine.Flat203 (push_loop)
variable {T : Addr → Stream} {pks : List Bytes} {ks : Slice keys.Key}

theorem key_at (hk : List.Forall₂ (KeyIs T) pks ks.val) {i : ℕ} (hi : i < ks.val.length) :
    KeyIs T ((listOf pks).key i) ks.val[i] := by
  have hl := hk.length_eq
  have := (List.forall₂_iff_get.1 hk).2 i (by omega) hi
  show KeyIs T (pks.getD i []) _
  rwa [List.getD_eq_getElem _ _ (show i < pks.length by omega)]

theorem present_spec (hk : List.Forall₂ (KeyIs T) pks ks.val) (i : Usize) : registered.columns.present ks i ⦃ b =>
    b = true ↔ (listOf pks).Present (pairsOf T) i.val ⦄ := by
  have hl := hk.length_eq
  unfold registered.columns.present Aggregate.Registered.Claim.Present
  dsimp only
  split
  · rename_i c
    have c' : i.val < ks.val.length := by scalar_tac
    step as ⟨k, hk'⟩
    rw [hk', (key_at hk c').2.2.1, bind_tc_ok]
    refine (spec_ok _).2 ?_
    have : i.val < (listOf pks).keys.length := show i.val < pks.length by omega
    simp [this, Registration.pairsOf, Option.isSome_iff_ne_none]
  · rename_i c
    have c' : ¬ i.val < ks.val.length := by scalar_tac
    exact (spec_ok _).2 ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd (show i.val < ks.val.length from hl ▸ h.1) c'⟩

theorem nibbles_of_spec (tr : Array U8 64#usize) : registered.columns.nibbles_of tr ⦃ r => ∀ u < 256,
    r.val[u]!.val = if u < 128 then ((bytes tr.val).getD (u / 2) 0).val >>> (4 * (u % 2)) % 16 else 0 ⦄ := by
  have tl : tr.val.length = 64 := tr.property
  unfold registered.columns.nibbles_of registered.columns.nibbles_of_loop
  refine spec_mono (Rust.fill_loop _ (fun u (x : U32) => x.val = ((bytes tr.val).getD (u / 2) 0).val >>> (4 * (u % 2)) % 16)
    0#usize 128#usize _ (by simp) (by simp) ?_ ?_) fun r hr u hu => ?_
  · intro u it it' x _ hu e _ _
    have hu' : u.val < 128 := hu
    simp only [registered.columns.nibbles_of_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨b, hb⟩
    step as ⟨j, hj⟩
    step as ⟨s, hs⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨v, hv⟩
    step as ⟨a, ha⟩
    refine ⟨v, ?_, by rw [ha]⟩
    have m : z.val = y.val % 2 ^ 4 := by rw [hz]; exact Rust.Scalar.and_low (k := 4) rfl
    have c : v.val = z.val := by rw [hv]; scalar_tac
    rw [c, m, hy, hs, hj, hb, ← hi, bytes, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
    rfl
  · intro it it' x e
    simp only [registered.columns.nibbles_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · split
    · exact hr.1 u (by simp) ‹_›
    · rw [hr.2 u (.inr (by simpa using ‹¬ u < 128›)), Array.repeat_val, getElem!_pos _ u (by rw [List.length_replicate]; exact hu),
        List.getElem_replicate]
      rfl

theorem front_mut {A : Type} {N : Usize} (a : Array A N) (e : Usize) (h : e.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice A)) a ⟨e⟩
      ⦃ r => r.1.val = a.val.take e.val ∧ ∀ s : Slice A, s.val.length = e.val → (r.2 s).val = s.val ++ a.val.drop e.val ⦄ := by
  have ha : a.val.length = N.val := a.property
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
  rw [if_pos (by simpa [ha] using h)]
  simp only [bind_tc_ok]
  refine (spec_ok _).2 ⟨by simp [List.slice], fun s hs => ?_⟩
  have : (a.val.setSlice! 0 s.val) = s.val ++ a.val.drop e.val := by
    simp [List.setSlice!, hs, ha, h, List.take_of_length_le hs.le]
  simp [Array.from_slice, this, hs, ha, h]

theorem nibble_row_spec (hk : List.Forall₂ (KeyIs T) pks ks.val) (i : Usize) : registered.columns.nibble_row ks i ⦃ r =>
    ∀ u < 256, r.val[u]!.val = (((listOf pks).listed (pairsOf T)).row i.val 36 u).val ⦄ := by
  have hl := hk.length_eq
  have close (a : Poly) (f : ℕ → ℕ) (hf : ∀ u, f u ≤ 16) (ha : ∀ u < 256, a.val[u]!.val = if u < 128 then f u else 0) :
      mldsa.ring.ntt a ⦃ r => ∀ u < 256, r.val[u]!.val =
        (Aggregate.Flat.transform (fun v => if v < 128 then (f v : ℕ) else 0) u).val ⦄ := by
    refine spec_mono (Refine.Mldsa.ntt_spec a fun j hj => ?_) fun r hr u hu => ?_
    · have := hf j
      rw [ha j hj]; unfold Fips204.q; split <;> omega
    · rw [val_of_red hr.1 ⟨u, hu⟩, hr.2, ntt_transform _ (fun v => if v < 128 then (f v : ℕ) else 0) fun j => ?_]
      rw [Fin.getElem_fin, rq, Vector.getElem_ofFn, ha j j.2]
      split <;> simp
  unfold registered.columns.nibble_row
  step with present_spec hk i as ⟨b, hb⟩
  cases b
  · have np : ¬ (listOf pks).Present (pairsOf T) i.val := fun h => Bool.false_ne_true (hb.2 h)
    simp only [Bool.false_eq_true, if_false, bind_assoc]
    refine spec_bind (front_mut _ 128#usize (by decide)) ?_
    rintro ⟨s, back⟩ ⟨hs, hback⟩
    dsimp only at hs hback ⊢
    have sl : s.val.length = 128 := by rw [hs, Array.repeat_val, List.length_take, List.length_replicate]; rfl
    simp only [lift, bind_tc_ok, bind_assoc]
    generalize hs1 : (Array.repeat 128#usize 16#u32).to_slice = s1
    have v1 : s1.val = List.replicate 128 16#u32 := by rw [← hs1, Rust.to_slice_val, Array.repeat_val]; rfl
    have l1 : s1.val.length = 128 := by rw [v1, List.length_replicate]
    step as ⟨s2, hs2⟩
    simp only [Aggregate.Registered.Claim.listed, if_neg np, if_true]
    refine close _ (fun _ => 16) (fun _ => le_rfl) fun u hu => ?_
    rw [hback s2 (hs2 ▸ l1), hs2, v1, Array.repeat_val, List.drop_replicate,
      getElem!_pos _ u (by rw [List.length_append, List.length_replicate, List.length_replicate]; exact hu), List.getElem_append]
    simp only [List.length_replicate, List.getElem_replicate]
    split <;> rfl
  · have p := hb.1 rfl
    have c : i.val < ks.val.length := hl ▸ p.1
    simp only [if_true, bind_assoc]
    step as ⟨k, hk'⟩
    step with nibbles_of_spec as ⟨a, ha⟩
    rw [hk', (key_at hk c).1] at ha
    simp only [Aggregate.Registered.Claim.listed, if_pos p, show ¬ 36 < 30 by omega, false_and, dif_neg, not_false_eq_true,
      show ¬ 36 - 30 < 6 by omega]
    exact close a _ (fun _ => (Nat.mod_lt _ (by omega)).le) ha

theorem coefficient_spec (hk : List.Forall₂ (KeyIs T) pks ks.val) (nb : Slice (Array U32 256#usize)) (c i l : Usize)
    (hc : c.val < 276) (hl : l.val < 64) (hi : i.val < nb.val.length)
    (hn : ∀ u < 256, nb.val[i.val].val[u]!.val = (((listOf pks).listed (pairsOf T)).row i.val 36 u).val) :
    registered.columns.coefficient ks nb c i l ⦃ x => x.val = columnOf T pks c.val (64 * i.val + l.val) ⦄ := by
  have hlen := hk.length_eq
  have hL : mldsa.L = 5#usize := by simp [mldsa.L]
  have hK : mldsa.K = 6#usize := by simp [mldsa.K]
  have hR : registered.RING_COLUMNS = 148#usize := by simp [registered.RING_COLUMNS]
  have c32 (x : U32) : (UScalar.cast .U64 x).val = x.val := by scalar_tac
  have e1 : (64 * i.val + l.val) / 64 = i.val := by omega
  have e2 : (64 * i.val + l.val) % 64 = l.val := by omega
  unfold registered.columns.coefficient columnOf
  simp only [e1, e2, hL, hK, hR]
  step as ⟨row, hrow⟩
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  step as ⟨u, hu⟩
  step as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  replace hb1 : b1.val = 36 := by scalar_tac
  have eu : 64 * (c.val % 4) + l.val = u.val := by omega
  have ul : u.val < 256 := by omega
  rw [eu, ← hrow]
  split
  · rename_i r
    have r' : row.val = 36 := by rw [r, hb1]
    step as ⟨p, hp⟩
    step as ⟨x, hx⟩
    rw [if_pos (by omega), c32, r', ← hn u.val ul, hx, ← hp, getElem!_pos]
  · rename_i r
    have r' : row.val ≠ 36 := fun e => r (UScalar.eq_of_val_eq (by rw [e, hb1]))
    step with present_spec hk i as ⟨p, hp⟩
    cases p
    · have np : ¬ (listOf pks).Present (pairsOf T) i.val := fun h => Bool.false_ne_true (hp.2 h)
      refine (spec_ok _).2 ?_
      simp only [Aggregate.Registered.Claim.listed, if_neg np, if_neg r']
      split
      · rfl
      · split
        · have : pairsOf T (addr ((listOf pks).key i.val)) = none := by
            simpa [Aggregate.Registered.Claim.Present, *] using np
          rw [this]; rfl
        · rfl
    · have p := hp.1 rfl
      have il : i.val < ks.val.length := hlen ▸ p.1
      simp only [if_true]
      have d30 : (6#usize * 5#usize : Result Usize) ⦃ d => d.val = 30 ⦄ := by step*
      step with d30 as ⟨d, hd⟩
      split
      · rename_i s
        have s' : row.val < 30 := by rw [← hd]; exact s
        step as ⟨k, hk'⟩
        step as ⟨q, hq⟩
        step as ⟨m, hm⟩
        subst hk'
        step with (key_at hk il).2.1 q m u (by omega) ul (by omega) as ⟨x, hx⟩
        rw [if_pos (by omega), c32, hx, entryOf, dif_pos (by omega)]
        simp only [Aggregate.Registered.Claim.listed, if_pos p, dif_pos (And.intro s' ul), hq, hm]
      · rename_i s
        have s' : ¬ row.val < 30 := by rw [← hd]; exact s
        split
        · rename_i t
          have t' : c.val < 148 := t
          step as ⟨k, hk'⟩
          step with d30 as ⟨d1, hd1⟩
          step as ⟨q, hq⟩
          have q6 : q.val < 6 := by omega
          rw [hk']
          refine spec_bind ((key_at hk il).2.1 q 5#usize u q6 ul (by decide)) fun x hx => ?_
          have xl : x.val < 8380417 := hx ▸ ZMod.val_lt _
          have sub : fq.subq 0#u32 x ⦃ r => r.val = (-(x.val : ZMod 8380417)).val ⦄ := by
            unfold fq.subq
            have := Q_val
            split
            · step as ⟨r, h1, h2⟩
              have z : x.val = 0 := by scalar_tac
              rw [h1, z]; rfl
            · step as ⟨j, hj⟩
              step as ⟨r, h1, h2⟩
              have z : x.val ≠ 0 := by scalar_tac
              have e : r.val = 8380417 - x.val := by scalar_tac
              rw [e, ZMod.neg_val, if_neg (by rw [ZMod.natCast_eq_zero_iff]; omega), ZMod.val_natCast, Nat.mod_eq_of_lt xl]
          step with sub as ⟨y, hy⟩
          rw [if_pos t', c32, hy, hx, ZMod.natCast_zmod_val, entryOf, dif_neg (by decide)]
          have q' : q.val = row.val - 30 := by omega
          simp only [Aggregate.Registered.Claim.listed, if_pos p, s', false_and, dif_neg, not_false_eq_true,
            dif_pos (show row.val - 30 < 6 by omega), q']
        · rename_i t
          have t' : ¬ c.val < 148 := t
          step as ⟨h, hh⟩
          step as ⟨k, hk'⟩
          step as ⟨h1, hh1⟩
          step as ⟨h2, hh2⟩
          step as ⟨h3, hh3⟩
          step as ⟨h4, hh4⟩
          subst hk'
          obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 p.2
          have b1 : h1.val < 2 := by omega
          have b4 : h4.val < 4096 := by omega
          have f1 : (⟨h1.val, b1⟩ : Fin 2) = if c.val < 212 then 0 else 1 := by
            split <;> exact Fin.ext (by simp; omega)
          have f4 : (⟨h4.val, b4⟩ : Fin 4096) = Fin.ofNat 4096 (64 * ((c.val - 148) % 64) + l.val) :=
            Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega)
          refine spec_mono ((key_at hk il).2.2.2 M hM h1 h4 b1 b4) fun x hx => ?_
          rw [if_neg t', hx, f1, f4]
          simp only [Aggregate.Registered.Claim.listed, if_pos p.1, hM, Option.getD_some]

theorem columns_new_spec {R : Type} (rn : run.Runner R) (u : R) {T : Addr → Stream} {pks : List Bytes} (ks : Slice keys.Key)
    (hk : List.Forall₂ (KeyIs T) pks ks.val) (n : Usize) (hn : n.val ≤ 14) (hl : pks.length ≤ 2 ^ n.val) :
    registered.columns.plain.Columns.new rn ks n u ⦃ c => c.values.val.map (·.val.map (·.val)) =
      (List.range 276).map fun a => (List.range (2 ^ (n.val + 6))).map (columnOf T pks a) ⦄ := by
  have big := Rust.usize_big
  have hP : registered.LOG_PLACES.val = 6 := by simp [registered.LOG_PLACES]
  have p14 : 2 ^ n.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hn
  unfold registered.columns.plain.Columns.new registered.columns.nibble_rows registered.columns.nibble_rows_loop
  simp only [bind_assoc]
  step with one_shl n (by omega) as ⟨m, hm⟩
  refine spec_bind (push_loop (fun (a : Array U32 256#usize) => (List.range 256).map fun u => a.val[u]!.val)
    (fun i => (List.range 256).map fun u => (((listOf pks).listed (pairsOf T)).row i 36 u).val) _ m _ rfl ?_ ?_) fun nb hnb => ?_
  · intro i it it' v hi e hv
    simp only [registered.columns.nibble_rows_loop.body, e, bind_tc_ok]
    step with nibble_row_spec hk i as ⟨a, ha⟩
    step as ⟨v', hv'⟩
    exact ⟨a, v', rfl, hv', List.map_congr_left fun u hu => ha u (List.mem_range.1 hu)⟩
  · intro it v e
    simp only [registered.columns.nibble_rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  have nl : nb.val.length = 2 ^ n.val := by simpa [hm] using congrArg List.length hnb
  have nv (i : ℕ) (hi : i < nb.val.length) (u : ℕ) (hu : u < 256) :
      nb.val[i].val[u]!.val = (((listOf pks).listed (pairsOf T)).row i 36 u).val := by
    have h1 := List.getElem_of_eq hnb (i := i) (by simpa using hi)
    rw [List.getElem_map, List.getElem_map, List.getElem_range] at h1
    exact List.map_inj_left.1 h1 u (List.mem_range.2 hu)
  step with column_count_spec as ⟨k, hk'⟩
  unfold registered.columns.plain.Columns.new_loop
  refine spec_bind (push_loop (fun (a : alloc.vec.Vec U64) => a.val.map (·.val))
    (fun a => (List.range (2 ^ (n.val + 6))).map (columnOf T pks a)) _ k _ rfl ?_ ?_) fun all h => (spec_ok _).2 (hk' ▸ h)
  · intro c it it' v hc e hv
    simp only [registered.columns.plain.Columns.new_loop.body, e, bind_tc_ok]
    have col : registered.columns.plain.column ks nb.deref n c ⦃ x =>
        x.val.map (·.val) = (List.range (2 ^ (n.val + 6))).map (columnOf T pks c.val) ⦄ := by
      unfold registered.columns.plain.column registered.columns.plain.column_loop
      step as ⟨a, ha⟩
      step with one_shl a (by omega) as ⟨b, hb⟩
      step as ⟨a1, ha1⟩
      step with one_shl a1 (by omega) as ⟨b1, hb1⟩
      rw [ha1, hP] at hb1
      rw [← hb1]
      refine push_loop _ _ _ b1 _ rfl ?_ ?_
      · intro z it it' w hz e hw
        have zl : z.val < 2 ^ n.val * 64 := by rw [hb1, pow_add] at hz; exact hz
        simp only [registered.columns.plain.column_loop.body, e, bind_tc_ok, show registered.LOG_PLACES = 6#usize by simp [registered.LOG_PLACES]]
        step as ⟨i, hi⟩
        · cases System.Platform.numBits_eq <;> simp [*]
        step with one_shl 6#usize (by decide) as ⟨d, hd⟩
        replace hd : d.val = 64 := hd
        step as ⟨l, hl'⟩
        rw [hd] at hl'
        rw [Nat.shiftRight_eq_div_pow] at hi
        have il : i.val < nb.deref.val.length := by rw [Rust.deref_val, nl]; omega
        step with coefficient_spec hk nb.deref c i l (hk' ▸ hc) (by omega) il
          (fun u hu => by simpa only [Rust.deref_val] using nv i.val (by omega) u hu) as ⟨x, hx⟩
        step as ⟨w', hw'⟩
        exact ⟨x, w', rfl, hw', by rw [hx]; congr 1; omega⟩
      · intro it w e
        simp only [registered.columns.plain.column_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 rfl
    step with col as ⟨x, hx⟩
    step as ⟨v', hv'⟩
    exact ⟨x, v', rfl, hv', hx⟩
  · intro it v e
    simp only [registered.columns.plain.Columns.new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.FlatRegistered.Code
