import Refine.AllLive.Proof.Steer.Closer
import Refine.AllLive.Proof.Steer.Flip
import Refine.AllLive.Proof.Steer.Hint
import Refine.AllLive.Proof.Steer.Filter
/-! # steer.rs: the tables, Steer, the filter and the offset -/
noncomputable section
namespace AllLive.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust all_live AllLive.Tie.SteerModel Steer
open Rime (Phase phase turn co phases cells nearest least shiftOf Challenge)
open AllLive (Row Filter fips rows)
open Refine.Mldsa (Poly SignedPoly Red AllRed)

/-! ## Steer in the model -/
/-- The model's Steer keeps the commitment hash and the challenge. -/
theorem value_steer {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (hash : Bytes → Prog Z V Out) (r : Row) (A : Mat) (t : Vec 6 Fq)
    (mu : Bytes) (w : Vec 6 Fq) :
    value g (r.steer hash A t mu w) = (steerAt (fun y => value g (hash y)) r A t mu w).map fun p => ⟨p.ct, p.c⟩ := by
  simp only [Row.steer, steerAt, pickedAt, value_bind, value_each, value_map, value_pure, Option.map_map, Function.comp_def]
theorem steers : Steers := fun _ _ r A t mu w => value_steer _ fips r A t mu w
/-- The filter as a truth value. -/
def filters (c : Challenge) : Bool := @decide (Filter c) (Classical.dec _)
theorem filters_iff {c : Challenge} : filters c = true ↔ Filter c := @decide_eq_true_iff _ (Classical.dec _)
theorem choose_score (r : Row) (t : Vec 6 Fq) (C : Rime.Cells) (c : Fin 8 → Challenge) : r.choose t C c =
    least ((List.finRange 8).filter fun m => filters (c m)) fun m => hintScore r.hid t (C.o m) (c m) := by
  unfold Row.choose hintScore hintTerm fine filters; rewrite [Common.low_fun]; rfl
/-- A pick has a hash of 48 bytes of its high bits, and the challenge of that hash, which passes the filter. -/
theorem steerAt_some {F : Bytes → Out} {r : Row} {A : Mat} {t w : Vec 6 Fq} {mu : Bytes} {p : Picked}
    (h : steerAt F r A t mu w = some p) :
    p.ct = take 48 (F (mu ++ w1Encode (p.C.w1 p.j))) ∧ p.ct.length = 48 ∧ p.c = sampleInBall (F p.ct) ∧ Filter p.c := by
  rw [steerAt, choose_score, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨by simp only [pickedAt], by simp only [pickedAt, take, List.length_take, List.length_ofFn]; rfl, by simp only [pickedAt], ?_⟩
  generalize hl : List.filter _ _ = l at hj
  have hn : l ≠ [] := fun e => by rw [e] at hj; cases hj
  obtain ⟨k, hk, e, -⟩ := least_first _ l (hl ▸ (List.pairwise_lt_finRange 8).filter _) hn
  obtain rfl : k = j := Option.some.inj (e.symm.trans hj)
  rw [← hl, List.mem_filter] at hk
  exact filters_iff.1 hk.2
/-- The challenge of a pick has coefficients of size at most 1, and their sizes sum to at most 49. -/
theorem steerAt_short {F : Bytes → Out} {r : Row} {A : Mat} {t w : Vec 6 Fq} {mu : Bytes} {p : Picked}
    (h : steerAt F r A t mu w = some p) :
    (∀ k, |p.c k| ≤ 1) ∧ ∑ k, |p.c k| ≤ 49 :=
  (steerAt_some h).2.2.1 ▸ ⟨Regularity.abs_sampleInBall_le _, Regularity.sum_abs_sampleInBall _⟩

namespace Steer
theorem holds_iff {n : ℕ} {v : List Poly} {x : Vec n Fq} : Holds n v x ↔ v.length = n ∧ AllRed v n ∧ fqs n v = x :=
  ⟨fun h => ⟨h.1, h.under, funext fun p => (congrArg _ (h.2 p)).trans (ZMod.natCast_zmod_val _)⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, fun p => h3 ▸ (ZMod.val_natCast_of_lt (h2.2 _ p.divNat.isLt _ p.modNat.isLt)).symm⟩⟩
theorem best_offset_spec (t : all_live.steer.Table) {A : Mat} {key W : Vec 6 Fq}
    (ht : IsTable t A key) (hidden : U64) (hh : hidden.val < 2 ^ 15) (w : Slice (Array U16 256#usize)) (hw : Phased w.val (phase W)) :
    all_live.steer.best_offset t hidden w ⦃ r => r.val = ((phases A W).best hidden.val).val ⦄ := by
  have hs : hidden.val * hidden.val ≤ 32768 * 32768 := Nat.mul_le_mul hh.le hh.le
  have tau : (IScalar.hcast .U64 params.TAU).val = 49 := by unfold params.TAU; rfl
  unfold all_live.steer.best_offset
  simp only [Std.lift, bind_tc_ok]
  generalize IScalar.hcast .U64 params.TAU = τ at tau ⊢
  have l2 := ht.second.1
  have l3 := ht.rows.1
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hb' : b.val = 2 ^ 26 := by rw [hb]; simp [U64.size, U64.numBits]
  clear hb
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  have e1 : e.val = hidden.val ^ 2 + 49 * 2 ^ 26 / 12 := by rw [he, hd, hc, hb', ha, sq, tau]
  refine spec_bind (root_spec e (by rw [e1, sq]; omega)) fun s hs' => ?_
  have e2 : s.val < 36800 := by rw [hs', Nat.sqrt_lt, e1, sq]; omega
  step as ⟨f, hf⟩
  step as ⟨g, hg⟩
  step as ⟨i, hi⟩
  refine spec_bind steer_q fun u hu => ?_
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  refine spec_bind steer_q fun v hv => ?_
  step as ⟨m, hm⟩
  rw [hu] at hj; rw [hv] at hm
  have hr : (UScalar.cast .U8 m).val = m.val := by scalar_tac
  generalize UScalar.cast .U8 m = reach at hr ⊢
  have r1 : reach.val ≤ 127 := by omega
  refine spec_bind (bases_spec t l2 w hw.1) fun base ⟨b1, b2⟩ => ?_
  refine spec_bind (floors_spec _ _ (by simpa using b1) (by simpa using l3) reach r1) fun floor ⟨f1, f2⟩ => ?_
  refine spec_bind (lowest_spec _ (by simp [f1])) fun low hlow => ?_
  simp only [deref_val, f1] at hlow f2
  refine spec_bind (score_spec _ _ (by simpa using b1) (by simpa using l3) low hlow reach r1 _) fun s0 ⟨s1, s2⟩ => ?_
  simp only [deref_val] at s1 s2
  have top : scoreAt base.val t.coarse.val reach.val low.val ≤ 6 * 2 ^ 24 := rows_le _ _ _ _ 6 (by omega)
  have s3 := s2 (by show _ < 4294967295; omega)
  refine spec_bind (U32.add_spec (by clear * - s1 top; scalar_tac)) fun best eb => ?_
  refine spec_mono (scan_spec t.coarse base b1 l3 reach r1 floor f1 f2 best hlow (by rw [eb, s3]; exact Nat.lt_succ_self _)) fun r h => ?_
  have same (κ : ℕ) (hκ : κ < 4096) : scoreAt base.val t.coarse.val reach.val κ = offsetScore A W reach.val κ := by
    unfold scoreAt wholeScore rowScore offsetScore
    rw [sum_rows fun l i => inside reach.val (byteAt base.val t.coarse.val (6 * (κ / 512)) (startAt (κ % 512)) l i) ^ 2]
    refine sum_congr rfl fun p _ => ?_
    have := p.modNat.isLt
    have := p.divNat.isLt
    have := startAt_le (show κ % 512 < 512 by omega)
    rw [byteAt, b2 _ (by omega) _ p.modNat.isLt, ht.coarse _ p.divNat.isLt _ (by omega),
      show (6 * (κ / 512) + p.divNat.val) % 6 = p.divNat.val by omega, show (6 * (κ / 512) + p.divNat.val) / 6 = κ / 512 by omega,
      hw.2 p, ht.first.turn (by omega), ht.second.turn (by omega)]
  refine (best_of ?_).symm
  rw [show (Nat.sqrt (hidden.val ^ 2 + 49 * 2 ^ 26 / 12) * 24 / 10 * 4096 + q / 2) / q = reach.val by
    rw [hr, hm, hk, hj, hi, hg, hf, hs', e1]]
  exact ⟨h.1, fun j hj => by rw [← same _ h.1, ← same _ hj]; exact h.2.1 j hj,
    fun j hj => by rw [← same _ h.1, ← same _ (hj.trans h.1)]; exact h.2.2 j hj⟩
/-- The loop keeps the first admissible candidate of least score among those seen. -/
theorem steer_loop_spec [all_live.Ext] (t : all_live.steer.Table) (mu : Array U8 64#usize) (kappa : U32) (w1 : alloc.vec.Vec Poly)
    (off : alloc.vec.Vec (Array I16 256#usize)) (near : Array Usize 3#usize) (reach : I32) (adm : Fin 8 → Bool) (f : Fin 8 → ℤ)
    (Good : Fin 8 → all_live.steer.Pick → Prop)
    (h : ∀ (mask : Usize) (m : Fin 8), mask.val = m.val → all_live.steer.flipped w1.deref off.deref near mask ⦃ w o =>
      all_live.steer.candidate mu kappa w ⦃ x => Good m x ∧ all_live.steer.admissible x.c ⦃ b => b = adm m ⦄ ∧
        mldsa.ring.centred x.c ⦃ u => all_live.steer.hint_score t.low.deref u o.deref reach ⦃ s => s.val = f m ⦄ ⦄ ⦄ ⦄) :
    all_live.steer.steer_loop ⟨0#usize, 8#usize⟩ t mu kappa w1 off near reach 0#i64 none ⦃ r =>
      Option.Rel (fun x j => Good j x) r (least ((List.finRange 8).filter adm) f) ⦄ := by
  unfold all_live.steer.steer_loop
  refine range_loop _ 8 (fun n (x : I64 × Option all_live.steer.Pick) =>
    (least (((List.finRange 8).take n).filter adm) f).elim (x.2 = none) fun j =>
      x.1.val = f j ∧ ∃ y, x.2 = some y ∧ Good j y) _ _ _ rfl (Nat.zero_le _) rfl ?_ ?_
  · rintro i it it' ⟨best, pick⟩ hi e hI
    unfold all_live.steer.steer_loop.body
    dsimp only at hI ⊢; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (h i ⟨_, hi⟩ rfl) ?_
    rintro ⟨w', o'⟩ h1
    refine spec_bind h1 fun next ⟨h2, h3, h4⟩ => spec_bind h4 fun u hu => spec_bind hu fun s hs => ?_
    rw [least_take adm f ⟨_, hi⟩]
    dsimp only
    generalize least (((List.finRange 8).take i.val).filter adm) f = L at hI
    cases L with
    | none =>
      obtain rfl : pick = none := hI
      rw [if_pos (by rfl)]
      refine spec_bind h3 fun b hb => ?_
      subst hb
      split
      · exact (spec_ok _).2 ⟨_, rfl, hs, _, rfl, h2⟩
      · exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    | some j =>
      obtain ⟨e1, y, rfl, g⟩ := hI
      rw [if_neg (by exact Bool.false_ne_true)]
      simp only [Option.elim_some]
      split
      · rename_i c
        have c : f ⟨_, hi⟩ < f j := by rw [← hs, ← e1]; exact c
        refine spec_bind h3 fun b hb => ?_
        subst hb
        rw [if_pos c]
        split
        · exact (spec_ok _).2 ⟨_, rfl, hs, _, rfl, h2⟩
        · exact (spec_ok _).2 ⟨_, rfl, e1, _, rfl, g⟩
      · rename_i c
        have c : ¬ f ⟨_, hi⟩ < f j := by rw [← hs, ← e1]; exact c
        rw [if_neg c, ite_self]
        exact (spec_ok _).2 ⟨_, rfl, e1, _, rfl, g⟩
  · rintro it ⟨best, pick⟩ e hI
    unfold all_live.steer.steer_loop.body
    dsimp only at hI ⊢; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at hI
    generalize least ((List.finRange 8).filter adm) f = L at hI
    cases L with
    | none => exact (show pick = none from hI) ▸ .none
    | some j => obtain ⟨-, y, rfl, g⟩ := hI; exact .some g
end Steer

/-- The tables for the matrix that a holds, and for the low part of key. -/
@[step] theorem steer_table_spec (a : mldsa.ring.Matrix) (t0 : Slice SignedPoly) {A : Mat} {key : Vec 6 Fq} (ha : IsMat a A)
    (hl : t0.val.length = 6) (ht : Refine.Gauss.flat 6 t0.val = low key) : steer.table a t0 ⦃ t => IsTable t A key ⦄ :=
  have ⟨_, hB, e⟩ := ha; e ▸ table_spec a t0 hB hl (congrFun ht)
@[step] theorem steer_admissible_spec (c : Poly) (hc : Red c) (h : ∀ k, |chal c k| ≤ 1) :
    steer.admissible c ⦃ b => b = true ↔ Filter (chal c) ⦄ := admissible_spec c hc h
@[step] theorem steer_offset_spec (kappa : U32) {κ : Fin 4096} (h : kappa.val = κ.val) :
    steer.offset kappa ⦃ r => r.val.length = 5 ∧ AllRed r.val 5 ∧ fqs 5 r.val = shiftOf κ ⦄ :=
  spec_mono (offset_spec kappa h) fun _ => holds_iff.1
@[step] theorem steer_spec [all_live.Ext] {φ : Fns} {O : Oracles} (hX : Computes φ O) (t : steer.Table) (hidden : U64) (mu : Array U8 64#usize)
    (w : Slice Poly) {r : Row} {A : Mat} {key : Vec 6 Fq} (ht : IsTable t A key) (hr : hidden.val = r.hid) (hh : r.hid < 2 ^ 15) (hl : w.val.length = 6)
    (hw : AllRed w.val 6) :
    steer.steer t hidden mu w ⦃ o => Option.Rel IsPick o (steerAt O.fips r A key (bytes mu.val) (fqs 6 w.val)) ⦄ := by
  have hW : Holds 6 w.val (fqs 6 w.val) := holds_iff.2 ⟨hl, hw, rfl⟩
  generalize fqs 6 w.val = W at hW
  rw [← hr] at hh
  unfold steer.steer
  refine spec_bind (Pₘ := fun x : U64 => x.val = 2 ^ 15) (by clear * -; step as ⟨x, e⟩; rw [e]; simp [U64.size, U64.numBits]) fun wide ewide => ?_
  rw [if_neg (by clear * - hh ewide; scalar_tac)]
  refine spec_bind (vec_phases_spec w hW) fun ph hph => ?_
  have hph' : Phased ph.deref.val (phase W) := by rwa [deref_val]
  refine spec_bind (best_offset_spec t ht hidden hh _ hph') fun kappa hk => ?_
  have hκ := ((phases A W).best hidden.val).isLt
  refine spec_bind (UScalar.cast_inBounds_spec .Usize kappa (by clear * -; scalar_tac)) fun k ek => ?_
  refine spec_bind (cells_spec t ht _ hph' k _ (ek.trans hk)) ?_
  rintro ⟨w1, off⟩ ⟨⟨l1, l2⟩, h1, h2⟩
  replace h1 (p) : w6 w1.val p = (cellV (phases A W) ((phases A W).best hidden.val) p / 4096 : ℕ) := congrArg _ (h1 p)
  refine spec_bind (nearest_spec off.deref (by rwa [deref_val])) fun near hn => ?_
  refine spec_bind (U64.mul_spec (by clear * - hh; scalar_tac)) fun i1 e1 => ?_
  refine spec_bind (U64.div_spec _ (by decide)) fun i2 e2 => ?_
  refine spec_bind (Pₘ := fun x : U64 => x.val = 2 ^ 19) (by clear * -; step as ⟨x, e⟩; rw [e]; simp [U64.size, U64.numBits]) fun i3 e3 => ?_
  replace e1 : i1.val = hidden.val * 24 := e1
  replace e2 : i2.val = i1.val / 10 := e2
  refine spec_bind (U64.mul_spec (by clear * - hh e1 e2 e3; scalar_tac)) fun i4 e4 => spec_bind steer_q fun u hQ => ?_
  refine spec_bind (U64.div_spec _ (by rw [hQ]; decide)) fun i5 e5 => ?_
  rw [e4, e3, e2, e1, hQ] at e5
  refine spec_bind (UScalar.hcast_inBounds_spec .I32 i5 (by clear * - hh e5; scalar_tac)) fun reach hr' => ?_
  have top : reach.val < 2 ^ 14 := by omega
  rw [e5] at hr'
  have hC := cells_eq A hidden.val W _ _ h1 h2
  have hv (p) : cellV (phases A W) ((phases A W).best hidden.val) p < 65536 := ZMod.val_lt _
  rw [deref_val] at hn
  rw [steerAt, choose_score, ← hr]
  generalize cells A hidden.val W = C at hC ⊢
  refine spec_mono (steer_loop_spec t mu kappa w1 off near reach (fun m => filters (pickedAt O.fips C (bytes mu.val) m).c)
    (fun m => hintScore hidden.val key (C.o m) (pickedAt O.fips C (bytes mu.val) m).c)
    (fun m x => IsPick x (pickedAt O.fips C (bytes mu.val) m)) fun mask m hm => ?_) ?_
  · refine spec_mono (flipped_spec w1.deref off.deref near mask (by rwa [deref_val]) (by rwa [deref_val]) _ m hn hm
      (fun p => by have := hv p; rw [deref_val, h1]; omega) fun p => by rw [deref_val, h2]; omega) ?_
    rintro ⟨w', o'⟩ ⟨⟨g0, g0'⟩, g1, g2⟩
    simp only [deref_val] at g1 g2
    have ew : Holds 6 w'.val (C.w1 m) := ⟨g0, fun i => by
      have r16 : 0 ≤ w6 w'.val i ∧ w6 w'.val i < 16 := by rw [g1]; omega
      have : ((w6 w'.val i : ℤ) : ZMod 16) = C.w1 m i := by
        rw [g1, hC]
        refine (ZMod.intCast_mod _ 16).trans ?_
        push_cast; exact add_eq_left.2 rfl
      have e := ZMod.val_intCast (n := 16) (w6 w'.val i)
      rw [this, Int.emod_eq_of_lt r16.1 (by exact r16.2)] at e
      exact Int.ofNat.inj e.symm⟩
    have eo : off6 o'.val = C.o m := by rw [hC]; exact funext g2
    refine spec_mono (candidate_spec hX mu kappa w' ew) ?_
    rintro x ⟨x1, x2, x3, x4, x5⟩
    have one (k) : |chal x.c k| ≤ 1 := x5 ▸ Regularity.abs_sampleInBall_le _ k
    replace x3 : bytes x.hash.val = (pickedAt O.fips C (bytes mu.val) m).ct := by rw [x3]; simp only [pickedAt]
    replace x5 : chal x.c = (pickedAt O.fips C (bytes mu.val) m).c := by rw [x5]; simp only [pickedAt]
    refine ⟨⟨by rw [x1, hC]; exact hk, x2 ▸ ⟨g0, ew.under, ew.vi⟩, x3, x4, x5⟩,
      spec_mono (admissible_spec x.c x4 one) fun b hb => by rw [← x5, Bool.eq_iff_iff, hb, filters_iff],
      spec_mono (centred_chal x.c x4) fun a ha => ?_⟩
    have := hint_score_spec t.low.deref (key := key) (by rw [deref_val]; exact ht.rows.2) (by rw [deref_val]; exact ht.low) a ha one
      o'.deref (by rwa [deref_val]) reach (hidden := hidden.val) hr' top
    rwa [deref_val, eo, x5] at this
  · intro o h
    generalize least ((List.finRange 8).filter _) _ = L at h ⊢
    cases h with
    | none => exact .none
    | some g => exact .some g
/-- The claim steers of Reads. -/
theorem steers_spec [all_live.Ext] {φ : Fns} {O : Oracles} (hX : Computes φ O) (a : mldsa.ring.Matrix) (A : Mat) (t0 : Slice SignedPoly)
    (t : Vec 6 Fq) (ha : IsMat a A) (hl : t0.length = 6) (ht : Refine.Gauss.flat 6 t0.val = low t) :
    steer.table a t0 ⦃ T => ∀ (r : Row) (hidden : U64) mu (w : Slice Poly), hidden.val = r.hid → w.length = 6 →
      AllRed w.val 6 → steer.steer T hidden mu w ⦃ o => (r ∈ rows → r.hid < 2 ^ 15) ∧ Option.Rel IsPick o
        (if r.hid < 2 ^ 15 then steerAt O.fips r A t (bytes mu.val) (fqs 6 w.val) else none) ⦄ ⦄ := by
  refine spec_mono (steer_table_spec a t0 ha hl ht) fun T hT r hidden mu w e lw hw => ?_
  have low (hr : r ∈ rows) : r.hid < 2 ^ 15 := (tame hr).hid.trans (by decide)
  split_ifs with c
  · exact spec_mono (steer_spec hX T hidden mu w hT e c lw hw) fun _ k => ⟨low, k⟩
  unfold steer.steer
  refine spec_bind (Pₘ := fun x : U64 => x.val = 2 ^ 15) (by clear * -; step as ⟨x, e⟩; rw [e]; simp [U64.size, U64.numBits]) fun wide ewide => ?_
  rw [if_pos (by clear * - c e ewide; scalar_tac)]
  exact (spec_ok _).2 ⟨low, .none⟩
end AllLive.Tie
