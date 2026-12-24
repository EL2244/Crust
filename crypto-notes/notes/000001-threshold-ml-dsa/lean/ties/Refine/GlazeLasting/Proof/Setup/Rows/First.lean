import Refine.GlazeLasting.Proof.Setup.Rows.Own
import Refine.GlazeLasting.Proof.Lanes.Words
/-! # Toss A and the claims -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Rows
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Glaze (Runs Words64 cshake stream draws firstKept label)
open Glaze.Argument (labelled_after after_string after_finish)
open Mldsa (Gives)
open Refine.MoulinUnaided (secret_push secret_extend)
open Trees (slot_lt sec_deref sec_mut sec_new sl_at vec_at)
attribute [local irreducible] Glaze.Runs

theorem half_eq : ∃ h, setup.rows.HALF = ok h ∧ h.val = 2 ^ 23 := by
  refine spec_imp_exists (show setup.rows.HALF ⦃ h => h.val = 2 ^ 23 ⦄ from ?_)
  unfold setup.rows.HALF
  have : params.TIE_BITS.val = 24 := by simp [params.TIE_BITS]
  step as ⟨i, hi⟩
  step as ⟨r, hr, _⟩
  rw [hr, show i.val = 23 by omega]; simp [U64.size, U64.numBits]
theorem tossed_spec (t : Slice U8) (l : String) (h : bytes t.val = label l) (h0 : label l ≠ []) (hl : t.length < 2 ^ 30) (dg total : Std.Array U8 64#usize) :
    setup.rows.tossed t dg total ⦃ s => Gives s (stream cshake l [bytes dg.val, bytes total.val]) 0 ⦄ := by
  unfold setup.rows.tossed
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (labelled_after t l h h0 hl) fun x hx => spec_bind (after_string x _ hx (by simp)) fun y hy => spec_bind (after_string y _ hy (by simp)) fun z hz =>
    spec_mono (after_finish z hz) fun s hs => ?_
  simpa [stream, Glaze.strings] using hs
variable [Arith.Laws]
theorem residues_runs {s f i} (h : Gives s f i) (n : Usize) :
    Runs (setup.rows.residues s n) (draws (drawQ f) n.val i) fun r y => AreZ r.1.val y.1 ∧ y.1.length = n.val ∧ Gives r.2 f y.2 := by
  unfold setup.rows.residues
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO n rfl) fun z ⟨_, z2⟩ => ?_)
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have := Arith.Laws.fill s z.slice h
  rw [show z.slice.length = n.val from z2] at this
  rw [← Option.map_id_apply (x := draws _ _ _)]
  exact Runs.map this fun ⟨s', v⟩ y hy q => (spec_ok _).2 ⟨q.1, Glaze.draws_length hy, q.2⟩

omit [Arith.Laws] in
theorem omega_loop {s f i} (h : Gives s f i) (n : Usize) (m : U32) (hm : m.val = 2 ^ 24 + 1) (v : alloc.vec.Vec U32) (hv : v.val = []) (b) :
    Runs (setup.rows.First.new_loop1 s n m v b) (draws (firstKept 4 (fun b => if number b < 255 * (2 ^ 24 + 1) then some (number b % (2 ^ 24 + 1)) else none) f) n.val i)
      fun r y => nats r.val = y.1 ∧ ∀ w ∈ y.1, w ≤ 2 ^ 24 := by
  unfold setup.rows.First.new_loop1
  generalize hk : (fun b : Common.Bytes => if number b < 255 * (2 ^ 24 + 1) then some (number b % (2 ^ 24 + 1)) else none) = keep
  refine Lanes.while_draws _ (fun j => some (Mldsa.read f j 4, j + 4)) keep _ (fun j => ?_) (fun j x e => by cases e; simp) (fun j x e => Lanes.firstKept_lt (by norm_num) e)
    (fun xs j (x : mldsa.keccak.Stream × alloc.vec.Vec U32 × Std.Array U8 4#usize) => Gives x.1 f j ∧ nats x.2.1.val = xs ∧ ∀ w ∈ xs, w ≤ 2 ^ 24) _ _ ?_ ?_ _ _
    ⟨h, by rw [hv]; rfl, by simp⟩
  · rw [Option.bind_some]
    cases c : keep (Mldsa.read f j 4)
    exacts [Lanes.firstKept_skip c, Glaze.firstKept_first c]
  · rintro ⟨s, v, b⟩ xs j ⟨h1, h2, h3⟩ lt
    have lv : v.val.length = xs.length := by rw [← h2, nats_length]
    have := n.hBounds
    refine Runs.some ?_
    simp only [setup.rows.First.new_loop1.body, Std.lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
    rw [if_pos (by scalar_tac)]
    refine spec_bind (Mldsa.squeeze_spec s _ h1) fun ⟨s', y⟩ ⟨y1, y2, y3⟩ => ?_
    have l4 : b.to_slice.val.length = 4 := by simp
    rw [l4] at y1 y2 y3
    have val : (core.num.U32.from_le_bytes (b.from_slice y)).val = number (Mldsa.read f j 4) := by
      rw [u32_from_le, Array.from_slice, dif_pos (show y.val.length = (4#usize).val from y1), Array.from_val, y2]
    simp only [uncurry_apply_pair]
    step as ⟨t, ht⟩
    subst hk
    split
    · next c =>
      have c : number (Mldsa.read f j 4) < 255 * (2 ^ 24 + 1) := by rw [← val, ← hm, ← ht]; exact c
      step as ⟨r, hr⟩
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, y3, by simp only [hv', if_pos c, Option.toList_some, nats_append, h2]; simp [nats, hr, val, hm], fun w hw => ?_⟩
      simp only [if_pos c, Option.toList_some, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      exacts [h3 w hw, by omega]
    · next c =>
      have c : ¬ number (Mldsa.read f j 4) < 255 * (2 ^ 24 + 1) := by rw [← val, ← hm, ← ht]; exact c
      exact (spec_ok _).2 ⟨_, rfl, y3, by simpa only [if_neg c, Option.toList_none, List.append_nil] using ⟨h2, h3⟩⟩
  · rintro ⟨s, v, b⟩ xs j ⟨h1, h2, h3⟩ e
    have lv : v.val.length = xs.length := by rw [← h2, nats_length]
    simp only [setup.rows.First.new_loop1.body]
    rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩

variable [X : glaze_lasting.Ext] {s : setup.shape.Shape} {a : Ask}
theorem first_law (dg total) (hs : ShapeIs s a) : Runs (setup.rows.First.new s dg total) (First.new (bytes dg.val) (bytes total.val)) FirstIs := by
  unfold setup.rows.First.new First.new
  obtain ⟨half, eh, hh⟩ := half_eq
  have := big32; have := columns_val; have := lanes12
  simp only [Std.lift, bind_tc_ok, hs.1, sec_new, eh]
  refine Runs.step (spec_mono (tossed_spec _ "glaze-lasting/toss-a" (by decide) (by decide) (by decide) dg total) fun st h0 => ?_)
  refine Runs.step (spec_mono rows_spec fun i hi => Runs.step ?_)
  step as ⟨rows, hr⟩
  refine Runs.step ?_
  step as ⟨n, hn⟩
  rw [show 684 = n.val by omega]
  refine Runs.bind (residues_runs h0 n) fun ⟨beta, s2⟩ ⟨B, j⟩ _ ⟨b1, b2, b3⟩ => Runs.step ?_
  dsimp only at b1 b2 b3
  have lb := b1.length
  step as ⟨i2, _⟩
  refine Runs.step ?_
  step as ⟨beta1, e1⟩
  have all : AreZ beta1.val (B ++ [1]) := e1 ▸ b1.push isZ_one
  have l1 : beta1.val.length = 685 := by rw [e1, List.length_append, List.length_singleton]; omega
  refine Runs.step (spec_mono (P₀ := fun (v : alloc.vec.Vec zq.Zq) => Columns v.val 685 31 ((B ++ [1]).map fun b _ => b)) ?_ fun data hd => ?_)
  · unfold setup.rows.First.new_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec zq.Zq) => Columns v.val 685 k ((B ++ [1]).map fun b _ => b)) _ _ _ _ (by simp) (Columns.nil ..) ?_ ?_
    · intro c it it' v hc e hv
      have := hv.1
      simp only [setup.rows.First.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (secret_extend _ (fun _ => rfl) v _ (by rw [deref_val]; omega)) fun v' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h', deref_val]
      refine hv.push (by omega) l1 fun r hr => (all.get! (by omega)).congr ?_
      rw [getElem!_pos (List.map _ _) r (by rw [List.length_map, ← all.length]; omega), List.getElem_map, getElem!_pos]
    · intro it it' v e hv
      simp only [setup.rows.First.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [columns_val] at hv⟩
  refine Runs.step (spec_mono keyed_spec fun k hk => Runs.step ?_)
  step as ⟨cnt, hc⟩
  have c32 : (UScalar.cast .U32 half).val = 2 ^ 23 := by rw [UScalar.cast_val_eq, hh]; rfl
  refine Runs.step ?_
  step as ⟨i6, h6⟩
  refine Runs.step ?_
  step as ⟨m, hm⟩
  rw [show 12 * 8192 = cnt.val by rw [hc, hk, lanes12]]
  refine Runs.bind (omega_loop b3 cnt m (by omega) _ (with_capacity_val _) _) fun o ⟨W, _⟩ hW ⟨o1, o2⟩ => Runs.ok ?_
  have lB : (B ++ [1]).length = 685 := all.length ▸ l1
  exact ⟨Columns.table ((show rows.val = 685 by omega) ▸ hd) (by rw [List.length_map, lB]; omega), lB, o1, (Glaze.draws_length hW).trans (by rw [hc, hk, lanes12]), o2⟩
end Refine.GlazeLasting.Setup.Rows
