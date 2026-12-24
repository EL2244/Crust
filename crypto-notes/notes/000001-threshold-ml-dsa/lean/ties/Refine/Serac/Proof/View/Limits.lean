import Refine.Serac.Statement.View
import Refine.Serac.Proof.Profile
import Refine.Serac.Proof.Engine
import Refine.Serac.Proof.Seal
import Refine.NunatakCores.Proof.View
/-! # The constants of the tests, and the lengths of messages -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open Refine.NunatakCores (block atCore runs slotOf pairs byPlace spread inSlot Within Cores ranges place plane)
open Refine.NunatakCores.Proof (block_spec' runs_spec' places_spec' scatter_bits_spec ones mem_inSlot inSlot_nodup inSlot_length range_at
  wordAt allUnder_iff wordAt_set wordAt_zero vi_eq byPlace_congr words_ext place_vi nats_get cast32 castQ)
variable {p : Profile} {L : view.Limits} {S : ℕ}

@[step] theorem holds_spec (L : view.Limits) (rule : U64) : view.Limits.holds L rule ⦃ r => r = true ⦄ := by simp [view.Limits.holds]
theorem flag_val (b : Bool) : (UScalar.cast_fromBool .Usize b).val = if b then 1 else 0 := by
  rw [UScalar.cast_fromBool_val_eq]; cases b <;> rfl

/-- The mask of the places of slot s in a core, stage by stage. -/
theorem mask_of_spec (W : Words64) {c : nunatak_cores.profile.Profile} (h : Cores c) {s : ℕ} (hs : s < c.slots.val)
    (runs' : alloc.vec.Vec (Usize × Usize)) (hr : pairs runs' = runs c (block c) s) (n : Usize) (hn : n.val = block c) :
    view.mask_of runs' c.stages n ⦃ r => ∀ l < 1536, bit r.val l = decide (slotOf c (block c) (l % block c) = s) ⦄ := by
  obtain ⟨b1, -, b3, b4, b5, b6⟩ := h.block_eq
  have sp : spread (pairs runs') = inSlot c (block c) s := by rw [hr, h.spread_runs (.inr rfl) hs]
  have wi : Within (pairs runs') (block c) := hr ▸ h.within (.inr rfl) hs
  unfold view.mask_of view.mask_of_loop
  refine index_loop _ (fun k (r : Array U64 24#usize) =>
    ∀ l < 1536, bit r.val l = decide (l < k * block c ∧ slotOf c (block c) (l % block c) = s)) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro l hl
    have one (n i : ℕ) (h : i < n) : (List.replicate n 0#u64)[i]! = 0#u64 := by simp [h]
    rw [bit_eq, Array.repeat_val, one (24#usize : Usize).val _ (by simp; omega)]; simp
  · rintro k it it' r hk e h2
    simp only [view.mask_of_loop.body, e, bind_tc_ok, lift, Array.to_slice_mut]
    have hkb : k.val * block c + block c ≤ 1536 := by rw [← Nat.succ_mul]; exact b1 ▸ Nat.mul_le_mul_right _ hk
    have : k.val * n.val ≤ 1536 := by rw [hn]; omega
    step as ⟨j, hj⟩
    rw [hn] at hj
    have hlen := inSlot_length c (block c) s
    have md (l : ℕ) (c1 : j.val ≤ l) (c2 : l - j.val < block c) : l % block c = l - j.val := by
      conv_lhs => rw [show l = (l - j.val) + k.val * block c by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c2]
    refine spec_bind (scatter_bits_spec W 24 24 r.to_slice j _ 0#usize 1#usize runs' (by simp) (by simp) (by simp) (by simp) (by simp)
      (by rw [sp]; show 0 + _ ≤ _; omega) (fun x hx => by have := wi x hx; omega) (sp ▸ inSlot_nodup ..) ?_) fun y hy => ?_
    · intro c hc l hl
      rw [sp, mem_inSlot] at hl
      have : c = 0 := by simpa using hc
      subst this
      simp only [plane, Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
      rw [Array.val_to_slice]
      exact (h2 (j.val + l) (by omega)).trans (decide_eq_false fun u => by omega)
    · refine ⟨_, rfl, fun l hl => ?_⟩
      have := hy.2 0 (by simp) l (by omega)
      simp only [plane, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, sp, mem_inSlot] at this
      rw [Array.from_slice_val _ _ (by simpa using hy.1), this, Nat.succ_mul]
      split
      · rename_i d
        obtain ⟨c1, c2, c3⟩ := d
        have hi : (inSlot c (block c) s).idxOf (l - j.val) < 1536 :=
          (List.idxOf_lt_length_of_mem (mem_inSlot.2 ⟨c2, c3⟩)).trans_le (by omega)
        exact (ones _ (by simpa using hi)).trans (decide_eq_true ⟨by omega, md l c1 c2 ▸ c3⟩).symm
      · rename_i d
        rw [Array.val_to_slice, h2 l hl]
        refine decide_eq_decide.2 ⟨fun ⟨u, v⟩ => ⟨by omega, v⟩, fun ⟨u, v⟩ => ⟨?_, v⟩⟩
        by_contra g
        exact d ⟨by omega, by omega, md l (by omega) (by omega) ▸ v⟩
  · rintro it it' r e h2
    simp only [view.mask_of_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, fun l hl => (h2 l hl).trans (by simp [b1, hl])⟩

@[step] theorem limits_spec (W : Words64) (h : Row p) : view.Limits.new p ⦃ L => IsLimits L p ∧ L.kid = none ⦄ := by
  have hc := h.cores
  have hs := hc.slots_le
  have hf := hc.f_le
  obtain ⟨-, -, b3, b4, -⟩ := hc.block_eq
  have := @usize_big
  unfold view.Limits.new view.Limits.new_loop0
  refine spec_bind (places_spec' W hc) fun ⟨a, b⟩ hab => spec_bind (block_spec' hc) fun n hn => ?_
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (I64 × I64)) =>
    x.val.map (fun x => (x.1.val, x.2.val)) = (List.range k).map fun l => (atCore p.cores l).block)
    (fun x => x.val.map (fun x => (x.1.val, x.2.val)) = (List.range n.val).map fun l => (atCore p.cores l).block) _ _ _ (by simp) (by simp) ?_ ?_)
    fun window hw => ?_
  · intro l it it' x hl e hx
    have : x.val.length = l.val := by simpa using congrArg List.length hx
    simp only [view.Limits.new_loop0.body, e, bind_tc_ok]
    refine spec_bind (range_at hab.2 l (by omega)) fun r hr => ?_
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, List.map_append, hx, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, ← hr]; rfl⟩
  · intro it it' x e hx
    simp only [view.Limits.new_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx⟩
  unfold view.Limits.new_loop1
  let I (k : ℕ) (x : alloc.vec.Vec (alloc.vec.Vec (Usize × Usize) × Array U64 24#usize)) : Prop := x.val.length = k ∧
    ∀ s (h : s < x.val.length), pairs x.val[s].1 = runs p.cores (block p.cores) s ∧
      ∀ l < 1536, bit x.val[s].2.val l = decide (slotOf p.cores (block p.cores) (l % block p.cores) = s)
  refine spec_bind (index_loop _ I (I p.cores.slots.val) _ _ _ (by simp) (by simp [I]) ?_ ?_) fun slots hslots => ?_
  · rintro s it it' x hi e ⟨h1, h2⟩
    simp only [view.Limits.new_loop1.body, e, bind_tc_ok]
    refine spec_bind (block_spec' hc) fun n hn => spec_bind (runs_spec' W n s hc (.inr hn) hi) fun r hr =>
      spec_bind (block_spec' hc) fun n' hn' => spec_bind (mask_of_spec W hc hi r (hn ▸ hr) n' hn') fun m hm' => ?_
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, h1], fun j hj => ?_⟩
    simp only [hy, List.length_append, List.length_singleton] at hj
    simp only [hy]
    by_cases c : j < x.val.length
    · rw [List.getElem_append_left c]; exact h2 j c
    · have : j = s.val := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_singleton]
      exact this ▸ ⟨hn ▸ hr, hm'⟩
  · rintro it it' x e hx
    simp only [view.Limits.new_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx⟩
  simp only [spec_ok]
  exact ⟨⟨rfl, hn ▸ hw, hslots.1, hslots.2, rfl⟩, trivial⟩
theorem of_spec (L : view.Limits) (g : key.Group) : sealed.Limits.of L g ⦃ L' => L' = { L with kid := L'.kid } ∧ NamesKey L' g ⦄ := by
  unfold sealed.Limits.of NamesKey sealedKid core.bool.Bool.then_some
  cases g.profile.sealed <;> simp
theorem _root_.Refine.Serac.IsLimits.kid (h : IsLimits L p) (k) : IsLimits { L with kid := k } p := ⟨h.1, h.2, h.3, h.4, h.5⟩

theorem top_bytes_spec (W : Words64) (x : Usize × Usize × U32) (h : Row p) (hL : IsLimits L p) (hx : x.2.1.val ≤ 1536) :
    view.Limits.top_bytes L x ⦃ r => r.val = topBytes p (part x) ⦄ := by
  have hs : p.cores.stages.val ≤ 3 := h.stages.2
  have := @usize_big
  obtain ⟨a, n, o⟩ := x
  unfold view.Limits.top_bytes
  rw [hL.profile]
  step as ⟨i, hi⟩
  have : i.val * n.val ≤ 12 * 1536 := Nat.mul_le_mul (by omega) hx
  step as ⟨j, hj⟩
  refine spec_mono (bytes_spec W _ _ (by omega) (by simp)) fun r hr => ?_
  rw [hr, hj, hi]; simp [topBytes, part]

/-- The bytes of the tops of some blocks, against their places. -/
theorem tops_sum (p : Profile) (l : List Part) : 4 * stages p * (l.map (·.2.1)).sum ≤ 8 * (l.map (topBytes p)).sum ∧
    8 * (l.map (topBytes p)).sum ≤ 4 * stages p * (l.map (·.2.1)).sum + 7 * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, topBytes, Nat.mul_add] at *; omega
theorem tops_le (h : Row p) : 768 ≤ ((blocks p S).map (topBytes p)).sum ∧ ((blocks p S).map (topBytes p)).sum ≤ 783 := by
  have t := tops_sum p (blocks p S)
  have := blocks_length (S := S) h
  have e : stages p * block p.cores = 1536 := h.cores.block_eq.1
  rw [blocks_sum h, Nat.mul_assoc, e] at t
  omega
theorem part_at {parts : List (Usize × Usize × U32)} (h : Row p) (hp : parts.map part = blocks p S) {b : ℕ} (hb : b < parts.length) :
    parts[b].1.val + parts[b].2.1.val ≤ block p.cores ∧ parts[b].2.1.val ≤ 1536 := by
  have := blocks_within (S := S) h (part parts[b]) (hp ▸ List.mem_map_of_mem (List.getElem_mem hb))
  have := h.cores.block_eq
  simp only [part] at *
  omega
theorem sum_take_le (l : List ℕ) (k : ℕ) : (l.take k).sum ≤ l.sum := (List.take_sublist k l).sum_le_sum (by simp)
theorem sum_succ {α : Type} (g : α → ℕ) (l : List α) {k : ℕ} (hk : k < l.length) :
    ((l.take (k + 1)).map g).sum = ((l.take k).map g).sum + g l[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]; simp
theorem take_le {α : Type} (g : α → ℕ) (l : List α) (k : ℕ) : ((l.take k).map g).sum ≤ (l.map g).sum := by
  rw [List.map_take]; exact sum_take_le ..

theorem reply_bytes_spec (W : Words64) (parts : Slice (Usize × Usize × U32)) (step : Usize) (h : Row p) (hL : IsLimits L p)
    (hp : parts.val.map part = blocks p S) : view.Limits.reply_bytes L parts step ⦃ r => r.val = replyBytes p (blocks p S) step.val ⦄ := by
  obtain ⟨-, -, b3, b4, -⟩ := h.cores.block_eq
  have := @usize_big
  unfold view.Limits.reply_bytes
  split
  · rw [replyBytes, if_neg (by scalar_tac), hL.profile]
    refine spec_bind (block_spec' h.cores) fun n hn => spec_bind (bytes_spec W n _ (by omega) (by simp)) fun r hr => ?_
    have fl := flag_val (decide (step = p.cores.stages))
    simp only [lift, bind_tc_ok]
    have : (UScalar.cast_fromBool .Usize (decide (step = p.cores.stages))).val ≤ 1 := by rw [fl]; split <;> omega
    rw [show (23#usize : Usize).val = 23 from rfl] at hr
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    rw [hj, hr, hi, fl, hn]
    simp [UScalar.eq_equiv]
  · rw [replyBytes, if_pos (by scalar_tac), ← hp]
    have top := (tops_le (S := S) h).2
    rw [← hp, List.map_map] at top
    unfold view.Limits.reply_bytes_loop
    refine index_loop _ (fun k (s : Usize) => s.val = ((parts.val.take k).map (topBytes p ∘ part)).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro b it it' s hb e hs
      have hb : b.val < parts.val.length := by simpa using hb
      simp only [view.Limits.reply_bytes_loop.body, e, bind_tc_ok]
      step as ⟨t, ht⟩
      refine spec_bind (top_bytes_spec W t h hL (ht ▸ (part_at h hp hb).2)) fun i hi => ?_
      have e1 := sum_succ (topBytes p ∘ part) parts.val hb
      have e2 := take_le (topBytes p ∘ part) parts.val (b.val + 1)
      rw [Function.comp, ← ht, ← hi] at e1
      step as ⟨u, hu⟩
      exact ⟨_, rfl, by omega⟩
    · intro it it' s e hs
      simp only [view.Limits.reply_bytes_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, by simpa using hs⟩

theorem filter_le {α : Type} (g : α → ℕ) (P : α → Bool) (l : List α) : ((l.filter P).map g).sum ≤ (l.map g).sum :=
  (List.filter_sublist.map g).sum_le_sum (by simp)
theorem opened_le (h : Row p) (j : ℕ) : opened (blocks p S) j ≤ block p.cores := blocks_sum (S := S) h ▸ filter_le ..
theorem replyBytes_le (h : Row p) (step : ℕ) : 7 ≤ replyBytes p (blocks p S) step ∧ replyBytes p (blocks p S) step ≤ 4423 := by
  obtain ⟨-, -, b3, b4, -⟩ := h.cores.block_eq
  have := tops_le (S := S) h
  unfold replyBytes
  split_ifs <;> omega
theorem sentBytes_le (h : Row p) (step j : ℕ) : sentBytes p (blocks p S) step j ≤ 5000 := by
  obtain ⟨-, -, b3, b4, -⟩ := h.cores.block_eq
  have := tops_le (S := S) h
  have := filter_le (topBytes p) (·.2.2.testBit j) (blocks p S)
  have := opened_le (S := S) h j
  have : f p ≤ 8 := h.cores.f_le.2
  have := sealBytes_le h step
  rw [sentBytes_eq, bare]
  by_cases c : SealsAt p step
  · rw [if_pos c.2.2, if_neg (show ¬ p.kind = .First by simp [c.2.1])]
    generalize sealBytes p step = b at *
    split_ifs <;> omega
  · rw [sealBytes, if_neg c, Nat.zero_add]
    clear this
    split_ifs <;> omega

theorem sent_loop (W : Words64) (parts : Slice (Usize × Usize × U32)) (j : Usize) (h : Row p) (hL : IsLimits L p)
    (hp : parts.val.map part = blocks p S) (hj : j.val < 32) :
    view.Limits.sent_bytes_loop ⟨0#usize, parts.len⟩ L.profile L.window L.slots L.without L.kid parts j 0#usize 0#usize ⦃ a b =>
      a.val = (((blocks p S).filter (·.2.2.testBit j.val)).map (topBytes p)).sum ∧ b.val = opened (blocks p S) j.val ⦄ := by
  obtain ⟨-, -, b3, b4, -⟩ := h.cores.block_eq
  have := @usize_big
  have top := (tops_le (S := S) h).2
  have all := blocks_sum (S := S) h
  have hlen : parts.val.length = (blocks p S).length := by simpa using congrArg List.length hp
  let g (u : Part → ℕ) (x : Part) : ℕ := if x.2.2.testBit j.val then u x else 0
  have eg (u : Part → ℕ) (l : List Part) : ((l.filter (·.2.2.testBit j.val)).map u).sum = (l.map (g u)).sum := by
    induction l with
    | nil => rfl
    | cons x l ih => by_cases c : x.2.2.testBit j.val <;> simp [g, c, ih]
  have le (u : Part → ℕ) (k : ℕ) : (((blocks p S).take k).map (g u)).sum ≤ ((blocks p S).map u).sum :=
    (take_le ..).trans (eg u _ ▸ filter_le ..)
  unfold view.Limits.sent_bytes_loop
  refine index_loop _ (fun k (s : Usize × Usize) => s.1.val = (((blocks p S).take k).map (g (topBytes p))).sum ∧
    s.2.val = (((blocks p S).take k).map (g (·.2.1))).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro b it it' ⟨s, t⟩ hb e ⟨hs, ht⟩
    have hb : b.val < parts.val.length := by simpa using hb
    have eb : (blocks p S)[b.val] = part parts.val[b.val] := by simp [← hp]
    have e1 := sum_succ (g (topBytes p)) (blocks p S) (hlen ▸ hb)
    have e2 := sum_succ (g (·.2.1)) (blocks p S) (hlen ▸ hb)
    have l1 := le (topBytes p) (b.val + 1)
    have l2 := le (·.2.1) (b.val + 1)
    dsimp only at hs ht
    simp only [view.Limits.sent_bytes_loop.body, e, bind_tc_ok]
    step as ⟨x, y, o, hx⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have bit : i3.val = (o.val.testBit j.val).toNat := by
      rw [hi3, UScalar.val_and, hi2]
      show o.val >>> j.val &&& 1 = _
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
    rw [eb, ← hx] at e1 e2
    split
    · have c : o.val.testBit j.val := by
        have : i3.val = 1 := by scalar_tac
        revert bit; cases o.val.testBit j.val <;> simp [this]
      rw [show g (topBytes p) (part (x, y, o)) = topBytes p (part (x, y, o)) from if_pos c] at e1
      rw [show g (·.2.1) (part (x, y, o)) = y.val from if_pos c] at e2
      step as ⟨z, hz⟩
      refine spec_bind (top_bytes_spec W z h hL (hz ▸ (part_at h hp hb).2)) fun i hi => ?_
      rw [hz, ← hx] at hi
      step as ⟨u, hu⟩
      step as ⟨x', y', o', hx'⟩
      obtain ⟨-, rfl, -⟩ : x' = x ∧ y' = y ∧ o' = o := by simpa using hx'.trans hx.symm
      step as ⟨v, hv⟩
      exact ⟨_, rfl, by dsimp only; omega, by dsimp only; omega⟩
    · have c : o.val.testBit j.val = false := by
        have : i3.val ≠ 1 := by scalar_tac
        revert bit; cases o.val.testBit j.val <;> simp [this]
      rw [show g (topBytes p) (part (x, y, o)) = 0 from if_neg (by simp [part, c])] at e1
      rw [show g (·.2.1) (part (x, y, o)) = 0 from if_neg (by simp [part, c])] at e2
      exact ⟨_, rfl, hs.trans e1.symm, ht.trans e2.symm⟩
  · rintro it it' ⟨s, t⟩ e ⟨hs, ht⟩
    simp only [view.Limits.sent_bytes_loop.body, e, bind_tc_ok]
    rw [show parts.len.val = (blocks p S).length by simpa using hlen, List.take_length] at hs ht
    exact ⟨_, rfl, hs.trans (eg ..).symm, ht.trans (eg ..).symm⟩

theorem sent_bytes_spec (W : Words64) (parts : Slice (Usize × Usize × U32)) (step j : Usize) (h : Row p) (hL : IsLimits L p)
    (hp : parts.val.map part = blocks p S) (hj : j.val < 32) :
    view.Limits.sent_bytes L parts step j ⦃ r => r.val = sentBytes p (blocks p S) step.val j.val ⦄ := by
  obtain ⟨-, -, b3, b4, -⟩ := h.cores.block_eq
  have := @usize_big
  have := opened_le (S := S) h j.val
  have hf : p.cores.f.val ≤ 8 := h.cores.f_le.2
  have := nonce_val
  unfold view.Limits.sent_bytes
  refine spec_bind (sent_loop W parts j h hL hp hj) ?_
  rintro ⟨top, places⟩ ⟨e1, e2⟩
  simp only [uncurry_apply_pair]
  rw [hL.profile]
  step as ⟨b, hb⟩
  apply spec_bind (Pₘ := fun x : nunatak_cores.profile.Profile × Usize => x.1 = p.cores ∧ x.2.val = if p.kind = .First then 64 * f p else 0)
  · split
    · step as ⟨i, hi⟩
      rw [if_pos (hb.1 ‹_›), hi]
    · exact (spec_ok _).2 ⟨rfl, by rw [if_neg (mt hb.2 ‹_›)]; rfl⟩
  rintro ⟨_, tags⟩ ⟨rfl, ht⟩
  dsimp only at ht e1 e2
  simp only [uncurry_apply_pair]
  have : tags.val ≤ 512 := by rw [ht, f]; split <;> omega
  rw [Sealing.seals_eq, bind_tc_ok, sentBytes, sealBytes]
  simp only [decide_eq_true_eq]
  split
  · rename_i on
    have z := h.fields
    have := (tops_le (S := S) h).2
    have := filter_le (topBytes p) (·.2.2.testBit j.val) (blocks p S)
    refine spec_bind (bytes_spec W places _ (by omega) (by simp)) fun r hr => ?_
    rw [show (23#usize : Usize).val = 23 from rfl] at hr
    have fl := flag_val (decide (step = p.cores.stages))
    simp only [lift, bind_tc_ok]
    have : (UScalar.cast_fromBool .Usize (decide (step = p.cores.stages))).val ≤ 1 := by rw [fl]; split <;> omega
    step as ⟨i3, hi3⟩
    step as ⟨low, hlow⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    split
    · simp only [bind_tc_ok]
      step as ⟨u, hu⟩
      rw [hu, hi5, hi4, e1, if_pos (by scalar_tac)]
    · simp only [bind_tc_ok]
      step as ⟨u, hu⟩
      rw [hu, hi5, hi4, hlow, hr, hi3, fl, e2, if_neg (c := step.val = 0) (by scalar_tac), if_pos on.2.2, on.2.1]
      simp [UScalar.eq_equiv]
  rw [Nat.zero_add]
  split
  · rw [if_pos (by scalar_tac), spec_ok]; exact e1
  · split
    · rw [if_neg (by scalar_tac), if_pos (by simp only [stages]; scalar_tac)]
      refine spec_bind (bytes_spec W places _ (by omega) (by simp)) fun r hr => ?_
      rw [show (23#usize : Usize).val = 23 from rfl] at hr
      have fl := flag_val (decide (step = p.cores.stages))
      step as ⟨i2, hi2⟩
      simp only [lift, bind_tc_ok]
      have : (UScalar.cast_fromBool .Usize (decide (step = p.cores.stages))).val ≤ 1 := by rw [fl]; split <;> omega
      have : i2.val * (UScalar.cast_fromBool .Usize (decide (step = p.cores.stages))).val ≤ 519 * 1 := Nat.mul_le_mul (by omega) this
      step as ⟨i4, hi4⟩
      step as ⟨u, hu⟩
      rw [hu, hr, hi4, fl, hi2, ht, e2]
      simp [UScalar.eq_equiv]
    · rw [if_neg (by scalar_tac), if_neg (by simp only [stages]; scalar_tac)]
      step with first_spec as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have : i2.val * i3.val ≤ 133 * 9 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨i4, hi4⟩
      refine spec_bind (bytes_spec W _ _ (by omega) (by simp)) fun r hr => ?_
      rw [show (23#usize : Usize).val = 23 from rfl] at hr
      step as ⟨u, hu⟩
      rw [hu, hi4, hi2, hi1, hi3, hr, nonce_val]
theorem reserve_eq (W : Words64) (parts : Slice (Usize × Usize × U32)) (step j : Usize) (out : alloc.vec.Vec U8) (h : Row p) (hL : IsLimits L p)
    (hp : parts.val.map part = blocks p S) (hj : j.val < 32) (ho : out.val.length < 2 ^ 60) :
    sealed.Limits.room L parts step j out = ok (out.len, out) := by
  have := usize_max W
  have := sentBytes_le (S := S) h step.val j.val
  suffices c : sealed.Limits.room L parts step j out ⦃ r => r = (out.len, out) ⦄ from let ⟨_, e, c⟩ := spec_imp_exists c; c ▸ e
  unfold sealed.Limits.room
  step with sent_bytes_spec W parts step j h hL hp hj as ⟨n, hn⟩
  step as ⟨m, hm⟩
  rw [alloc.vec.Vec.reserve, if_pos (by omega)]
  simp

end Refine.Serac.Proof
