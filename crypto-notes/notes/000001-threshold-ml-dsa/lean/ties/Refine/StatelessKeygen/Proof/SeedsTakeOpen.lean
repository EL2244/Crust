import Refine.StatelessKeygen.Proof.SeedsTakeHeld
/-! # Opening items and judging complaints -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open ControlFlow
namespace Take
variable [Outside] {E : Setting} (law : Laws E.toCalls)
include law

theorem match_deal_spec (purpose) (header : keygen.seeds.Header) (me : Usize) (body) (hp : bytes purpose.val = E.π)
    (hi : header.from.val < 4) : keygen.seeds.match_deal purpose header me body ⦃ r =>
      r = if E.TrueDeal (toHeader header) me.val (bytes body.val) then .Good body else .False ⦄ := by
  unfold keygen.seeds.match_deal
  step with deal_body_const as ⟨n, en⟩
  split
  · rename_i c
    rw [Stateless.vec_wipe]
    exact (spec_ok _).2 (if_neg fun h => by have := h.1; simp only [bytes_length] at this; scalar_tac).symm
  rename_i c
  have hb : body.val.length = 96 := by scalar_tac
  have h4 := parties
  have loop : keygen.seeds.match_deal_loop ⟨0#usize, params.PARTIES⟩ purpose header.from header.table me body 0#usize true ⦃ r =>
      r = true ↔ ∀ x ∈ (others header.from.val me.val).zipIdx,
        E.entry header.from.val x.1 (block (bytes body.val) x.2) = (toHeader header).table[x.1]! ⦄ := by
    unfold keygen.seeds.match_deal_loop
    refine index_loop _ (fun k (x : Usize × Bool) => x.1.val = 32 * (othersTo header.from.val me.val k).length ∧
        (x.2 = true ↔ ∀ y ∈ (othersTo header.from.val me.val k).zipIdx,
          E.entry header.from.val y.1 (block (bytes body.val) y.2) = (toHeader header).table[y.1]!))
      _ 0#usize params.PARTIES (0#usize, true) (by simp) ⟨by simp [othersTo], by simp [othersTo]⟩ ?_ ?_
    · rintro l it it' ⟨a, x⟩ hl e ⟨h1, h2⟩
      dsimp only at h1 h2
      simp only [keygen.seeds.match_deal_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      rw [othersTo_succ]
      by_cases c1 : l.val = header.from.val
      · rw [if_neg (by simp [UScalar.eq_equiv, c1])]
        exact (spec_ok _).2 ⟨_, rfl, by simpa [c1] using h1, by simpa [c1] using h2⟩
      rw [if_pos (by simp [UScalar.eq_equiv, c1])]
      by_cases c2 : l.val = me.val
      · rw [if_neg (by simp [UScalar.eq_equiv, c2])]
        exact (spec_ok _).2 ⟨_, rfl, by simpa [c2] using h1, by simpa [c2] using h2⟩
      rw [if_pos (by simp [UScalar.eq_equiv, c2]), if_pos ⟨c1, c2⟩]
      have k2 := othersTo_lt (b := me.val) hi (show l.val < 4 by omega) c1
      step as ⟨s, back, e1, e2⟩
      step as ⟨a1, ea1⟩
      step as ⟨s1, es1, ls1⟩
      step as ⟨s2, es2⟩
      have eb : bytes (back s2).val = block (bytes body.val) (othersTo header.from.val me.val l.val).length := by
        rw [e2, from_slice_val' _ _ (by scalar_tac), es2, es1, ea1, h1, block_slice]
      cases x
      · simp only [Bool.false_eq_true, if_false, bind_tc_ok, Std.uncurry_apply_pair, Stateless.array_wipe]
        step as ⟨a2, ea2⟩
        refine ⟨_, rfl, by simp [ea2, h1]; omega, ?_⟩
        simp only [List.zipIdx_append, List.forall_mem_append, ← h2]; simp
      simp only [if_true]
      step with entry_spec law purpose header.from l (back s2) hp as ⟨d, ed⟩
      step as ⟨s3, es3⟩
      step as ⟨t, et⟩
      step as ⟨s4, es4⟩
      step as ⟨c, ec⟩
      rw [Stateless.array_wipe]
      step as ⟨a2, ea2⟩
      refine ⟨_, rfl, by simp [ea2, h1]; omega, ?_⟩
      have t : (toHeader header).table[l.val]! = bytes s4.val := by
        rw [table_at header (by omega), es4, et, getElem!_pos _ l.val (by scalar_tac)]; simp
      simp only [List.zipIdx_append, List.forall_mem_append, ← h2, List.zipIdx_singleton, List.mem_singleton, forall_eq,
        Nat.zero_add, t, ← eb, ← ed, ec, true_and]
      simp [es3]
    · rintro it it' ⟨a, x⟩ e ⟨-, h2⟩
      simp only [keygen.seeds.match_deal_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨x, rfl, by rw [h4] at h2; exact h2⟩
  step with loop as ⟨r, er⟩
  cases r
  · simp only [Bool.false_eq_true, if_false, Stateless.vec_wipe]
    exact (spec_ok _).2 (if_neg fun h => by simpa using er.2 h.2).symm
  · exact (spec_ok _).2 (if_pos ⟨by simpa using hb, er.1 rfl⟩).symm
theorem match_forward_spec (purpose list) (holder me : Usize) (body) (hp : bytes purpose.val = E.π) (hf : (toList list).Fits)
    (hL : (toList list).Pairwise (·.src < ·.src)) : keygen.seeds.match_forward purpose list holder me body ⦃ r =>
      r = if E.TrueForward (toList list) holder.val me.val (bytes body.val) then .Good body else .False ⦄ := by
  unfold keygen.seeds.match_forward
  have big := usize_big
  step with shared_spec list holder me (by simpa [toList] using hf.1) as ⟨keys, ek, lk⟩
  have len : (shared (toList list) holder.val me.val).length = keys.val.length := by rw [← ek]; simp [toPairs]
  step as ⟨n, en⟩
  split
  · rename_i c
    rw [Stateless.vec_wipe]
    exact (spec_ok _).2 (if_neg fun h => by have := h.1; simp only [bytes_length, len] at this; scalar_tac).symm
  rename_i c
  have hb : body.val.length = 32 * keys.val.length := by scalar_tac
  have loop : keygen.seeds.match_forward_loop ⟨0#usize, keys.len⟩ purpose list body keys true ⦃ r =>
      r = true ↔ ∀ x ∈ (toPairs keys.val).zipIdx, E.Meets (toList list) x.1 (block (bytes body.val) x.2) ⦄ := by
    unfold keygen.seeds.match_forward_loop
    refine spec_mono (all_loop _ (fun k => ∀ h : k < keys.val.length,
      E.Meets (toList list) ((keys.val[k]).1.val, (keys.val[k]).2.val) (block (bytes body.val) k))
      0#usize keys.len true (by simp) ?_ ?_) ?_
    · rintro k it it' x - hk e
      have hk' : k.val < keys.val.length := by simpa using hk
      have mem := ek ▸ pairs_mem hk'
      have lt := Take.shared_lt hf mem
      simp only [keygen.seeds.match_forward_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i, l, ep⟩
      simp only [hk', forall_true_left]
      rw [← ep] at mem lt ⊢
      dsimp only at mem lt ⊢
      step as ⟨s, back, e1, e2⟩
      step as ⟨a, ea⟩
      step as ⟨a1, ea1⟩
      step as ⟨a2, ea2⟩
      step as ⟨s1, es1, ls1⟩
      step as ⟨s2, es2⟩
      have eb : bytes (back s2).val = block (bytes body.val) k.val := by
        rw [e2, from_slice_val' _ _ (by scalar_tac), es2, es1, ea2, ea, ea1, block_slice]
      step with listed_at_spec list i as ⟨o, eo⟩
      cases o with
      | none => obtain ⟨⟨h, hh, c⟩, -⟩ := Take.mem_shared.1 mem; exact absurd c (eo h hh)
      | some p =>
        obtain ⟨ha, ep, -⟩ := eo
        have mem : toHeader list.val[p.val] ∈ toList list := List.mem_map.2 ⟨_, List.getElem_mem ha, rfl⟩
        have src : (toHeader list.val[p.val]).src = i.val := by rw [← ep]; rfl
        cases x
        · simp only [Bool.false_eq_true, if_false, bind_tc_ok, Std.uncurry_apply_pair, Stateless.array_wipe]
          exact (spec_ok _).2 ⟨_, rfl, by simp⟩
        simp only [if_true]
        step with entry_spec law purpose i l (back s2) hp as ⟨d, ed⟩
        step as ⟨s3, es3⟩
        step as ⟨h, eh⟩
        step as ⟨t, et⟩
        step as ⟨s4, es4⟩
        step as ⟨c, ec⟩
        rw [Stateless.array_wipe]
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        have key := meets_iff (E := E) hL mem l.val (bytes (back s2).val)
        have t : (toHeader h).table[l.val]! = bytes s4.val := by
          rw [table_at h lt.2, es4, et, getElem!_pos _ l.val (by scalar_tac)]; simp
        rw [src, ← eh, t, ← ed, show bytes d.val = bytes s3.val by simp [es3], ← ec, eb] at key
        simp [key]
    · rintro it it' x e
      simp [keygen.seeds.match_forward_loop.body, e]
    · intro r hr
      rw [hr]
      simp only [true_and, List.forall_mem_zipIdx']
      constructor
      · intro h i hi
        have hi' : i < keys.val.length := by simpa [toPairs] using hi
        simpa [toPairs] using h i (by simp) (by simpa using hi') hi'
      · intro h j _ _ hj
        simpa [toPairs] using h j (by simpa [toPairs] using hj)
  step with loop as ⟨r, er⟩
  rw [ek] at er
  cases r
  · simp only [Bool.false_eq_true, if_false, Stateless.vec_wipe]
    exact (spec_ok _).2 (if_neg fun h => by simpa using er.2 h.2).symm
  · exact (spec_ok _).2 (if_pos ⟨by simpa [len] using hb, er.1 rfl⟩).symm

theorem open_body_spec (me : Usize) (draw : U8) (sigma purpose ids header item) (hi : owned ids.val = E.ids)
    (hp : bytes purpose.val = E.π) (hx : (toItem item).Fits) :
    keygen.seeds.open_body me draw sigma purpose ids header item ⦃ r => match r with
      | .Good b => E.openDeal (bytes sigma.val) me.val draw.val (toHeader header) (toItem item) = some (bytes b.val) ∧
        header.from.val ≠ me.val ∧ b.val.length ≤ 256
      | .Ignored => E.openDeal (bytes sigma.val) me.val draw.val (toHeader header) (toItem item) = none
      | .False => False ⦄ := by
  unfold keygen.seeds.open_body
  split
  · rename_i c
    exact (spec_ok _).2 (if_neg fun h => h.1.1 (congrArg UScalar.val c))
  rename_i c
  have c' : header.from.val ≠ me.val := by simpa [UScalar.eq_equiv] using c
  step with header_valid_spec law header ids purpose hi hp as ⟨b, eb⟩
  cases b
  · exact (spec_ok _).2 (if_neg fun h => by simpa using eb.2 h.2.1)
  simp only [if_true]
  step with item_digest_spec law item hx as ⟨a, ea⟩
  step with header_names_spec header a as ⟨b1, eb1⟩
  cases b1
  · exact (spec_ok _).2 (if_neg fun h => by simpa using eb1.2 (ea ▸ h.2.2))
  simp only [if_true]
  split
  · rename_i d
    exact (spec_ok _).2 (if_neg fun h => by have := h.1.2.1; simp [toItem] at this; simp [UScalar.eq_equiv, this] at d)
  rename_i d
  have d' : item.to.val = me.val := by simpa [UScalar.eq_equiv] using d
  step with kem_seed_spec law sigma header.from draw as ⟨seed, es⟩
  step with law.kemKey seed as ⟨v, ev, lv⟩
  step with key_hash_spec law v.deref (by simp [lv]) as ⟨a1, ea1⟩
  rw [array_ne, bind_tc_ok]
  have hk : (toItem item).hk = E.keyHash (E.kemKey (E.kemSeed (bytes sigma.val) header.from.val draw.val)) ↔
      item.key_hash = a1 := by
    rw [← es, ← ev, show bytes v.val = bytes v.deref.val by simp, ← ea1, toItem, bytes_inj]
    exact ⟨fun h => Std.Array.ext _ _ h, fun h => h ▸ rfl⟩
  split
  · rename_i f
    rw [Stateless.array_wipe]
    exact (spec_ok _).2 (if_neg fun h => by simpa [hk.1 h.1.2.2] using f)
  rename_i f
  step with table_digest_spec law purpose header.from header.table hp as ⟨ctx, ec⟩
  step as ⟨s1, es1⟩
  step with open_item_spec law seed item s1 purpose header.from ctx hp (by simp [es1]) as ⟨body, lb, eb2⟩
  rw [Stateless.array_wipe]
  have opened : E.openDeal (bytes sigma.val) me.val draw.val (toHeader header) (toItem item) = body.map (bytes ·.val) := by
    rw [Setting.openDeal, if_pos ⟨⟨c', d', hk.2 (by simpa using f)⟩, eb.1 rfl, ea ▸ eb1.1 rfl⟩,
      eb2 "deal" (by rw [es1]; rfl), es, ec]; rfl
  cases body with
  | none => exact (spec_ok _).2 opened
  | some y => exact (spec_ok _).2 ⟨opened, c', by rw [lb y rfl]; simpa [toItem] using hx.2.2⟩
theorem open_deal_spec (me : Usize) (draw : U8) (sigma purpose ids header item) (hi : owned ids.val = E.ids)
    (hp : bytes purpose.val = E.π) (hh : header.from.val < 4) (hx : (toItem item).Fits) :
    keygen.seeds.open_deal me draw sigma purpose ids header item ⦃ r =>
      let y := E.openDeal (bytes sigma.val) me.val draw.val (toHeader header) (toItem item)
      match r with
      | .Good b => y = some (bytes b.val) ∧ E.TrueDeal (toHeader header) me.val (bytes b.val)
      | .Ignored => y = none
      | .False => ∃ b, y = some b ∧ ¬ E.TrueDeal (toHeader header) me.val b ⦄ := by
  unfold keygen.seeds.open_deal
  step with open_body_spec law me draw sigma purpose ids header item hi hp hx as ⟨o, eo⟩
  cases o with
  | Ignored => exact (spec_ok _).2 eo
  | False => exact eo.elim
  | Good b =>
    refine spec_mono (match_deal_spec law purpose header me b hp hh) fun r er => ?_
    subst er
    split_ifs with c
    exacts [⟨eo.1, c⟩, ⟨_, eo.1, c⟩]
theorem open_forward_spec (me : Usize) (draw : U8) (sigma purpose ids list fwd) (hi : owned ids.val = E.ids)
    (hp : bytes purpose.val = E.π) (hf : (toList list).Fits) (hL : (toList list).Pairwise (·.src < ·.src))
    (hw : (toForward fwd).Fits) : keygen.seeds.open_forward me draw sigma purpose ids list fwd ⦃ r =>
      let y := E.openForward (bytes sigma.val) me.val draw.val (toList list) (toForward fwd)
      match r with
      | .Good b => y = some (bytes b.val) ∧ E.TrueForward (toList list) fwd.from.val me.val (bytes b.val)
      | .Ignored => y = none
      | .False => ∃ b, y = some b ∧ ¬ E.TrueForward (toList list) fwd.from.val me.val b ⦄ := by
  unfold keygen.seeds.open_forward
  have h4 := parties
  have lt : fwd.from.val < 4 := hw.1
  step with list_digest_spec law purpose list hp (by simpa [toList] using hf.1) as ⟨lam, el⟩
  rw [if_neg (by scalar_tac)]
  split
  · rename_i c
    exact (spec_ok _).2 (if_neg fun h => h.1.1 (congrArg UScalar.val c))
  rename_i c
  have c' : fwd.from.val ≠ me.val := by simpa [UScalar.eq_equiv] using c
  rw [array_ne, bind_tc_ok]
  have hl : (toForward fwd).list = E.lambda (toList list) ↔ fwd.list = lam := by
    rw [← el, toForward, bytes_inj]
    exact ⟨fun h => Std.Array.ext _ _ h, fun h => h ▸ rfl⟩
  split
  · rename_i f
    exact (spec_ok _).2 (if_neg fun h => by simpa [hl.1 h.2.1] using f)
  rename_i f0
  split
  · rename_i d
    exact (spec_ok _).2 (if_neg fun h => by
      have := h.1.2.1; simp [toForward, toItem] at this; simp [UScalar.eq_equiv, this] at d)
  rename_i d
  have d' : fwd.item.to.val = me.val := by simpa [UScalar.eq_equiv] using d
  step with forward_valid_spec law fwd ids purpose hi hp hw.2.1 as ⟨b, eb⟩
  cases b
  · exact (spec_ok _).2 (if_neg fun h => by simpa using eb.2 h.2.2)
  simp only [if_true]
  step with kem_seed_spec law sigma fwd.from draw as ⟨seed, es⟩
  step with law.kemKey seed as ⟨v, ev, lv⟩
  step with key_hash_spec law v.deref (by simp [lv]) as ⟨a1, ea1⟩
  rw [array_ne, bind_tc_ok]
  have hk : (toItem fwd.item).hk = E.keyHash (E.kemKey (E.kemSeed (bytes sigma.val) fwd.from.val draw.val)) ↔
      fwd.item.key_hash = a1 := by
    rw [← es, ← ev, show bytes v.val = bytes v.deref.val by simp, ← ea1, toItem, bytes_inj]
    exact ⟨fun h => Std.Array.ext _ _ h, fun h => h ▸ rfl⟩
  split
  · rename_i f
    rw [Stateless.array_wipe]
    exact (spec_ok _).2 (if_neg fun h => by simpa [hk.1 h.1.2.2] using f)
  rename_i f
  step as ⟨s1, es1⟩
  step with open_item_spec law seed fwd.item s1 purpose fwd.from lam hp (by simp [es1]) as ⟨body, lb, eb2⟩
  rw [Stateless.array_wipe]
  have opened : E.openForward (bytes sigma.val) me.val draw.val (toList list) (toForward fwd) = body.map (bytes ·.val) := by
    rw [Setting.openForward, if_pos ⟨⟨c', d', hk.2 (by simpa using f)⟩, hl.2 (by simpa using f0), eb.1 rfl⟩,
      eb2 "forward" (by rw [es1]; rfl), es, el]; rfl
  cases body with
  | none => exact (spec_ok _).2 opened
  | some y =>
    refine spec_mono (match_forward_spec law purpose list fwd.from me y hp hf hL) fun r er => ?_
    subst er
    split_ifs with t
    exacts [⟨opened, t⟩, ⟨_, opened, t⟩]

end Take
end Refine.StatelessKeygen
