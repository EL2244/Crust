import Refine.Serac.Proof.Answer.Locks
import Refine.Serac.Proof.Sign.Base
/-! # The pads of Open and Answer -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.NunatakCores.Proof.Sign (hold_length hold_get hold_of hold_red shl_rule wipe_vec joined_three listed_lt)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

variable {sh : key.Share} {layer : Slice (Array U8 32#usize)} {L : view.Limits} {S : ℕ}

theorem pairStream_spec (h : Signer sh layer L S) (l : Usize) (s : String) (vw : Array U8 64#usize) (hs : Label s) (hl : l.val < N sh.group.profile) :
    answer.stream sh layer l (toStr s) vw ⦃ r => Gives r (pairTape sh (keyBytes layer.val) (bytes vw.val) s l.val) 0 ⦄ := by
  have := h.share.group.row.sizes; have := h.share.me; have hk := h.layer
  have c8 : ∀ x : Usize, x.val < 256 → (UScalar.cast .U8 x).val = x.val := fun x hx => by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hx
  unfold answer.stream
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun t : Array U8 2#usize => bytes t.val = le 1 (min sh.me.val l.val) ++ le 1 (max sh.me.val l.val)) ?_ fun t ht => ?_
  · have a := c8 sh.me (by omega); have b := c8 l (by omega)
    split
    · have c : sh.me.val < l.val := by scalar_tac
      rw [min_eq_left c.le, max_eq_right c.le, ← lowByte, ← lowByte]
      simp
    · have c : l.val ≤ sh.me.val := by scalar_tac
      rw [min_eq_right c, max_eq_left c, ← lowByte, ← lowByte]
      simp
  step as ⟨a, ha⟩
  refine spec_mono (prf_spec a s _ hs) fun r hr => ?_
  rw [joined_three, to_slice_val, to_slice_val, to_slice_val, ht] at hr
  have e : (keyBytes layer.val)[l.val]! = bytes a.val := by simp [keyBytes, ha, show l.val < layer.val.length by omega]
  simpa only [pairTape, e, List.append_assoc] using hr

theorem signOf_eq (sh : key.Share) keys S d (l : Usize) : signOf (decide (sh.me < l)) = (padsOf sh keys S d).sign l.val :=
  if_congr (by simp [padsOf]) rfl rfl

theorem among_spec {n y} (U : U32) (h : Signer sh layer L U.val) (x : deposits.Both) (a b : String) (vw : Array U8 64#usize) (ha : Label a)
    (hb : Label b) (hx : Sized x n) (e : among sh (keyBytes layer.val) (bytes vw.val) U.val a b (both x) = some y) :
    answer.pad sh layer L U x (toStr a, toStr b) vw ⦃ r => Sized r n ∧ both r = y ⦄ := by
  have ready : Sign.Ready ⟨U, vw⟩ sh layer _ := h.ready
  have others := Sign.others_spec ready L
  unfold sign.Step.others rule.PADS view.Limits.holds at others
  unfold answer.pad rule.PADS view.Limits.holds answer.pad_loop
  have := h.share.group.row.sizes; have := h.share.me
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (Deal.one_shl sh.me (by omega))
  obtain ⟨_, ek, -⟩ := spec_imp_exists (shl_rule 2#i32 (by decide) (by decide))
  dsimp only
  simp only [ei, ek, bind_tc_ok, lift, if_true] at others ⊢
  refine spec_bind others fun o ho => ?_
  refine spec_mono (foldM_loop (fun s y => Sized s n ∧ both s = y) _ _ id _ _ x ((nats_length o.val).symm.trans (congrArg List.length ho)) ⟨hx, rfl⟩ e ?_ ?_)
    fun r ⟨_, e1, e2⟩ => e1 ▸ e2
  · rintro k it it' s _ z hk en ⟨hs, rfl⟩ ez
    have lt := Sign.others_lt ready _ (List.getElem_mem hk)
    obtain ⟨l, el, hl⟩ := spec_imp_exists (Sign.at_list ho k hk)
    simp only [answer.pad_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    simp only [el, bind_tc_ok]
    refine spec_bind (pairStream_spec h l a vw ha (hl ▸ lt)) fun p hp => spec_bind (pairStream_spec h l b vw hb (hl ▸ lt)) fun q hq => ?_
    refine spec_bind (shift_spec s p q _ hs hp hq (by rw [signOf_eq, hl]; exact ez)) fun ⟨r, _, _⟩ hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' s en
    simp [answer.pad_loop.body, en]

theorem add_mask_spec (values mask : Slice U32) (add : Bool) {x : List Fq} {π : List ℕ} (hv : nats values.val = x.map ZMod.val)
    (hp : nats mask.val = π) (lx : x.length = 1280) (hl : π.length = 1280) (hq : ∀ p ∈ π, p < q) :
    answer.add_mask values mask add ⦃ r => nats r.val =
      (List.zipWith (fun (v : Fq) (p : ℕ) => v + (signOf add : Fq) * p) x π).map ZMod.val ⦄ := by
  have l1 := hold_length hv
  have l2 : mask.val.length = 1280 := by rw [← hl, ← hp, nats_length]
  have pq : ∀ i < 1280, IsQ mask.val[i]! (π[i]! : ℕ) := fun i hi =>
    Residue.isQ_of_val (by rw [← hp, Residue.nats_get]) (by rw [getElem!_pos π i (by omega)]; exact hq _ (List.getElem_mem _))
  unfold answer.add_mask answer.add_mask_loop
  rw [show profile.NONCE = values.len from UScalar.eq_of_val_eq (by simp [nonce_val, l1, lx])]
  refine spec_mono (Gaps.slice_loop _ (fun j v => IsQ v (x[j]! + (signOf add : Fq) * (π[j]! : ℕ))) values ?_ ?_) fun r ⟨h1, h2⟩ => ?_
  · intro i it it' y hi e hy hs
    simp only [answer.add_mask_loop.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun c => IsQ c ((signOf add : Fq) * (π[i.val]! : ℕ))) ?_ fun c hc => ?_
    · cases add
      · refine spec_bind (Residue.slice_at_spec mask i (by omega)) fun b eb => ?_
        exact spec_mono (subQ_spec 0#u32 b (Residue.isQ_self (by decide)) (eb ▸ pq _ (by omega))) fun r hr => by simpa [signOf, res] using hr
      · exact spec_mono (Residue.slice_at_spec mask i (by omega)) fun b eb => by simpa [signOf, eb] using pq i.val (by omega)
    refine spec_bind (Residue.slice_at_spec y i (by omega)) fun a ea => ?_
    refine spec_bind (addQ_spec a c (ea ▸ hs ▸ hold_get hv (by omega)) hc) fun d hd => ?_
    step as ⟨z, hz⟩
    exact ⟨d, hd, by rw [hz]⟩
  · intro it it' y e
    simp [answer.add_mask_loop.body, e]
  · refine hold_of (by simp; omega) fun i hi => ?_
    have hi' : i < x.length := by simp at hi; omega
    have := h2 i (by omega)
    rwa [getElem!_pos (List.zipWith _ x π) i hi, List.getElem_zipWith, ← getElem!_pos x i hi', ← getElem!_pos π i (by omega)]

theorem masked_spec {x y} (h : Signer sh layer L S) (signers : Slice Usize) (vw : Array U8 64#usize) (z values : Slice U32)
    (hs : nats signers.val = listed S) (lz : z.val.length = 1280) (hz : Red z.val) (hv : nats values.val = x.map ZMod.val) (lx : x.length = 1280)
    (e : (padsOf sh (keyBytes layer.val) S (bytes vw.val)).others.foldlM (fun y l => (padQ (pairTape sh (keyBytes layer.val) (bytes vw.val)
      "serac/answer-mask" l) ((padsOf sh (keyBytes layer.val) S (bytes vw.val)).sign l) y).run' 0) (.zipWith (· + ·) x (resQ z.val)) = some y) :
    answer.masked sh layer L signers vw z values ⦃ r => nats r.val = y.map ZMod.val ∧ y.length = 1280 ⦄ := by
  rw [NunatakCores.Pads.others, List.foldlM_filter] at e
  change (listed S).foldlM _ _ = _ at e
  have ls : signers.val.length = (listed S).length := by rw [← hs, nats_length]
  unfold answer.masked answer.masked_loop
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 profile.NONCE rfl as ⟨mask, _, lm⟩
  refine spec_bind (add_mask_spec values z true hv rfl lx (by simpa using lz) fun p hp => ?_) fun v1 h1 => ?_
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    exact hz a ha
  refine spec_bind (foldM_loop (fun (s : Slice U32 × alloc.vec.Vec U32) (y : List Fq) => nats s.1.val = y.map ZMod.val ∧ y.length = 1280 ∧
    s.2.val.length = 1280) _ _ id _ _ (v1, mask) ls ⟨?_, by simp [lx, resQ, lz], lm.trans nonce_val⟩ e ?_ ?_) ?_
  · rw [h1, resQ, nats, List.zipWith_map_right, List.zipWith_map_right]
    simp [signOf, res]
  · rintro k it it' ⟨v, m⟩ a b hk en ⟨hv, la, lm⟩ eb
    have el : (signers.val[k.val]!).val = (listed S)[k.val] := by rw [← Residue.nats_get, hs, getElem!_pos]
    obtain ⟨l, ei, rfl⟩ := spec_imp_exists (Residue.slice_at_spec signers k (ls ▸ hk))
    dsimp only at eb hv lm
    rw [← el] at eb
    simp only [answer.masked_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    simp only [ei, bind_tc_ok, rule.PADS, view.Limits.holds]
    by_cases c : (signers.val[k.val]!).val = sh.me.val
    · rw [if_neg (by simpa using c)]
      rw [if_neg (by simpa [padsOf] using c)] at eb
      cases eb
      exact (spec_ok _).2 ⟨_, rfl, hv, la, lm⟩
    rw [if_pos (by simpa using c)]
    rw [if_pos (by simpa [padsOf] using c)] at eb
    obtain ⟨π, j, eπ, rfl⟩ := padQ_run eb
    obtain ⟨f1, f2, -⟩ := manyBelowQ_facts eπ
    refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
    simp only [if_true, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (pairStream_spec h _ _ vw (by constructor <;> decide +kernel) (el ▸ listed_lt h.signs.1.2 _ (List.getElem_mem hk))) fun s hs' => ?_
    refine spec_bind (residues_spec s m.slice hs' (show manyBelowQ _ m.val.length 0 = some (π, j) by rw [lm, ← la]; exact eπ)) ?_
    rintro ⟨_, m'⟩ ⟨hm, -⟩
    refine spec_bind (add_mask_spec v _ _ hv (π := π) (by rw [deref_val]; exact hm) la (f1.trans la) f2) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, by simp [f1, la], ?_⟩
    · rw [hr, signOf_eq]
    · simpa [f1, la] using congrArg List.length hm
  · rintro it it' ⟨v, m⟩ en
    simp [answer.masked_loop.body, en]
  rintro ⟨v, m⟩ ⟨_, rfl, hv, ly, -⟩
  exact spec_bind (wipe_vec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => (spec_ok _).2 ⟨hv, ly⟩

end Refine.Serac.Proof
