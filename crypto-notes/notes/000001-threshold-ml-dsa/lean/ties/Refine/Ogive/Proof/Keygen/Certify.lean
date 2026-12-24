import Refine.Ogive.Proof.Keygen.Reply
/-! # Certification and the reply -/
noncomputable section
namespace Refine.Ogive.Keygen
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly AllRed read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns}
variable {x : keygen.KeyGen} {u : KeyRun}

/-- A held block that another party deals comes from a lower party. -/
theorem held_from {τ : Terms} {i U : ℕ} (hi : 1 ≤ i) (hU : U ∈ τ.held i) (hd : dealer U ≠ i) :
    1 ≤ dealer U ∧ dealer U < i ∧ (τ.sent (dealer U) i).idxOf U < (τ.sent (dealer U) i).length := by
  have m := List.mem_filter.1 hU
  have out : ¬ has U i := by simpa using m.2
  have d := dealer_le U
  have : ¬ i < dealer U := fun c => out (d.2.2.2 i hi c)
  exact ⟨d.1, by omega, List.idxOf_lt_length_of_mem (List.mem_filter.2 ⟨List.mem_filter.2 ⟨m.1, by simp⟩, m.2⟩)⟩
theorem heldSeed_length (h : IsKeyRun φ x u) (h4 : 4 ≤ u.t.round) {U} (hU : U ∈ u.τ.held u.i) : (u.heldSeed φ U).length = 32 := by
  unfold KeyRun.heldSeed
  split <;> rename_i c
  · exact seedOf_length _
  · have := held_from h.i.2.1 hU c
    exact part_length _ (by rw [(h.deals.2 h4).2 _ this.1 this.2.1]; dsimp only [KeyRun.τ] at *; omega)
theorem held_seed_spec (C : Computes φ) (h : IsKeyRun φ x u) (h4 : 4 ≤ u.t.round) (c : U16) (hc : c.val ∈ u.τ.held u.i) :
    keygen.KeyGen.held_seed x c ⦃ a => bytes a.val = u.heldSeed φ c.val ⦄ := by
  unfold keygen.KeyGen.held_seed KeyRun.heldSeed
  have := usize_big; have hi := h.i
  refine spec_bind (dealer_spec c) fun j hj => ?_
  split <;> rename_i k
  · rw [if_pos (by rw [← hj, k, hi.1])]; exact dealt_seed_spec C h c
  have k : dealer c.val ≠ u.i := fun e => k (UScalar.eq_of_val_eq (by rw [hj, e, hi.1]))
  have f := held_from hi.2.1 hc k
  have d := h.deals.2 h4
  have s5 := h.t.fit.sent_le (dealer c.val) u.i
  rw [if_neg k, terms_eq, bind_tc_ok]
  refine spec_bind (sent_spec h.terms j x.i) fun v hv => spec_bind (index_spec _ c) fun a ha => ?_
  rw [deref_val, hv, hj, hi.1] at ha
  dsimp only [KeyRun.τ] at *
  step as ⟨i, e0⟩
  step as ⟨i1, e1⟩
  refine spec_bind (owned_vec h.deals.1 i1 (by omega)) fun w hw => ?_
  rw [show i1.val = dealer c.val - 1 by omega] at hw
  step as ⟨i2, e2⟩
  have lw : w.deref.val.length = _ := (length_of (deref_bytes hw)).trans (d.2 _ f.1 f.2.1)
  refine spec_mono (cut_spec _ _ i2 (by simp only [Slice.length, lw]; simp; omega)) fun r hr => ?_
  rw [hr, deref_bytes hw, e2, ha]; rfl
theorem secret_length (h : IsKeyRun φ x u) (h4 : 4 ≤ u.t.round) (hu : u.upper.length = 32 * (u.τ.N - u.i)) :
    (u.secret φ).length = u.τ.secretLen u.i := by
  have := h.lower.2 h4; have := h.i
  rw [KeyRun.secret, List.length_append, flat_len fun _ hU => heldSeed_length h h4 hU, Terms.secretLen, Terms.boxedKeys]
  split <;> simp [KeyRun.root]; omega
theorem own_secret_spec (C : Computes φ) (h : IsKeyRun φ x u) (h4 : 4 ≤ u.t.round) (hu : u.upper.length = 32 * (u.τ.N - u.i)) :
    keygen.KeyGen.secret x ⦃ v => bytes v.val = u.secret φ ⦄ := by
  unfold keygen.KeyGen.secret KeyRun.secret keygen.KeyGen.put_held_seeds keygen.KeyGen.put_held_seeds_loop
  have hT := h.N; have hi := h.i; have hl := h.lower.2 h4
  simp only [terms_eq, bind_tc_ok, wiped_new]
  refine spec_bind (secret_len_spec h.terms x.i) fun n _ => ?_
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U8 => bytes v.val = if u.τ.form = .three then [] else u.root φ ++ u.lower ++ u.upper) ?_
    fun v1 h1 => ?_
  · unfold keygen.KeyGen.put_keys
    simp only [terms_eq, seeded_eq h.terms, bind_tc_ok, whole]
    split <;> rename_i c
    · rw [if_pos (of_decide_eq_true c)]; exact (spec_ok _).2 rfl
    rw [if_neg fun e => c (decide_eq_true e)]
    refine spec_bind (own_root_spec C h) fun w hw => ?_
    have lw : (u.root φ).length = 32 := arr_length hw
    refine spec_bind (extend_bytes (x := []) rfl (arr_bytes hw) (by simp; omega)) fun v1 h1 => ?_
    refine spec_bind (extend_bytes h1 (deref_bytes h.lower.1) (by simp; omega)) fun v2 h2 => ?_
    exact extend_bytes h2 (deref_bytes h.upper) (by simp; omega)
  have l1 : v1.val.length ≤ 1024 := by rw [length_of h1]; split <;> simp [KeyRun.root]; omega
  refine spec_bind (without_spec _ x.i) fun v2 h2 => ?_
  have h2 : nats v2.deref.val = u.τ.held u.i := by rw [deref_val, h2, deref_val, h.terms.blocks, hi.1]; rfl
  have lh : (u.τ.held u.i).length ≤ 16 := by rw [h.t.fit.held_length (Terms.mem_parties.2 hi.2)]; split <;> dsimp only [KeyRun.τ] at * <;> omega
  rw [← h1]
  refine spec_bind (list_loop _ (u.heldSeed φ) (u.τ.held u.i) v2.deref.len (by rw [← h2]; simp) _ rfl (fun m it it' o hm en ho => ?_)
    fun it it' o en => by unfold nextOf at en; simp only [keygen.KeyGen.put_held_seeds_loop.body, en, bind_tc_ok]; rfl)
    fun r hr => (spec_ok _).2 hr
  unfold nextOf at en
  simp only [keygen.KeyGen.put_held_seeds_loop.body, en, bind_tc_ok, whole]
  refine spec_bind (nats_spec h2 m hm) fun c hc => spec_bind (held_seed_spec C h h4 c (hc ▸ List.getElem_mem hm)) fun w hw => ?_
  have : (((u.τ.held u.i).take m.val).flatMap (u.heldSeed φ)).length = 32 * ((u.τ.held u.i).take m.val).length :=
    flat_len fun _ hU => heldSeed_length h h4 (List.mem_of_mem_take hU)
  exact spec_bind (extend_bytes rfl (arr_bytes hw) (by
    rw [ho, arr_length hw]; simp only [List.length_append, this, List.length_take, bytes_length]; simp; omega))
    fun o' ho' => (spec_ok _).2 ⟨_, rfl, hc ▸ ho'⟩
theorem certify_spec (C : Computes φ) (h : IsKeyRun φ x u) (h5 : u.t.round = 5) (hu : u.upper.length = 32 * (u.τ.N - u.i)) :
    keygen.KeyGen.certify x ⦃ (Gave (fun y z => IsKeying (Waits φ) (.Certified y) z) · (u.certify φ)) ⦄ := by
  unfold keygen.KeyGen.certify KeyRun.certify
  simp only [wiped_new, bind_tc_ok]
  have hi := h.i
  have hp := deref_bytes h.t.pub.1
  refine spec_bind (view_spec h.t) fun a ha => ?_
  refine spec_bind (record_read_spec C h.t.d a _ ((length_of hp).trans (h.t.pub.2.trans (if_pos h5)))) fun r hr => ?_
  rw [ha, hp] at hr
  refine try_then hr (fun _ => residual_err _ _) fun y g eg ⟨hg, eτ⟩ => spec_bind (own_secret_spec C h (by omega) hu) fun s hs => ?_
  have ls : s.deref.val.length = u.τ.secretLen u.i := (length_of (deref_bytes hs)).trans (secret_length h (by omega) hu)
  have most : u.τ.secretLen u.i ≤ 6000 := by have := certLen_le h.t.fit u.i; unfold Terms.certLen at this; dsimp only [KeyRun.τ]; omega
  refine spec_bind (close_box_spec C x.seed y.gid x.i _ (by rw [ls]; exact most.trans (by decide))) fun box ⟨hb, lb⟩ => ?_
  rw [deref_bytes hs, h.seed, hg.names.2.1, hi.1] at hb
  have lb' : box.deref.val.length = u.τ.secretLen u.i + 64 := by rw [deref_val, lb, ls]
  refine spec_bind (open_box_spec C x.seed y.gid x.i _ (by omega)) fun r hr => ?_
  rw [deref_bytes hb, h.seed, hg.names.2.1, hi.1] at hr
  refine try_then hr (fun _ => residual_err _ _) fun o O _ ⟨ho, lo⟩ => ?_
  refine spec_bind (load_spec C hg x.i (by rw [eτ, hi.1]; exact Terms.mem_parties.2 hi.2) _ (by
    rw [eτ, hi.1, length_of (deref_bytes ho), lo, lb']; rfl)) fun r hr => ?_
  rw [deref_bytes ho, hi.1] at hr
  refine try_then hr (fun _ => residual_err _ _) fun _ _ _ _ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (draw_spec C h "sig") fun f hf => spec_bind (secret_spec C hf _) fun rnd hr => ?_
  have hr : bytes rnd.val = u.draw φ "sig" [] 32 := hr
  refine spec_bind (certified_spec C y.gid x.i _) fun c hc => ?_
  rw [deref_bytes hb, hg.names.2.1, hi.1] at hc
  refine spec_bind (identity_sign_spec C x.seed "certify" _ _ rnd (by decide) (by decide)) fun r ⟨hs, ls'⟩ => ?_
  rw [h.seed, arr_bytes hc, hr] at hs
  rcases hs.cases with ⟨sig, z, rfl, ez, hz⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  · refine then_ok (spec_bind (join_bytes (deref_bytes hb) (deref_bytes hz) (by
      rw [← length_of (deref_bytes hb), ← length_of hz, ls' _ rfl, lb']; omega)) fun m hm => (spec_ok _).2 hm)
  · exact then_err (leave_spec rfl)
theorem message_spec (C : Computes φ) (h : IsKeyRun φ x u) (h2 : 2 ≤ u.t.round ∧ u.t.round ≤ 4)
    (up : 4 ≤ u.t.round → u.upper.length = 32 * (u.τ.N - u.i)) : keygen.KeyGen.message x ⦃ r x' =>
      Gave (fun m z => IsKeying (Waits φ) (.Round x' m) z) r (match u.t.round with
        | 2 => u.second φ | 3 => u.third φ | 4 => pure (.round { u with mine := u.opening φ } (u.opening φ)) | _ => u.certify φ) ⦄ := by
  unfold keygen.KeyGen.message
  have e := h.t.round.1
  split
  · next c =>
    have c : u.t.round = 2 := by rw [← e, c]; rfl
    simp only [c]; exact second_spec C h c
  · next c =>
    have c : u.t.round = 3 := by rw [← e, c]; rfl
    simp only [c]; exact third_spec C h c
  · next c2 c3 =>
    have c : u.t.round = 4 := by
      have := mt (fun e : x.run.round.val = 2 => UScalar.eq_of_val_eq (j := 2#u16) e) c2
      have := mt (fun e : x.run.round.val = 3 => UScalar.eq_of_val_eq (j := 3#u16) e) c3
      omega
    simp only [c]
    unfold keygen.KeyGen.fourth
    simp only [vec_clone, bind_assoc_eq, bind_tc_ok]
    refine spec_bind (opening_spec C h (by omega)) fun w hw => spec_bind (vec_bytes (deref_bytes hw)) fun m hm => ?_
    exact (spec_ok _).2 ⟨⟨{ h with mine := hm }, c.le, fun _ => up c.ge⟩, hm⟩
theorem reply_spec (C : Computes φ) (h : Waits φ x u) (b : Slice U8) :
    keygen.KeyGen.reply x b ⦃ (Gave (IsKeying (Waits φ)) · (u.reply φ (bytes b.val))) ⦄ := by
  unfold keygen.KeyGen.reply KeyRun.reply
  refine spec_bind (take_spec C h.1 h.2.1 b) fun ⟨r, y⟩ hr => try_then hr (fun _ => residual_err _ _) fun _ v _ ⟨hv, e1, e2, e3, e4⟩ => ?_
  have e := hv.t.round.1; have := h.1.t.round; have := h.2.1
  have up (c : 4 ≤ v.t.round) : v.upper.length = 32 * (v.τ.N - v.i) := by
    dsimp only [KeyRun.τ]; rw [e2, e3, e4]; exact h.2.2 (by omega)
  dsimp only
  split
  · next c =>
    have c : v.t.round = 5 := by scalar_tac
    simp only [c]
    refine spec_bind (certify_spec C hv c (up (by omega))) fun r hr => ?_
    rcases hr.cases with ⟨_, _, rfl, ez, hz⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
    exacts [then_ok ((spec_ok _).2 hz), then_err (leave_spec rfl)]
  · refine spec_bind (message_spec C hv ⟨by omega, by scalar_tac⟩ up) fun ⟨r, z⟩ hr => ?_
    rcases hr.cases with ⟨_, _, rfl, ez, hz⟩ | ⟨w, rfl, ez⟩
    · exact then_ok ((spec_ok _).2 (Eq.mpr (congrArg (Gave _ _) ez) hz))
    · exact then_err (leave_spec (Eq.mpr (congrArg (Gave _ _) ez) rfl))
end Refine.Ogive.Keygen
