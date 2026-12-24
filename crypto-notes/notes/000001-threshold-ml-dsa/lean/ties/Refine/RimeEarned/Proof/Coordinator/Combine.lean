import Refine.RimeEarned.Proof.Coordinator.Next
import Refine.RimeEarned.Proof.Accept
import Refine.RimeEarned.Proof.Respond
import Refine.Mldsa.Proof.Verify
/-! # Combine -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {y : coordinator.Coordinator} {s : Group} {F : File} {u : coordinator.Session} {t : Desk}
open Refine.Mldsa (assembleOn centre1 IsPublicOn)

theorem unframed_spec (h : IsRow x s.ρ) (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length ≤ 17) :
    coordinator.unframed x v ⦃ f => f.val = least (fun l => s.Framed (owned v.val)[l - 1]!) v.val.length ⦄ := by
  unfold coordinator.unframed coordinator.unframed_loop
  refine index_loop _ (fun k (f : Usize) => f.val = least (fun l => s.Framed (owned v.val)[l - 1]!) k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro l it it' f hl e hf
    have hl : l.val < v.val.length := by simpa using hl
    unfold coordinator.unframed_loop.body
    simp only [e, bind_tc_ok]
    split <;> rename_i c
    · refine spec_bind (slice_index v l hl) fun z hz => spec_bind (framed_spec h z.deref) fun b hb => ?_
      rw [deref_val, hz, ← owned_get _ hl] at hb
      split <;> rename_i d
      · exact (spec_ok _).2 ⟨_, rfl, least_keep hf (.inr (hb.1 d))⟩
      · exact note_spec l (by omega) hf c (mt hb.2 d) (fun y => cont (it', y)) fun y h => ⟨_, rfl, h⟩
    · exact (spec_ok _).2 ⟨_, rfl, least_keep hf (.inl c)⟩
  · intro it it' f e hf
    unfold coordinator.unframed_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using hf⟩

/-- The challenge c is c' with the constant term 1. -/
theorem one_spec {c z} (h : IsBall c z) : Array.update c 0#usize 1#u32 ⦃ r => Red r ∧ centre1 (rq r) = z.set 0 1 ⦄ := by
  refine spec_mono (Array.update_spec c 0#usize 1#u32 (by simp)) fun r hr => ?_
  have e (i : ℕ) : r.val[i]! = if i = 0 then 1#u32 else c.val[i]! := by rw [hr, Mldsa.set_get _ _ _ _ (by simp)]; rfl
  refine ⟨fun i hi => by rw [e]; split; exacts [by decide, h.1 i hi], Vector.ext fun i hi => ?_⟩
  rw [Vector.getElem_set, ← h.centre]
  simp only [centre1, rq, Vector.getElem_map, Vector.getElem_ofFn, e]
  by_cases c : i = 0
  · rw [if_pos c, if_pos c.symm]; decide +kernel
  · rw [if_neg c, if_neg (Ne.symm c)]
theorem assemble_at {pk tr} {P : Params} {A : Vector (Vector Rq P.l) P.k} (key : mldsa.verify.PublicKey) (hs : Mldsa.par key.set = P)
    (hk : IsPublicOn key pk A tr) (c : Poly) (ct : Slice U8) (z w sig : Slice _) (hc : Red c) (hct : ct.val.length = P.lambda / 4)
    (hz : AllRed z.val P.l) (hw : P.k ≤ w.val.length) (hsig : sig.val.length = P.sigLen) :
    mldsa.verify.PublicKey.assemble_for key c ct z w sig ⦃ r =>
      assembleOn P A (centre1 (rq c)) pk (bytes ct.val) (vq z.val P.l) (vi w.val P.k) = if r.1 then some (bytes r.2.val) else none ⦄ := by
  subst hs
  refine spec_mono (Mldsa.assemble_for_spec key A c ct z w sig hk hc) ?_
  rintro ⟨made, r⟩ ⟨h1, -, h3⟩
  have e : (bytes ct.val).take ((Mldsa.par key.set).lambda / 4) = bytes ct.val := List.take_of_length_le (by rw [bytes_length, hct])
  cases made
  · have := mt h1.2 (by simp)
    rw [if_neg (by simp), ← Option.not_isSome_iff_eq_none, ← e]
    exact fun s => this ⟨hct.ge, hsig, hz, hw, s⟩
  · rw [if_pos rfl, ← e]; exact h3 rfl

theorem combined_spec (h : IsGroup gx s) (u : coordinator.Session) (hc : Same u.ctx t.ctx) (hm : Same u.msg t.msg) {w U o}
    (hw : IsOffset s.ρ w U o) {p z} (hz : IsPick φ s.ρ p z) (v : Slice (alloc.vec.Vec U8)) (hv : v.length ≤ 17 ∧ ∀ b ∈ owned v.val, s.Framed b) :
    coordinator.Session.combined u gx w p v ⦃ r => r.map (bytes ·.val) = t.combined s U z (owned v.val) ⦄ := by
  unfold coordinator.Session.combined Desk.combined
  refine spec_bind (sum_spec h.row v hv hw) fun o ho => ?_
  generalize s.sum U (owned v.val) = o' at ho
  cases ho with
  | none => exact try_none rfl ((spec_ok _).2 rfl)
  | @some z3 Z h3 =>
  refine try_some (spec_bind (Mldsa.sig_len_spec _) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun sig ⟨_, ls⟩ => ?_)
  rw [h.row.set] at hn
  refine spec_bind (one_spec hz.fit.1.1) fun c ⟨c1, c2⟩ => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (assemble_at gx.public (h.key.1 ▸ h.row.set) h.key.2 c _ z3.deref p.w1.deref sig.slice c1
    (by rw [deref_val, ← bytes_length, hz.ctilde.1, hz.ctilde.2]) (by simpa using h3.2.1) (by simpa using hz.w₁.1.ge) (ls.trans hn)) ?_
  rintro ⟨made, s4⟩ hs
  have ew : vi p.w1.val s.ρ.P.k = polys s.ρ.P.k z.w₁ := Vector.ext fun l hl => Vector.ext fun i hi => by
    simp only [vi, ri, polys, Vector.getElem_ofFn]
    have := (hz.w₁.2 (256 * l + i) (by show _ < 256 * s.ρ.P.k; omega)).1
    rwa [show (256 * l + i) / 256 = l by omega, show (256 * l + i) % 256 = i by omega] at this
  rw [c2, deref_val, deref_val, deref_val, h3.2.2, ew, hz.ctilde.1] at hs
  simp only [uncurry_apply_pair]
  refine spec_mono (P₀ := fun r : Option (alloc.vec.Vec U8) => r.map (bytes ·.val) = (if made then some (bytes s4.val) else none).filter
    fun sig => Fips204.verify s.ρ.P real Mldsa.used s.pk t.msg sig t.ctx = some (some true)) ?_ fun r hr => hr.trans (congrArg _ hs.symm)
  split
  · refine spec_bind (Mldsa.verify_spec _ _ _ _ _) fun b hb => ?_
    rw [deref_val, deref_val, deref_val, deref_val, h.names.2.2.1, hc, hm, h.row.set, vec_mk_val] at hb
    rw [Option.filter_some]
    split <;> rename_i d
    · rw [if_pos (decide_eq_true (hb.1 d))]; exact (spec_ok _).2 rfl
    · rw [if_neg (by rw [decide_eq_true_iff]; exact mt hb.2 d)]; exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 rfl

/-- The lines of responded that finish stands for. -/
def ended (φ : Fns) (s : Group) (t : Desk) (v : List Bytes) : Option Attempt → Except Why (Option Bytes)
  | some ⟨_, u, _, _, _, some z⟩ => t.names s (fun a => t.combined s u z v = none →
      s.Near φ t.commits[a]! (part t.low (48 * a) 48) (part t.high (48 * a) 48) a t.asked z.c v[a]!) >>= fun _ => pure (t.combined s u z v)
  | _ => pure none
theorem finish_spec (C : Laws φ) (h : IsGroup gx s) (hu : IsDesk φ s F u t) (st : 5 ≤ t.stage.rank) (v : Slice (alloc.vec.Vec U8))
    (hv : v.length = s.ρ.T ∧ ∀ b ∈ owned v.val, s.Framed b) : coordinator.Session.finish u gx v
      ⦃ (Gives (fun r z => r.map (bytes ·.val) = z) · (ended φ s t (owned v.val) (t.attempts t.asked))) ⦄ := by
  have big := usize_big; have ⟨_, _⟩ := h.row.sizes.T
  have pl := hu.attempts (by omega)
  have ⟨a1, a2⟩ := hu.asked
  unfold coordinator.Session.finish
  refine spec_bind (vec_index u.attempts u.asked (by rw [pl.1, a1]; exact a2)) fun o ho => ?_
  have r := pl.2 _ a2
  rw [← a1, ← ho, a1] at r
  generalize t.attempts t.asked = a at r
  cases r with
  | none => exact (spec_ok _).2 rfl
  | @some p a r =>
  obtain ⟨e, U, O, I, S', o⟩ := a
  have c := r.pick
  dsimp only at c ⊢
  generalize p.pick = o' at c
  cases c with
  | none => exact (spec_ok _).2 rfl
  | @some w z c =>
  refine spec_bind (combined_spec (t := t) h _ hu.ctx.1 hu.msg.1 r.offset c v ⟨by omega, hv.2⟩) fun sig hsig => ?_
  simp only [ended, ← hsig]
  cases sig with
  | some b =>
    rw [Desk.names, List.find?_eq_none.2 (by simp)]
    exact (spec_ok _).2 rfl
  | none =>
  have l1 := hu.low.2 (by omega); have l2 := hu.high.2 st
  have ⟨c1, c2⟩ := hu.commits.2 (by omega)
  refine spec_bind (join_spec u.low_seeds.deref u.high_seeds.deref (by
    rw [← hu.low.1] at l1; rw [← hu.high.1] at l2; simp at l1 l2 ⊢; omega)) fun sd hsd => ?_
  refine spec_bind (far_spec C h u.commits.deref ⟨by rw [← c1, ← hu.commits.1, owned_length]; simp, by rwa [deref_val, hu.commits.1]⟩ sd.deref
    ⟨by rw [deref_val, hsd, bytes_append, deref_val, deref_val, hu.low.1, hu.high.1], l1, l2⟩ u.asked (a1 ▸ a2) c.fit.1.1 v hv) fun f hf => ?_
  rw [deref_val, hu.commits.1, a1] at hf
  exact fits_bind _ hu.party f (hf.trans (least_congr fun _ _ _ => by simp)) (fun _ => passed_on _) fun _ _ => (spec_ok _).2 rfl
end Refine.RimeEarned.Co
