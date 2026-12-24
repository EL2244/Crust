import Refine.RimeEarned.Proof.FixedSet.Keygen.Reply
/-! # Certification, the reply and the end of the key check -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns}
variable {x : keygen.KeyGen} {u : Run}

theorem secret_spec' (C : Computes φ) (h : IsRun φ x u) (h4 : 4 ≤ u.t.round) (hu : u.upper.length = 32 * (u.t.d.ρ.T - u.i)) :
    keygen.KeyGen.secret x ⦃ v => bytes v.val = u.deal φ "root" [0, 0] ++ u.lower ++ u.upper ++ u.deal φ "seed" u.U ++ le 1 u.kept ∧
      v.length = 32 * (u.t.d.ρ.T + 1) + 1 ⦄ := by
  unfold keygen.KeyGen.secret keygen.KeyGen.row
  have := usize_big; have hT := h.t.T; have hi := h.i; have et := h.t.d.row.t; have hl := h.lower.2 h4
  simp only [bind_tc_ok, whole, wipe.Wiped.new]
  refine spec_bind (box_len_spec _ (by omega)) fun n _ => spec_bind (own_root_spec C h) fun w hw => ?_
  refine spec_bind (extend_bytes (x := []) rfl (arr_bytes hw) (by simp)) fun v1 h1 => ?_
  refine spec_bind (extend_bytes h1 (deref_bytes h.lower.1) (by simp; omega)) fun v2 h2 => ?_
  refine spec_bind (extend_bytes h2 (deref_bytes h.upper) (by simp; omega)) fun v3 h3 => spec_bind (piece_seed_spec C h) fun s hs => ?_
  refine spec_bind (extend_bytes h3 (arr_bytes hs) (by simp; omega)) fun v4 h4 => ?_
  have l : v4.val.length = 32 * (u.t.d.ρ.T + 1) := by rw [length_of h4]; simp; omega
  step as ⟨v, hv⟩
  exact ⟨by rw [hv, bytes_append, h4, ← h.kept, le_one]; rfl, by simp [hv, l]⟩
theorem certify_spec (C : Computes φ) (h : IsRun φ x u) (h5 : u.t.round = 5) (hu : u.upper.length = 32 * (u.t.d.ρ.T - u.i)) :
    keygen.KeyGen.certify x ⦃ (Gives (fun m z => z = .certified (u.mark φ) (bytes m.val)) · (u.certify φ)) ⦄ := by
  unfold keygen.KeyGen.certify Run.certify
  have hT := h.t.T; have hi := h.i
  have hp := deref_bytes h.t.pub.1
  refine spec_bind (view_spec h.t) fun a ha => ?_
  refine spec_bind (made_new_spec C h.t.d a _ ((length_of hp).trans (h.t.pub.2.trans (if_pos h5)))) fun r hr => ?_
  rw [ha, hp] at hr
  refine try_then hr (fun _ => residual_err _) fun y g eg ⟨hg, eρ⟩ => spec_bind (secret_spec' C h (by omega) hu) fun s ⟨hs, ls⟩ => ?_
  have gid := hg.group.names.2.1
  have ls' : s.deref.length = 32 * (u.t.d.ρ.T + 1) + 1 := by simpa using ls
  refine spec_bind (close_box_spec C x.seed y.g.gid x.i _ (by omega)) fun box ⟨hb, lb⟩ => ?_
  rw [deref_bytes hs, h.seed, gid, hi.1] at hb
  have lb' : box.deref.length = 32 * (u.t.d.ρ.T + 1) + 1 + 64 := by rw [← ls', ← lb]; simp
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (open_box_spec C x.seed y.g.gid x.i _ (by omega)) fun r hr => ?_
  rw [deref_bytes hb, h.seed, gid, hi.1] at hr
  refine try_then hr (fun _ => residual_err _) fun o O _ ⟨ho, lo⟩ => ?_
  refine spec_bind (load_spec C hg x.i (by rw [eρ]; omega) _ (by rw [eρ]; simp at lo lb' ⊢; omega)) fun r hr => ?_
  rw [deref_bytes ho, hi.1] at hr
  refine try_then hr (fun _ => residual_err _) fun _ _ _ _ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (draw_spec h "sig" (by decide) (by decide)) fun f hf => spec_bind (secret_spec C hf.1 _) fun rnd hr => ?_
  have hr : bytes rnd.val = u.draw φ "sig" [] 32 := hr
  refine spec_bind (certified_spec C y.g.gid x.i _ (by omega)) fun c hc => ?_
  rw [deref_bytes hb, gid, hi.1] at hc
  refine spec_bind (identity_sign_spec C x.seed _ "certify" ⟨by decide, by decide⟩ _ rnd) fun r hs => ?_
  rw [h.seed, arr_bytes hc, hr] at hs
  refine try_then hs (fun _ => residual_err _) fun sig S _ ⟨hS, lS⟩ => ?_
  refine spec_bind (join_bytes (deref_bytes hb) (deref_bytes hS) (by
    rw [← length_of (deref_bytes hb), ← length_of hS, show sig.val.length = 4627 from lS]; simp at lb' ⊢; omega)) fun m hm => ?_
  exact (spec_ok _).2 (congrArg _ hm.symm)
theorem reply_spec (C : Computes φ) (h : Waits φ x u) (b : Slice U8) :
    keygen.KeyGen.reply x b ⦃ (Gives (runs φ).next · (u.reply φ (bytes b.val))) ⦄ := by
  obtain ⟨h, g⟩ := h
  unfold keygen.KeyGen.reply Run.reply
  rw [g.passes, bind_tc_ok]
  refine then_ok ?_
  refine spec_bind (take_spec C h.1 h.2.1 b) fun ⟨r, y⟩ hr => try_then hr (fun _ => residual_err _) fun _ v _ ⟨hv, e1, e2, e3, e4, sm⟩ => ?_
  replace sm := sm h.2.2.2
  have e := hv.t.round.1; have := h.1.t.round; have := h.2.1
  have up (c : 4 ≤ v.t.round) : v.upper.length = 32 * (v.t.d.ρ.T - v.i) := by rw [e2, e3, e4]; exact h.2.2.1 (by omega)
  dsimp only
  split
  · next c =>
    have c : v.t.round = 5 := by scalar_tac
    simp only [c]
    refine spec_bind (certify_spec C hv c (up (by omega))) fun r hr => ?_
    rcases cases_of hr with ⟨m, _, rfl, ez, rfl⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
    · refine then_ok ?_
      simp only [wipe.Wiped.new, bind_tc_ok]
      exact spec_bind (mark_spec C hv) fun a ha => (spec_ok _).2 ⟨(spec_ok _).2 ha, vec_bytes (deref_bytes rfl)⟩
    · exact then_err (leave_spec rfl)
  split
  · next c =>
    have c : v.t.round = 3 := by scalar_tac
    simp only [c]
    exact spec_bind (waiting_spec C hv sm) fun k hk => search_spec C (x := { y with guard := k }) { hv with } c sm hk 0#u8 (by simp)
  split
  · next c =>
    have c : v.t.round = 2 := by scalar_tac
    simp only [c]
    refine spec_bind (second_spec C hv c sm) fun ⟨r, z⟩ hr => ?_
    rcases cases_of hr with ⟨m, _, rfl, ez, _, _, rfl, hw, hm⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
    exacts [then_ok (spec_bind (hold_spec C hw m hm) fun p hp => (spec_ok _).2 hp), then_err (leave_spec rfl)]
  · have c : v.t.round = 4 := by scalar_tac
    simp only [c]
    unfold keygen.KeyGen.fourth
    simp only [wipe.Wiped.new, bind_assoc, bind_tc_ok]
    refine spec_bind (opening_spec C hv (by omega)) fun w hw => spec_bind (vec_bytes (deref_bytes hw)) fun m hm => ?_
    refine spec_bind (vec_bytes (deref_bytes hm)) fun m' hm' => ?_
    have hw : Ready φ { y with mine := m } { v with mine := v.opening φ } :=
      ⟨{ hv with mine := hm }, c.le, fun _ => up c.ge, sm.1, sm.2.1, by simp [Run.opening]⟩
    exact spec_bind (hold_spec C hw m' hm') fun p hp => (spec_ok _).2 hp

/-! ## Tallies -/
variable {y : keygen.Search} {s : Search}
/-- The tallies bear the label and follow one another from a to e. -/
def Chain (label : Bytes) : ℕ → List Tally → ℕ → Prop
  | a, [], e => a = e
  | a, t :: l, e => t.label = label ∧ t.start = a ∧ a ≤ t.stop ∧ Chain label t.stop l e
theorem tiles_iff (a : ℕ) (l : List Tally) : s.Tiles φ a l ↔ Chain (s.label φ) a l s.u.t.d.ρ.nc := by
  induction l generalizing a with
  | nil => rfl
  | cons t l ih => simp only [Search.Tiles, Chain, ih]
theorem chain_concat {label : Bytes} {a e : ℕ} {l : List Tally} {t : Tally} : Chain label a (l ++ [t]) e ↔
    ∃ m, Chain label a l m ∧ t.label = label ∧ t.start = m ∧ m ≤ t.stop ∧ t.stop = e := by
  induction l generalizing a with
  | nil => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | cons _ l ih => simp only [List.cons_append, Chain, ih, and_assoc, exists_and_left]
theorem chain_sum {label : Bytes} {a e : ℕ} {l : List Tally} (h : Chain label a l e) :
    (∀ t ∈ l, t.label = label) ∧ a + (l.map fun t => t.stop - t.start).sum = e := by
  induction l generalizing a with
  | nil => exact ⟨by simp, h⟩
  | cons t l ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have := ih h4
    exact ⟨by simpa using ⟨h1, this.1⟩, by simp; omega⟩
theorem tile_spec (v : Slice check.Tally) {l : List Tally} (hv : List.Forall₂ IsTally v.val l) (label : Array U8 64#usize) (e : U64) :
    keygen.tile v label e ⦃ r => (r = true ↔ Chain (bytes label.val) 0 l e.val) ⦄ := by
  unfold keygen.tile keygen.tile_loop
  have n := hv.length_eq
  refine spec_bind (Pₘ := fun z : U64 × Bool => ∀ m, (z.2 = true ∧ z.1.val = m) ↔ Chain (bytes label.val) 0 l m) ?_ fun ⟨a, b⟩ hz => ?_
  · refine index_loop _ (fun k (z : U64 × Bool) => ∀ m, (z.2 = true ∧ z.1.val = m) ↔ Chain (bytes label.val) 0 (l.take k) m) _ _ _ _
      (by simp) (by simp [Chain]) ?_ ?_
    · rintro i it it' ⟨a, b⟩ hi en hz
      have hi : i.val < v.val.length := by simpa using hi
      unfold nextOf at en
      simp only [keygen.tile_loop.body, en, bind_tc_ok]
      step as ⟨t, ht⟩
      have ht' : IsTally t l[i.val] := ht ▸ (List.forall₂_iff_get.1 hv).2 i.val hi (by omega)
      refine spec_bind (Pₘ := fun c => c = true ↔ l[i.val].label = bytes label.val ∧ l[i.val].start = a.val ∧ a.val ≤ l[i.val].stop) ?_
        fun c hc => ?_
      · unfold keygen.follows
        rw [array_eq, bind_tc_ok, ← ht'.1, ← ht'.2.1, ← ht'.2.2.1, bytes_inj]
        by_cases c1 : t.label = label
        · by_cases c2 : t.from = a <;> simp [c1, c2, UScalar.eq_equiv]
          intro c; exact absurd (UScalar.eq_of_val_eq c) c2
        · have : t.label.val ≠ label.val := fun e => c1 (Std.Array.ext _ _ e)
          simp [c1, this]
      step as ⟨t1, ht1⟩
      refine ⟨_, rfl, fun m => ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), chain_concat, Bool.and_eq_true, hc, ht1, ← ht, ht'.2.2.1]
      dsimp only at hz
      exact ⟨fun ⟨⟨b1, b2, b3, b4⟩, b5⟩ => ⟨_, (hz _).1 ⟨b1, rfl⟩, b2, b3, b4, b5⟩,
        fun ⟨k, b1, b2, b3, b4, b5⟩ => by obtain ⟨c1, rfl⟩ := (hz k).2 b1; exact ⟨⟨c1, b2, b3, b4⟩, b5⟩⟩
    · rintro it it' ⟨a, b⟩ en hz
      unfold nextOf at en
      simp only [keygen.tile_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at hz⟩
  · have := hz e.val
    dsimp only at this
    show (if b = true then ok (decide (a = e)) else ok false) ⦃ _ ⦄
    split <;> rename_i c
    · exact (spec_ok _).2 (by rw [← this]; simp [c, UScalar.eq_equiv])
    · exact (spec_ok _).2 (by rw [← this]; simp [c])
theorem samples_spec (h : IsSearch φ y s) : keygen.Search.samples y ⦃ (·.val = s.u.t.d.ρ.nc) ⦄ := by
  unfold keygen.Search.samples keygen.KeyGen.row
  rw [bind_tc_ok]; exact (spec_ok _).2 h.run.1.t.d.row.nc
theorem part_spec' (C : Computes φ) (h : IsSearch φ y s) (a e : U64) : keygen.Search.part y a e ⦃ (IsTally · (Search.part φ s a.val e.val)) ⦄ := by
  unfold keygen.Search.part Search.part
  refine spec_bind (samples_spec h) fun n hn => ?_
  step as ⟨e', he⟩
  step as ⟨a', ha⟩
  have he : e'.val = min e.val s.u.t.d.ρ.nc := by rw [he, ← hn]; simp
  have ha : a'.val = min a.val e'.val := by rw [ha]; simp
  have := sampled_part_spec C h.sampled h.tables a' e' (by omega)
  rwa [ha, he] at this
theorem finish_spec (C : Computes φ) (h : IsSearch φ y s) (v : alloc.vec.Vec check.Tally) {l} (hv : List.Forall₂ IsTally v.val l)
    (hρ : ∀ t ∈ l, t.label = s.label φ → t.ρ = s.u.t.d.ρ) : keygen.Search.finish y v ⦃ (Gives (runs φ).next · (s.finish φ l)) ⦄ := by
  unfold keygen.Search.finish Search.finish keygen.KeyGen.row
  rw [h.guard.passes, bind_tc_ok]
  refine then_ok ?_
  have hv' : List.Forall₂ IsTally v.deref.val l := (deref_val v).symm ▸ hv
  refine spec_bind (samples_spec h) fun n hn => spec_bind (tile_spec _ hv' y.label n) fun b hb => ?_
  rw [h.label, hn] at hb
  split
  swap
  · next c => rw [need_neg (mt (tiles_iff ..).1 (mt hb.2 c))]; exact (spec_ok _).2 rfl
  next c =>
  have ch := chain_sum (hb.1 c)
  rw [need_pos ((tiles_iff ..).2 (hb.1 c)), ok_bind]
  simp only [bind_tc_ok, ct.open]
  refine spec_bind (check_passes_spec h.run.1.t.d.row _ hv' (fun t ht => hρ t ht (ch.1 t ht)) (by omega)) fun p hp => ?_
  split <;> rename_i c
  · rw [if_pos (hp.1 c), ← h.r.1]
    exact third_spec C h.run.1 h.run.2 h.small y.r _ ((deref_val y.x).symm ▸ h.piece.1) h.piece.2
  · rw [if_neg (mt hp.2 c)]
    have := h.r
    step as ⟨r, hr⟩
    have := search_spec C h.run.1 h.run.2 h.small h.guard r (by omega)
    rwa [hr, h.r.1] at this
theorem guard_refuses (x : keygen.KeyGen) (b k) (hk : x.waiting = ok k) (ne : k ≠ x.guard) : x.reply b = ok (.Err .Fault) := by
  unfold keygen.KeyGen.reply
  rw [guarded_of hk, if_neg ne, bind_tc_ok, branch_err, bind_tc_ok]; exact residual_err _
theorem search_refuses (x : keygen.Search) (v k) (hk : x.run.waiting = ok k) (ne : k ≠ x.run.guard) : x.finish v = ok (.Err .Fault) := by
  unfold keygen.Search.finish
  rw [guarded_of hk, if_neg ne, bind_tc_ok, branch_err, bind_tc_ok]; exact residual_err _
end Refine.RimeEarned.FixedSet.Keygen
