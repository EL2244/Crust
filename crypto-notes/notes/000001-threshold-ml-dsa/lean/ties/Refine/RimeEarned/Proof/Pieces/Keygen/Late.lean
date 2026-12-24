import Refine.RimeEarned.Proof.Pieces.Keygen.Start
import Refine.RimeEarned.Proof.Pieces.Keygen.Second
import Refine.RimeEarned.Proof.Pieces.Keygen.Third
import Refine.RimeEarned.Proof.Pieces.Keygen.Fifth
import Refine.RimeEarned.Proof.Pieces.Keygen.Close
/-! # Replies, the search and the certification -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {bx : transcript.Transcript} {t : Board} {y : keygen.KeyGen} {u : Run}

theorem certify_spec (C : Computes φ) (r : IsRun φ 7 y u) (hr : u.t.round = 8) (hg : IsGroup gx g) {s : Shares} (drawn)
    (hd : bytes drawn.val = s.drawn φ g.ρ u.i u.seed g.gid) : keygen.KeyGen.certify y gx drawn ⦃ (Gives IsCertified · (u.certify φ g s)) ⦄ := by
  obtain ⟨rec, len, -⟩ := r.board.record (by omega)
  obtain ⟨fst, -⟩ := r.board.first (by omega)
  have hl' := r.held_le; have pl := Rec.places r.board.row
  unfold keygen.KeyGen.certify Run.certify
  simp only [bind_tc_ok, wipe.Wiped.new, lift]
  have ls : (alloc.vec.Vec.deref y.seeds).length = 32 * u.held.length := by
    show (alloc.vec.Vec.deref y.seeds).val.length = _; rw [deref_val, r.lens.2]
  refine spec_bind (close_box_spec C hg _ _ _ _ (by omega)) fun bx ⟨lb, hbx⟩ => ?_
  rw [r.seed, r.party.1, fst, deref_val, r.common (by norm_num)] at hbx
  have lb' := length_of hbx
  have lb : bx.val.length = 32 * u.held.length + 64 := ls ▸ lb
  have ld := arr_length hd; have lf := arr_length fst
  have lr : (u.t.record φ).length ≤ 2 ^ 13 := by omega
  simp only [UScalar.ofNatCore_val_eq] at ld lf
  refine spec_bind (join_bytes (deref_bytes hbx) (arr_bytes hd) (by omega)) fun v1 e1 => ?_
  refine spec_bind (join_bytes (deref_bytes rec) (arr_bytes fst) (by omega)) fun v2 e2 => ?_
  refine spec_bind (join_bytes (deref_bytes e2) (deref_bytes e1) (by simp only [List.length_append]; omega)) fun v3 e3 => ?_
  refine spec_bind (mark_spec C r.pledge r.board.round.1) fun mk hmk => ?_
  refine spec_bind (entry_spec C r.toCore _ (b := []) rfl (by simp)) fun ⟨r4, y2⟩ ⟨_, h4⟩ => try_then h4 (fun _ => residual_err _) ?_
  rintro m ⟨u2, ms⟩ - ⟨hm, -⟩
  refine (spec_ok _).2 ⟨(spec_ok _).2 hg.names.2.1, (spec_ok _).2 hmk, (spec_ok _).2 ?_, vec_bytes (deref_bytes hm)⟩
  rw [deref_val, e3]; simp only [List.append_assoc]
theorem eighth_spec (C : Computes φ) (h : IsRun φ 7 y u) (hr : u.t.round = 8) (gd : Sealed y) :
    keygen.KeyGen.eighth y ⦃ (Gives ((runs φ).next φ) · (u.eighth φ)) ⦄ := by
  obtain ⟨rec, len, -⟩ := h.board.record (by omega)
  obtain ⟨-, salt, -⟩ := h.board.fourth (by omega)
  unfold keygen.KeyGen.eighth Run.eighth
  refine spec_bind (read_record_spec C h.board.d _ (by rw [← len]; exact (length_of (deref_bytes rec)))) fun r hg => ?_
  rw [deref_bytes rec] at hg
  refine try_then hg (fun _ => residual_err _) fun gx g eg hgx => ?_
  have er := Rec.group_row eg
  have hx : IsRow gx.row g.ρ := .of hgx.row (er ▸ h.board.d.row.kind)
  have gi := hgx.names.2.1
  have sd := h.common (by norm_num)
  refine spec_bind (shares_spec C hx _ y.i (by rw [er, h.party.1]; exact h.party.2) _ _
    (by show (alloc.vec.Vec.deref y.seeds).val.length = _; rw [deref_val, h.lens.2, er, h.party.1]; rfl)) fun r hs => ?_
  rw [gi, salt, h.party.1, deref_val, sd, h.seed] at hs
  refine try_then hs (fun _ => residual_err _) fun ⟨sx, dr⟩ s _ ⟨hsx, hdr⟩ => ?_
  show (if gx.row.nc = 0#u64 then _ else _ : Result _) ⦃ _ ⦄
  have nc := hx.nc
  split_ifs with c d d
  · rw [map_eq_pure_bind]
    exact spec_bind (certify_spec C h hr hgx dr hdr) fun r hc => try_then hc (fun _ => residual_err _) fun _ _ _ k => (spec_ok _).2 k
  · exact absurd (by rw [← nc, c]; rfl) d
  · exact absurd (UScalar.eq_of_val_eq (show gx.row.nc.val = (0#u64).val from nc.trans d)) c
  · exact spec_bind (sampled_new_spec C (z := ⟨u, g, s⟩) hx d _ _ _ gi h.party.1 hsx) fun sm hsm => (spec_ok _).2 ⟨h, hr, hgx, hsm, hdr, gd⟩
/-- The body of the open round. -/
def bodyOf (φ : Fns) (u : Run) : Except Why (Run × Bytes) :=
  match u.t.round with
  | 2 => pure (u.second φ)
  | 3 => pure (u.third φ)
  | 4 => do need u.Agrees .nobody; pure (u, u.draw φ "coin" 0)
  | 5 => u.fifth φ
  | 6 => pure (u, [])
  | _ => pure (u, u.opening)
theorem body_spec (C : Computes φ) (h : IsRun φ (u.t.round - 1) y u) (hr : 2 ≤ u.t.round ∧ u.t.round ≤ 7) (v : Slice transcript.Entry)
    (hv : IsClosed u.t v.val) : keygen.KeyGen.body y v ⦃ r y' => Gives (Makes φ u.t.round u y') r (bodyOf φ u) ⦄ := by
  have e := h.board.round.1
  have up {k k'} (h : IsRun φ k y u) (a : 3 ≤ k) (b : 5 ≤ k' → 5 ≤ k) : IsRun φ k' y u :=
    ⟨h.toCore, h.pairs, fun i hi _ => h.seeds i hi (.inl a), ⟨h.opening.1, fun c => h.opening.2 (b c)⟩, h.mine, h.pledge⟩
  unfold keygen.KeyGen.body bodyOf
  obtain c | c | c | c | c | c : u.t.round = 2 ∨ u.t.round = 3 ∨ u.t.round = 4 ∨ u.t.round = 5 ∨ u.t.round = 6 ∨ u.t.round = 7 := by omega
  all_goals rw [c] at e h ⊢
  · rw [show y.run.round = 2#u8 from UScalar.eq_of_val_eq e]
    exact spec_bind (second_spec C h c v hv) fun ⟨b, y'⟩ m => (spec_ok _).2 m
  · rw [show y.run.round = 3#u8 from UScalar.eq_of_val_eq e]
    exact spec_bind (third_spec C h c v hv) fun ⟨b, y'⟩ m => (spec_ok _).2 m
  · rw [show y.run.round = 4#u8 from UScalar.eq_of_val_eq e]
    refine spec_bind (fourth_spec C h.toCore c v hv) fun r m => (spec_ok _).2 ?_
    rcases cases_of m with ⟨a, b, rfl, eb, hp⟩ | ⟨w, rfl, eb⟩ <;> simp only [eb]
    · exact ⟨hp, by simp [Run.draw], up h le_rfl (by omega), rfl⟩
    · rfl
  · rw [show y.run.round = 5#u8 from UScalar.eq_of_val_eq e]
    exact fifth_spec C h c
  · rw [show y.run.round = 6#u8 from UScalar.eq_of_val_eq e]
    exact (spec_ok _).2 ⟨rfl, by simp, up h (by omega) (by omega), rfl⟩
  · rw [show y.run.round = 7#u8 from UScalar.eq_of_val_eq e]
    have := h.opening.2 (by omega)
    exact spec_bind (vec_bytes (deref_bytes h.opening.1)) fun r m => (spec_ok _).2 ⟨m, by have := h.board.k; show u.opening.length ≤ _; omega,
      up h (by omega) (by omega), rfl⟩
theorem heard_spec (C : Computes φ) (h : IsRun φ u.t.round y u) (b : Slice U8) :
    keygen.KeyGen.heard y b ⦃ (Gives (fun v e => IsEntries u.t v.val e) · (u.heard φ (bytes b.val))) ⦄ := by
  unfold keygen.KeyGen.heard Run.heard
  refine spec_bind (entries_spec h.board b) fun r he => try_then he (fun _ => residual_err _) fun v e _ hv => ?_
  obtain ⟨p1, p2, p3⟩ := h.party
  have lv := hv.1
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨w, hw⟩
  have ew : bytes w.body.val = (e u.i).1 := by
    have := (hv.2 i1.val (by omega)).1
    rwa [← hw, show i1.val + 1 = u.i by omega] at this
  refine spec_bind (same_bytes (deref_bytes ew) (deref_bytes h.mine)) fun b1 hb => ?_
  split_ifs with c
  swap
  · rw [need_neg fun x => c (hb.2 x.1)]; exact (spec_ok _).2 rfl
  refine spec_bind (all_signed_spec (e := e) C h.board (by rw [deref_val]; exact hv)) fun b2 h2 => ?_
  split_ifs with c2
  · rw [need_pos ⟨hb.1 c, h2.1 c2⟩]; exact (spec_ok _).2 hv
  · rw [need_neg fun x => c2 (h2.2 x.2)]; exact (spec_ok _).2 rfl
theorem sound_spec (C : Computes φ) (h : Core φ y u) (hm : Same y.mine u.mine) (hl : u.t.round = 7 → 736 * u.t.d.ρ.k ≤ u.mine.length) :
    keygen.KeyGen.sound y ⦃ (Gives (fun _ _ => True) · (u.sound φ)) ⦄ := by
  unfold keygen.KeyGen.sound Run.sound
  refine spec_bind (passes_spec C h.board y.i (by rw [h.party.1]; exact h.party.2) _ (by rw [deref_bytes hm]; exact hl)) fun c hc => ?_
  rw [h.party.1, deref_bytes hm] at hc
  split_ifs with d
  · rw [need_pos (hc.1 d)]; exact (spec_ok _).2 trivial
  · rw [need_neg (mt hc.2 d)]; exact (spec_ok _).2 rfl
theorem reply_spec (C : Computes φ) (h : IsRun φ u.t.round y u) (hr : u.t.round ≤ 7 ∧ (u.t.round = 7 → 736 * u.t.d.ρ.k ≤ u.mine.length) ∧ Sealed y)
    (b : Slice U8) : keygen.KeyGen.reply y b ⦃ (Gives ((runs φ).next φ) · (u.reply φ (bytes b.val))) ⦄ := by
  unfold keygen.KeyGen.reply Run.reply
  rw [guarded_eq hr.2.2, if_pos rfl, bind_tc_ok, branch_ok, bind_tc_ok]
  refine spec_bind (sound_spec C h.toCore h.mine hr.2.1) fun r0 h0 => try_then h0 (fun _ => residual_err _) fun _ _ _ _ => ?_
  refine spec_bind (heard_spec C h b) fun r he => ?_
  rcases cases_of he with ⟨v, e, rfl, ee, hv⟩ | ⟨w, rfl, ee⟩ <;> rw [ee]
  swap; · exact (spec_ok _).2 ⟨⟨h, hr⟩, rfl⟩
  dsimp only
  unfold Run.step
  replace hr := hr.1
  refine spec_bind (close_spec (e := e) C h.board (by omega) b _ (by rw [deref_val]; exact hv)) fun ⟨r1, t1⟩ ⟨hc, _⟩ => ?_
  refine try_then hc (fun _ => residual_err _) fun _ t _ ⟨hb', cl, ed, er⟩ => ?_
  have h' := h.board' hb' ed
  have e8 := hb'.round.1
  have r1 := h.board.round.2.1
  dsimp only
  split_ifs with d d' d'
  · exact spec_bind (seal_spec C h'.toCore) fun w hw => eighth_spec C (IsRun.sealed (by rwa [show u.t.round = 7 by omega] at h') w) d' hw
  · exact absurd (by rw [← e8, d]; rfl) d'
  · exact absurd (UScalar.eq_of_val_eq (show t1.round.val = (8#u8).val from e8.trans d')) d
  refine spec_mono (P₀ := (Gives ((runs φ).next φ) · (bodyOf φ { u with t := t } >>= fun x => Run.send φ x.1 x.2))) ?_ fun r hr => (congrArg (Gives _ r) ?_).mp hr
  swap
  · unfold bodyOf
    dsimp only
    generalize t.round = n
    match n with
    | 4 => exact bind_assoc _ _ _
    | 0 | 1 | 2 | 3 | 5 | 6 | n + 7 => rfl
  refine spec_bind (body_spec (u := { u with t := t }) C (by rwa [show t.round - 1 = u.t.round by omega]) (by show 2 ≤ t.round ∧ t.round ≤ 7; omega)
    _ cl) fun ⟨r3, y1⟩ h3 => try_then h3 (fun _ => residual_err _) fun body ⟨u1, bd⟩ eb ⟨m1, m2, m3, m4⟩ => ?_
  unfold Run.send
  refine spec_bind (entry_spec C m3.toCore body m1 m2) fun ⟨r4, y2⟩ ⟨ey, h4⟩ => try_then h4 (fun _ => residual_err _) ?_
  rintro m ⟨u2, ms⟩ - ⟨hm, rfl⟩
  subst ey
  dsimp only at m3 m4
  have rt : u1.t.round = t.round := by rw [m4]
  have run : IsRun φ t.round { y1 with mine := body } { u1 with mine := bd } :=
    ⟨⟨m3.board, m3.seed, m3.party, m3.root, m3.held, m3.lens⟩, m3.pairs, m3.seeds, m3.opening, m1, m3.pledge⟩
  have full : u1.t.round = 7 → 736 * u1.t.d.ρ.k ≤ bd.length := fun c => by
    have c : t.round = 7 := rt.symm.trans c
    unfold bodyOf at eb
    dsimp only at eb
    rw [c] at eb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj eb)
    exact (Nat.le_add_right _ _).trans (h'.opening.2 (by omega)).ge
  refine spec_bind (sound_spec C run.toCore run.mine full) fun r5 h5 => try_then h5 (fun _ => residual_err _) fun _ _ _ _ => ?_
  exact spec_bind (seal_spec C run.toCore) fun w hw => (spec_ok _).2 (pending_of (u := { u1 with mine := bd }) C
    (by show IsRun φ u1.t.round _ _; rw [rt]; exact run.sealed w) ⟨by show u1.t.round ≤ 7; omega, full, hw⟩ hm)
variable {z : keygen.Search} {s : Search}
theorem samples_spec (h : IsSearch φ z s) : keygen.Search.samples z ⦃ (·.val = s.g.ρ.nc) ⦄ := (spec_ok _).2 h.group.row.nc
theorem search_part_spec (C : Computes φ) (h : IsSearch φ z s) (a e : U64) : keygen.Search.part z a e ⦃ (IsTally φ · (s.part a.val e.val)) ⦄ := by
  unfold keygen.Search.part Search.part
  refine spec_bind (samples_spec h) fun n hn => ?_
  step as ⟨e1, h1⟩
  step as ⟨a1, h2⟩
  have h1 : e1.val = min e.val s.g.ρ.nc := by rw [h1, ← hn]; simp
  have h2 : a1.val = min a.val e1.val := by rw [h2]; simp
  have := sampled_part_spec C h.sampled h.group.tables.2.2.2.1 a1 e1 (by omega)
  rwa [h2, h1] at this
theorem finish_spec (C : Computes φ) (h : IsSearch φ z s) (v : alloc.vec.Vec check.Tally) {l} (hv : List.Forall₂ (IsTally φ) v.val l)
    (hl : ∀ t ∈ l, t.s.label φ = s.label φ → t.s = s) : keygen.Search.finish z v ⦃ (Gives IsCertified · (s.finish φ l)) ⦄ := by
  have hv' : List.Forall₂ (IsTally φ) v.deref.val l := by rwa [deref_val]
  unfold keygen.Search.finish Search.finish
  rw [guarded_eq h.guard, if_pos rfl, bind_tc_ok, branch_ok, bind_tc_ok]
  refine spec_bind (tiled_spec C h.sampled _ hv') fun b hb => ?_
  split_ifs with c
  swap
  · rw [need_neg (mt hb.2 c)]; exact (spec_ok _).2 rfl
  rw [need_pos (hb.1 c), ok_bind]
  refine spec_bind (check_passes_spec C h.sampled _ hv' (hb.1 c) hl) fun b1 h1 => ?_
  simp only [ct.open, bind_tc_ok]
  split_ifs with d
  swap
  · rw [need_neg (mt h1.2 d)]; exact (spec_ok _).2 rfl
  rw [need_pos (h1.1 d), ok_bind]
  exact certify_spec C h.run h.round h.group _ h.drawn
theorem guard_refuses (x : keygen.KeyGen) (b k) (e : x.waiting = ok k) (ne : k ≠ x.guard) : x.reply b = ok (.Err .Fault) := by
  unfold keygen.KeyGen.reply
  rw [guarded_eq e, if_neg ne, bind_tc_ok, branch_err, bind_tc_ok]; exact residual_err _
theorem search_refuses (x : keygen.Search) (v k) (e : x.run.waiting = ok k) (ne : k ≠ x.run.guard) : x.finish v = ok (.Err .Fault) := by
  unfold keygen.Search.finish
  rw [guarded_eq e, if_neg ne, bind_tc_ok, branch_err, bind_tc_ok]; exact residual_err _
end Refine.RimeEarned.Pieces.Keygen
