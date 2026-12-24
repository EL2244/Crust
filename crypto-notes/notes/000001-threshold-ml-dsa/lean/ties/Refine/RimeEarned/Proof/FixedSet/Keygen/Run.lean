import Refine.RimeEarned.Proof.FixedSet.Keygen.Relay
import Refine.RimeEarned.Proof.FixedSet.Check
import Refine.RimeEarned.Proof.Fit
import Refine.RimeEarned.Proof.Rows.Calls
/-! # A party's run: its reading, its draws, and rounds 1 and 2 -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns}

structure IsRun (φ : Fns) (x : keygen.KeyGen) (u : Run) : Prop where
  (t : IsBoard φ x.run u.t) (seed : bytes x.seed.val = u.seed) (i : x.i.val = u.i ∧ 1 ≤ u.i ∧ u.i ≤ u.t.d.ρ.T)
  (root : bytes x.root.val = u.run) (role : bytes x.role.val = u.role) (dz : bytes x.dz.val = u.dz)
  (lower : Same x.lower u.lower ∧ (4 ≤ u.t.round → u.lower.length = 32 * (u.i - 1))) (upper : Same x.upper u.upper)
  (kept : x.kept.val = u.kept) (mine : Same x.mine u.mine) (first : Same x.first u.first ∧ u.first.length ≤ 2 ^ 20)
/-- The lists that the guard reads are short, and the guard is current. -/
def Small (u : Run) : Prop := u.lower.length ≤ 2 ^ 20 ∧ u.upper.length ≤ 2 ^ 20 ∧ u.mine.length ≤ 2 ^ 20
def Guarded (x : keygen.KeyGen) : Prop := keygen.KeyGen.waiting x = ok x.guard
/-- A run whose message is formed, and a run that waits for a reply. -/
def Ready (φ : Fns) (x : keygen.KeyGen) (u : Run) : Prop :=
  IsRun φ x u ∧ u.t.round ≤ 4 ∧ (3 ≤ u.t.round → u.upper.length = 32 * (u.t.d.ρ.T - u.i)) ∧ Small u
def Waits (φ : Fns) (x : keygen.KeyGen) (u : Run) : Prop := Ready φ x u ∧ Guarded x
structure IsSearch (φ : Fns) (x : keygen.Search) (s : Search) : Prop where
  (run : IsRun φ x.run s.u ∧ s.u.t.round = 3) (r : x.r.val = s.r ∧ s.r < 64)
  (piece : Holds (s.u.t.d.ρ.l + s.u.t.d.ρ.k) x.x.val s.x ∧ Within (256 * (s.u.t.d.ρ.l + s.u.t.d.ρ.k)) (2 ^ 19) s.x)
  (label : bytes x.label.val = s.label φ) (sampled : IsSampled x.sampled s.u.t.d.ρ s.x (s.u.key φ) (s.label φ))
  (tables : spectrum.Tables.new = ok x.tables) (small : Small s.u) (guard : Guarded x.run)
abbrev runs (φ : Fns) : Runs := ⟨Waits φ, IsSearch φ, IsTally, fun x t => IsBoard φ x.run t⟩
variable {x : keygen.KeyGen} {u : Run}

theorem pair_secret_spec (C : Computes φ) (key view) (i j : U16) {s : Slice U8} {ct : Bytes} (hs : bytes s.val = ct) (hl : ct.length ≤ 2 ^ 20) :
    keygen.pair_secret key view i j s ⦃ a => bytes a.val = pairSecret φ (bytes key.val) (bytes view.val) i.val j.val ct ⦄ := by
  unfold keygen.pair_secret
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_short "pair" (by decide) (by decide)) fun f h0 => ?_
  refine spec_bind (part_short h0 (arr_bytes rfl) (by simp)) fun f h1 => spec_bind (part_short h1 (arr_bytes rfl) (by simp)) fun f h2 => ?_
  refine spec_bind (word_short h2 i rfl) fun f h3 => spec_bind (word_short h3 j rfl) fun f h4 => ?_
  exact spec_bind (part_short h4 hs hl) fun f h5 => secret_spec C h5.1 _
theorem tag_spec (C : Computes φ) (ps) : keygen.tag ps ⦃ a => bytes a.val = tag φ (bytes ps.val) ⦄ := by
  unfold keygen.tag
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_short "tag" (by decide) (by decide)) fun f h0 => ?_
  refine spec_bind (part_short h0 (arr_bytes rfl) (by simp)) fun f h1 => ?_
  exact spec_bind (part_short h1 empty_bytes (by simp)) fun f h2 => public_spec C h2.1 _
theorem pair_key_spec (C : Computes φ) {set P} (hs : Mldsa.par set = P) (ps) :
    keygen.pair_key set ps ⦃ a => bytes a.val = pairKey φ P (bytes ps.val) ⦄ := by
  unfold keygen.pair_key
  simp only [lift, bind_tc_ok, whole]
  refine spec_bind (hk_short "give" (by decide) (by decide)) fun f h0 => ?_
  refine spec_bind (part_short h0 (arr_bytes rfl) (by simp)) fun f h1 => spec_bind (secret_spec C h1.1 _) fun a ha => ?_
  refine spec_bind (hr_short hs "dkg/pairkey" (by decide) (by decide)) fun f h2 => ?_
  exact spec_bind (part_short h2 (arr_bytes ha) (by rw [arr_length ha]; simp)) fun f h3 => secret_spec C h3.1 _
theorem draw_spec (h : IsRun φ x u) {s : Slice U8} (title : String) (hs : bytes s.val = ascii title) (hl : s.length ≤ 40) :
    keygen.KeyGen.draw x s ⦃ f => Short f (.hk "draw") [u.run, u.t.view, ascii title] ⦄ := by
  unfold keygen.KeyGen.draw
  simp only [lift, bind_tc_ok, whole]
  refine spec_bind (hk_short "draw" (by decide) (by decide)) fun f h0 => ?_
  refine spec_bind (part_short h0 (arr_bytes h.root) (by rw [arr_length h.root]; simp)) fun f h1 => spec_bind (view_spec h.t) fun a ha => ?_
  refine spec_bind (part_short h1 (arr_bytes ha) (by rw [arr_length ha]; simp)) fun f h2 => ?_
  exact part_short h2 hs (by rw [← length_of hs]; exact hl.trans (by norm_num))
theorem deal_spec (h : IsRun φ x u) {s y : Slice U8} (title : String) (hs : bytes s.val = ascii title) (hl : s.length ≤ 40) {b : Bytes}
    (hy : bytes y.val = b) (hb : b.length ≤ 2 ^ 20) : 
    keygen.KeyGen.deal x s y ⦃ f => Short f (.hr u.t.d.ρ.P "dkg/draw") [u.role, ascii title, b] ⦄ := by
  unfold keygen.KeyGen.deal keygen.KeyGen.row
  simp only [lift, bind_tc_ok, whole]
  refine spec_bind (hr_short h.t.d.row.set "dkg/draw" (by decide) (by decide)) fun f h0 => ?_
  refine spec_bind (part_short h0 (arr_bytes h.role) (by rw [arr_length h.role]; simp)) fun f h1 => ?_
  refine spec_bind (part_short h1 hs (by rw [← length_of hs]; exact hl.trans (by norm_num))) fun f h2 => part_short h2 hy hb
theorem coin_spec (C : Computes φ) (h : IsRun φ x u) : keygen.KeyGen.coin x ⦃ a => bytes a.val = u.deal φ "coin" [0, 0] ⦄ := by
  unfold keygen.KeyGen.coin
  simp only [lift, bind_tc_ok]
  exact spec_bind (deal_spec h "coin" (by decide) (by decide) (b := [0, 0]) (by decide) (by simp)) fun f hf => secret_spec C hf.1 _
theorem own_root_spec (C : Computes φ) (h : IsRun φ x u) : keygen.KeyGen.own_root x ⦃ a => bytes a.val = u.deal φ "root" [0, 0] ⦄ := by
  unfold keygen.KeyGen.own_root
  simp only [lift, bind_tc_ok]
  exact spec_bind (deal_spec h "root" (by decide) (by decide) (b := [0, 0]) (by decide) (by simp)) fun f hf => secret_spec C hf.1 _
theorem set_spec (h : IsRun φ x u) : keygen.KeyGen.set x ⦃ v => bytes v.val = u.U ∧ u.U.length ≤ 3 ⦄ := by
  unfold keygen.KeyGen.set keygen.KeyGen.row
  have := h.t.T; have := h.i; have e := h.t.d.row.t
  rw [bind_tc_ok]
  refine spec_mono (others_spec _ _ (by omega)) fun v hv => ?_
  rw [e, h.i.1] at hv
  exact ⟨hv.1, (length_of hv.1).symm.trans_le hv.2⟩
theorem piece_seed_spec (C : Computes φ) (h : IsRun φ x u) : keygen.KeyGen.piece_seed x ⦃ a => bytes a.val = u.deal φ "seed" u.U ⦄ := by
  unfold keygen.KeyGen.piece_seed
  simp only [lift, bind_tc_ok]
  refine spec_bind (set_spec h) fun v hv => ?_
  exact spec_bind (deal_spec h "seed" (by decide) (by decide) (deref_bytes hv.1) (by omega)) fun f hf => secret_spec C hf.1 _
theorem opening_spec (C : Computes φ) (h : IsRun φ x u) (h3 : 3 ≤ u.t.round) :
    keygen.KeyGen.opening x ⦃ v => bytes v.val = u.opening φ ⦄ := by
  unfold keygen.KeyGen.opening
  simp only [lift, bind_tc_ok]
  refine spec_bind (views_spec h.t.views.1 2#usize (by have := h.t.views.2; simp; omega)) fun a ha => ?_
  refine spec_bind (deal_spec h "opening" (by decide) (by decide) (arr_bytes ha) (by rw [arr_length ha]; simp)) fun f hf => ?_
  exact spec_mono (stream_spec C hf.1 _) fun v hv => hv.1
@[simp] theorem deal_length (title y n) : (u.deal φ title y n).length = n := HR_length ..
@[simp] theorem draw_length (title y n) : (u.draw φ title y n).length = n := HK_length ..
/-- The parties above i, as the code counts them. -/
theorem above_eq {a b : U16} (ha : a.val = u.i + 1) (hb : b.val = u.t.d.ρ.T + 1) : List.range' a.val (b.val - a.val) = u.above := by
  rw [ha, hb, Run.above]; congr 1; omega

/-! ## Round 1 -/
theorem first_entry_spec (C : Computes φ) (h : IsRun φ x u) : keygen.KeyGen.first_entry x ⦃ v => bytes v.val =
    u.draw φ "nonce" [] 32 ++ u.t.coinDigest φ u.i (u.deal φ "coin" [0, 0]) ++ u.above.flatMap (u.t.dealDigest φ u.i) ⦄ := by
  unfold keygen.KeyGen.first_entry keygen.KeyGen.put_deal_digests keygen.KeyGen.put_deal_digests_loop
  have := usize_big; have hT := h.t.T; have hi := h.i
  simp only [lift, bind_tc_ok, whole, wipe.Wiped.new]
  refine spec_bind (draw_spec h "nonce" (by decide) (by decide)) fun f hf => spec_bind (public_spec C hf.1 _) fun n hn => ?_
  refine spec_bind (t_spec h.t.d) fun T0 e0 => ?_
  step as ⟨c1, d1⟩
  step as ⟨c2, d2⟩
  refine spec_bind (extend_bytes (a := alloc.vec.Vec.with_capacity U8 c2) (x := []) rfl (arr_bytes hn) (by rw [arr_length hn]; simp)) fun o0 h0 => ?_
  refine spec_bind (coin_spec C h) fun w hw => spec_bind (coin_digest_spec C h.t.d x.i (arr_bytes hw) (by simp)) fun a ha => ?_
  have l1 := arr_length hn; have l2 := arr_length ha
  refine spec_bind (extend_bytes h0 (arr_bytes ha) (by rw [List.nil_append, l1, l2]; simp)) fun o ho => ?_
  rw [List.nil_append] at ho
  step as ⟨i, e1⟩
  refine spec_bind (t_spec h.t.d) fun T e2 => ?_
  step as ⟨i2, e3⟩
  refine spec_bind (append_loop _ (u.t.dealDigest φ u.i) _ _ _ ho (by omega) (fun j it it' o h1 h2 en ho => ?_)
    fun it it' o en => by simp only [keygen.KeyGen.put_deal_digests_loop.body, en, bind_tc_ok]; rfl) fun r hr => (spec_ok _).2 ?_
  · simp only [keygen.KeyGen.put_deal_digests_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (deal_digest_spec C h.t.d x.i j) fun d hd => ?_
    have : ((List.range' i.val (j.val - i.val)).flatMap (u.t.dealDigest φ u.i)).length = 64 * (j.val - i.val) :=
      flat_length fun _ _ _ => HR_length ..
    refine spec_bind (extend_bytes rfl (arr_bytes hd) (by
      rw [ho, List.length_append, List.length_append, this, l1, l2, arr_length hd]; simp; omega)) fun o' ho' => ?_
    exact (spec_ok _).2 ⟨_, rfl, hi.1 ▸ ho'⟩
  · rw [hr, above_eq (u := u) (by omega) (by omega), hi.1]; rfl
theorem mark_spec (C : Computes φ) (h : IsRun φ x u) : keygen.KeyGen.mark x ⦃ a => bytes a.val = u.mark φ ⦄ := by
  have := usize_big; have hr := h.t.round; have lf := length_of h.first.1; have := h.first.2
  unfold keygen.KeyGen.mark
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "mark" (by decide) (by decide)) fun f ⟨h0, l0⟩ => ?_
  have ld : x.first.deref.length = u.first.length := by simpa using lf
  refine spec_bind (part_spec h0 _ (by omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (part_spec h1 _ (by rw [l1]; show _ + 8 + 1 ≤ _; omega)) fun f2 ⟨h2, _⟩ => ?_
  refine spec_bind (public_spec C h2 _) fun a ha => (spec_ok _).2 ?_
  have c : (UScalar.cast .U8 x.run.round).val = u.t.round := by
    rw [UScalar.cast_val_eq, hr.1]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 8; omega)
  rw [ha, one_byte, c, deref_bytes h.first.1]; rfl
theorem fixed_any (t : transcript.Transcript) (h : t.views.val.length ≤ 2 ^ 10) : transcript.Transcript.fixed t ⦃ v =>
    bytes v.val = bytes t.d.pid.val ++ bytes t.rho.val ++ bytes t.sid.val ++ t.views.val.flatMap (bytes ·.val) ∧ v.val.length ≤ 2 ^ 20 ⦄ := by
  unfold transcript.Transcript.fixed transcript.Transcript.fixed_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (join_bytes (arr_bytes rfl) (arr_bytes rfl) (by simp)) fun v hv => ?_
  refine spec_bind (join_bytes (deref_bytes hv) (arr_bytes rfl) (by simp)) fun o ho => ?_
  have lo : o.val.length = 160 := (length_of ho).trans (by simp)
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => bytes y.val = bytes o.val ++ (t.views.val.take k).flatMap (bytes ·.val) ∧
    y.val.length = 160 + 64 * k) _ _ _ _ (by simp) ⟨by simp, lo⟩ ?_ ?_
  · rintro a it it' y ha en ⟨h1, h2⟩
    have ha : a.val < t.views.val.length := by simpa using ha
    unfold nextOf at en
    simp only [transcript.Transcript.fixed_loop.body, en, bind_tc_ok, lift]
    step as ⟨w, hw⟩
    refine spec_bind (extend_bytes rfl (arr_bytes rfl) (by simp [h2]; omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hz, h1, List.take_add_one, List.getElem?_eq_getElem ha, hw, Option.toList_some, List.flatMap_append, List.flatMap_singleton,
        List.append_assoc]
    · rw [length_of hz]; simp [h2]; omega
  · rintro it it' y en ⟨h1, h2⟩
    unfold nextOf at en
    simp only [transcript.Transcript.fixed_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, ho, List.take_of_length_le (by simp)], by simp at h2; omega⟩
theorem waiting_any (C : Computes φ) (x : keygen.KeyGen) (r : alloc.vec.Vec U8) (h1 : x.lower.length ≤ 2 ^ 20) (h2 : x.upper.length ≤ 2 ^ 20)
    (h3 : x.first.length ≤ 2 ^ 20) (h4 : x.mine.length ≤ 2 ^ 20) (h5 : x.run.views.length ≤ 2 ^ 10) (er : x.run.d.row.record = ok r)
    (lr : r.length ≤ 2 ^ 10) : x.waiting ⦃ (bytes ·.val = φ.H "guard" (guardParts x (bytes r.val)) 32) ⦄ := by
  have len {v : alloc.vec.Vec U8} (h : v.length ≤ 2 ^ 20) : (bytes v.val).length ≤ 2 ^ 20 := by rw [bytes_length]; exact h
  unfold keygen.KeyGen.waiting keygen.KeyGen.row
  simp only [lift, bind_tc_ok, whole, er]
  refine spec_bind (h_spec _ "guard" (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  have a0 : Short f (.h "guard") [] := ⟨a0, by simp [l0]⟩
  refine spec_bind (part_short a0 (arr_bytes rfl) (by simp)) fun f a1 => spec_bind (word_short a1 x.i rfl) fun f a2 => ?_
  refine spec_bind (word_short a2 x.run.round rfl) fun f a3 => spec_bind (part_short a3 (arr_bytes rfl) (by simp)) fun f a4 => ?_
  refine spec_bind (part_short a4 (arr_bytes rfl) (by simp)) fun f a5 => spec_bind (part_short a5 (arr_bytes rfl) (by simp)) fun f a6 => ?_
  refine spec_bind (part_short a6 (deref_bytes rfl) (len h1)) fun f a7 => spec_bind (part_short a7 (deref_bytes rfl) (len h2)) fun f a8 => ?_
  refine spec_bind (part_short a8 (one_byte x.kept) (by simp)) fun f a9 => spec_bind (part_short a9 (deref_bytes rfl) (len h3)) fun f b0 => ?_
  refine spec_bind (fixed_any _ h5) fun v hv => spec_bind (part_short b0 (deref_bytes hv.1) ((length_of hv.1).symm.trans_le hv.2)) fun f b1 => ?_
  refine spec_bind (part_short b1 (deref_bytes rfl) (len (lr.trans (by norm_num)))) fun f b2 => ?_
  exact spec_bind (part_short b2 (deref_bytes rfl) (len h4)) fun f b3 => secret_spec C b3.1 _
theorem waiting_spec (C : Computes φ) (h : IsRun φ x u) (hs : Small u) : x.waiting ⦃ k => Guarded { x with guard := k } ⦄ := by
  obtain ⟨r, er, hr⟩ := spec_imp_exists (record_spec h.t.d.row)
  have lv : x.run.views.val.length = u.t.round := by rw [← h.t.views.2, ← h.t.views.1]; simp [viewsOf]
  have := h.t.round
  obtain ⟨k, e, -⟩ := spec_imp_exists (waiting_any C x r ((length_of h.lower.1).trans_le hs.1) ((length_of h.upper).trans_le hs.2.1)
    ((length_of h.first.1).trans_le h.first.2) ((length_of h.mine).trans_le hs.2.2) (by show x.run.views.val.length ≤ _; omega) er hr.2)
  rw [e]; exact (spec_ok _).2 e
theorem guarded_of {k} (hk : x.waiting = ok k) : x.guarded = ok (if k = x.guard then .Ok () else .Err .Fault) := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (same_spec (Array.to_slice k) (Array.to_slice x.guard))
  unfold keygen.KeyGen.guarded
  simp only [hk, whole, bind_tc_ok, e]
  by_cases c : k = x.guard
  · rw [if_pos c, if_pos (hb.2 (by rw [c]))]
  · rw [if_neg c, if_neg fun d : b = true => c (Aeneas.Std.Array.ext _ _ (by simpa using hb.1 d))]
theorem Guarded.passes (h : Guarded x) : x.guarded = ok (.Ok ()) := by rw [guarded_of h, if_pos rfl]
theorem hold_spec (C : Computes φ) (h : Ready φ x u) (m : alloc.vec.Vec U8) {b : Bytes} (hm : bytes m.val = b) :
    keygen.KeyGen.hold x m ⦃ ((runs φ).pending · (u.hold φ b)) ⦄ := by
  unfold keygen.KeyGen.hold
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (waiting_spec C (x := { x with out := m }) { h.1 with } h.2.2.2) fun k hk => ?_
  have h' : IsRun φ { x with out := m, guard := k } u := { h.1 with }
  refine spec_bind (mark_spec C h') fun a ha => (spec_ok _).2 ⟨(spec_ok _).2 ha, ?_⟩
  unfold keygen.Pending.release
  exact spec_bind (vec_bytes (deref_bytes hm)) fun v hv => (spec_ok _).2 ⟨⟨⟨h', h.2⟩, hk⟩, hv⟩
theorem entry_short (u : Run) (i : ℕ) (h : u.t.d.ρ.T ≤ 17) :
    (u.draw φ "nonce" [] 32 ++ u.t.coinDigest φ i (u.deal φ "coin" [0, 0]) ++ u.above.flatMap (u.t.dealDigest φ i)).length ≤ 2 ^ 20 := by
  have : (u.above.flatMap (u.t.dealDigest φ i)).length = 64 * (u.t.d.ρ.T - u.i) :=
    flat_length fun _ _ _ => by simp [Board.dealDigest, Fns.HR, RimeCapped.Fns.headed]
  rw [List.length_append, List.length_append, this]
  simp [Board.coinDigest, Run.draw, Fns.HR, RimeCapped.Fns.HK, RimeCapped.Fns.headed]; omega
theorem start_spec (C : Computes φ) (s) (b : Slice U8) (fresh) : keygen.KeyGen.start s b fresh
    ⦃ (Gives (runs φ).pending · (Run.start φ (bytes s.val) (bytes b.val) (bytes fresh.val))) ⦄ := by
  unfold keygen.KeyGen.start Run.start
  refine spec_bind (read_spec C b) fun r hr => try_then hr (fun _ => residual_err _) fun y d _ hd => ?_
  refine spec_bind (party_of_spec C hd s) fun r hr => try_then hr (fun _ => residual_err _) fun i j _ hi => ?_
  simp only [lift, bind_tc_ok, wipe.Wiped.new]
  refine spec_bind (same_bytes (y := List.replicate 32 0) (arr_bytes rfl) (by simp [bytes, byte])) fun z hz => ?_
  by_cases c : z = true
  · rw [if_pos c, need_neg fun q => q.1 (hz.1 c)]; exact (spec_ok _).2 rfl
  rw [if_neg c]
  refine spec_bind (same_bytes (arr_bytes rfl) (arr_bytes rfl)) fun z' hz' => ?_
  by_cases c' : z' = true
  · rw [if_pos c', need_neg fun q => q.2 (hz'.1 c')]; exact (spec_ok _).2 rfl
  rw [if_neg c', need_pos ⟨mt hz.2 c, mt hz'.2 c'⟩, ok_bind]
  refine spec_bind (hk_short "run" (by decide) (by decide)) fun f h0 => ?_
  refine spec_bind (part_short h0 (arr_bytes rfl) (by simp)) fun f h1 => ?_
  refine spec_bind (part_short h1 (arr_bytes hd.pid) (by simp [pid_length])) fun f h2 => ?_
  refine spec_bind (part_short h2 (arr_bytes rfl) (by simp)) fun f h3 => spec_bind (secret_spec C h3.1 _) fun w hw => ?_
  refine spec_bind (new_spec hd) fun t ht => spec_bind (cut_spec _ _ _ (by simp)) fun w1 h1 => ?_
  have h1 : bytes w1.val = bytes s.val := by rw [h1]; simp [part]
  have z : bytes (Array.repeat 64#usize 0#u8).val = List.replicate 64 0 := by simp [bytes, byte]
  have run role {R} (hR : bytes role.val = R) (mine first : alloc.vec.Vec U8) {M F} (hM : bytes mine.val = M) (hF : bytes first.val = F)
      (lF : F.length ≤ 2 ^ 20) : IsRun φ ⟨t, w1, i, w, role, Array.repeat 64#usize 0#u8, alloc.vec.Vec.new U8, alloc.vec.Vec.new U8, 0#u8,
        mine, first, alloc.vec.Vec.new U8, Array.repeat 32#usize 0#u8⟩ ⟨.start φ d, bytes s.val, j, φ.HK "run" [bytes s.val, d.pid φ, bytes fresh.val],
        R, List.replicate 64 0, [], [], 0, M, F⟩ :=
    ⟨ht, h1, hi, hw, hR, z, ⟨rfl, fun c => by simp [Board.start] at c⟩, rfl, rfl, hM, hF, lF⟩
  refine spec_bind (draw_spec (run _ z _ _ rfl rfl (by simp)) "role" (by decide) (by decide)) fun f hf =>
    spec_bind (secret_spec C hf.1 _) fun w6 h6 => ?_
  refine spec_bind (first_entry_spec C (run _ h6 _ _ rfl rfl (by simp))) fun v hv => ?_
  refine spec_bind (vec_bytes (deref_bytes hv)) fun v1 h7 => spec_bind (vec_bytes (deref_bytes hv)) fun m hm => ?_
  have hT := hd.row.sizes.T
  refine spec_bind (hold_spec C ⟨run _ h6 v v1 hv h7 ?_, by simp [Board.start], fun c => by simp [Board.start] at c, by simp, by simp, ?_⟩ m hm)
    fun p hp => (spec_ok _).2 hp
  all_goals exact entry_short _ _ hT.2

/-! ## Round 2 -/
theorem second_spec (C : Computes φ) (h : IsRun φ x u) (h2 : u.t.round = 2) (sm : Small u) : keygen.KeyGen.second x ⦃ r x' =>
    Gives (fun m z => ∃ v b, z = .round (Run.hold φ v b) ∧ Ready φ x' v ∧ bytes m.val = b) r (u.second φ) ⦄ := by
  unfold keygen.KeyGen.second Run.second
  simp only [lift, bind_tc_ok, whole, wipe.Wiped.new]
  refine spec_bind (draw_spec h "kem" (by decide) (by decide)) fun f hf => spec_bind (secret_spec C hf.1 _) fun w hw => ?_
  have hw : bytes w.val = u.draw φ "kem" [] 64 := hw
  have h' (mine : alloc.vec.Vec U8) : IsRun φ { x with dz := w, mine := mine } { u with dz := u.draw φ "kem" [] 64, mine := bytes mine.val } :=
    { h with dz := hw, mine := rfl }
  refine spec_bind (C.ek w) fun v hv => spec_bind (coin_spec C (h' x.mine)) fun c hc => ?_
  have hv' : bytes v.val = φ.ek (u.draw φ "kem" [] 64) := hw ▸ hv.2
  have lv : (φ.ek (u.draw φ "kem" [] 64)).length = 1568 := (length_of hv').symm.trans hv.1
  have hc : bytes c.val = u.deal φ "coin" [0, 0] := hc
  refine spec_bind (join_bytes (deref_bytes hv') (arr_bytes hc) (by simp [lv])) fun e he => ?_
  refine spec_bind (draw_spec (h' x.mine) "sig" (by decide) (by decide)) fun f hf => spec_bind (secret_spec C hf.1 _) fun rnd hr => ?_
  have hr : bytes rnd.val = u.draw φ "sig" [] 32 := hr
  refine spec_bind (signed_spec C h.t x.i (deref_bytes he) (by simp [lv])) fun a ha => ?_
  refine spec_bind (identity_sign_spec C x.seed _ "round" ⟨by decide, by decide⟩ _ rnd) fun r hs => ?_
  rw [h.seed, arr_bytes ha, hr, h.i.1] at hs
  rcases cases_of hs with ⟨sig, z, rfl, ez, hz⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  · refine then_ok (spec_bind (join_bytes (deref_bytes he) (deref_bytes hz.1) (by simp [lv, ← length_of hz.1, hz.2])) fun m hm => ?_)
    refine spec_bind (vec_bytes (deref_bytes hm)) fun m' hm' => ?_
    refine (spec_ok _).2 ⟨_, _, rfl, ⟨?_, h2.trans_le (by omega), fun c => by dsimp only at c; omega, sm.1, sm.2.1, ?_⟩, hm'⟩
    · have := h' m
      rw [hm] at this; exact this
    · simp [lv, ← length_of hz.1, hz.2]
  · exact then_err (then_leave ((spec_ok _).2 rfl))
end Refine.RimeEarned.FixedSet.Keygen
