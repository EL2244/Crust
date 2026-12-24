import Refine.RimeEarned.Proof.Pieces.Keygen.Cells
/-! # Round 1 -/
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

theorem draw_seeds_spec (C : Computes φ) (h : Core φ y u) : keygen.KeyGen.draw_seeds y ⦃ y' => ∃ w : alloc.vec.Vec U8,
    y' = { y with seeds := w } ∧ w.val.length = 32 * u.held.length ∧ HasSeeds False w.val { u with seeds := u.draw φ "seed" } ⦄ := by
  have big := usize_big
  have hl := h.held_le
  unfold keygen.KeyGen.draw_seeds keygen.KeyGen.draw_seeds_loop
  refine spec_bind (index_loop _ (fun k (w : alloc.vec.Vec U8) => w.val.length = 32 * u.held.length ∧
    ∀ a < k, u.Deals u.held[a]! → part (bytes w.val) (32 * a) 32 = u.draw φ "seed" u.held[a]!)
    (fun w => w.val.length = 32 * u.held.length ∧ HasSeeds False w.val { u with seeds := u.draw φ "seed" }) _ _ _ (by simp)
    ⟨h.lens.2, by simp⟩ ?_ ?_) fun w hw => (spec_ok _).2 ⟨w, rfl, hw⟩
  · rintro a it it' w ha e ⟨l, I⟩
    have ha : a.val < u.held.length := by simpa [h.held_len] using ha
    simp only [keygen.KeyGen.draw_seeds_loop.body, e, bind_tc_ok, full, lift]
    refine spec_bind (deals_spec (h.withSeeds w l) a ha) fun b hb => ?_
    split_ifs with c
    · refine spec_bind (vec_index _ a (h.held_len ▸ ha)) fun m hm => ?_
      have em : (UScalar.cast .U64 m).val = u.held[a.val]! := by
        have a1 : u.held[a.val]! < _ := (mem_held.1 (get_mem ha)).1
        have a2 := (rows_counted _ h.board.row).holders.1
        rw [← h.held_at ha, ← hm] at a1 ⊢
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
      refine spec_bind (draw_spec (u := u) C h.root _ "seed" (by rw [Array.val_to_slice]; decide) _) fun key hk => ?_
      step as ⟨b2, e2⟩
      step as ⟨b3, e3⟩
      step as ⟨b4, e4⟩
      step as ⟨s, back, _, ls, hback⟩
      step as ⟨s3, h3⟩
      obtain ⟨k1, k2, k3⟩ := cell_set w (n := a.val) (k := key.val) (by simp) (by omega)
      refine ⟨_, rfl, ?_⟩
      rw [hback, h3, e2, Array.val_to_slice]
      refine ⟨k1.trans l, fun m m1 m2 => ?_⟩
      by_cases d : m = a.val
      · rw [d, k2, hk, em]
      · rw [k3 _ d, I m (by omega) m2]
    · refine (spec_ok _).2 ⟨_, rfl, l, fun m m1 m2 => I m ?_ m2⟩
      have : m ≠ a.val := fun d => c (hb.2 (d ▸ m2))
      omega
  · rintro it it' w e ⟨l, I⟩
    simp only [keygen.KeyGen.draw_seeds_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun a ha c => I a (ha.trans_eq (h.held_len.symm.trans (by simp))) (c.resolve_left id)⟩
theorem encapsulate_spec (C : Computes φ) (h : Core φ y u) : keygen.KeyGen.encapsulate y ⦃ cts y' =>
    let sent (j : ℕ) := φ.enc ((u.t.d.enrolment j).drop 2592) (u.draw φ "kem-coins" j)
    Same cts (u.others.flatMap (sent · |>.1)) ∧ cts.val.length ≤ 1568 * 19 ∧ ∃ w : alloc.vec.Vec U8, y' = { y with pairs := w } ∧
      w.val.length = 32 * u.t.d.ρ.N ∧ HasPairs w.val { u with pair := (sent · |>.2) } ⦄ := by
  have hN := h.board.N
  have big := usize_big
  let sent (j : ℕ) := φ.enc ((u.t.d.enrolment j).drop 2592) (u.draw φ "kem-coins" j)
  let f (j : ℕ) : Bytes := if j = u.i then [] else (sent j).1
  unfold keygen.KeyGen.encapsulate
  refine spec_bind (parties_spec h.board.d) fun n hn => ?_
  step as ⟨n1, hn1⟩
  unfold keygen.KeyGen.encapsulate_loop
  refine spec_bind (span_loop steps16 _ (fun k (s : alloc.vec.Vec U8 × alloc.vec.Vec U8) => s.1.val.length = 32 * u.t.d.ρ.N ∧
    bytes s.2.val = (List.range' 1 (k - 1)).flatMap f ∧ s.2.val.length ≤ 1568 * (k - 1) ∧
    ∀ j, 1 ≤ j → j < k → j ≠ u.i → part (bytes s.1.val) (32 * (j - 1)) 32 = (sent j).2)
    (fun s : alloc.vec.Vec U8 × alloc.vec.Vec U8 => s.1.val.length = 32 * u.t.d.ρ.N ∧ bytes s.2.val = u.others.flatMap (sent · |>.1) ∧ s.2.val.length ≤ 1568 * 19 ∧
      HasPairs s.1.val { u with pair := (sent · |>.2) }) _ _ _ ⟨h.lens.1, rfl, by simp, fun j a b => absurd a (not_le.2 b)⟩ ?_ ?_)
    fun ⟨w, cts⟩ ⟨a, b, c, d⟩ => (spec_ok _).2 ⟨b, c, w, rfl, a, d⟩
  · rintro j it it' ⟨w, cts⟩ j1 j2 e ⟨l, E, L, I⟩
    have j1 : 1 ≤ j.val := j1
    dsimp only at l E L I
    unfold keygen.KeyGen.encapsulate_loop.body
    simp only [e, bind_tc_ok, full, lift]
    show (if _ then _ else _ : Result _) ⦃ _ ⦄
    split_ifs with c
    · have c : j.val ≠ u.i := by rw [← h.party.1]; simpa [UScalar.eq_equiv] using c
      refine spec_bind (kem_spec h.board.d j ⟨j1, by omega⟩) fun ek ⟨e1, l1⟩ => ?_
      refine spec_bind (draw_spec (u := u) C h.root _ "kem-coins" (by rw [Array.val_to_slice]; decide) _) fun coins hc => ?_
      refine spec_bind (C.enc ek coins l1 (e1 ▸ h.board.d.valid _ j1 (by omega))) fun ⟨ct, key⟩ ⟨lc, ec⟩ => ?_
      rw [e1, hc, core.convert.num.FromU64U16.from_val_eq] at ec
      have lc : ct.val.length = 1568 := lc
      have ej : (core.convert.num.FromUsizeU16.from j).val = j.val := by simp
      step as ⟨b1, e1⟩
      step as ⟨b2, e2⟩
      step as ⟨b3, e3⟩
      step as ⟨s, back, _, ls, hback⟩
      step as ⟨s3, h3⟩
      have e2 : b2.val = 32 * (j.val - 1) := by omega
      refine spec_bind (extend_bytes (b := ct.deref) rfl (deref_bytes rfl) (by simp only [bytes_length]; omega)) fun o ho => ?_
      have lo := length_of ho
      simp only [List.length_append, bytes_length] at lo
      obtain ⟨k1, k2, k3⟩ := cell_set w (n := j.val - 1) (k := key.val) (by simp) (by omega)
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      dsimp only
      rw [hback, h3, e2, Array.val_to_slice, flat_succ f j1, ho, E]
      refine ⟨k1.trans l, by simp only [f, if_neg c, sent, ← ec], by omega, fun m m1 m2 m3 => ?_⟩
      by_cases d : m = j.val
      · rw [d, k2]; simp only [sent, ← ec]
      · rw [k3 _ (by omega), I m m1 (by omega) m3]
    · have c : j.val = u.i := by rw [← h.party.1]; simpa [UScalar.eq_equiv] using c
      refine (spec_ok _).2 (.inl ⟨_, rfl, l, ?_, by dsimp only; omega, fun m m1 m2 m3 => I m m1 (by omega) m3⟩)
      rw [flat_succ f j1, E]; simp [f, c]
  · rintro it it' ⟨w, cts⟩ e ⟨l, E, L, I⟩
    unfold keygen.KeyGen.encapsulate_loop.body
    simp only [e, bind_tc_ok]
    rw [max_eq_right (by show 1 ≤ _; omega), hn1, hn] at E L I
    refine (spec_ok _).2 ⟨_, rfl, l, ?_, by dsimp only at L ⊢; omega, fun j a b c => I j a (Nat.lt_succ_of_le b) c⟩
    rw [E, Nat.add_sub_cancel, ← erase_flat _ u.i f (by simp [f]), Run.others, Description.parties]
    refine List.flatMap_congr fun j hj => if_neg fun d => ?_
    exact (List.Nodup.not_mem_erase (List.nodup_range' ..)) (d ▸ hj)
theorem start_spec (C : Computes φ) (s) (d : Slice U8) (fresh) : keygen.KeyGen.start s d fresh
    ⦃ (Gives ((runs φ).pending φ) · (Run.start φ (bytes s.val) (bytes d.val) (bytes fresh.val))) ⦄ := by
  have big := usize_big
  unfold keygen.KeyGen.start Run.start
  refine spec_bind (read_description_spec C d) fun r hd => try_then hd (fun _ => residual_err _) fun dx D _ hD => ?_
  refine spec_bind (party_of_spec C hD s) fun r hi => try_then hi (fun _ => residual_err _) fun i j _ ⟨ei, j1, jN⟩ => ?_
  have N := hD.row.counted.N
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_bytes (y := List.replicate 32 0) (arr_bytes rfl) (by simp [bytes, byte])) fun z hz => ?_
  by_cases c : z = true
  · rw [if_pos c, need_neg fun q => q (hz.1 c)]; exact (spec_ok _).2 rfl
  rw [if_neg c, need_pos (mt hz.2 c), ok_bind]
  refine spec_bind (board_new_spec hD) fun bx ⟨hbx, ed⟩ => ?_
  refine spec_bind (one_spec i (by omega)) fun o ho => ?_
  refine spec_bind (holding_spec _ (by rw [deref_val]; exact hbx.holders) ho.1) fun held hh => ?_
  have hh : nats held.val = D.ρ.held j := ei ▸ hh
  have lh : held.val.length ≤ 18564 := by rw [← nats_length, hh]; exact hD.row.counted.holders.2 _
  simp only [lift, bind_tc_ok, wipe.Wiped.new, ct.open_slice, full]
  step as ⟨w, hw⟩
  refine spec_bind (C.run _ _ _) fun root hroot => ?_
  have en : bx.d.row.n.val = D.ρ.N := hbx.d.row.n
  step as ⟨i1, h1⟩
  step as ⟨v, _, lv⟩
  step as ⟨i3, h3⟩
  step as ⟨v1, _, lv1⟩
  generalize Array.repeat 32#usize 0#u8 = g0
  let u : Run := ⟨.start φ D, bytes s.val, j, φ.HW "run" [bytes s.val, D.did φ, bytes fresh.val], default, default, [], [], []⟩
  have core : Core φ ⟨bx, w, i, root, v, held, v1, alloc.vec.Vec.new U8, alloc.vec.Vec.new U8, Array.repeat 64#usize 0#u8, g0⟩ u :=
    ⟨hbx, by rw [hw]; simp [part, u], ⟨ei, j1, jN⟩, by rw [hroot, hbx.d.did]; rfl, hh,
      lv.trans (by rw [h1, en]; rfl), lv1.trans (by rw [h3, show u.held = nats held.val from hh.symm]; simp)⟩
  let sent (j : ℕ) := φ.enc ((D.enrolment j).drop 2592) (u.draw φ "kem-coins" j)
  let cs := u.others.flatMap (sent · |>.1)
  let pledge := φ.HW "coin-commitment" [D.did φ, le 2 j, cs, u.draw φ "coin" 0]
  let u1 : Run := { u with pair := (sent · |>.2), seeds := u.draw φ "seed", pledge := pledge }
  show _ ⦃ (Gives _ · (u1.entry φ (pledge ++ cs))) ⦄
  refine spec_bind (draw_seeds_spec C core) fun y1 ⟨sd, e1, l1, s1⟩ => ?_
  refine spec_bind (encapsulate_spec C (e1 ▸ core.withSeeds sd l1)) fun ⟨cts, y2⟩ ⟨ec, lc, pr, e2, l2, p2⟩ => ?_
  have ready : Core φ y2 u1 ∧ HasPairs y2.pairs.val u1 ∧ HasSeeds False y2.seeds.val u1 ∧ Same y2.opening u1.opening := by
    have c := (core.withSeeds sd l1).withPairs pr l2
    subst e2 e1
    exact ⟨⟨c.board, c.seed, c.party, c.root, c.held, c.lens⟩, p2, s1, rfl⟩
  refine spec_bind (draw_spec C ready.1.root _ "coin" (by rw [Array.val_to_slice]; decide) _) fun coin hc => ?_
  refine spec_bind (C.coin _ _ _ _) fun pl hp => ?_
  have ec : bytes cts.val = cs := ec
  rw [deref_val, ec, Array.val_to_slice, hc, ready.1.board.d.did, ei] at hp
  have hp : bytes pl.val = pledge := hp
  have lc' := length_of ec
  have lp : pledge.length = 64 := HW_length _ _ _
  refine spec_bind (join_bytes (arr_bytes hp) (deref_bytes ec) (by omega)) fun body hbody => ?_
  have lb := length_of hbody
  rw [List.length_append] at lb
  have r1 : u1.t.round = 1 := rfl
  have ep : u1.pledge = pledge := rfl
  obtain ⟨k, p, sd', op⟩ := ready
  clear_value u1 pledge cs
  refine spec_bind (entry_spec C k body hbody (by rw [List.length_append]; omega)) fun ⟨r, y3⟩ ⟨ey, h4⟩ => ?_
  subst ey
  rcases cases_of h4 with ⟨m, ⟨u2, ms⟩, rfl, e, hm, rfl⟩ | ⟨x, rfl, e⟩ <;> rw [e]
  swap
  · exact then_err (leave_spec rfl)
  refine then_ok (spec_bind (digest_at_spec _ _ (by show 0 + 64 ≤ (alloc.vec.Vec.deref body).val.length; rw [deref_val]; omega))
    fun a ha => spec_bind (seal_spec C (y := { y2 with mine := body, pledge := a }) (u := u1)
      ⟨k.board, k.seed, k.party, k.root, k.held, k.lens⟩) fun gd hg => (spec_ok _).2 ?_)
  refine pending_of (y := { y2 with mine := body, pledge := a, guard := gd }) (u := { u1 with mine := pledge ++ cs }) C
    ⟨⟨k.board, k.seed, k.party, k.root, k.held, k.lens⟩, p,
    fun a ha c => sd' a ha (.inr (c.resolve_left (by show ¬ 3 ≤ u1.t.round; omega))),
    ⟨op, fun c => absurd c (by show ¬ 5 ≤ u1.t.round; omega)⟩, hbody, ?_⟩ ⟨by show u1.t.round ≤ 7; omega, fun c => absurd c (by show ¬ u1.t.round = 7; omega), hg⟩ hm
  show bytes a.val = u1.pledge
  rw [ha, bytes_part, deref_val, hbody, ep]
  exact List.take_left' lp
end Refine.RimeEarned.Pieces.Keygen
