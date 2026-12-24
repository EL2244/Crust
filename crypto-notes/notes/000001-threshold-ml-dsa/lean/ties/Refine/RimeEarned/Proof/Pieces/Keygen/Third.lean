import Refine.RimeEarned.Proof.Pieces.Keygen.Cells
/-! # Rounds 3 and 4 -/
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

theorem unseal_from_spec (C : Computes φ) (h : Core φ y u) (hp : HasPairs y.pairs.val u) (hr : u.t.round = 3) (j : U16)
    (hj : 1 ≤ j.val ∧ j.val < u.i) (body : Slice U8) (hb : bytes body.val = u.t.body 2 j.val) :
    keygen.KeyGen.unseal_from y j body ⦃ y' => ∃ w : alloc.vec.Vec U8, y' = { y with seeds := w } ∧ w.val.length = 32 * u.held.length ∧
      ∀ a < u.held.length, part (bytes w.val) (32 * a) 32 = if u.held[a]! ∈ u.t.d.ρ.dealt j.val u.i then
        (u.third φ).1.seeds u.held[a]! else part (bytes y.seeds.val) (32 * a) 32 ⦄ := by
  have big := usize_big
  have hN := h.board.N
  have hh := h.held_le
  obtain ⟨ei, i1, iN⟩ := h.party
  have len : (u.t.body 2 j.val).length = 32 * sentOf u.t.d.ρ j.val (u.t.d.ρ.N + 1) :=
    (h.board.lens 2 (by omega) (by omega)).2 _ hj.1 (by omega)
  have s1 := sentOf_succ u.t.d.ρ j.val i1
  have s2 := sentOf_mono u.t.d.ρ j.val (show 1 ≤ u.i + 1 by omega) (show u.i + 1 ≤ u.t.d.ρ.N + 1 by omega)
  have s3 := sentOf_le h.board.row j.val (u.t.d.ρ.N + 1)
  unfold keygen.KeyGen.unseal_from
  refine spec_bind (dealt_spec h.board.row _ (by rw [deref_val]; exact h.board.holders) j _ hj.1) fun pl hpl => ?_
  refine spec_bind (own_pair_spec h.lens.1 j ⟨hj.1, by omega⟩) fun key hk => ?_
  refine spec_bind (sent_below_spec h.board j _ hj.1 (by omega)) fun fr hfr => ?_
  rw [ei] at hpl hfr
  rw [hp _ hj.1 (by omega) (by omega)] at hk
  have lp : pl.val.length = (u.t.d.ρ.dealt j.val u.i).length := by rw [← hpl, nats_length]
  have nd := dealt_nodup u.t.d.ρ j.val u.i
  unfold keygen.KeyGen.unseal_from_loop
  generalize hD : u.t.d.ρ.dealt j.val u.i = D at *
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U8 × Array U8 32#usize) => s.2 = key ∧ s.1.val.length = 32 * u.held.length ∧
    ∀ a < u.held.length, part (bytes s.1.val) (32 * a) 32 = if u.held[a]! ∈ D.take k then
      (u.third φ).1.seeds u.held[a]! else part (bytes y.seeds.val) (32 * a) 32)
    (fun w => w.val.length = 32 * u.held.length ∧ ∀ a < u.held.length, part (bytes w.val) (32 * a) 32 = if u.held[a]! ∈ D then
      (u.third φ).1.seeds u.held[a]! else part (bytes y.seeds.val) (32 * a) 32) _ _ _ (by simp)
    ⟨rfl, h.lens.2, fun a _ => (if_neg (by simp)).symm⟩ ?_ ?_) fun w hw => (spec_ok _).2 ⟨w, rfl, hw⟩
  · rintro a it it' ⟨w, z⟩ ha e ⟨rfl, l, I⟩
    have ha : a.val < D.length := by simpa [lp] using ha
    dsimp only at l I
    have md : D[a.val]! ∈ u.t.d.ρ.dealt j.val u.i := by rw [hD]; exact get_mem ha
    have mh : D[a.val]! ∈ u.held := (mem_dealt.1 md).1
    unfold keygen.KeyGen.unseal_from_loop.body
    simp only [e, bind_tc_ok, full, full_mut]
    refine spec_bind (vec_index pl a (by omega)) fun m hm => ?_
    have em : m.val = D[a.val]! := by rw [hm, nats_at _ (by omega), hpl]
    refine spec_bind (C.sealing _ _) fun x hx => ?_
    refine spec_bind (vec_index pl a (by omega)) fun m' hm' => ?_
    obtain rfl : m = m' := hm.trans hm'.symm
    refine spec_bind (held_place h m (em ▸ mh)) fun p ⟨hp1, hp2⟩ => ?_
    rw [sent_eq] at hfr
    step as ⟨s, es⟩
    step as ⟨b3, e3⟩
    step as ⟨b4, e4⟩
    step as ⟨b5, e5⟩
    step as ⟨b6, e6⟩
    step as ⟨b7, e7⟩
    refine spec_bind (slice_part hb b4 b7 (n := 32) (by omega) (by omega)) fun c hc => ?_
    refine spec_bind (pad_xor x c hx hc (by simp [part]; omega)) fun r ⟨hr, lr⟩ => ?_
    step as ⟨s', es'⟩
    step as ⟨v, back, _, lv, hback⟩
    step as ⟨s6, h6⟩
    obtain ⟨k1, k2, k3⟩ := cell_set w (n := p.val) lr (by omega)
    have g : u.held[p.val]! = D[a.val]! := by rw [hp1, em]; exact get_idxOf mh
    have hd : u.t.d.ρ.holders[D[a.val]!]!.head! = j.val :=
      Option.some.inj ((dealer mh).1.symm.trans (mem_dealt.1 md).2.2)
    have es3 : (u.third φ).1.seeds D[a.val]! = xorBytes (φ.HW "seal" [bytes z.val, le 8 m.val] (32#usize).val)
        (part (u.t.body 2 j.val) b4.val 32) := by
      simp only [Run.third, hd, if_neg hj.2.ne, Run.sealed, hD, idxOf_get nd ha, sent_eq]
      rw [e4, e3, hfr, em, show bytes z.val = u.pair j.val from hk]; rfl
    refine ⟨_, rfl, rfl, ?_⟩
    dsimp only
    rw [hback, h6, es, take_succ_get _ _ ha]
    refine ⟨k1.trans l, fun b hb => ?_⟩
    by_cases d : b = p.val
    · rw [d, k2, hr, g, if_pos (by simp), es3]
    · have ne : u.held[b]! ≠ D[a.val]! := fun c => d (by rw [hp1, em, ← c]; exact (idxOf_get (held_nodup _ _) hb).symm)
      rw [k3 _ d, I b hb]
      exact if_congr (by rw [List.mem_append, List.mem_singleton, or_iff_left ne]) rfl rfl
  · rintro it it' ⟨w, z⟩ e ⟨-, l, I⟩
    unfold keygen.KeyGen.unseal_from_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, ?_⟩
    rwa [List.take_of_length_le (by simp [lp])] at I
theorem digests_spec (C : Computes φ) (h : Core φ y u) (hr : 1 < u.t.round) (hs : HasSeeds True y.seeds.val u) : keygen.KeyGen.digests y
    ⦃ (Same · (u.held.flatMap fun m => φ.HW "seed-digest" [u.t.d.did φ, u.t.view 1, le 8 m, u.seeds m])) ⦄ := by
  have big := usize_big
  have hh := h.held_le
  have lh := h.held_len
  have ly := h.lens.2
  unfold keygen.KeyGen.digests keygen.KeyGen.digests_loop
  step as ⟨n, _⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × alloc.vec.Vec U8) => s.1 = y.seeds ∧ bytes s.2.val =
    (u.held.take k).flatMap fun m => φ.HW "seed-digest" [u.t.d.did φ, u.t.view 1, le 8 m, u.seeds m]) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' ⟨w, o⟩ ha e ⟨rfl, I⟩
    have ha : a.val < u.held.length := by simpa [lh] using ha
    dsimp only at I
    unfold keygen.KeyGen.digests_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨b0, e0⟩
    step as ⟨b1, e1⟩
    step as ⟨b2, e2⟩
    refine spec_bind (vec_part rfl b0 b2 (n := 32) (by omega) (by rw [bytes_length]; omega)) fun c hc => ?_
    rw [e0, hs _ ha (.inl trivial)] at hc
    refine spec_bind (vec_index _ a (by omega)) fun m hm => ?_
    refine spec_bind (C.seedDigest _ _ _ _) fun x hx => ?_
    rw [h.board.d.did, (h.board.first hr).1, hc, hm, h.held_at ha] at hx
    have b := flat_bound (u.held.take a.val) (n := 64)
      (f := fun m => φ.HW "seed-digest" [u.t.d.did φ, u.t.view 1, le 8 m, u.seeds m]) fun m => by simp
    have b2 : (u.held.take a.val).length ≤ 18564 := by simp; omega
    refine spec_bind (extend_bytes I (arr_bytes hx) (by rw [HW_length]; show _ + 64 ≤ _; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    dsimp only
    rw [ho', take_flat _ _ ha]; rfl
  · rintro it it' ⟨w, o⟩ e ⟨-, I⟩
    unfold keygen.KeyGen.digests_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [lh])] at I
theorem third_spec (C : Computes φ) (h : IsRun φ 2 y u) (hr : u.t.round = 3) (v : Slice transcript.Entry) (hv : IsClosed u.t v.val) :
    keygen.KeyGen.third y v ⦃ b y' => Makes φ 3 u y' b (u.third φ) ⦄ := by
  obtain ⟨ei, i1, iN⟩ := h.party
  have hh := h.held_le
  have dl {a : ℕ} (ha : a < u.held.length) := dealer (show u.held[a]! ∈ u.t.d.ρ.held u.i from get_mem ha)
  unfold keygen.KeyGen.third keygen.KeyGen.third_loop
  refine spec_bind (span_loop steps16 _ (fun k (x : keygen.KeyGen) => ∃ w : alloc.vec.Vec U8, x = { y with seeds := w } ∧
    w.val.length = 32 * u.held.length ∧ ∀ a < u.held.length, u.t.d.ρ.holders[u.held[a]!]!.head! < k ∨
      u.t.d.ρ.holders[u.held[a]!]!.head! = u.i → part (bytes w.val) (32 * a) 32 = (u.third φ).1.seeds u.held[a]!)
    (fun x => ∃ w : alloc.vec.Vec U8, x = { y with seeds := w } ∧ w.val.length = 32 * u.held.length ∧ HasSeeds True w.val (u.third φ).1)
    _ _ _ ⟨y.seeds, rfl, h.lens.2, fun a ha d => ?_⟩ ?_ ?_) ?_
  · have := dl ha
    have d : u.t.d.ρ.holders[u.held[a]!]!.head! = u.i := d.resolve_left (by show ¬ _ < 1; omega)
    rw [h.seeds a ha (.inr (by rw [Run.Deals, this.1, d]))]
    simp only [Run.third, d, if_true]
  · rintro j it it' _ j1 j2 e ⟨w, rfl, l, I⟩
    have j1 : 1 ≤ j.val := j1
    unfold keygen.KeyGen.third_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a1, h1⟩
    refine spec_bind (closed_at v hv a1 (by omega)) fun x hx => ?_
    rw [hr, show a1.val + 1 = j.val by omega] at hx
    refine spec_bind (unseal_from_spec C (h.toCore.withSeeds w l) h.pairs hr j ⟨j1, by omega⟩ _ hx) ?_
    rintro _ ⟨w', rfl, l', I'⟩
    refine (spec_ok _).2 (.inl ⟨_, rfl, w', rfl, l', fun b hb d => ?_⟩)
    rw [I' b hb]
    split_ifs with c
    · rfl
    · refine I b hb (d.imp_left fun d => lt_of_le_of_ne (by omega) fun d' => c ?_)
      exact mem_dealt.2 ⟨get_mem hb, by omega, by rw [(dl hb).1, d']⟩
  · rintro it it' _ e ⟨w, rfl, l, I⟩
    unfold keygen.KeyGen.third_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, w, rfl, l, fun a ha _ => I a ha ?_⟩
    have := (dl ha).2.2
    rw [ei]; exact this.lt_or_eq.imp_left lt_max_of_lt_right
  · rintro _ ⟨w, rfl, l, I⟩
    have c0 := h.toCore.withSeeds w l
    have c : Core φ { y with seeds := w } (u.third φ).1 := ⟨c0.board, c0.seed, c0.party, c0.root, c0.held, c0.lens⟩
    refine spec_bind (digests_spec C c (by show 1 < u.t.round; omega) I) fun o ho => (spec_ok _).2 ⟨ho, ?_,
      ⟨c, h.pairs, fun a ha _ => I a ha (.inl trivial), ⟨h.opening.1, by omega⟩, h.mine, h.pledge⟩, rfl⟩
    exact (flat_bound u.held (n := 64) fun m => by simp).trans (by omega)
/-- The digest that party l lists for the piece at place m. -/
def listedBy (u : Run) (l m : ℕ) : Bytes := part (u.t.body 3 l) (64 * (u.t.d.ρ.held l).idxOf m) 64
theorem agrees_spec (h : Core φ y u) (hr : u.t.round = 4) (l : U16) (hl : 1 ≤ l.val ∧ l.val ≤ u.t.d.ρ.N) (own theirs : Slice U8)
    (ho : bytes own.val = u.t.body 3 u.i) (ht : bytes theirs.val = u.t.body 3 l.val) : keygen.KeyGen.agrees y l own theirs ⦃ b =>
      b = true ↔ ∀ a < u.held.length, l.val ∈ u.t.d.ρ.holders[u.held[a]!]! → listedBy u l.val u.held[a]! = listedBy u u.i u.held[a]! ⦄ := by
  have big := usize_big
  have hN := h.board.N
  have hh := h.held_le
  have lh := h.held_len
  have lo : (u.t.body 3 u.i).length = 64 * u.held.length := (h.board.lens 3 (by omega) (by omega)).2 _ h.party.2.1 h.party.2.2
  have lt : (u.t.body 3 l.val).length = 64 * (u.t.d.ρ.held l.val).length := (h.board.lens 3 (by omega) (by omega)).2 _ hl.1 hl.2
  have ll := (rows_counted _ h.board.row).holders.2 l.val
  unfold keygen.KeyGen.agrees keygen.KeyGen.agrees_loop
  refine spec_bind (one_spec l ⟨hl.1, by omega⟩) fun o hone => ?_
  refine spec_bind (holding_spec _ (by rw [deref_val]; exact h.board.holders) hone.1) fun hd hhd => ?_
  replace hhd : nats hd.val = u.t.d.ρ.held l.val := hhd
  refine spec_mono (all_loop _ (fun a => l.val ∈ u.t.d.ρ.holders[u.held[a]!]! → listedBy u l.val u.held[a]! = listedBy u u.i u.held[a]!)
    _ _ _ (by simp) ?_ ?_) fun r hr => by simpa [lh] using hr
  · intro a it it' x _ ha e
    have ha : a.val < u.held.length := by simpa [lh] using ha
    have m := mem_held.1 (show u.held[a.val]! ∈ u.t.d.ρ.held u.i from get_mem ha)
    unfold keygen.KeyGen.agrees_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index _ a (by omega)) fun i hi => ?_
    have ei : i.val = u.held[a.val]! := by rw [hi, h.held_at ha]
    refine spec_bind (vec_index _ i (by rw [h.board.holders.length_eq, ei]; exact m.1)) fun s hs => ?_
    refine spec_bind (has_spec (S := u.t.d.ρ.holders[u.held[a.val]!]!) (by rw [hs, ei]; exact (set_at h.board.holders m.1).1) l)
      fun b hb => ?_
    split_ifs with c
    · have c := hb.1 c
      have ml : u.held[a.val]! ∈ u.t.d.ρ.held l.val := mem_held.2 ⟨m.1, c⟩
      refine spec_bind (vec_index _ a (by omega)) fun i' hi' => ?_
      obtain rfl : i = i' := hi.trans hi'.symm
      refine spec_bind (place_in_spec _ i (L := u.t.d.ρ.held l.val) (by rw [deref_val, hhd]) (holding_sorted _ _) (ei ▸ ml) (by omega))
        fun p hp1 => ?_
      rw [ei] at hp1
      have := List.idxOf_lt_length_of_mem ml
      step as ⟨s0, e0⟩
      step as ⟨s1, e1⟩
      step as ⟨s2, e2⟩
      step as ⟨s3, e3⟩
      refine spec_bind (slice_part ho s1 s3 (n := 64) (by omega) (by omega)) fun c1 h1 => ?_
      step as ⟨s4, e4⟩
      refine spec_bind (slice_part ht s0 s4 (n := 64) (by omega) (by omega)) fun c2 h2 => ?_
      refine spec_bind (same_bytes h1 h2) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, hr, listedBy, listedBy, show (u.t.d.ρ.held u.i).idxOf u.held[a.val]! = a.val from idxOf_get (held_nodup _ _) ha,
        e0, e1, hp1]
      exact and_congr_right fun _ => ⟨fun e _ => e.symm, fun e => (e c).symm⟩
    · exact (spec_ok _).2 ⟨_, rfl, ⟨fun e => ⟨e, fun d => absurd (hb.2 d) c⟩, And.left⟩⟩
  · intro it it' x e
    unfold keygen.KeyGen.agrees_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem all_agree_spec (h : Core φ y u) (hr : u.t.round = 4) (v : Slice transcript.Entry) (hv : IsClosed u.t v.val) :
    keygen.KeyGen.all_agree y v ⦃ b => b = true ↔ u.Agrees ⦄ := by
  have hN := h.board.N
  obtain ⟨ei, i1, iN⟩ := h.party
  unfold keygen.KeyGen.all_agree keygen.KeyGen.all_agree_loop
  refine spec_mono (all_loop _ (fun k => ∀ a < u.held.length, k + 1 ∈ u.t.d.ρ.holders[u.held[a]!]! →
    listedBy u (k + 1) u.held[a]! = listedBy u u.i u.held[a]!) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro a it it' x _ ha e
    have ha : a.val < u.t.d.ρ.N := by simpa [hv.1] using ha
    unfold keygen.KeyGen.all_agree_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (party_spec a (by omega)) fun l hl => ?_
    refine spec_bind (Usize.sub_spec (by simp; omega)) fun b hb => ?_
    have hb : b.val + 1 = u.i := by have := hb.1; simp at this; omega
    refine spec_bind (closed_at v hv b (by omega)) fun x1 h1 => ?_
    refine spec_bind (closed_at v hv a ha) fun x2 h2 => ?_
    rw [hr, hb] at h1
    rw [hr, ← hl] at h2
    refine spec_bind (agrees_spec h hr l (by omega) _ _ h1 h2) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hr, hl]
  · intro it it' x e
    unfold keygen.KeyGen.all_agree_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [hr]
    refine ⟨fun ⟨_, c⟩ m hm l hl => ?_, fun c => ⟨rfl, fun k _ _ a ha hl => c _ (get_mem ha) _ hl⟩⟩
    have r := (holder_mem (mem_held.1 hm).1).2 l hl
    have := c (l - 1) (by simp) (by simp [hv.1]; omega) _ (List.idxOf_lt_length_of_mem hm)
    rw [get_idxOf hm, show l - 1 + 1 = l by omega] at this
    exact this hl
theorem fourth_spec (C : Computes φ) (h : Core φ y u) (hr : u.t.round = 4) (v : Slice transcript.Entry) (hv : IsClosed u.t v.val) :
    keygen.KeyGen.fourth y v ⦃ (Gives (fun b _ => Same b (u.draw φ "coin" 0)) · (need u.Agrees .nobody)) ⦄ := by
  unfold keygen.KeyGen.fourth
  refine spec_bind (all_agree_spec h hr v hv) fun b hb => ?_
  split_ifs with c
  · simp only [lift, bind_tc_ok]
    refine spec_bind (draw_spec C h.root _ "coin" (by rw [Array.val_to_slice]; decide) _) fun w hw => ?_
    refine spec_bind (vec_bytes (arr_bytes hw)) fun r hr => (spec_ok _).2 ?_
    rw [need_pos (hb.1 c)]; exact hr
  · rw [need_neg (mt hb.2 c)]; exact (spec_ok _).2 rfl
end Refine.RimeEarned.Pieces.Keygen
