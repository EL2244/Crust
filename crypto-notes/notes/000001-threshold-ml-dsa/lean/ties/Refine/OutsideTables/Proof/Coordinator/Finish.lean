import Refine.OutsideTables.Proof.Coordinator.Asks
/-! # The signature -/
noncomputable section
namespace Refine.OutsideTables.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen residues ceilDiv chunk)
open Refine.SeedEngine.Proof
open Refine.Frazil.Desk (shownBytes batchName)
variable {c c' : Coordinator} {b b' : Board} {p : Profile}
open Refine.Mldsa (vq vi AllRed)
open Refine.Frazil.Desk (signature)
open Refine.Frazil.Desk.Proof (cell cell_set cell_pair below_at)
open Refine.Frazil.Proof (places_spec)
variable {f : Live} {x : coordinator.Run}

theorem covers_spec (W : Words64) (kid : Digest) (without : U64) (κ : Both) (u : view.Name) (ks : alloc.vec.Vec Usize) (z : alloc.vec.Vec U32) {n K w y}
    (lk : ks.val.length = n) (hn : n ≤ 9) (hκ : Has (6 * n, 2 * n) κ K) (hz : Holds 1280 z.val w)
    (e : total (nats ks.val).zipIdx (fun a => coverOf (bytes kid.val) (item u) a.1 (fun k => K.1 (6 * a.2 + k)) (K.2 (2 * a.2 + 1))) = some y) :
    Coordinator.finish_loop0 ⟨0#usize, ks.len⟩ kid without κ u.rid u.kind u.index z ks ⦃ r => Holds 1280 r.val (w + y) ⦄ := by
  have := umax W
  obtain ⟨g, hg, rfl⟩ := total_terms e
  obtain ⟨lp, lq⟩ := Has.lens hκ
  dsimp only at lp lq
  unfold Coordinator.finish_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec U32) => Holds 1280 r.val (w + (((nats ks.val).zipIdx.take j).map g).sum)) _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro j it it' r hj ei hr
    have hj : j.val < n := by simpa [lk] using hj
    have lt : j.val < (nats ks.val).length := by simpa [lk] using hj
    simp only [Coordinator.finish_loop0.body, ei, bind_tc_ok]
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨s, hs, _⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨k1, hk1⟩
    step as ⟨a, ha⟩
    have hs' : Holds 6 s.val fun i => K.1 (6 * j.val + i) := by
      have := (holdsP.1 hκ.1).slice (6 * j.val) 6 (by dsimp only; omega)
      refine holdsP.2 ?_
      rwa [hs, List.slice, h5, h4, h3, show 6 * j.val + 6 - 6 * j.val = 6 by omega]
    have ek : elK k1 = K.2 (2 * j.val + 1) := by rw [hk1, ← h6, ← h7]; exact (holdsK.1 hκ.2).2 _ _
    step with cover_spec W kid u a s k1 without hs' as ⟨st, hst⟩
    step with lend as ⟨s2, back, h2, hb⟩
    have l2 : s2.val.length = 1280 := h2 ▸ Holds.length hr
    have := hg ((nats ks.val)[j.val], j.val) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt))
    rw [show (nats ks.val)[j.val] = a.val by simp [nats, ha], coverOf, ← ek] at this
    obtain ⟨t, et, eg⟩ := Option.map_eq_some_iff.1 this
    step with mix_q_spec W hst s2 true (l2 ▸ h2 ▸ hr) (l2 ▸ et) as ⟨st', s3, h3', _⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, sum_zipIdx_take g _ lt, show (nats ks.val)[j.val] = a.val by simp [nats, ha], ← eg, ← add_assoc, ← l2]
    exact h3'
  · intro it it' r ei hr
    simp only [Coordinator.finish_loop0.body, ei, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hr⟩

variable [X : Ext]
theorem finish_spec (W : Words64) (h : Core c b) (o : Out c.record.profile b f) (e : IsLive c.record.profile x f) (a : After c.record.profile f)
    (h0 : 0 < f.answered) (rs : ∃ z : ℕ → Fq, f.response = residues 1280 z) (κ : Both) {K} (hκ : Has (6 * keepers c.record.profile, 2 * keepers c.record.profile) κ K)
    (μ : Digest) {sig} (es : b.signatureOf c.record f (bytes μ.val) K = some sig) : Coordinator.finish c x κ μ ⦃ r => r.map (bytes ·.val) = sig ⦄ := by
  obtain ⟨-, -, -, hset, hkey⟩ := h.fixed
  have row := h.row
  have z := sizes row
  have ord := a.order
  have lt : f.answered - 1 < f.positions.length := by omega
  have lc : f.answered - 1 < f.picks.length := by omega
  obtain ⟨p0, hx⟩ := o.pool
  obtain ⟨lp, px⟩ := forall₂_at h.pools (e.names.1 ▸ hx : b.pools[x.pool.val]? = some p0)
  obtain ⟨u, _, ev, eu, -⟩ := Paired.at e.names.2.2 lt
  have lv := Paired.length e.names.2.2
  obtain ⟨s, kp, eb, eK, t, li, of⟩ := attempt_at W h u (eu ▸ o.lies row (mem_items (List.getElem_mem lt)).1) (eu ▸ (o.kinds.2 _ (List.getElem_mem lt)).1)
  obtain ⟨lk, hy, pk⟩ := forall₂_at e.picks (List.getElem?_eq_getElem lc)
  simp only [Board.signatureOf, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lc, hx, ← eu, eK, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at es
  obtain ⟨cv, ecv, rfl⟩ := es
  generalize f.picks[f.answered - 1] = Y at hy pk ⊢
  have ea : (nats x.asked.val)[1]! = f.answered := by rw [e.asked.1]; rfl
  unfold Coordinator.finish
  step with asked_at as ⟨i, hi⟩
  rw [ea] at hi
  step as ⟨i1, h1⟩
  step as ⟨a', ha⟩
  step as ⟨u', hu⟩
  obtain rfl : u' = u := by simp [hu, ha, h1, hi, ev]
  step with asked_at as ⟨i2, h2⟩
  rw [ea] at h2
  step as ⟨i3, h3⟩
  step as ⟨y, ey⟩
  rw [show x.picks.val[f.answered - 1] = y by simp [ey, h3, h2]] at hy pk
  step with of as ⟨bt, hb, l1, hK⟩
  obtain ⟨zz, ez, hz⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := x.response.slice) fun _ _ => rfl)
  simp only [alloc.vec.CloneVec.clone, ez, ← hz, bind_tc_ok]
  step with keepers_at W row bt.order.turn u'.index (hb ▸ t) li as ⟨ks, hks, lks⟩
  step as ⟨q, hq⟩
  step with lend as ⟨s1, back, hs1, hbk⟩
  obtain ⟨w, ew⟩ := rs
  have hw : Holds 1280 s1.val (cast (m := Common.q) f.response) := by
    have : Holds 1280 s1.val w := by rw [Holds, hs1, ← ew, ← e.sums.2.2.2]
    exact Holds.congr this fun i hi => by rw [ew, cast_residues _ hi]
  step with respond_spec W row pk q.key.s1.deref s1 (by rw [deref_val, hq]; exact px.2.1.1) hw as ⟨s2, hs2⟩
  rw [show b.keepersOf c.record (item u') = nats ks.val by rw [Board.keepersOf, eb, hks, hb]; rfl] at ecv
  step with covers_spec W c.record.kid c.without κ u' ks (back s2) lks (by omega) hκ (hbk s2 ▸ hs2) ecv as ⟨z2, hz2⟩
  generalize cast f.response + scaledBy Y.pick.c p0.key.s₁ + cv = Z at hz2 ⊢
  have gz := holdsQ.1 hz2
  have gy := holdsQ.1 hK.y
  have lz := gz.1; have ly := gy.1
  obtain ⟨ls, gs⟩ := below_at hy.1
  obtain ⟨lw, gw⟩ := below_at hy.2.2.1
  step as ⟨n, hn⟩
  step as ⟨out, ho⟩
  step with places0 as ⟨m, hm⟩
  refine spec_bind (?_ : _ ⦃ (fun s : Std.Array Mldsa.Poly 5#usize =>
    ∀ j (hj : j < 1280), (cell s.val j).val = (((fun k => (Z + kp.y) k : Common.Vec 5 Fq) + Y.shift) ⟨j, hj⟩).val) ⦄) fun sum hsum => ?_
  · unfold Coordinator.finish_loop1
    refine index_loop _ (fun k s => ∀ j (hj : j < 1280), j < k → (cell s.val j).val = (((fun k => (Z + kp.y) k : Common.Vec 5 Fq) + Y.shift) ⟨j, hj⟩).val)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' s hk e hs
      simp only [Coordinator.finish_loop1.body, e, bind_tc_ok]
      step as ⟨k', hk'⟩
      subst hk'
      step as ⟨v1, e1⟩
      step as ⟨v2, e2⟩
      have q1 := gy.2 k.val (by omega)
      have q2 : v2.val = (Y.shift ⟨k.val, by omega⟩).val := by rw [e2]; exact gs _ _ _
      step with Mldsa.add_spec v1 v2 (e1 ▸ q1.1) (q2 ▸ ZMod.val_lt _) as ⟨v3, b3, e3⟩
      step as ⟨v4, e4⟩
      have q4 := gz.2 k.val (by omega)
      step with Mldsa.add_spec v4 v3 (e4 ▸ q4.1) b3 as ⟨w, hw0, hw⟩
      step as ⟨r, hr⟩
      step as ⟨t, ht⟩
      step as ⟨a, back, ha, hb⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, fun j hj hjk => ?_⟩
      rw [hb, ha', ha, cell_set s r t w k.val j hr ht]
      split_ifs with c
      · subst c
        rw [← ZMod.val_cast_of_lt hw0, hw, e3, q2, ZMod.natCast_zmod_val, Pi.add_apply, Pi.add_apply, ← q1.2, ← q4.2, e1, e4, add_assoc]; rfl
      · exact hs j hj (by omega)
    · intro it it' s e hs
      simp only [Coordinator.finish_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, fun j hj => hs j hj (by omega)⟩
  generalize (fun k => (Z + kp.y) k : Common.Vec 5 Fq) = Z' at hsum ⊢
  step with places_spec 1#usize (by simp) as ⟨i', hi'⟩
  have hi' : i'.val = 1536 := hi'
  refine spec_bind (?_ : _ ⦃ (fun x : moulin_core.pick.Pick × Std.Array Mldsa.Poly 6#usize => x.1 = y.pick ∧
    ∀ j (hj : j < 1536), (cell x.2.val j).val = (Y.w₁ ⟨j, hj⟩).val) ⦄) ?_
  · unfold Coordinator.finish_loop2
    refine index_loop _ (fun k s => ∀ j (hj : j < 1536), j < k → (cell s.val j).val = (Y.w₁ ⟨j, hj⟩).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' s hk e hs
      simp only [Coordinator.finish_loop2.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      have eu : u.val = (Y.w₁ ⟨k.val, by omega⟩).val := by rw [hu]; exact gw _ _ _
      step as ⟨r, hr⟩
      step as ⟨t, ht⟩
      step as ⟨a, back, ha, hb⟩
      step as ⟨w, hw⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, fun j hj hjk => ?_⟩
      rw [hb, ha', ha, cell_set s r t w k.val j hr ht]
      split_ifs with c
      · subst c; rw [← eu, hw]; simp
      · exact hs j hj (by omega)
    · intro it it' s e hs
      simp only [Coordinator.finish_loop2.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, fun j hj => hs j hj (by omega)⟩
  rintro ⟨y1, high⟩ ⟨ey1, hhigh⟩
  dsimp only at ey1 hhigh ⊢
  subst y1
  have e1 : vq sum.val 5 = Fips204.ofVec (Z' + Y.shift) := by
    ext i hi k hk
    have := hsum _ (finProdFinEquiv ((⟨i, hi⟩ : Fin 5), (⟨k, hk⟩ : Fin 256))).isLt
    rw [cell_pair] at this
    simp only [vq, Mldsa.rq, Fips204.ofVec, Vector.getElem_ofFn, this, ZMod.natCast_zmod_val]
  have e2 : vi high.val 6 = Fips204.ofVec fun i => ((Y.w₁ i).val : ℤ) := by
    ext i hi k hk
    have := hhigh _ (finProdFinEquiv ((⟨i, hi⟩ : Fin 6), (⟨k, hk⟩ : Fin 256))).isLt
    rw [cell_pair] at this
    simp only [vi, Mldsa.ri, Fips204.ofVec, Vector.getElem_ofFn, this]
  have red : AllRed sum.val 5 := ⟨by simp, fun i hi k hk => by
    have := hsum _ (finProdFinEquiv ((⟨i, hi⟩ : Fin 5), (⟨k, hk⟩ : Fin 256))).isLt
    rw [cell_pair] at this
    exact this ▸ ZMod.val_lt _⟩
  have ct : (bytes y.pick.ctilde.val).take 48 = Y.pick.ct := by rw [List.take_of_length_le (by simp [bytes]), hy.2.2.2.1]
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have asm := Mldsa.assemble_total c.verifier y.pick.ctilde.to_slice sum.to_slice high.to_slice out.slice hkey
  have ver := fun s => Mldsa.verify_mu_spec c.verifier μ s hkey
  revert asm ver
  generalize c.verifier = key at hset
  obtain ⟨set, ka, kt, ktr⟩ := key
  dsimp only at hset
  subst hset
  intro asm ver
  refine spec_bind asm ?_
  rintro ⟨good, s⟩ ⟨g1, -, g3⟩
  simp only [Mldsa.par, Array.val_to_slice] at g1 g3 ver
  change (_ ↔ _ ∧ _ ∧ _ ∧ _ ∧ (Fips204.assemble Fips204.ml65 _ _ _ ((bytes y.pick.ctilde.val).take 48) (vq sum.val 5) (vi high.val 6)).isSome) at g1
  change (_ → Fips204.assemble Fips204.ml65 _ _ _ ((bytes y.pick.ctilde.val).take 48) (vq sum.val 5) (vi high.val 6) = _) at g3
  rw [ct, e1, e2] at g1 g3
  clear asm
  unfold signature
  show (if good = true then _ else _ : Result _) ⦃ _ ⦄
  split
  · rw [g3 ‹_›]
    step with ver as ⟨v, hv⟩
    rw [deref_val] at hv
    split <;> rw [spec_ok]
    · rw [Option.filter_some, if_pos (by simpa using hv.1 ‹_›)]; rfl
    · rw [Option.filter_some, if_neg (by simpa using mt hv.2 ‹_›)]; rfl
  · rw [spec_ok]
    have := mt g1.2 ‹_›
    rcases e : Fips204.assemble Fips204.ml65 _ _ _ Y.pick.ct _ _ with _ | x
    · rfl
    · refine absurd ⟨by simp, ?_, red, by simp, by rw [e]; rfl⟩ this
      show out.val.length = _
      rw [ho, List.length_replicate]; exact hn

end Refine.OutsideTables.Desk.Proof
