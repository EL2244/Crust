import Refine.RimeEarned.Proof.Groups.Run.Commit.Draws
import Refine.RimeEarned.Proof.Groups.Run.Commit.Points
import Refine.RimeEarned.Proof.Groups.Run.Commit.Mask
/-! # Round 3 -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn
open Cm
variable {x : groups.run.KeyGen} {u : Run}
omit [rime_earned.Ext] in
theorem Cm.sentTo_length (h3 : Three u.d.ρ) [rime_earned.Ext] (a : ℕ → ℤ) (j : ℕ) : (sentTo u a j).length ≤ 4480 := by
  unfold sentTo
  split_ifs
  · simp
  · rw [packed_length _ _ _ (by norm_num), h3.nums.2.1]
theorem Cm.last_call (h : Paired x u) (hs : Sums x u) {a} (sent : alloc.vec.Vec (alloc.vec.Vec U8)) (hl : sent.val.length = u.d.ρ.N - 1)
    (he : ∀ b < u.d.ρ.N - 1, bytes (sent.val[b]!).val = sentTo u a (other u.k.i b)) (m : Usize) (hm : m.val = u.d.ρ.N - 1)
    (out : alloc.vec.Vec U8) (ho : out.val.length = 64) (i : Usize) (hi : i.val = u.k.i) :
    groups.run.KeyGen.commit_loop ⟨0#usize, m⟩ x.d x.i x.round x.kem x.run x.identity x.hedge x.held x.dealers x.seeds x.sent x.roots x.own
      x.listed x.sid x.salt x.rho x.sums x.share x.drawn x.opening x.guard i sent out
      ⦃ r => bytes r.val = bytes out.val ++ u.others.flatMap fun j => sentTo u a j ++ u.agree u.k.i j j (sentTo u a j) ⦄ := by
  have := @usize_big
  have p := h.party
  have hN : u.d.ρ.N ≤ 25 := by have := h.desc.cls.three.nums.1; omega
  unfold groups.run.KeyGen.commit_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length ≤ 64 + 4512 * k ∧ bytes r.val = bytes out.val ++
    ((List.range k).map (other u.k.i)).flatMap fun j => sentTo u a j ++ u.agree u.k.i j j (sentTo u a j)) _ _ _ _ (by simp)
    ⟨by omega, by simp⟩ ?_ ?_
  · rintro b it it' r hb e ⟨a1, a2⟩
    have hb : b.val < u.d.ρ.N - 1 := by omega
    unfold groups.run.KeyGen.commit_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, whole_index]
    refine spec_bind (vec_index sent b (by omega)) fun v hv => ?_
    have ev : bytes v.val = sentTo u a (other u.k.i b.val) := hv ▸ he _ hb
    have lv : v.val.length ≤ 4480 := by rw [← bytes_length, ev]; exact sentTo_length h.desc.cls.three _ _
    refine spec_bind (extend_spec r _ (by rw [deref_val]; omega)) fun r1 h1 => spec_bind (other_call _ b (by omega)) fun j hj => ?_
    replace hj : j.val = other u.k.i b.val := p.1 ▸ hj
    refine spec_bind (vec_index sent b (by omega)) fun v' hv' => spec_bind (agree_call h hs i j b hb (.inl ⟨hi, hj⟩) _) fun w hw =>
      spec_bind (extend_spec r1 _ (by simp [h1]; omega)) fun r2 h2 => (spec_ok _).2 ⟨_, rfl, by simp [h2, h1]; omega, ?_⟩
    rw [deref_val, hv', ← hv, ev, hi, hj] at hw
    rw [h2, h1, bytes_append, bytes_append, a2, deref_val, ev, Array.val_to_slice, hw, List.range_succ, List.map_append, List.flatMap_append]
    simp
  · rintro it it' r e ⟨_, a2⟩
    unfold groups.run.KeyGen.commit_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [Run.others, others_eq p.2, ← hm]; exact a2⟩
theorem commit_call (h : After2 x u) (hr : u.round = 2) (b : Slice U8) (he : u.tests (bytes b.val) = .ok () → (u.tossed (bytes b.val)).Ends) :
    groups.run.KeyGen.commit x b ⦃ r x' => Steps After3 x (u.commit (bytes b.val)) r x' ⦄ := by
  have := @usize_big
  have p := h.party
  have T := tests_eq p.2 hr (bytes b.val)
  unfold groups.run.KeyGen.commit Run.commit Steps
  refine spec_bind (n_call h.desc) fun n ⟨hn, lo, hi⟩ => ?_
  step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
  have h4 : i4.val = 64 * u.d.ρ.N + 32 * (u.d.ρ.N - 1) := by omega
  split_ifs with c
  · rw [T, need_neg (by rw [bytes_length, ← h4]; simpa [UScalar.eq_equiv] using c)]; exact (spec_ok _).2 rfl
  have lb : b.val.length = 64 * u.d.ρ.N + 32 * (u.d.ρ.N - 1) := by rw [← h4]; simpa [UScalar.eq_equiv] using c
  rw [need_pos (by rw [bytes_length, lb]), ok_bind] at T
  step as ⟨i5, h5⟩
  step as ⟨coins, hc, _⟩
  replace hc : coins.val = b.val.take i5.val := by rw [hc]; simp [List.slice]
  have ec : bytes coins.val = (bytes b.val).take (64 * u.d.ρ.N) := by rw [hc, bytes_take, h5, hn]
  refine spec_bind (coins_open_call h.desc _ coins (by rw [deref_val, ← bytes_length, h.listed.1, h.listed.2])
    (by rw [hc, List.length_take]; omega)) fun b1 hb1 => ?_
  rw [deref_val, h.listed.1, ec] at hb1
  split_ifs with c1
  swap
  · rw [T, need_neg fun z => c1 (hb1.2 z.1)]; exact (spec_ok _).2 rfl
  step as ⟨i6, h6⟩
  step as ⟨s1, hs1, _⟩
  refine spec_bind (all_same_call h s1 (by rw [hs1, List.length_drop]; omega)) fun b2 hb2 => ?_
  rw [hs1, bytes_drop, h6, hn] at hb2
  split_ifs with c2
  swap
  · rw [T, need_neg fun z => c2 (hb2.2 z.2)]; exact (spec_ok _).2 rfl
  rw [need_pos ⟨hb1.1 c1, hb2.1 c2⟩] at T
  have E := he T
  rw [T, ok_bind]
  refine spec_bind (toss_call _ _ coins) fun ⟨rho, salt⟩ ⟨t1, t2⟩ => ?_
  rw [h.sid, ec] at t1 t2
  simp only [Std.uncurry_apply_pair]
  have hsalt : bytes salt.val = (u.tossed (bytes b.val)).k.salt := t2
  have hrho : bytes rho.val = (u.tossed (bytes b.val)).rho := t1
  have C : Core { x with sent := alloc.vec.Vec.new _, salt := salt, rho := rho } (u.tossed (bytes b.val)) :=
    ⟨h.desc, h.row, h.party, h.identity, h.hedge, h.held, h.dealers, h.own, h.shared⟩
  have hroots : Roots x (u.tossed (bytes b.val)) := h.roots
  have hsid : bytes x.sid.val = (u.tossed (bytes b.val)).k.sid := h.sid
  have hrun : bytes x.run.val = (u.tossed (bytes b.val)).run := h.run
  have ei : u.k.i = (u.tossed (bytes b.val)).k.i := rfl
  have ed : u.d = (u.tossed (bytes b.val)).d := rfl
  have hsums := h.sums
  rw [ei, ed]
  rw [ei, ed] at p
  rw [ed] at hn lo hi hsums
  generalize u.tossed (bytes b.val) = w at *
  refine spec_bind (draws_call C hsid hsalt hrun hsums) fun ⟨r, x1⟩ hr1 => ?_
  cases r with
  | Err e =>
    obtain ⟨rfl, q⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, cm_residual, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ?_
    cases h1 : w.k.part (w.draw 5 0 64) with
    | none => exact rfl
    | some _ => cases h2 : w.k.drawn with
      | none => exact rfl
      | some _ =>
        rw [must_some, ok_bind, must_some, ok_bind, need_neg ((q.resolve_left (by simp [h1])).resolve_left (by simp [h2]))]; exact rfl
  | Ok v =>
    obtain ⟨⟨a, ea, ha, hw⟩, sums, ws, dr, rfl, edr, hS⟩ := hr1
    rw [show w.k.part (w.draw 5 0 64) = some a from ea, edr, must_some, ok_bind, must_some, ok_bind, need_pos sums, ok_bind]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
    have P1 : Paired { x with sent := alloc.vec.Vec.new _, salt := salt, rho := rho, sums := ws, drawn := dr } w :=
      ⟨C.desc, C.party, hsalt, hroots, E⟩
    refine spec_bind (points_call P1 _ (by rw [deref_val]; exact ha) hw) fun ⟨sent, x2⟩ ⟨l1, l2, sh, ex, hsh⟩ => ?_
    subst ex
    simp only [Std.uncurry_apply_pair]
    have P2 : Paired { x with sent := alloc.vec.Vec.new _, salt := salt, rho := rho, sums := ws, drawn := dr, share := sh } w :=
      ⟨C.desc, C.party, hsalt, hroots, E⟩
    refine spec_bind (contribution_call P2 hrun hrho _ (by rw [deref_val]; exact ha) hw) fun r1 hr1 => ?_
    generalize image w.d.ρ w.rho a = y at hr1
    rcases r1 with op | e <;> rcases y with z | t <;> simp only [gives_ok, gives_err, gives_ok_err, gives_err_ok] at hr1
    swap
    · simp only [cm_residual, bind_tc_ok]; exact (spec_ok _).2 hr1
    rw [ok_bind]
    simp only [wipe.Wiped.new, bind_tc_ok, ct.open, lift]
    refine spec_bind (commitment_call _ x.i (by omega) _) fun com hcom =>
      spec_bind (waiting_call _ (by show sh.val.length ≤ 15; rw [hsh.1]; norm_num)) fun g hg => ?_
    rw [deref_val, hr1.1, p.1] at hcom
    step as ⟨i7, h7⟩; step as ⟨i8, h8⟩; step as ⟨i9, h9⟩
    refine spec_bind (total_call _ (by rw [deref_val]; omega) fun k hk => ?_) fun tt ht => ?_
    · rw [deref_val] at hk ⊢
      rw [← bytes_length, l2 k (by omega)]; exact sentTo_length C.desc.cls.three _ _
    step as ⟨i11, h11⟩
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o ho => ?_
    step as ⟨i12, h12⟩
    have P3 : Paired { x with
        sent := alloc.vec.Vec.new _, salt := salt, rho := rho, sums := ws, drawn := dr, share := sh,
        run := Array.repeat 64#usize 0#u8, own := com, opening := op, guard := g } w := ⟨C.desc, C.party, hsalt, hroots, E⟩
    refine spec_bind (last_call P3 hS sent l1 l2 i12 (by omega) o (by simp [ho]) x.i p.1) fun out hout => (spec_ok _).2 ⟨?_,
      ⟨⟨⟨C.desc, C.row, C.party, C.identity, C.hedge, C.held, C.dealers, C.own, C.shared⟩, hsid, hsalt, hrho, rfl, hsh, hroots, hg⟩,
        hsid ▸ hcom, hr1.1, hS, E⟩, rfl⟩
    show bytes out.val = _
    rw [hout, ho, with_capacity_val, List.nil_append, Array.val_to_slice, hcom]
    show commitment (bytes x.sid.val) _ _ ++ _ = _
    rw [hsid]; rfl
end Rn
end Refine.RimeEarned.Groups
