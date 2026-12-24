import Refine.RimeWider.Proof.Keygen.Start.Parts
/-! # Round 1 -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Trying Starting

theorem begin_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : keygen.Setup} {D : Description} (hs : IsSetup φ x D)
    (s : Array U8 64#usize) (i : U16) (fresh : Array U8 32#usize) : keygen.KeyGen.begin x s i fresh
      ⦃ (Gives (Sends (IsRun φ)) · (Run.begin φ D (bytes s.val) i.val (bytes fresh.val))) ⦄ := by
  have big := usize_big
  unfold Run.begin
  have ⟨_, _, hN, _⟩ := (tame hs.row.listed).sizes
  have en := hs.row.sizes.2.2.1
  have ⟨_, _, ld, _⟩ := described hs.read
  have lx : x.description.val.length = 69 + 4160 * D.ρ.N := by rw [← bytes_length, hs.description, ld]
  unfold keygen.KeyGen.begin
  dsimp only
  split_ifs with c0 c1
  · rw [need_bind_neg fun k => by have := mem_parties.1 k.1; subst c0; simp at this]; exact (spec_ok _).2 rfl
  · rw [need_bind_neg fun k => by have := mem_parties.1 k.1; scalar_tac]; exact (spec_ok _).2 rfl
  have i1 : 1 ≤ i.val := by scalar_tac
  have i2 : i.val ≤ D.ρ.N := by scalar_tac
  have hi : i.val ∈ D.ρ.parties := mem_parties.2 ⟨i1, i2⟩
  step as ⟨j1, e1⟩
  simp only [lift, bind_tc_ok]
  have e2 : (core.convert.num.FromUsizeU16.from j1).val = i.val - 1 := by simp [e1]
  generalize core.convert.num.FromUsizeU16.from j1 = j2 at e2
  step as ⟨j3, e3⟩
  step as ⟨j4, e4⟩
  step as ⟨j5, e5⟩
  step as ⟨a, ea⟩
  step as ⟨j6, e6⟩
  step as ⟨j7, e7⟩
  rw [e3, e2] at e4
  refine spec_bind (AllLive.Tie.vec_range x.description a j7 (by omega) (by omega)) fun own ho => ?_
  have eo : bytes own.val = D.enrolment i.val := by
    rw [ho, bytes_take, bytes_drop, hs.description, Description.enrolment, part, show j7.val - a.val = 4160 by omega, ea, e4, e5]
  refine spec_bind (enrol_spec' hX s) fun v ⟨_, hv⟩ => ?_
  rw [wipe.Wiped.new, bind_tc_ok, show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = ok v.slice from rfl, bind_tc_ok,
    ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq own v.slice), bind_tc_ok]
  have same : own.val = v.slice.val ↔ D.enrolment i.val = enrol φ (bytes s.val) := by rw [← eo, ← (hv : _ = _), bytes_inj]; rfl
  split_ifs with c2
  · rw [need_bind_neg fun k => by simp [same.2 k.2] at c2]; exact (spec_ok _).2 rfl
  rw [need_bind_pos ⟨hi, same.1 (by simpa using c2)⟩]
  refine spec_bind (hX.run s x.did fresh) fun run hr => spec_bind (one_spec i ⟨i1, by omega⟩) fun one h1 => ?_
  refine spec_bind (holding_spec x.holders.deref one (l := D.ρ.holders φ) (by rw [deref_val]; exact hs.holders) fun S hS =>
    (holders_mem hs.fills hs.row.listed hS).2.trans (Finset.Icc_subset_Icc_right hN)) fun held hh => ?_
  refine spec_bind (hX.subSeed64 s _) fun kem hk => spec_bind (hX.subSeed s _) fun id hd => ?_
  obtain ⟨u, hu⟩ : ∃ u : Run, u = ⟨D, bytes s.val, i.val, φ.H "run" [bytes s.val, D.did φ, bytes fresh.val], [], default, default,
    [], none⟩ := ⟨_, rfl⟩
  have ur : bytes run.val = u.run := by rw [hr, hu, hs.did]; rfl
  have uh : nats held.val = u.held φ := by rw [hh, h1, hu]; rfl
  have few : (u.held φ).length ≤ 735471 := by
    rw [hu]; exact (held_length hs.row.listed _).trans (tame hs.row.listed).counts.1
  have lh : held.val.length = (u.held φ).length := by rw [← uh, nats_length]
  have us : IsSetup φ x u.d := hu ▸ hs
  step as ⟨n, hn⟩
  step as ⟨z, hz, lz⟩
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (draw_of hX _ (u := u) ur _ "coin" (by simp; rfl) _) fun w ⟨w1, w2⟩ => ?_
  refine spec_bind (cut_spec _ _ _ (by simp [w1])) fun coin hc => ?_
  have ec : bytes coin.val = u.draw φ "coin" 0 := (cut_whole w1 hc).trans w2
  refine spec_bind (encapsulate_spec hX (u := u) us ur (by rw [hu]) rfl) ?_
  rintro ⟨cts, k⟩ ⟨k1, k2, k3, k4⟩
  dsimp only at k1 k2 k3 k4
  have ks : k.s = x := by rw [k1]
  have kc : k.coin = coin := by rw [k1]
  show (core.array.Array.index _ k.coin () >>= _) ⦃ _ ⦄
  rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) k.coin () =
    ok k.coin.to_slice from rfl, bind_tc_ok]
  refine spec_bind (hX.coin _ i _ _) fun cm hm => ?_
  refine spec_bind (Lengths.both_spec _ _ (by rw [deref_val]; simp; omega)) fun body hy => ?_
  obtain ⟨b, hb⟩ : ∃ b : Slice U8, b = cm.to_slice := ⟨_, rfl⟩
  rw [← hb] at hy
  replace hb : b.val = cm.to_slice.val := by rw [hb]
  refine spec_bind (draw_seeds_spec hX (u := u) (ks ▸ us) (by rw [k1]; exact ur) (by rw [k1, hu]) (by rw [k1]; exact uh)
    (by rw [k1, ← lh]; simp [hz, hn])) fun y ⟨y1, y2, y3⟩ => ?_
  obtain ⟨w, hw⟩ : ∃ w : Run, w = { u with
    pair := fun j => (φ.enc ((u.d.enrolment j).drop 2592) (u.draw φ "kem-coins" j)).2, seeds := u.draw φ "seed" } := ⟨_, rfl⟩
  have wr : w.round = 1 := by rw [hw, hu]; rfl
  have core : Core φ y w 1 := by
    rw [y1, k1, hw]
    refine ⟨us, by rw [hu]; exact ⟨rfl, hi⟩, ur, ?_, ?_, uh, ec, ⟨y2, fun m hm hd => y3 m hm (hd.resolve_left (by omega))⟩,
      fun _ => k2, fun c => by omega, fun c => by omega, fun c => by omega, fun c => by omega, fun c => by omega, fun c => by omega⟩
    · rw [hu]; exact hk
    · rw [hu]; exact hd
  refine spec_bind (entry_spec hX (w := w) (wr ▸ core) 1#u8 ⟨by rw [wr]; rfl, by rw [y1, k1], by simp⟩
    (by rw [wr, y1, k1, hw]; exact us.did) body (by rw [hy, hb, deref_val]; simp; omega)) ?_
  rintro ⟨r, x'⟩ g
  have eb : bytes body.val = φ.H "coin-commitment" [u.d.did φ, le 2 i.val, bytes cts.val, u.draw φ "coin" 0] ++ bytes cts.val := by
    rw [hy, bytes_append, hb, to_slice_val, hm, ks, us.did, kc, to_slice_val, ec, deref_val]; rfl
  rw [eb, k3, hw] at g
  subst hu
  obtain ⟨m, t, rfl, e, g1, g2⟩ | ⟨e, rfl, g'⟩ := Gives.cases g
  · refine then_ok ((spec_ok _).2 ?_)
    erw [e]; exact ⟨g1, g2⟩
  · refine then_err (leave ?_)
    erw [g']; rfl
theorem start_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) (s : Array U8 64#usize) (i : U16) (d : Slice U8)
    (fresh : Array U8 32#usize) (hF : Served φ (bytes d.val)) : keygen.KeyGen.start s i d fresh
      ⦃ (Gives (Sends (IsRun φ)) · (Run.start φ (bytes s.val) i.val (bytes d.val) (bytes fresh.val))) ⦄ := by
  unfold keygen.KeyGen.start Run.start
  refine spec_bind (setup_read_spec hX d hF) fun r k => ?_
  obtain ⟨x, D, rfl, e, hs⟩ | ⟨e, rfl, k'⟩ := k.cases
  swap
  · rw [k']; exact then_err (leave rfl)
  rw [e, ok_bind]
  exact then_ok (begin_spec hX hs s i fresh)
end Refine.RimeWider
