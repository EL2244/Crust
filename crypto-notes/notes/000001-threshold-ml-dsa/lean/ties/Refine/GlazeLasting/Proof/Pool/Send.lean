import Refine.GlazeLasting.Proof.Use.Pool
import Refine.GlazeLasting.Proof.Pool.Go
import Refine.GlazeJoined.Proof.Base.Hash
/-! # A round leaves, a toss opens, and secrets meet their commitments -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs

theorem wide (w : Words64) : Wide := by unfold Wide; simp [Usize.max, Usize.numBits, show System.Platform.numBits = 64 from w]
variable [Ext] (w : Words64) [Requests] {r : pool.Run} {ρ : Run} (h : Reads r ρ)
/-- The channel is that of the request at the own place. -/
structure Seat (ρ : Run) : Prop where
  (place : ρ.place < ρ.size) (parties : ρ.ch.parties = ρ.ask.ps) (at' : ρ.ch.place = ρ.place) (party : ρ.ch.party)
omit w in
theorem Run.Fine.seat (f : ρ.Fine) : Seat ρ := ⟨f.place, f.ch.1, f.ch.2.1, f.ch.2.2.1⟩
omit w in
theorem due_some {T} (a : T) : pool.due (some a) = ok (.Ok a) := rfl
include w h
theorem send_spec (s : Seat ρ) (few : ρ.round < 2 ^ 20) {d : alloc.vec.Vec (alloc.vec.Vec U8)} {data} (hd : owned d.val = data)
    (sized : List.Forall₂ (Sized ρ.ch) (ρ.ask.fields (ρ.round + 1)) data) :
    r.send d ⦃ x => ∃ m, x.1 = .Ok (.Send m) ∧ text m = (ρ.send data).1 ∧ Reads x.2 (ρ.send data).2 ⦄ := by
  have big := usize_big
  unfold pool.Run.send
  refine spec_bind (Usize.add_spec (by rw [h.numbers.2.2]; simp; omega)) fun i hi => ?_
  have hi : i.val = ρ.round + 1 := by rw [← h.numbers.2.2]; simpa using hi
  refine spec_bind (Requests.fields i h.request) fun v hv => ?_
  simp only [moulin_mpc.channel.Round.new, bind_tc_ok]
  refine spec_bind (spec_fixed (send_fixed _ _) (chan_send (wide w) h.channel s.party (r := ⟨ρ.ask.fields (ρ.round + 1), data⟩)
    ⟨by rw [s.parties, ← hi]; exact hv, hd, sized⟩)) ?_
  rintro ⟨o, c⟩ ⟨⟨h1, h2, h3⟩, fixed⟩
  have crs : c.crs_seed = none := (congrArg (·.2.crs_seed) fixed).trans h.idle.1
  rw [Ask.senders_fields, s.parties, Ask.places_signers, if_pos (List.mem_range.2 (s.at' ▸ s.place))] at h3
  obtain ⟨m, rfl, hm⟩ := Option.map_eq_some_iff.1 h3
  simp only [due_some, branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  exact (spec_ok _).2 ⟨m, rfl, hm, { h with
    numbers := ⟨h.numbers.1, h.numbers.2.1, hi⟩, channel := h1, waiting := fun _ e => Option.some.inj e ▸ h2, idle := ⟨crs, nofun⟩ }⟩
theorem size_spec : r.size ⦃ x => x.val = ρ.ask.entry ⦄ := (Requests.counts h.request).2.2.2.2.1
omit w in
theorem sid_eq : r.sid = ok r.channel.sid := rfl
omit w in
theorem sid_bytes : bytes r.channel.sid.val = ρ.sid := h.channel.sid
omit w in
theorem set_at {j : ℕ} (hj : j < ρ.size) : j < r.request.set.val.length ∧ r.request.set.val[j]!.val = ρ.ask.set[j]! := by
  have e := h.request.set
  have lt : j < r.request.set.val.length := by rw [← nats_length, e]; exact hj
  exact ⟨lt, by rw [← e]; simp [nats, lt]⟩
theorem opens_spec (early : Bool) (commit : Bytes → ℕ → Bytes → Bytes)
    (hc : ∀ i (x : Slice U8), x.length < 2 ^ 32 → (if early then glaze_joined.tossed.early_commit r.channel.sid i x else strings.toss_commit r.channel.sid i x)
      ⦃ y => bytes y.val = commit ρ.sid i.val (bytes x.val) ⦄) (entries secrets : Slice U8) (le : entries.length = ρ.size * ρ.ask.entry)
    (ls : secrets.length = ρ.size * 32) :
    r.opens entries secrets early ⦃ x => Alike (fun _ _ => True) x (ρ.opens commit (bytes entries.val) (bytes secrets.val)) ⦄ := by
  have big := usize_big
  have few := h.request.fits.size; have en := h.request.fits.entry
  have len : r.request.set.val.length = ρ.size := by rw [← nats_length, h.request.set]; rfl
  unfold pool.Run.opens
  refine spec_bind (size_spec w h) fun size hs => ?_
  simp only [sid_eq h, bind_tc_ok]
  let P (j : ℕ) := commit ρ.sid ρ.ask.set[j]! (cut 32 ρ.size (bytes secrets.val))[j]! = (cut ρ.ask.entry ρ.size (bytes entries.val))[j]!.drop (ρ.ask.entry - 64)
  refine spec_bind (Pₘ := fun b => b = true ↔ ∀ j < ρ.size, P j) ?_ fun b hb => spec_mono (check_need _ hb) fun x hx => by
    rcases alike_either hx with ⟨_, _, rfl, e, -⟩ | ⟨_, rfl, e⟩ <;> (rw [Run.opens, e]; trivial)
  unfold pool.Run.opens_loop
  refine index_loop _ (fun k (b : Bool) => b = true ↔ ∀ j < k, P j) _ _ _ _ (by simp) (by simp) (fun k it it' b hk e hb => ?_) fun it it' b e hb => ?_
  · have hk : k.val < ρ.size := by simpa [len] using hk
    have room : (k.val + 1) * ρ.ask.entry ≤ ρ.size * ρ.ask.entry := Nat.mul_le_mul_right _ hk
    have top : ρ.size * ρ.ask.entry ≤ 32 * 2 ^ 18 := Nat.mul_le_mul few.2 en.2
    have one : ρ.ask.entry ≤ (k.val + 1) * ρ.ask.entry := Nat.le_mul_of_pos_left _ (by omega)
    have sz : ρ.size ≤ 32 := few.2
    obtain ⟨lt, ea⟩ := set_at h hk
    simp only [pool.Run.opens_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at _ lt, show strings.SECRET = 32#usize by unfold strings.SECRET; rfl, Std.lift]
    refine spec_bind (Usize.mul_spec (by simp; omega)) fun i hi => spec_bind (Usize.add_spec (by simp; omega)) fun i1 h1 =>
      spec_bind (Usize.mul_spec (by simp at h1 ⊢; omega)) fun i2 h2 => ?_
    simp at hi h1 h2
    refine spec_bind (MoulinUnaided.Wire.slice_range secrets (by omega) (by simp at ls; omega)) fun sec hsec => ?_
    have lsec : sec.length < 2 ^ 32 := by have := congrArg List.length hsec; simp at this ⊢; omega
    refine spec_bind (hc _ sec lsec) fun due hdue => ?_
    refine spec_bind (Usize.add_spec (by simp; omega)) fun i3 h3 => ?_
    simp at h3
    refine spec_bind (Usize.mul_spec (by rw [hs, h3, mul_comm]; omega)) fun i4 h4 => ?_
    rw [hs, h3, mul_comm] at h4
    refine spec_bind (Usize.sub_spec (by simp; omega)) fun i5 h5 => spec_bind (Usize.add_spec (by simp; omega)) fun i6 h6 => ?_
    simp at h5 h6
    refine spec_bind (Usize.mul_spec (by rw [hs, h6, mul_comm]; omega)) fun i7 h7 => ?_
    rw [hs, h6, mul_comm] at h7
    refine spec_bind (MoulinUnaided.Wire.slice_range entries (by omega) (by simp at le; omega)) fun s1 hs1 => ?_
    refine spec_bind (MoulinUnaided.Wire.same_spec _ _) fun b' hb' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have here : b' = true ↔ P k.val := by
      rw [hb', ← bytes_inj, to_slice_val, hdue, hs1, hsec, ea]
      have a1 : (cut 32 ρ.size (bytes secrets.val))[k.val]! = ((bytes secrets.val).drop i.val).take (i2.val - i.val) := by
        rw [show i2.val - i.val = 32 by omega, hi]; simp [cut, hk]
      have a2 : (cut ρ.ask.entry ρ.size (bytes entries.val))[k.val]!.drop (ρ.ask.entry - 64) = ((bytes entries.val).drop i5.val).take (i7.val - i5.val) := by
        have : (k.val + 1) * ρ.ask.entry = ρ.ask.entry * k.val + ρ.ask.entry := by ring
        simp only [cut, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some, List.drop_take, List.drop_drop]
        congr 1
        · omega
        · congr 1; omega
      simp only [P, a1, a2]
    rw [Bool.and_eq_true, hb, here, Nat.forall_lt_succ_right]
  · simp only [pool.Run.opens_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [len] using hb⟩
end Refine.GlazeLasting.Pool
