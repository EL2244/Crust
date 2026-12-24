import Refine.GlazeLasting.Proof.Pool.Send
/-! # The tosses of a pool and its seeds -/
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
open MoulinUnaided.Wire (numberOf number_take number_bytes uncommit)

theorem add_piece (a : Std.Array U8 64#usize) {y : alloc.vec.Vec U8} (hy : y.val.length = 64) :
    pool.Run.total_loop0_loop0 ⟨0#usize, 64#usize⟩ a y 0#u32 ⦃ b => numberOf b.val ≡ numberOf a.val + numberOf y.val [MOD 256 ^ 64] ⦄ := by
  have la : a.val.length = 64 := by simp
  unfold pool.Run.total_loop0_loop0
  refine index_loop _ (fun k (s : Std.Array U8 64#usize × U32) => s.2.val ≤ 1 ∧ (∀ j, k ≤ j → s.1.val[j]! = a.val[j]!) ∧
    numberOf (s.1.val.take k) + 256 ^ k * s.2.val = numberOf (a.val.take k) + numberOf (y.val.take k)) _ _ 64#usize _ (by simp)
    ⟨by simp, fun _ _ => rfl, rfl⟩ ?_ ?_
  · rintro k it it' ⟨s, c⟩ hk e ⟨hc, same, sum⟩
    have hk : k.val < 64 := hk
    have ls : s.val.length = 64 := by simp
    dsimp only at hc same sum
    simp only [pool.Run.total_loop0_loop0.body, e, plumb, vec_at y (show k.val < _ by omega)]
    refine spec_bind (Array.index_usize_spec s k (by simpa using hk)) fun u eu => ?_
    rw [← getElem!_pos s.val, same k le_rfl] at eu
    have b1 : u.val < 256 := u.hBounds
    have b2 : (y.val[k.val]!).val < 256 := (y.val[k.val]!).hBounds
    refine spec_bind (U32.add_spec (by scalar_tac)) fun i hi => spec_bind (U32.add_spec (by scalar_tac)) fun t ht => ?_
    have ht : t.val = c.val + (u.val + (y.val[k.val]!).val) := by scalar_tac
    refine spec_bind (Array.update_spec s k _ (by simpa using hk)) fun s' es => ?_
    step as ⟨c', ec⟩
    have ec : c'.val = t.val / 256 := by rw [ec, Nat.shiftRight_eq_div_pow]
    have low : (UScalar.cast .U8 t).val = t.val % 256 := by simp [UScalar.cast_val_eq]
    refine ⟨_, rfl, by dsimp only; omega, fun j hj => ?_, ?_⟩
    · rw [← same j (by omega), es]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show k.val ≠ j by omega)]
    · have front : s'.val.take k = s.val.take k := by rw [es]; simp [List.take_set_of_le]
      have here : s'.val[k.val]! = UScalar.cast .U8 t := by rw [es]; simp [hk]
      dsimp only
      rw [number_take (by simp [hk]), number_take (by omega), number_take (by omega), front, here, low, ec, ← eu, pow_succ]
      have := Nat.div_add_mod t.val 256
      nlinarith [congrArg (256 ^ k.val * ·) this, congrArg (256 ^ k.val * ·) ht]
  · rintro it it' ⟨s, c⟩ e ⟨-, -, sum⟩
    simp only [pool.Run.total_loop0_loop0.body, e, plumb]
    refine spec.ret ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp), List.take_of_length_le (by simp [hy])] at sum
    rw [← sum]; exact (Nat.add_mul_mod_self_left _ _ _).symm

variable [Ext] (w : Words64) [Requests] {r : pool.Run} {ρ : Run} (h : Reads r ρ) (s : Seat ρ)
include w h s
theorem total_spec (lp : ρ.pieces.length = 256 * ρ.size) (n : U8) (hn : n.val = 1 ∨ n.val = 2) {m t Y y} (hm : 64 ≤ m ∧ m ≤ 96)
    (hy : Heard ρ.ch [plain (.echo t) [.bytes m] .signers .signers] Y y) : r.total n Y ⦃ x =>
      Alike (fun a b => coinOf a.1 = b.1 ∧ text a.2 = b.2 ∧ b.2.length = ρ.size * (m - 64)) x (ρ.total y n.val) ⦄ := by
  have big := usize_big
  have few : ρ.size ≤ 32 := h.request.fits.size.2
  have len : r.request.set.val.length = ρ.size := by rw [← nats_length, h.request.set]; rfl
  have lp' : r.pieces.val.length = 256 * ρ.size := by rw [← lp, ← h.pieces, text, bytes_length]
  have fits := heard_fits s.parties (s.at' ▸ s.place) hy (i := 0) rfl
  obtain ⟨hL, ⟨ep, -⟩, ef⟩ := hy
  rw [s.parties] at ep
  have f0 : y.fields[0]? = some (plain (.echo t) [.bytes m] .signers .signers) := by rw [ef]; rfl
  have are : MoulinUnaided.Wire.PartiesAre r.channel.parties ρ.ch.parties := MoulinUnaided.Wire.ChannelIs.are (c := seeded r.channel) h.channel
  let P (j : ℕ) := uncommit calls ρ.sid (ρ.ch.parties.number j) (tossName n.val) ((ρ.pieces.drop (128 * (2 * j + n.val - 1))).take 128) ((y.entry 0 j).take 64) 64
  let I (k : ℕ) (z : Std.Array U8 64#usize × alloc.vec.Vec U8 × Bool) := (z.2.2 = true ↔ ∀ x ∈ (List.range k).map P, x.isSome) ∧
    (z.2.2 = true → numberOf z.1.val ≡ (((List.range k).map P).map fun x => number (x.getD [])).sum [MOD 256 ^ 64]) ∧
    text z.2.1 = ((List.range k).flatMap fun j => (y.entry 0 j).drop 64) ∧ z.2.1.val.length = k * (m - 64)
  unfold pool.Run.total
  refine spec_bind (Pₘ := I ρ.size) ?_ ?_
  · unfold pool.Run.total_loop0
    refine index_loop _ I _ _ _ _ (by simp) ⟨by simp, fun _ => show numberOf (Array.repeat 64#usize 0#u8).val ≡ 0 [MOD _] by
      rw [Array.repeat_val, numberOf, nats, List.map_replicate, show (0#u8).val = 0 from rfl, Nat.ofDigits_replicate_zero], rfl, by simp⟩ ?_ ?_
    · rintro k it it' ⟨u, v, b⟩ hk e ⟨h1, h2, h3, h4⟩
      have hk : k.val < ρ.size := by simpa [len] using hk
      have mem : k.val ∈ y.parties.places .signers := by rw [ep, Ask.places_signers]; exact List.mem_range.2 hk
      have le := MoulinUnaided.Wire.entry_length f0 trivial (ep ▸ fits) mem
      have le : (y.entry 0 k.val).length = m := by simpa [MoulinUnaided.Wire.entry_same] using le
      have : k.val * (m - 64) ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
      dsimp only at h1 h2 h3 h4
      simp only [pool.Run.total_loop0.body, e, plumb, show pool.PIECE = 128#usize by unfold pool.PIECE; rfl]
      refine spec_bind (Usize.mul_spec (by simp; omega)) fun i hi => ?_
      have cast : (UScalar.cast .Usize n).val = n.val := by simp
      refine spec_bind (Usize.add_spec (by simp at hi; omega)) fun i2 h2' => spec_bind (Usize.sub_spec (by simp at hi h2' ⊢; omega)) fun i3 h3' => ?_
      have e3 : i3.val = 2 * k.val + n.val - 1 := by simp at hi h2' h3'; omega
      refine spec_bind (Usize.mul_spec (by simp; omega)) fun pos hpos => ?_
      have hpos : pos.val = 128 * (2 * k.val + n.val - 1) := by rw [← e3]; simpa using hpos
      refine spec_bind (MoulinUnaided.Wire.entry_spec (wide w) hL (i := 0#usize) (j := k) f0 trivial (ep ▸ fits.1) mem) fun o ho => ?_
      have ho : bytes o.val = y.entry 0 k.val := ho
      have lo : o.val.length = m := by rw [← bytes_length, ho, le]
      refine spec_bind (Usize.add_spec (by simp; omega)) fun i4 h4' => ?_
      have h4' : i4.val = pos.val + 128 := by simpa using h4'
      refine spec_bind (MoulinUnaided.Wire.vec_range r.pieces (by omega) (by omega)) fun x hx => ?_
      have lx : x.val.length = 128 := by have := congrArg List.length hx; simp at this; omega
      step as ⟨o1, ho1, lo1⟩
      refine spec_bind (MoulinUnaided.Wire.open_spec (n := r.channel) (e := .Toss n) (fun _ z => by cases z; omega) are
        (by rw [s.parties]; exact MoulinUnaided.Wire.places_all (ep ▸ mem)) x o1 (k := 64#usize) (by simp) lx) ?_
      rintro ⟨piece, holds⟩ ⟨lpc, hp⟩
      have hP : P k.val = if holds then some (bytes piece.val) else none := by
        rw [← hp, sid_bytes h, hx, ho1, show i4.val - pos.val = 128 by omega, hpos, ← text, h.pieces]
        simp only [P, ← ho, ← bytes_take]; simp [MoulinUnaided.Wire.titleOf, List.slice]
      refine spec_bind (add_piece u (by simpa using lpc)) fun u' hu' => ?_
      step as ⟨o2, ho2, lo2⟩
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, ?_, fun z => ?_, ?_, ?_⟩
      · simp only [List.range_succ, List.map_append, List.mem_append, or_imp, forall_and, ← h1, Bool.and_eq_true]
        cases holds <;> simp [hP]
      · obtain ⟨rfl, rfl⟩ : b = true ∧ holds = true := by simpa using z
        simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, hP, if_true, Option.getD_some, List.sum_singleton]
        rw [number, number_bytes]
        exact hu'.trans ((h2 rfl).add_right _)
      · rw [List.range_succ, List.flatMap_append, ← h3, text, hv', bytes_append, ho2, bytes_drop, ho]; simp [text]
      · rw [hv', List.length_append, h4, ho2, Nat.succ_mul]; simp [lo]
    · rintro it it' z e hz
      simp only [pool.Run.total_loop0.body, e, plumb]
      exact spec.ret ⟨_, rfl, by simpa [len] using hz⟩
  rintro ⟨u, v, b⟩ ⟨h1, h2, h3, h4⟩
  simp only [plumb]
  refine ex_bind (check_need _ h1) (fun _ _ _ hb => ?_) fun _ _ hb => ?_
  · obtain ⟨_, rfl, hb⟩ := alike_ok hb
    simp only [branch_ok, plumb, moulin_mpc.toss.Coin.on]
    refine spec.ret ⟨?_, h3, by rw [← h3, text, bytes_length, h4]⟩
    show Coin.mk _ _ _ = Coin.mk _ _ _
    rw [sid_bytes h, ← MoulinUnaided.Wire.le_64 (bytes u.val) (by simp), number_bytes, MoulinUnaided.Wire.le_eq, ← GlazeJoined.le_mod, h2 (h1.2 hb), GlazeJoined.le_mod]
    simp [P]
  · cases alike_err hb
    simp only [branch_err, residual_err, plumb]
    exact spec.ret rfl
omit s in
theorem seed_spec [Strings.Laws] (ll : ρ.list.length = ρ.size * ρ.ask.entry) (dg : Std.Array U8 64#usize) (x : Slice U8) (lx : x.length = ρ.size * 32) :
    r.seed dg x ⦃ z => Alike (fun _ v => Reads z.2 v) z.1 (ρ.seed (bytes dg.val) (bytes x.val)) ⦄ := by
  have few : ρ.size ≤ 32 := h.request.fits.size.2
  unfold pool.Run.seed Run.seed
  have := opens_spec w h false (Strings.tossCommit cshake) (fun i x hx => sid_bytes h ▸ Strings.Laws.tossCommit _ i x hx) r.listed.list.deref x
    (by rw [← ll, ← h.heard.1]; simp [text]) lx
  rw [deref_val, ← text, h.heard.1] at this
  refine ex_bind this (fun _ _ _ hb => ?_) fun _ _ hb => ?_
  · obtain ⟨_, rfl, -⟩ := alike_ok hb
    simp only [branch_ok, plumb]
    refine spec_bind (Strings.Laws.tossSeed _ _ dg x (by simp) (by omega)) fun a ha => spec.ret ?_
    rw [to_slice_val, h.request.key, h.request.sn] at ha
    exact { h with toss := congrArg some ha }
  · cases alike_err hb
    simp only [branch_err, residual_err, plumb]
    exact spec.ret rfl
omit s in
theorem first_seed_spec [Strings.Laws] [Tossed.Laws] (ll : (if ρ.ask.tossed then ρ.roots else ρ.list).length = ρ.size * ρ.ask.entry)
    (dg : Std.Array U8 64#usize) (x : alloc.vec.Vec U8) (lx : x.val.length = ρ.size * 32) : r.first_seed dg x ⦃ z => Alike (fun _ v => Reads z.2 v) z.1
      (if ρ.ask.tossed then ρ.earlySeed (bytes dg.val) (text x) else ρ.seed (bytes dg.val) (text x)) ⦄ := by
  have few : ρ.size ≤ 32 := h.request.fits.size.2
  unfold pool.Run.first_seed
  rw [h.request.tossed]
  split <;> rename_i t <;> simp only [t, if_true, if_false] at ll
  · unfold Run.earlySeed
    have := opens_spec w h true (Tossed.earlyCommit cshake) (fun i x hx => sid_bytes h ▸ Tossed.Laws.earlyCommit _ i x hx) r.listed.roots.deref x.deref
      (by rw [← ll, ← h.heard.2.1]; simp [text]) (by simpa using lx)
    rw [deref_val, deref_val, ← text, ← text, h.heard.2.1] at this
    refine ex_bind this (fun _ _ _ hb => ?_) fun _ _ hb => ?_
    · obtain ⟨_, rfl, -⟩ := alike_ok hb
      simp only [branch_ok, plumb]
      refine spec_bind (Tossed.Laws.early _ _ dg x.deref (by simp) (by simp; omega)) fun a ha => spec.ret ?_
      rw [to_slice_val, h.request.key, h.request.sn, deref_val] at ha
      exact { h with heard := ⟨h.heard.1, h.heard.2.1, ha, h.heard.2.2.2⟩ }
    · cases alike_err hb
      simp only [branch_err, residual_err, plumb]
      exact spec.ret rfl
  · simpa [text] using seed_spec w h (by simpa using ll) dg x.deref (by simpa using lx)
omit s in
theorem second_seed_spec [Strings.Laws] (ll : ρ.list.length = ρ.size * ρ.ask.entry) (dg : Std.Array U8 64#usize) (x : alloc.vec.Vec U8)
    (lx : ρ.ask.tossed → x.val.length = ρ.size * 32) : r.second_seed dg x ⦃ z => Alike (fun _ v => Reads z.2 v) z.1
      (if ρ.ask.tossed then ρ.seed (bytes dg.val) (text x) else pure ρ) ⦄ := by
  unfold pool.Run.second_seed
  rw [h.request.tossed]
  split <;> rename_i t
  · simpa [text] using seed_spec w h ll dg x.deref (by simpa using lx t)
  · exact spec.ret h
end Refine.GlazeLasting.Pool
