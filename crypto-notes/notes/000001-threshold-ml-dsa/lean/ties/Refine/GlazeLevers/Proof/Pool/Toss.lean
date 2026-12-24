import Refine.GlazeLevers.Proof.Pool.Send
/-! # The toss of a pool -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store Sends
open GlazeLasting.Pool hiding Ask Run Next RequestIs TaskIs Requests Reads RunIs NextIs Starts Laws Fns Seat Drawn Went Sits Took
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs Runs.step Runs.bind Runs.map Runs.some)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb readMod residual_err senders tossName vec_at)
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

variable [Ext] (w : Words64) [Requests] [Strings.Laws] {r : pool.Run} {ρ : Run} (h : Reads r ρ) (s : Seat ρ)
include w h s
theorem total_spec (lp : ρ.pieces.length = 128 * ρ.size) (ll : ρ.list.length = ρ.size * ρ.ask.entry) {t more Y y}
    (hy : Heard ρ.ch (plain (.echo t) [.bytes 96] .signers .signers :: more) Y y) : r.total Y ⦃ x =>
      Alike (fun a b => bytes a.1.val = b.1 ∧ text a.2 = b.2 ∧ b.2.length = ρ.size * 32) x (ρ.total y) ⦄ := by
  have big := usize_big
  have few : ρ.size ≤ 32 := h.request.fits.size.2
  have en := h.request.fits.entry
  have len : r.request.set.val.length = ρ.size := by rw [← nats_length, h.request.set]; rfl
  have lp' : r.pieces.val.length = 128 * ρ.size := by rw [← lp, ← h.pieces.2, text, bytes_length]
  have le' : r.listed.list.val.length = ρ.size * ρ.ask.entry := by rw [← ll, ← h.heard, text, bytes_length]
  have fits := heard_fits s.parties (s.at' ▸ s.place) hy (i := 0) rfl
  obtain ⟨hL, ⟨ep, -⟩, ef⟩ := hy
  rw [s.parties] at ep
  have f0 : y.fields[0]? = some (plain (.echo t) [.bytes 96] .signers .signers) := by rw [ef]; rfl
  have are : MoulinUnaided.Wire.PartiesAre r.channel.parties ρ.ch.parties := MoulinUnaided.Wire.ChannelIs.are (c := seeded r.channel) h.channel
  have each (j) (hj : j < ρ.size) : (y.entry 0 j).length = 96 := by
    have := MoulinUnaided.Wire.entry_length f0 trivial (ep ▸ fits) (show j ∈ y.parties.places .signers by rw [ep, Ask.places_signers]; exact List.mem_range.2 hj)
    simpa [MoulinUnaided.Wire.entry_same] using this
  let P (j : ℕ) := uncommit calls ρ.sid (ρ.ch.parties.number j) (tossName 1) ((ρ.pieces.drop (128 * j)).take 128) ((y.entry 0 j).take 64) 64
  let O (j : ℕ) := Strings.tossCommit cshake ρ.sid ρ.ask.set[j]! ((y.entry 0 j).drop 64) = (cut ρ.ask.entry ρ.size ρ.list)[j]!.drop (ρ.ask.entry - 64)
  let I (k : ℕ) (z : Std.Array U8 64#usize × alloc.vec.Vec U8 × Bool) := (z.2.2 = true ↔ (∀ x ∈ (List.range k).map P, x.isSome) ∧ ∀ j < k, O j) ∧
    (z.2.2 = true → numberOf z.1.val ≡ (((List.range k).map P).map fun x => number (x.getD [])).sum [MOD 256 ^ 64]) ∧
    text z.2.1 = ((List.range k).flatMap fun j => (y.entry 0 j).drop 64) ∧ z.2.1.val.length = k * 32
  unfold pool.Run.total
  refine spec_bind (size_spec w h) fun size hs => spec_bind (Pₘ := I ρ.size) ?_ ?_
  · unfold pool.Run.total_loop0
    refine index_loop _ I _ _ _ _ (by simp) ⟨by simp, fun _ => show numberOf (Array.repeat 64#usize 0#u8).val ≡ 0 [MOD _] by
      rw [Array.repeat_val, numberOf, nats, List.map_replicate, show (0#u8).val = 0 from rfl, Nat.ofDigits_replicate_zero], rfl, by simp⟩ ?_ ?_
    · rintro k it it' ⟨u, v, b⟩ hk e ⟨h1, h2, h3, h4⟩
      have hk : k.val < ρ.size := by simpa [len] using hk
      have mem : k.val ∈ y.parties.places .signers := by rw [ep, Ask.places_signers]; exact List.mem_range.2 hk
      have room : (k.val + 1) * ρ.ask.entry ≤ ρ.size * ρ.ask.entry := Nat.mul_le_mul_right _ hk
      have top : ρ.size * ρ.ask.entry ≤ 32 * 2 ^ 20 := Nat.mul_le_mul few en.2
      have one : ρ.ask.entry ≤ (k.val + 1) * ρ.ask.entry := Nat.le_mul_of_pos_left _ (by omega)
      obtain ⟨lt, ea⟩ := set_at h hk
      dsimp only at h1 h2 h3 h4
      simp only [pool.Run.total_loop0.body, e, plumb, show pool.PIECE = 128#usize by unfold pool.PIECE; rfl, vec_at _ lt]
      refine spec_bind (Usize.mul_spec (by simp; omega)) fun pos hpos => spec_bind (Usize.add_spec (by simp; omega)) fun i2 h2' =>
        spec_bind (Usize.mul_spec (by simp at h2' ⊢; omega)) fun i4 h4' => ?_
      simp at hpos h2' h4'
      refine spec_bind (MoulinUnaided.Wire.vec_range r.pieces (by omega) (by omega)) fun x hx => ?_
      have lx : x.val.length = 128 := by have := congrArg List.length hx; simp at this; omega
      refine spec_bind (MoulinUnaided.Wire.entry_spec (wide w) hL (i := 0#usize) (j := k) f0 trivial (ep ▸ fits.1) mem) fun o ho => ?_
      have ho : bytes o.val = y.entry 0 k.val := ho
      have lo : o.val.length = 96 := by rw [← bytes_length, ho, each _ hk]
      step as ⟨o1, ho1, lo1⟩
      refine spec_bind (MoulinUnaided.Wire.open_spec (n := r.channel) (e := .Toss 1#u8) (fun _ z => by cases z; simp) are
        (by rw [s.parties]; exact MoulinUnaided.Wire.places_all (ep ▸ mem)) x o1 (k := 64#usize) (by simp) lx) ?_
      rintro ⟨piece, holds⟩ ⟨lpc, hp⟩
      have hP : P k.val = if holds then some (bytes piece.val) else none := by
        rw [← hp, sid_bytes h, hx, ho1, show i4.val - pos.val = 128 by omega, hpos, ← text, h.pieces.2]
        simp only [P, ← ho, ← bytes_take]; simp [MoulinUnaided.Wire.titleOf, List.slice]
      refine spec_bind (add_piece u (by simpa using lpc)) fun u' hu' => ?_
      step as ⟨o3, ho3, lo3⟩
      refine spec_bind (Strings.Laws.tossCommit _ _ o3 (by simp at lo3 ⊢; omega)) fun due hdue => ?_
      rw [sid_bytes h, ho3, bytes_drop, ho, ea] at hdue
      refine spec_bind (Usize.add_spec (by simp; omega)) fun i3 g3 => ?_
      simp at g3
      refine spec_bind (Usize.mul_spec (by rw [hs, g3, mul_comm]; omega)) fun i5 g4 => ?_
      rw [hs, g3, mul_comm] at g4
      refine spec_bind (Usize.sub_spec (by simp; omega)) fun i6 g5 => spec_bind (Usize.add_spec (by simp; omega)) fun i7 g6 => ?_
      simp at g5 g6
      refine spec_bind (Usize.mul_spec (by rw [hs, g6, mul_comm]; omega)) fun i8 g7 => ?_
      rw [hs, g6, mul_comm] at g7
      refine spec_bind (MoulinUnaided.Wire.vec_range r.listed.list (by omega) (by omega)) fun s1 hs1 => ?_
      refine spec_bind (MoulinUnaided.Wire.same_spec _ _) fun b' hb' => ?_
      have here : b' = true ↔ O k.val := by
        rw [hb', ← bytes_inj, to_slice_val, hdue, hs1, ← text, h.heard]
        have a2 : (cut ρ.ask.entry ρ.size ρ.list)[k.val]!.drop (ρ.ask.entry - 64) = (ρ.list.drop i6.val).take (i8.val - i6.val) := by
          have : (k.val + 1) * ρ.ask.entry = ρ.ask.entry * k.val + ρ.ask.entry := by ring
          simp only [cut, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some, List.drop_take, List.drop_drop]
          congr 1
          · omega
          · congr 1; omega
        simp only [O, a2]
      step as ⟨o2, ho2, lo2⟩
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, ?_, fun z => ?_, ?_, ?_⟩
      · simp only [List.range_succ, List.map_append, List.mem_append, or_imp, forall_and, Bool.and_eq_true, h1, here, Nat.forall_lt_succ_right]
        cases holds <;> simp [hP, and_assoc]
      · obtain ⟨rfl, rfl, -⟩ : b = true ∧ holds = true ∧ b' = true := by simpa using z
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
  have opens : (∀ j < ρ.size, O j) ↔ ρ.Opens ((List.range ρ.size).flatMap fun j => (y.entry 0 j).drop 64) := by
    refine forall₂_congr fun j hj => ?_
    have := GlazeLasting.Pool.piece_flatten (l := (List.range ρ.size).map fun j => (y.entry 0 j).drop 64)
      (List.forall_mem_map.2 fun i hi => by rw [List.length_drop, each i (List.mem_range.1 hi)]) (j := j) (by simpa using hj)
    simp only [O, List.flatMap_def, cut, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some] at this ⊢
    rw [this]
  rw [opens] at h1
  refine ex_bind (check_need _ h1) (fun _ _ _ hb => ?_) fun _ _ hb => ?_
  · obtain ⟨_, rfl, hb⟩ := alike_ok hb
    simp only [branch_ok, plumb]
    refine spec.ret ⟨?_, h3, by rw [← h3, text, bytes_length, h4]⟩
    show bytes u.val = le 64 _
    rw [← MoulinUnaided.Wire.le_64 (bytes u.val) (by simp), number_bytes, MoulinUnaided.Wire.le_eq, ← GlazeJoined.le_mod, h2 (h1.2 hb), GlazeJoined.le_mod]
  · cases alike_err hb
    simp only [branch_err, residual_err, plumb]
    exact spec.ret rfl
end Refine.GlazeLevers.Pool
