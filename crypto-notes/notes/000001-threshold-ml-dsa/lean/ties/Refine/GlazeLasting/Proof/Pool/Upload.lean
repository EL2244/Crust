import Refine.GlazeLasting.Proof.Pool.Steps
/-! # Round 1 -/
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
open Glaze (Runs.step Runs.bind Runs.map Runs.some)

variable [Ext] (w : Words64) [Requests] [Layout.Laws] [Streams.Laws] [Strings.Laws] [Tossed.Laws] [Relation.Leaves] {R} [Relation.Proves R] [Relation.Fixes R]
  [Session.Base] {r : pool.Run} {ρ : Run} {L l} {S} [Session.Laws S] (h : RunIs r ρ) (hl : IsLoaded L l) (on : ρ.On l) (open' : ρ.record = none)
include w h hl on open'
theorem upload_runs (K : glaze_joined.keys.Key) (ν) (hk : Small 31 (ip K.tested.kappa)) (task : ρ.ch.task = none) (e : ρ.round = 0) :
    Runs (r.upload K L) (ρ.upload R (keyWith K ν) S l).run (Went ρ l) := by
  have big := usize_big
  have f := h.2; have seat := f.seat
  obtain ⟨st, rnds0, e0, caps0, none', π, eπ, πs, πp⟩ := f.first e
  have lv := f.leaves
  rw [if_neg (by split <;> omega)] at lv
  have toss0 : ρ.toss = none := by by_contra z; have := f.late z; split at this <;> omega
  have fit := h.1.request.fits.layout
  have := fit.coins_le'; have := fit.blocks_le
  obtain ⟨p, ep, hp⟩ : ∃ p, r.pairs = some p ∧ PairsIs p π := by
    have := h.1.pairs; rw [show ρ.pairs = some π from eπ] at this
    generalize r.pairs = o at this
    cases this with | some q => exact ⟨_, rfl, q⟩
  obtain ⟨a0, a1, el⟩ : ∃ a b, r.later.val.val = [a, b] := List.length_eq_two.1 (by simp)
  have later := h.1.later
  simp only [el, strs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at later
  unfold pool.Run.upload Run.upload
  refine Runs.step (spec_mono (party_spec w h.1 f.place) fun j ⟨hj, j128⟩ => ?_)
  refine Runs.step (spec_mono (spec_fixed (derive_fixed _ _) (MoulinUnaided.Wire.derive_spec h.1.coins st r.channel.sid)) fun c ⟨⟨C, eC, hC, _⟩, fixed⟩ => ?_)
  rw [sid_bytes h.1] at eC
  simp only [eC, engine, Except.mapError, lift_ok]
  refine go_except (P := fun x z => Alike (fun (y : alloc.vec.Vec U8) z => bytes y.val = z.1 ∧ y.val.length = 256 ∧ z.2.length = 2 ∧
    TossesIs ρ.ch x.2 1 2 z.2 none) (match x.1 with | .Ok a => .Ok a | .Err a => .Err (.Engine a)) z)
    (spec_mono (chan_draw (wide w) h.1.channel seat.party hC (rnds0 ▸ h.1.tosses) (by omega)) ?_) ?_ ?_
  · rintro ⟨x, t⟩ hx
    rcases MoulinUnaided.Wire.Ends.either hx with ⟨a, b, rfl, eb, q⟩ | ⟨a, rfl, eb⟩ <;> rw [show [1, 2] = List.range' 1 2 from rfl, eb]
    · exact q
    · rfl
  swap
  · rintro ⟨_ | a, t⟩ z hz <;> cases alike_err hz
    simp only [plumb, branch_err]
    exact went_err (engine_err _)
  rintro ⟨x, t⟩ ⟨pieces, rnds⟩ - hz
  obtain ⟨y, ey, rfl, ly, lr, ht⟩ := alike_ok hz
  obtain rfl : x = .Ok y := by cases x <;> cases ey; rfl
  dsimp only at lr ht
  simp only [plumb, branch_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine Runs.step (spec_mono (spec_fixed (f := fun x => { x with secret := c.secret, string := c.string })
    (by simp only [moulin_mpc.coins.Coins.erase, moulin_mpc.coins.erased, plumb]) (MoulinUnaided.Wire.erase_spec hC .Early)) fun c1 ⟨hc1, fixed1⟩ => ?_)
  have gone : c1.secret.val = [] ∧ c1.string.val = [] := by rw [fixed1, fixed]; exact ⟨rfl, rfl⟩
  refine Runs.step (spec_mono (Array.index_usize_spec _ _ (by simp)) fun b1 hb1 => Runs.step (spec_mono (Streams.Laws.draws_new b1 r.channel.sid) fun dr hdr => ?_))
  rw [sid_bytes h.1, show bytes b1.val = ρ.later.2 by simp [hb1, el, later.2]] at hdr
  simp only [ep, core.option.Option.take, due_some, plumb, branch_ok, Session.Base.clone, show ρ.pairs = some π from eπ, due, Option.elim, lift_ok]
  have run := Session.Laws.upload r.request.plan r.channel.sid r.channel.digest hl hp hdr
  rw [h.1.request.plan, sid_bytes h.1, show bytes r.channel.digest.val = ρ.last from h.1.channel.dg] at run
  refine go_bind run ?_ ?_
  swap
  · intro x a ha
    cases alike_err ha
    simp only [plumb, branch_err]
    exact went_err (residual_err _)
  rintro x ⟨data, σ⟩ ha
  obtain ⟨⟨s, d⟩, rfl, hs, sent, σπ, σp, σl, -, spent, party⟩ := alike_ok ha
  dsimp only at hs sent σπ σp σl spent
  have sits : Sits ρ σ := ⟨σp, σπ ▸ πs, σπ ▸ πp, σl.trans on.1⟩
  obtain ⟨sized, few⟩ := sized_sends seat.parties sent ⟨sits.1, sits.2.1, sits.2.2.1.trans seat.at'.symm⟩
  have ld : d.val.length ≤ 2 := by rw [← sent.1] at few; simpa [owned] using few
  simp only [plumb, branch_ok]
  refine Runs.step (spec_mono (Array.index_usize_spec _ _ (by simp)) fun b0 hb0 => ?_)
  refine Runs.step (spec_mono (Glaze.draw_new_spec (l := "glaze-lasting/list") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _ (by simp)) fun dw hdw => ?_)
  have parts' : parts (Array.make 3#usize [b0.to_slice, r.channel.sid.to_slice, (core.num.U16.to_le_bytes (UScalar.cast .U16 j)).to_slice]).to_slice.val =
      [ρ.later.1, ρ.sid, two ρ.party] := by
    have c : (UScalar.cast .U16 j).val = ρ.party := by rw [UScalar.cast_val_eq, ← hj]; exact Nat.mod_eq_of_lt (by simp; omega)
    simp [parts, hb0, el, later.1, sid_bytes h.1, u16_to_le, c, two]
  rw [parts'] at hdw
  have zero : zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) r.later = ok ⟨Array.repeat 2#usize (Array.repeat 64#usize 0#u8)⟩ := by
    unfold zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
    rw [show (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))).zeroize r.later.val =
      ok (Array.repeat 2#usize (Array.repeat 64#usize 0#u8)) from Glaze.array_zeroize _ _ (fun x => Glaze.array_zeroize _ 0#u8 (fun _ => rfl) x) _, bind_tc_ok]
  simp only [zero, bind_tc_ok]
  have pad := padded_runs w h.1.request.layout hs (by rw [hs.fine.lasting.2.2.1, σp]; exact h.1.request.fits.used) _ h.1.request.layout.blocks r.channel.sid
  rw [sid_bytes h.1] at pad
  refine go_option pad fun sh x _ ⟨hx, lx⟩ => ?_
  refine Runs.step (spec_mono (Layout.coins_spec h.1.request.layout) fun n hn => ?_)
  have eb := h.1.request.layout.blocks
  refine Runs.step (spec_mono (fill_spec w r.listed hdw sh.deref (by simpa using hx) n _ (by omega) (by omega)
    (by have := h.1.e.2; rw [e0] at this; simpa using this) ⟨by rw [eb, ← f.blocks.2, ← h.1.mu.1, List.length_map], h.1.mu.2⟩
    (by rw [eb, ← f.blocks.1, ← h.1.kept.1, strs, List.length_map])) ?_)
  rintro ⟨_, _⟩ ⟨e', mu, seeds, secrets, rfl, q1, q2, q3, q4⟩
  rw [hn, eb] at *
  generalize eρ : (Run.mk ρ.ask _ _ _ _ _ _ rnds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = ρ1
  have h1 : Reads { r with coins := c1, tosses := t, later := ⟨Array.repeat 2#usize (Array.repeat 64#usize 0#u8)⟩, pairs := none, session := some s
                           listed := { r.listed with e := e', mu, seeds, secrets } } ρ1 := eρ ▸
    { h.1 with coins := hc1, tosses := ht, later := rfl, pairs := .none, session := .some hs, e := q1, mu := q2, kept := ⟨q3, h.1.kept.2⟩, secrets := q4
               erased := fun _ => gone }
  have drawn : Drawn ρ1 := eρ ▸ ⟨f.place, by simp, by simp, by simp; omega⟩
  have last (r2 : pool.Run) (m : alloc.vec.Vec U8) (entry leaves caps halves) (h2 : Reads r2 { ρ1 with leaves, caps, halves }) (hm : text m = entry)
      (le : entry.length = ρ.ask.entry) (lc : caps.length = ρ.ask.L.blocks) (ll : if ρ.ask.tossed then leaves = [] ∧ halves = [] else
        leaves.length = ρ.ask.L.blocks ∧ (∀ x ∈ leaves, x.length = 48 * ρ.ask.L.per) ∧ halves.length = 0) :
      (do let (x, _) ← alloc.vec.Vec.append Global (alloc.slice.Slice.into_vec (Array.make 2#usize [y, m]).to_slice) d
          r2.send x) ⦃ x => Went ρ l x (.ok (Run.sends { ρ1 with leaves, caps, halves } (bytes y.val :: entry :: data))) ⦄ := by
    subst eρ
    refine spec_bind (MoulinUnaided.Wire.append_val _ d (by rw [MoulinUnaided.Wire.listed_val]; simp; omega)) ?_
    rintro ⟨all, _⟩ hall
    refine sends_went w h2 ⟨seat.1, seat.2, seat.3, seat.4⟩ (by simp [e]) (by rw [hall, MoulinUnaided.Wire.listed_val, ← sent.1, ← hm]; rfl) ?_
      ⟨f.place, ⟨f.ch.1, f.ch.2.1, f.ch.2.2.1, fun _ => task⟩, fun _ z => by cases z; exact ⟨rfl, open'⟩, ⟨drawn.seeds, drawn.mu⟩, nofun,
        fun _ => ⟨lr, drawn.e, lc, σ, rfl, sits⟩, by revert ll; simp only [Run.send, e]; cases ρ.ask.tossed <;> simp, fun z => by simp [Run.send, e] at z,
        fun z => by simp [Run.send, e] at z, by simp only [Run.send, e, toss0]; split <;> simp, fun z => by simp [Run.send, e] at z, fun z => absurd open' z⟩
      ⟨rfl, rfl, rfl, by simp [Run.send, none', spent], fun z => absurd toss0 z⟩ ⟨on.1, fun _ => party.trans (by rw [Pairs.party, πs, πp]; rfl)⟩
    simp only [e]
    exact .cons (sized_plain (.inl trivial) (by simp [ly, len])) (.cons (sized_plain (.inl trivial) (by simpa using le)) sized)
  have e1 : ρ1.ask = ρ.ask ∧ ρ1.caps = [] ∧ ρ1.leaves = [] ∧ ρ1.halves = [] := eρ ▸ ⟨rfl, caps0, lv⟩
  simp only [plumb, e1.1]
  rw [h.1.request.tossed]
  split <;> rename_i tt <;> simp only [LawfulMonad.bind_assoc, plumb]
  · refine go_option (rooting_runs w h1 K ν hk drawn e1.2.1) ?_
    rintro ⟨m, r2⟩ ⟨entry, ρ2⟩ - ⟨hm, le, h2, caps, e2, lc⟩
    dsimp only at hm le h2 e2
    subst e2
    simp only [plumb]
    exact go_pure (last r2 m entry _ caps _ h2 hm (e1.1 ▸ le) (e1.1 ▸ lc) (by rw [if_pos tt]; exact e1.2.2))
  · refine go_option (listing_runs w h1 K ν hk drawn (fun z => absurd (e1.1 ▸ z) tt) ⟨e1.2.2.1, e1.2.2.2, by rw [e1.1, if_neg tt]; exact e1.2.1⟩) ?_
    rintro ⟨m, r2⟩ ⟨entry, ρ2⟩ - ⟨hm, le, h2, leaves, caps, halves, e2, q1, q2, q3, -, q4⟩
    dsimp only at hm le h2 e2
    subst e2
    simp only [plumb]
    rw [e1.1] at le q1 q2 q3 q4
    exact go_pure (last r2 m entry _ _ _ h2 hm le q3 (by rw [if_neg tt] at q4 ⊢; exact ⟨q1, q2, q4⟩))
end Refine.GlazeLasting.Pool
