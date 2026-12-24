import Refine.PingoHelped.Proof.Ahead.ProveSpend
import Refine.PingoHelped.Proof.Ahead.ProveParts
import Refine.Pingo.Proof.Steps.Prove.Facts
/-! # Helpers ahead: Prove -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo hiding First dig Stage pairs Block nodeOf Named blocking folding Pick Roots Masked Weighs Pool
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open Refine.Pingo.Signer (entryWidths)
open Refine.Pingo.Pv hiding half_spec widths_eq widths_sum write_spec masked_all_spec frame later_free later_small
open Refine.PingoHelped.Pv (widths_eq widths_sum later_small)
open Holder (put)
variable {Γ : Family} {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside}

variable [glaze_helped.Ext] {live} (c : Ctx key H O live) {p s} (h : Stands key H O live p s)
include c h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem prove_step (x : Slice U8) : Runs (blocks.Pool.prove p x) (H.proving O (bytes x.val) s) (Gave (Stands key H O live)) := by
  unfold blocks.Pool.prove Holder.proving
  rw [arc, bind_tc_ok, h.1]
  obtain ⟨q0, e⟩ | e : (∃ a, p.stage = .Ready a) ∨ ∀ a, p.stage ≠ .Ready a := by cases p.stage <;> simp
  swap
  · have := unready h e H.spend (fun r b => H.prove O r b r.x.series[b / H.Z.blocks]!) (bytes x.val)
    cases e' : p.stage <;> first | exact this | exact (e _ e').elim
  obtain ⟨y, rfl, hq0⟩ := h.ready e
  rw [e]
  have hz := h.2.1
  refine block_frame_g h.1 hz hq0 x _ _ _ (fun a q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q1 r s hb l _ _ hu hq1 _
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  unfold Holder.spend
  generalize y.x.blocks[b.val]! = v at hu ⊢
  cases u <;> cases v <;> first | exact hu.elim | exact Runs.ok ⟨rfl, h.1, hz, hq1⟩ | skip
  rename_i drawn scored a ct' picks sent
  obtain ⟨⟨d1, d2, d3, -, d5, d6, d7, d8⟩, rfl, ⟨s1, s2, s3, s4, s5, s6⟩, hvoid⟩ := hu
  have hw := c.c.words
  have mx := hw.max
  have fc := c.c.facts
  obtain ⟨z0, z1, z2, z3, -, z5, f1, f2, f3, f4, f5, f6⟩ := id hz
  have pos : 0 < H.Z.blocks := Nat.pos_of_ne_zero fun h => by simp [h] at f5
  refine Runs.step ?_
  step as ⟨n, hn⟩
  rw [z2] at hn
  have ln : n.val < H.Z.series := by rw [hn]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  refine Runs.step (spec_mono (spend_spec hw hz hq1 n ln) ?_)
  rintro ⟨u, q⟩ ⟨hu, hq⟩
  rw [hn] at hu hq
  change SeriesIs H y.x.pid y.x.μ _ u y.x.series[_]! at hu
  have err (e : Abort) : Runs (ok (.Err e, { p with stage := .Ready q })) (some (.error e)) (After key H O live (taken H y (b.val / H.Z.blocks)) b.val) :=
    Runs.ok ⟨rfl, h.1, hz, put_taken y b.val ▸ hq⟩
  change Runs _ _ (After key H O live (taken H y (b.val / H.Z.blocks)) b.val)
  simp only [uncurry_apply_pair, Holder.prove, run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  generalize y.x.series[b.val / H.Z.blocks]! = v at hu ⊢
  rcases u with ⟨⟨early, nodes⟩, own⟩ | _ <;> rcases v with _ | ⟨leaves, mark⟩ <;> first | exact hu.elim | exact err _ | skip
  obtain ⟨he1, he2, he3, -, hown⟩ := hu
  have sg : H.K.j.val < Γ.row.active := hq.1
  obtain ⟨hpid, -, hc, lc, kept, -⟩ := hq.2.1
  have htr : bytes q.tr.val = y.tr := hq.2.2.1
  change bytes q.pool.pid.val = y.x.pid at hpid
  change nats q.pool.coins.masked.val = y.x.coins at hc
  change y.x.coins.length = _ at lc
  change Keeps _ _ _ _ _ y.x.pid y.x.μ at kept
  have lb : q.pool.blocks.val.length = H.Z.series * H.Z.blocks := hq.lengths.1
  have pl := c.place
  obtain ⟨k1, -, -, -, -, k6, -, k8, -⟩ := sizes_spec hw c.row hz
  simp only [arc, bind_tc_ok, Option.elim_some, parts_eq']
  refine Runs.step (spec_mono c.c.party_spec fun party hp => ?_)
  change party.val = H.party at hp
  refine Runs.step (spec_mono k6 fun ℓ hℓ => ?_)
  refine (attempt_reads c.c l hℓ).bind (fun k r5 k' s5' _ ⟨ek, hk'⟩ l5 _ => ?_) fun er r' _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err _
  subst ek
  change k.val < H.Z.attempts at hk'
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [show many Γ.row.active score' = many p.z.signers.val score' by rw [z5]]
  refine (scores_reads l5 _).bind (fun o r7 o' s7 _ ⟨eo, lo, o13⟩ l7 _ => ?_) fun er r' _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err _
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
  refine Runs.step (spec_mono (done_spec l7) ?_)
  rintro _ rfl
  by_cases hs0 : s7 = []
  swap
  · simp only [if_neg hs0, branch_err, bind_tc_ok, residual_err]; exact err _
  subst hs0
  simp only [if_true, branch_ok, bind_tc_ok, Option.bind_some, core.option.Option.ok_or]
  have lp : scored.picks.val.length = H.Z.attempts := by rw [s2]; simpa using s1
  refine Runs.step (spec_mono (swap_spec Global scored.picks k (by omega)) ?_)
  rintro ⟨o2, _⟩ (e2 : o2 = _)
  have pk : picks[k.val]? = some picks[k.val]! := by rw [getElem!_pos picks _ (by omega), List.getElem?_eq_getElem]
  rw [at_map s2 pk] at e2
  subst e2
  rcases hpick : picks[k.val]! with _ | ⟨pc, sn'⟩
  · simp only [uncurry_apply_pair, Option.map_none, branch_err, bind_tc_ok, residual_err]; exact err _
  rw [hpick] at pk
  obtain ⟨c1, n1, room, shown⟩ := s6 _ _ _ pk
  simp only [uncurry_apply_pair, Option.map_some, branch_ok, bind_tc_ok, Option.elim_some, Option.bind_some, run_need]
  have ls : scored.sent.val.length = H.Z.attempts := by rw [← s5, ← s4, nats_length]
  have lo' : o.val.length = Γ.row.active := by rw [← z5, ← lo, ← eo, nats_length]
  refine Runs.step ?_
  step as ⟨sn, hsn⟩
  have esn : sn.val = sent[k.val]! := by rw [← s4, nats_get _ _ (by omega), hsn]
  have idx : b.val * H.Z.attempts + k.val < H.Z.series * H.Z.blocks * H.Z.attempts := by nlinarith
  have lm : q.pool.coins.masked.val.length = H.Z.series * H.Z.blocks * H.Z.attempts := by rw [← Form.count, ← lc, ← hc, nats_length]
  refine Runs.step ?_
  step as ⟨i3, hi3⟩
  refine Runs.step ?_
  step as ⟨i4, hi4⟩
  rw [hi3, z3] at hi4
  refine Runs.step ?_
  step as ⟨i5, hi5⟩
  refine Runs.step ?_
  step as ⟨i2, hi2⟩
  have ei2 : i2.val = o'[H.K.j.val]! := by rw [← eo, ← pl, nats_get _ _ (by omega), hi2]
  by_cases ne : i2 = sn
  swap
  · rw [if_pos (by simpa using ne), if_neg fun hh => ne (UScalar.eq_of_val_eq (by rw [ei2, esn, hh.1]))]; exact err _
  rw [if_neg (by simp [ne])]
  refine Runs.step (spec_mono (passes_spec c.row.1 i5 _ (by simp; omega)) fun b1 hb1 => ?_)
  rw [window _ _ o' (by simpa using eo) _ Γ.row.active rfl (by simpa using lo'),
    show i5.val = y.x.coins[b.val * H.Z.attempts + k.val]! by rw [← hc, ← hi4, nats_get _ _ (by omega), hi5]] at hb1
  cases b1
  · rw [if_neg (by simp), if_neg fun hh => by simpa using hb1.2 hh.2]; exact err _
  rw [if_pos rfl, if_pos ⟨by rw [← ei2, ← esn, ne], hb1.1 rfl⟩]
  obtain ⟨z, hz'⟩ : ∃ z, a[k.val]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨fx, w, hw1, sh, ra, rb, vd, -⟩ := d8 _ z hz'
  have tw := c.c.meets.twist q.tr b k party
  rw [hp, htr, hw1] at tw
  simp only [Option.bind_some, run_ends, hw1, hz', Option.map_some, Option.elim_some]
  refine Runs.step (spec_mono tw ?_)
  rintro w ⟨rfl, w1, -, w2⟩
  refine Runs.step (spec_mono (bits_spec (c.rigged hz) kept n false) fun bits ⟨hbits, _⟩ => ?_)
  rw [hn, funext fun l => if_pos hq.1] at hbits
  have lf : drawn.fixed.val.length = H.Z.attempts := by rw [d2]; simpa using d1
  have ll : drawn.latents.val.length = H.Z.attempts := by rw [d5]; simpa using d1
  have lsum : drawn.sums.val.val.length = H.Z.attempts := by simpa using congrArg List.length d7
  have lsc : scored.scores.val.val.length = H.Z.attempts := by simpa [s1] using congrArg List.length s3
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok,
    _root_.ct.open, _root_.ct.open_slice, lift, uncurry_apply_pair, alloc.vec.Vec.deref_mut, values.Held.impl.basis]
  refine Runs.step ?_
  step as ⟨fixed, hfixed⟩
  obtain rfl : fixed = z.fixed := hfixed.trans (at_map d2 hz' _)
  refine Runs.step ?_
  step as ⟨lat, hlat⟩
  obtain rfl : lat = z.latent := hlat.trans (at_map d5 hz' _)
  refine Runs.step ?_
  step as ⟨sums, hsums⟩
  have esum : nats sums.val = ofFn fun l => Coin.bitSum H.K.j (H.bit y b.val k.val l) := by
    have := List.getElem_of_eq d7 (i := k.val) (by simp; omega)
    simpa [← hsums] using this
  refine Runs.step (spec_mono (mask_is _ _ sums esum) fun m1 hm1 => Runs.step (spec_mono (mask_is _ _ bits.own hbits) fun m2 hm2 => ?_))
  have echi : (m1 ^^^ m2).val = Coin.mask H.K.j (H.bit y b.val k.val) ^^^ Coin.mask H.K.j (seriesBit H.rig y.x.pid (b.val / H.Z.blocks) H.K.j) := by
    rw [UScalar.val_xor, hm1, hm2]
  generalize m1 ^^^ m2 = chi at echi ⊢
  rw [← echi]
  have h48 : names.HASH.val = 48 := by simp [names.HASH]
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  have st : ({ «end» := names.HASH } : core.ops.range.RangeTo Usize).end.val ≤ pc.c_tilde.to_slice.length := by simp [h48]
  refine Runs.step ?_
  step as ⟨s4', hs4, ls4⟩
  have hs4 : bytes s4'.val = (bytes pc.c_tilde.val).take 48 := by rw [hs4, h48]; simp [List.slice, bytes, List.map_take]
  have l48 : s4'.val.length = 48 := by simpa using congrArg List.length hs4
  have lrep : (Array.repeat 48#usize 0#u8).to_slice.length = s4'.length := by simp [l48]
  refine Runs.step ?_
  step as ⟨t5, hs5⟩
  have eh : bytes ((Array.repeat 48#usize 0#u8).from_slice t5).val = (bytes pc.c_tilde.val).take 48 := by rw [Glaze.back_val _ _ (by simp [hs5, l48]), hs5, hs4]
  generalize (Array.repeat 48#usize 0#u8).from_slice t5 = hash at eh ⊢
  have c1' : ∀ i : Fin 256, |(pc.c.val[i.val]!).val| ≤ 1 := fun i => c1 _ (by rw [getElem!_pos pc.c.val _ (by simp)]; exact List.getElem_mem _)
  have ic : IsCall Γ ⟨b, k, scored.ct, hash, pc.c, o⟩ ⟨b.val, k.val, bytes scored.ct.val, (bytes pc.c_tilde.val).take 48, fun i => (pc.c.val[i.val]!).val, o'⟩ :=
    ⟨rfl, rfl, rfl, eh, ints_self _ rfl, eo, c1', lo.trans z5, o13⟩
  refine Runs.step (spec_mono (statement_spec hw q.pool.pid ic party n chi) fun nm ⟨hnm, lnm⟩ => ?_)
  rw [hpid, hp, hn] at hnm
  dsimp only at hnm
  refine Runs.step (spec_mono (w2 (vd ▸ hvoid _ _ z pk hz')) fun mt hmt => ?_)
  refine Runs.step (spec_mono (turn_of_spec c.c 0#usize) fun r4 h4 => ?_)
  rw [show H.key.turn (0#usize).val = 0 from Nat.zero_mod _] at h4
  change Res _ _ ((H.K.part 0).elim _ _) at h4
  rcases hp4 : H.K.part 0 with _ | part <;> rw [hp4] at h4 <;> rcases r4 with t | er <;> first | exact h4.elim | skip
  · cases h4
    simp only [branch_err, bind_tc_ok, residual_err]; exact err _
  have ht := c.c.isKey.turns.2 0 c.c.turns.1
  rw [getElem!_def, show key.turns.val[0]? = some (some t) from h4, show H.key.part 0 = some part from hp4] at ht
  obtain ⟨-, -, -, hk, hks⟩ := ht
  have room := room part hp4
  simp only [branch_ok, bind_tc_ok, Option.elim_some]
  refine Runs.step (spec_mono (Pv.half_spec t _ hk) fun kap hkap => ?_)
  have e17 : (Scores.ends z.latent.shell.val : ℤ) ≤ 2 ^ 17 := by exact_mod_cast ends_le _
  refine Runs.step (spec_mono (radius_spec z.latent ((Int.natCast_nonneg _).trans ra) (rb.trans e17)) fun rad hrad => ?_)
  refine Runs.step ?_
  step as ⟨sc, hsc⟩
  have esc : sc.val = sn' := by
    have := at_map s3 pk (by simp; omega)
    simpa [ints, ← hsc] using this
  generalize hP : Signer.publicOf O (fun i => (pc.c.val[i.val]!).val) w sent[k.val]! = P
  generalize hX : (⟨part.2, fun t => Signer.leafOf z.fixed (.dir t), Signer.leafOf z.fixed .u, z.latent.rho.val, sn',
    fun l => (Coin.bitSum H.K.j (H.bit y b.val k.val l) : ℕ)⟩ : Squares.Secrets) = X
  generalize statement (input y.x.pid [b.val, H.party]) (bytes scored.ct.val) k.val ((bytes pc.c_tilde.val).take 48) ++ two (b.val / H.Z.blocks) ++ two chi.val = N at hnm ⊢
  have lt13 : sent[k.val]! < 2 ^ 13 := shown ▸ ZMod.val_lt _
  have pub : IsPublic ⟨alloc.vec.Vec.deref nm, pc.c, alloc.vec.Vec.deref mt, w.shift, sn⟩ N P := by
    subst hP
    refine ⟨by simpa using hnm, ?_, ints_self _ rfl, c1', (deref_val mt).symm ▸ hmt.1, hmt.2, rfl, esn.trans (ZMod.val_cast_of_lt lt13).symm⟩
    show (alloc.vec.Vec.deref nm).length < _
    simp at lnm ⊢; omega
  have sm : (nats sums.val).map Nat.cast = ofFn X.sums := by subst hX; rw [esum, List.map_ofFn]; rfl
  have xa : ∀ t, |X.a t| ≤ 2 ^ 14 := fun t => by
    subst hX; refine fx.1 _ ?_
    rw [getElem!_pos z.fixed.a.val _ (by simp)]; exact List.getElem_mem _
  have sec : IsSecret ⟨z.fixed.a, z.fixed.u, z.latent.shell, rad, kap, sc, sums⟩ X P := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, sm, xa, ?_, ?_⟩ <;> subst hX hP
    exacts [ints_self _ rfl, rfl, sh, hrad, hkap, esc, hks, n1]
  have hon : X.Honest Γ.row P := by
    have e1 : X.u = z.fixed.u.val := hX ▸ rfl
    have e2 : P.shift = w.shift.val := hP ▸ rfl
    have e3 : X.radius = (z.latent.rho.val + 2 ^ 99) / 2 ^ 100 := hX ▸ rfl
    have e4 : P.sent = (sent[k.val]! : ℕ) := hP ▸ rfl
    have e5 : X.n = sn' := hX ▸ rfl
    have := fx.2
    refine ⟨by subst hX hP; exact room, by omega, by omega, ?_, ?_⟩
    · rw [← show (z.latent.shell.val : ℕ) = X.shell P from sec.2.2.1, e3]; exact ⟨ra, rb⟩
    · rw [e4, e5, shown, ZMod.natCast_zmod_val, mask_cast H.K.j _ X (fun l => by rw [← hX]), Int.cast_natCast]
  refine Runs.step (spec_mono (fills hw _ _ _ _ P _ X c.row pub sec hon) ?_)
  rintro ⟨en, holds⟩ hen
  simp only [uncurry_apply_pair] at hen ⊢
  rcases hent : X.entries Γ.row P with _ | val <;> rw [hent] at hen <;> cases holds <;> simp at hen
  · exact err _
  obtain ⟨pass, rfl⟩ : X.Passes Γ.row P ∧ X.filled Γ.row P = val := by
    unfold Squares.Secrets.entries at hent; split_ifs at hent with g; exact ⟨g, Option.some.inj hent⟩
  simp only [if_true, Option.elim_some]
  refine Runs.step (spec_mono (halves_spec bits.own _ hbits _ hen (order_length _)) fun s9 h9 => ?_)
  have small : ∀ e, |(X.filled Γ.row P).entry (.inr e)| ≤ 2 ^ 100 := later_small c.row hon pass xa pub.2.2.2.2.2.1 sec.2.2.2.2.2.2.2.2.2 fun l => by
    have := List.getElem_of_eq sm (i := l.val) (by simp)
    simp only [nats, List.getElem_map, List.getElem_ofFn] at this
    rw [← this]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast UScalar.hBounds _⟩
  have leaf : ∀ e, (X.filled Γ.row P).entry (.inl e) = Signer.leafOf z.fixed e := fun e => by subst hX; cases e <;> rfl
  generalize hE : List.mapIdx _ (order (X.filled Γ.row P).entry) = E at h9 ⊢
  have lE : E.length = 311 := by rw [← hE, List.length_mapIdx, order_length]
  have gE (e : Relation.Entry) : (e.isLeft → E[e.index]! = (X.filled Γ.row P).entry e) ∧ (e.isRight → |E[e.index]!| ≤ 2 ^ 120) := by
    have side : ∀ e : Relation.Entry, e.isLeft → e.index < 258 := by decide +kernel
    rw [getElem!_pos E _ (lE ▸ index_lt e), ← order_get (X.filled Γ.row P).entry e, getElem!_pos _ _ (by rw [order_length]; exact index_lt e)]
    subst hE
    rw [List.getElem_mapIdx]
    refine ⟨fun l => dif_neg (by have := side e l; omega), fun r => ?_⟩
    split
    · rename_i g
      have := List.getElem_of_eq hbits (i := e.index - 278) (by simp; omega)
      simp only [nats, List.getElem_map, List.getElem_ofFn] at this
      have hb := UScalar.hBounds (bits.own.val[e.index - 278]'(by simp; omega))
      rw [this] at hb
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast (Nat.div_le_self _ _).trans (hb.le.trans (by decide))
    · rw [← getElem!_pos, order_get]
      obtain ⟨e, rfl⟩ := Sum.isRight_iff.1 r
      exact (small e).trans (by norm_num)
  refine Runs.step (spec_mono k1 fun i7 hi7 => ?_)
  have fo : H.Z.folds = 41 ∨ H.Z.folds = 19 := by unfold Form.folds; split <;> simp
  refine Runs.step (spec_mono (late_spec c.c q.pool.pid n i7 (by omega)) fun late hl => ?_)
  rw [hpid, hn, hi7] at hl
  refine Runs.step (spec_mono (masked_all_on c.c z.fixed fx y.x.pid _ early late _ _ (fun e => E[e.index]!) he1 hl
    (by simpa [h9] using order_ext _ E lE fun _ => rfl) fun e => (gE (.inr e)).2 rfl) fun mk hmk => ?_)
  generalize hM : List.mapIdx _ E = M
  have emk : ints mk.val.val = M := by
    rw [hmk]
    refine (order_ext _ M (by rw [← hM, List.length_mapIdx, lE]) fun e => ?_).symm
    rw [getElem!_pos M _ (by rw [← hM, List.length_mapIdx, lE]; exact index_lt e)]
    subst hM
    have side : ∀ e : Relation.Entry, (e.index < 258 ↔ e.isLeft) := by decide +kernel
    rw [List.getElem_mapIdx, order_get, ← getElem!_pos]
    unfold Holder.maskOf entryPiece
    rcases e with e | e
    · simp only [if_pos ((side (.inl e)).2 rfl), (gE (.inl e)).1 rfl, leaf]; rfl
    · simp only [if_neg fun h => Bool.false_ne_true ((side (.inr e)).1 h)]; rfl
  have lM : M.length = 311 := by rw [← hM, List.length_mapIdx, lE]
  have lmk : (alloc.vec.Vec.deref mk.val).length = 311 := by simpa [lM] using congrArg List.length emk
  refine Runs.step (spec_mono sizes_eq fun a3 ha3 => ?_)
  obtain ⟨w1', w2'⟩ := widths_eq c.c a3 ha3
  refine Runs.step (spec_mono (masked_fit_spec _ a3.to_slice _ w2' (by rw [lmk]; simp)) fun b2 hb2 => ?_)
  rw [w1', show a3.to_slice.length = 311 by simp, deref_val, emk] at hb2
  cases b2
  · rw [if_neg (by simp), if_neg fun g => by simpa using hb2.2 g]; exact err _
  have fit := hb2.1 rfl
  rw [if_pos rfl, if_pos fit]
  refine Runs.some ?_
  have bound : ∀ v ∈ M, |v| < 2 ^ 126 := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have f := fit i (lM ▸ hi)
    have nw := w2' (entryWidths Γ)[i]! (by rw [w1', getElem!_pos _ _ (by simpa [entryWidths, sizes_length, lM] using hi)]; exact List.getElem_mem _)
    rw [getElem!_pos M i hi] at f
    have : (2 : ℤ) ^ ((entryWidths Γ)[i]! - 1) ≤ 2 ^ 125 := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold Relation.Fits at f
    rw [abs_lt]; omega
  refine spec_bind (first_spec hw (p := ⟨_, alloc.vec.Vec.deref mk.val, chi, alloc.vec.Vec.deref (alloc.vec.Vec.new _)⟩) (s := ⟨P, N, M, chi.val, []⟩)
    ⟨pub, by simpa using emk, lM, bound, rfl, by simp [Holds]⟩) ?_
  rintro ⟨h0, wt⟩ ⟨eh0, ewt⟩
  simp only [uncurry_apply_pair]
  step with lifted_spec kap part.2 hkap bits.own _ hbits as ⟨li, hli⟩
  step with lift_spec as ⟨xs, hxs⟩
  step with k1 as ⟨i8, hi8⟩
  have : (1#usize).val ≤ i8.val := by show 1 ≤ _; omega
  step as ⟨last, hlast⟩
  have kp := KAPPA_val
  have lli : li.val.val.length = 141 := by rw [hli.length, List.length_append, List.length_ofFn, List.length_ofFn]
  have st1 : ({ «end» := params.KAPPA } : core.ops.range.RangeTo Usize).end.val ≤ li.val.length := by show params.KAPPA.val ≤ li.val.val.length; omega
  have st2 : ({ start := params.KAPPA } : core.ops.range.RangeFrom Usize).start.val ≤ li.val.length := st1
  step as ⟨lft, hlft, _⟩
  step as ⟨rgt, hrgt, _⟩
  have lμ : late.fields.val.length = H.Z.folds := by rw [hl.2.1.length, List.length_map, List.length_range]
  step as ⟨f0, hf0⟩
  generalize hμ : List.map _ (range H.Z.folds) = μ
  have hf : Holds late.fields.val μ := hμ ▸ hl.2.1
  have hK : Holds lft.val (ofFn fun t => (part.2 t : F)) := by
    have := holds_stretch hli 0 128
    rwa [List.drop_zero, List.drop_zero, List.take_left' (List.length_ofFn ..), ← show lft.val = li.val.val.take 128 by simpa [List.slice, kp] using hlft] at this
  have hS := holds_stretch hli 128 13
  rw [List.drop_left' (List.length_ofFn ..), List.take_of_length_le (by simp [lli]), List.take_of_length_le (List.length_ofFn ..).le,
    ← show rgt.val = li.val.val.drop 128 by rw [hrgt, kp]] at hS
  have h0' : Is f0 μ[H.Z.folds - 1]! := by rw [hf0, ← hi8, ← hlast]; exact hf.get _ _
  refine spec_bind (claim_spec hw c.row pub (alloc.vec.Vec.deref wt) (alloc.vec.Vec.deref xs) lft rgt chi (by simpa using ewt) (X := E.map Int.cast)
    (by simpa [h9] using hxs) (by simp [lE]) hK (List.length_ofFn ..) hS (List.length_ofFn ..) h0') fun cl hcl => ?_
  step with first_part_spec hw c.row hz _ kept.basis hcl h0 (alloc.vec.Vec.deref late.fields) (by simpa using hf) (by rw [← hf.length, lμ]) as ⟨fd, rest, hfd, hrest⟩
  rw [← ofFn_dig, eh0] at hfd
  step with k8 as ⟨i9, _⟩
  have lsa : drawn.salts.val.val.length = H.Z.attempts := by simpa [d1] using congrArg List.length d3
  step as ⟨sa, hsa⟩
  have esa : bytes sa.val = z.salt := by
    have := at_map d3 hz' (by simp; omega)
    simpa [← hsa] using this
  step with extend_spec (alloc.vec.Vec.with_capacity U8 i9) sa.to_slice (by simp [alloc.vec.Vec.with_capacity]; omega) as ⟨v1, h1⟩
  have e1 : bytes v1.val = z.salt := by rw [h1, ← esa]; simp [alloc.vec.Vec.with_capacity]
  have l1 : v1.val.length = 32 := by simp [h1, alloc.vec.Vec.with_capacity]
  step as ⟨j0, hj0⟩
  rw [z2] at hj0
  have jl : (j0.val + 1) * H.Z.attempts ≤ H.Z.blocks * H.Z.attempts := Nat.mul_le_mul_right _ (hj0 ▸ Nat.mod_lt _ pos)
  have bl : H.Z.blocks * H.Z.attempts ≤ 2 ^ 16 := le_trans (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)) f6
  rw [Nat.add_mul] at jl
  step as ⟨j1, hj1⟩
  rw [z3] at hj1
  step as ⟨j2, hj2⟩
  change leaves.length = _ at he2
  have dk : j2.val < 2 ^ Nat.clog 2 leaves.length := lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by norm_num) _)
  step with path_spec hw _ leaves (alloc.vec.Vec.deref nodes) j2 (by simpa using he3) dk as ⟨pt, hpt⟩
  have lpt : pt.val.length = H.Z.depth := by simpa [he2, Form.depth] using path_length _ _ _ _ _ _ hpt
  have ept : H.grove.pathOf (input y.x.pid [b.val / H.Z.blocks, H.party]) leaves (b.val % H.Z.blocks * H.Z.attempts + k.val) = pt.val.map dig := by
    rw [he2, hj2, hj1, hj0] at hpt; exact sure_fixed hpt
  have d16 : H.Z.depth ≤ 16 := (Nat.clog_le_iff_le_pow (by norm_num)).2 bl
  step with add_path_spec hw (alloc.vec.Vec.deref pt) (by simp; omega) v1 (by scalar_tac) as ⟨v2, h2⟩
  have lpath : ((pt.val.map dig).flatMap ofFn).length = 64 * H.Z.depth := by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => 64) fun _ _ => List.length_ofFn, List.map_const', List.sum_replicate, List.length_map, lpt, smul_eq_mul, mul_comm]
  have l2 : v2.val.length = 32 + 64 * H.Z.depth := by
    have := congrArg List.length h2
    rwa [bytes_length, List.length_append, bytes_length, deref_val, lpath, l1] at this
  step with sizes_eq as ⟨a6, ha6⟩
  obtain ⟨w3, w4⟩ := widths_eq c.c a6 ha6
  step with pack_masked_spec hw _ a6.to_slice key.group.val.d.extra v2 (by simp) w4 (lmk.trans (by simp)) (by rw [w3, deref_val, emk]; simpa using fit) (by scalar_tac) as ⟨v3, h3⟩
  rw [w3, deref_val, emk] at h3
  have ws := widths_sum c.c
  have l3 : v3.val.length = 32 + 64 * H.Z.depth + ((entryWidths Γ).sum + 7) / 8 := by
    have := congrArg List.length h3
    rwa [bytes_length, List.length_append, bytes_length, putSigned_length, l2] at this
  step with extend_spec v3 (core.num.U16.to_le_bytes chi).to_slice (by simp; omega) as ⟨v4, h4'⟩
  have l4 : v4.val.length = v3.val.length + 2 := by simp [h4']
  generalize hF : (if H.Z.coin = true then _ else _ : List F) = Fv at hfd ⊢
  have lF : Fv.length = H.Z.shown := by
    subst hF; unfold Form.shown; split
    · simp [firstPart]
    · rw [halved_count]
  have sh30 : H.Z.shown ≤ 30 := by unfold Form.shown; split <;> omega
  step with write_spec hw (alloc.vec.Vec.deref fd) (by simpa using hfd) (by omega) as ⟨wr, hwr⟩
  have lwr : wr.val.length = 32 * H.Z.shown := by
    have := congrArg List.length hwr
    rwa [bytes_length, List.length_flatMap, List.map_congr_left (g := fun _ => 32) fun _ _ => by simp [putF], List.map_const', List.sum_replicate, lF, smul_eq_mul, mul_comm] at this
  step with extend_spec v4 (alloc.vec.Vec.deref wr) (by simp; omega) as ⟨pr, h5⟩
  have ln' : drawn.nonces.val.length = H.Z.attempts := d6.length_eq.trans d1
  step with swap_spec Global drawn.nonces k (by omega) as ⟨nn, _, hnn⟩
  rw [vec_clone, bind_tc_ok]
  step as ⟨_, back, _, hb1'⟩
  subst hb1'
  have hpr : bytes pr.val = z.salt ++ (pt.val.map dig).flatMap ofFn ++ putSigned (entryWidths Γ) M ++ two chi.val ++ Fv.flatMap putF := by
    rw [h5, h4', bytes_append, bytes_append, h3, h2, e1, deref_val, deref_val, hwr, to_slice_val, u16_to_le]; rfl
  rw [ept]
  refine ⟨pr, rfl, hpr, h.1, hz, ?_⟩
  rw [← taken_put]
  refine hq.put b.val (BlockIs.move (r := y) rfl rfl rfl ?_) _ (alloc.vec.Vec.set_val_eq ..)
  refine ⟨⟨rfl, rfl, hk', eh, esn, hpr, ?_, ⟨rfl, hmt⟩, ?_, hown⟩, fun hc => ?_⟩
  · rw [← hpr, bytes_length, h5, List.length_append, l4, l3, deref_val, lwr]; rfl
  · obtain ⟨hk2, rfl⟩ := List.getElem?_eq_some_iff.1 hz'
    exact hnn ▸ d6.get (by omega) hk2
  · obtain ⟨w', rfl, hw'⟩ := hrest hc
    exact ⟨cl, w', rfl, hcl, hw', by rw [List.length_take, List.length_drop, ← hf.length, lμ, Form.folds, if_pos hc]; rfl⟩

end Refine.PingoHelped.Ahead
