import Refine.Pingo.Proof.Steps.Prove
import Refine.PingoHelped.Proof.Steps.Prove.Parts
/-! # Prove -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo hiding First dig Stage pairs Block nodeOf Named blocking folding Pick Roots Masked Weighs Pool
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes entryWidths)
open Refine.Pingo.Pv hiding half_spec widths_eq widths_sum write_spec masked_all_spec frame later_free later_small
open Refine.PingoHelped.Pv
variable {Γ : Family} [glaze_helped.Ext] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
include c h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem prove_step (x : Slice U8) : Runs (glaze_helped.session.Pool.prove p x) (blocking (fun y tr _ b => K.prove O y tr b) (bytes x.val) s) (Gave (Stands K O live key)) := by
  unfold glaze_helped.session.Pool.prove
  rw [arc, bind_tc_ok, h.1]
  obtain ⟨pool, ready, e⟩ | e : (∃ a b, p.stage = .Ready a b) ∨ ∀ a b, p.stage ≠ .Ready a b := by
    cases p.stage <;> simp
  swap
  · have := unready h e (fun y tr _ b => K.prove O y tr b) (bytes x.val)
    cases e' : p.stage <;> first | exact this | exact (e _ _ e').elim
  have hs := h.2.2
  rw [e] at hs ⊢
  obtain ⟨y, tr, m, rfl⟩ : ∃ y tr m, s = .ready y tr m := by cases s <;> first | exact hs.elim | exact ⟨_, _, _, rfl⟩
  obtain rfl : tr = bytes ready.tr.val := hs.2.1.symm
  refine frame c h.1 h.2.1 hs x _ _ (fun a q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) (fun _ _ => rfl) ?_
  intro b u q r s hb l hu hq lq hc lc
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize y.blocks[b.val]! = v at hu ⊢
  cases u <;> cases v <;> first | exact hu.elim | exact Runs.ok rfl | skip
  rename_i early drawn ct scored leaves a ct' picks sent
  obtain ⟨he, ⟨d1, d2, d3, -, d5, d6, d7, d8⟩, rfl, ⟨s1, s2, s3, s4, s5, s6⟩, hvoid⟩ := hu
  have hw := c.words
  have mx := hw.max
  have act := c.row.1.active
  have fc := c.facts
  have hbl := c.blocks
  have hsz := c.size
  simp only [Signer.prove, arc, bind_tc_ok, run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step (spec_mono c.party_spec fun party hp => ?_)
  refine Runs.step (spec_mono (turn_of_spec c b) fun r4 h4 => ?_)
  rcases hp4 : K.part (K.turn b.val) with _ | part <;> rw [hp4] at h4 <;> rcases r4 with t | er <;> first | exact h4.elim | skip
  · cases h4
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  have ht := c.isKey.turns.2 _ (c.group.turn_lt b.val)
  rw [getElem!_def, show key.turns.val[K.turn b.val]? = some (some t) from h4, hp4] at ht
  obtain ⟨-, -, -, hk, hks⟩ := ht
  simp only [branch_ok, bind_tc_ok, Option.elim_some]
  refine (attempt_reads c l h.2.1).bind (fun k r5 k' s5' _ ⟨ek, hk'⟩ l5 _ => ?_) fun er r' _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst ek
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [show many Γ.row.active score' = many key.group.val.d.row.active.val score' by rw [act]]
  refine (scores_reads l5 _).bind (fun o r7 o' s7 _ ⟨eo, lo, _⟩ l7 _ => ?_) fun er r' _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
  refine Runs.step (spec_mono (done_spec l7) ?_)
  rintro _ rfl
  split_ifs with hs0
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst hs0
  obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.1 ((c.slot_some b.val).2 he.1)
  have seat := (c.slot_iff b.val sl).1 hsl
  simp only [branch_ok, bind_tc_ok, Option.bind_some, hsl, Option.elim_some]
  refine Runs.step (spec_mono (c.own_slot b) fun o1 ho => ?_)
  rw [hsl] at ho
  obtain ⟨so, rfl, hso⟩ := Option.map_eq_some_iff.1 ho
  replace hso : so.val = sl.val := hso
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok]
  have lp : scored.picks.val.length = K.size := by rw [s2]; simpa using s1
  refine Runs.step (spec_mono (swap_spec Global scored.picks k (by omega)) ?_)
  rintro ⟨o2, _⟩ (e2 : o2 = _)
  have pk : picks[k.val]? = some picks[k.val]! := by rw [getElem!_pos picks _ (by omega), List.getElem?_eq_getElem]
  rw [at_map s2 pk] at e2
  subst e2
  rcases hpick : picks[k.val]! with _ | ⟨pc, n⟩
  · simp only [uncurry_apply_pair, Option.map_none, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [hpick] at pk
  obtain ⟨c1, n1, room, shown⟩ := s6 _ _ _ pk
  have room := room part hp4
  have shown := shown sl hsl
  simp only [uncurry_apply_pair, Option.map_some, branch_ok, bind_tc_ok, Option.elim_some, Option.bind_some, run_bind, run_need]
  have ls : scored.sent.val.length = K.size := by rw [← s5, ← s4, nats_length]
  have lo' : o.val.length = Γ.row.active := by rw [← act, ← lo, ← eo, nats_length]
  have := sl.2
  refine Runs.step ?_
  step as ⟨sn, hsn⟩
  have esn : sn.val = sent[k.val]! := by rw [← s4, nats_get _ _ (by omega), hsn]
  refine Runs.step ?_
  step as ⟨i2, hi2⟩
  have ei2 : i2.val = o'[sl.val]! := by rw [← eo, ← hso, nats_get _ _ (by omega), hi2]
  by_cases ne : i2 = sn
  swap
  · rw [if_pos (by simpa using ne), if_neg fun hh => ne (UScalar.eq_of_val_eq (by rw [ei2, esn, hh.1]))]; exact Runs.ok rfl
  rw [if_neg (by simp [ne])]
  have la : p.layout.attempts.val = K.size := h.2.1.2
  have idx : b.val * K.size + k.val < K.blocks * K.size := by nlinarith
  have := c.most
  have lm : q.coins.masked.val.length = K.blocks * K.size := by rw [← lc, ← hc, nats_length]
  refine Runs.step ?_
  step as ⟨i3, hi3⟩
  refine Runs.step ?_
  step as ⟨i4, hi4⟩
  rw [hi3, la] at hi4
  refine Runs.step ?_
  step as ⟨i5, hi5⟩
  refine Runs.step (spec_mono (passes_spec c.row.1 i5 _ (by simp; omega)) fun b1 hb1 => ?_)
  rw [window _ _ o' (by simpa using eo) _ Γ.row.active rfl (by simpa using lo'),
    show i5.val = y.coins[b.val * K.size + k.val]! by rw [← hc, ← hi4, nats_get _ _ (by omega), hi5]] at hb1
  cases b1
  · rw [if_neg (by simp), if_neg fun hh => by simpa using hb1.2 hh.2]; exact Runs.ok rfl
  rw [if_pos rfl, if_pos ⟨by rw [← ei2, ← esn, ne], hb1.1 rfl⟩]
  obtain ⟨z, hz⟩ : ∃ z, a[k.val]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨fx, w, -, -, -, hw1, -, sh, ra, rb, vd, -⟩ := d8 _ z hz
  have tw := c.meets.twist ready.tr b k party
  rw [hp, hw1] at tw
  simp only [Option.bind_some, run_bind, run_ends, hw1, hz, Option.map_some, run_orElse, Option.elim_some, Option.bind_eq_bind]
  refine Runs.step (spec_mono tw ?_)
  rintro w ⟨rfl, w1, -, w2⟩
  refine Runs.step (spec_mono (w2 (vd ▸ hvoid _ _ z pk hz)) fun mt hmt => ?_)
  simp only [lift, bind_tc_ok]
  refine Runs.step (spec_mono (input_spec hw q.pid _ (by simp)) fun v hv => ?_)
  have hv : bytes (alloc.vec.Vec.deref v).val = input y.pid [b.val, K.party K.j] := by simpa [nats, hq, hp] using hv
  have lpid : y.pid.length = 64 := by rw [← hq]; simp
  have lv : (alloc.vec.Vec.deref v).length = 68 := by simpa [input_length, lpid] using congrArg List.length hv
  have h48 : names.HASH.val = 48 := by simp [names.HASH]
  refine Runs.step ?_
  step as ⟨s3', hs3, ls3⟩
  have hs3 : bytes s3'.val = (bytes pc.c_tilde.val).take 48 := by rw [hs3, h48]; simp [List.slice, bytes, List.map_take]
  refine Runs.step (spec_mono (statement_spec hw _ ct k s3' (by unfold Short; omega) (by unfold Short; scalar_tac)) fun nm hnm => ?_)
  rw [hv, hs3] at hnm
  refine Runs.step (spec_mono (Pv.half_spec t _ hk) fun kap hkap => ?_)
  have lf : drawn.fixed.val.length = K.size := by rw [d2]; simpa using d1
  have ll : drawn.latents.val.length = K.size := by rw [d5]; simpa using d1
  have d7 := d7 sl hsl
  have lsum : drawn.sums.val.val.length = K.size := by simpa using congrArg List.length d7
  have lsc : scored.scores.val.val.length = K.size := by simpa [s1] using congrArg List.length s3
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, _root_.ct.open, _root_.ct.open_slice]
  refine Runs.step ?_
  step as ⟨fixed, hfixed⟩
  obtain rfl : fixed = z.fixed := hfixed.trans (at_map d2 hz _)
  refine Runs.step ?_
  step as ⟨lat, hlat⟩
  obtain rfl : lat = z.latent := hlat.trans (at_map d5 hz _)
  refine Runs.step ?_
  step as ⟨sums, hsums⟩
  have esum : nats sums.val = List.ofFn fun l => Coin.bitSum K.j (K.bit y.pid b.val k.val sl l) := by
    have := List.getElem_of_eq d7 (i := k.val) (by simp; omega)
    simpa [← hsums] using this
  have e17 : (Scores.ends z.latent.shell.val : ℤ) ≤ 2 ^ 17 := by exact_mod_cast ends_le _
  refine Runs.step (spec_mono (radius_spec z.latent ((Int.natCast_nonneg _).trans ra) (rb.trans e17)) fun rad hrad => ?_)
  refine Runs.step ?_
  step as ⟨sc, hsc⟩
  have esc : sc.val = n := by
    have := at_map s3 pk (by simp; omega)
    simpa [ints, ← hsc] using this
  generalize hP : Signer.publicOf O (fun i => (pc.c.val[i.val]!).val) w sent[k.val]! = P
  generalize hR : Relation.masks K.j (K.masks y.pid b.val (bytes ct.val) k.val sl) = R
  have rs : ∀ l, R.sums l = (Coin.bitSum K.j (K.bit y.pid b.val k.val sl l) : ℕ) := fun l => by
    rw [← hR]; exact bitSum_cast K.j (K.bit y.pid b.val k.val sl l)
  generalize hX : (⟨part.2, fun t => Signer.leafOf z.fixed (.dir t), Signer.leafOf z.fixed .u, z.latent.rho.val, n, R.sums⟩ : Squares.Secrets) = X
  have lt13 : sent[k.val]! < 2 ^ 13 := shown ▸ ZMod.val_lt _
  have pub : IsPublic ⟨alloc.vec.Vec.deref nm, pc.c, alloc.vec.Vec.deref mt, w.shift, sn⟩
      (statement (input y.pid [b.val, K.party K.j]) (bytes ct.val) k.val ((bytes pc.c_tilde.val).take 48)) P := by
    subst hP
    refine ⟨by simpa using hnm, ?_, ints_self _ rfl, fun i => c1 _ ?_, (deref_val mt).symm ▸ hmt.1, hmt.2, rfl, ?_⟩
    · have := congrArg List.length hnm
      simp [statement, input_length, lpid, two_length] at this
      show (alloc.vec.Vec.deref nm).length < _
      simp; omega
    · rw [getElem!_pos pc.c.val _ (by simp)]; exact List.getElem_mem _
    · exact esn.trans (ZMod.val_cast_of_lt lt13).symm
  have sm : (nats sums.val).map Nat.cast = List.ofFn X.sums := by
    subst hX; rw [esum, List.map_ofFn]; exact congrArg List.ofFn (funext fun l => (rs l).symm)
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
    have e5 : X.n = n := hX ▸ rfl
    have := fx.2
    refine ⟨by subst hX hP; exact room, by omega, by omega, ?_, ?_⟩
    · rw [← show (z.latent.shell.val : ℕ) = X.shell P from sec.2.2.1, e3]; exact ⟨ra, rb⟩
    · rw [e4, e5, shown, ZMod.natCast_zmod_val, mask_cast K.j _ X (fun l => by rw [← rs, ← hX]), Int.cast_natCast]
  refine Runs.step (spec_mono (fills hw _ _ _ _ P _ X c.row pub sec hon) ?_)
  rintro ⟨en, holds⟩ hen
  simp only [uncurry_apply_pair] at hen ⊢
  rcases hent : X.entries Γ.row P with _ | val <;> rw [hent] at hen <;> cases holds <;> simp at hen
  · exact Runs.ok rfl
  obtain ⟨pass, rfl⟩ : X.Passes Γ.row P ∧ X.filled Γ.row P = val := by
    unfold Squares.Secrets.entries at hent; split_ifs at hent with g; exact ⟨g, Option.some.inj hent⟩
  simp only [if_true, Option.elim_some, Option.bind_some, run_bind, run_need, run_pure]
  refine Runs.step (spec_mono (input_spec hw ct _ (by simp)) fun v3 hv3 => ?_)
  have hv3 : bytes (alloc.vec.Vec.deref v3).val = input (bytes ct.val) [k.val, K.party K.j] := by simpa [nats, hp] using hv3
  have lv3 : (alloc.vec.Vec.deref v3).length = 68 := by simpa [input_length] using congrArg List.length hv3
  refine Runs.step (spec_mono sizes_eq fun a2 ha2 => ?_)
  have lf' := LEAF_val
  have l311 : a2.to_slice.length = 311 := by simp
  have st : ({ start := params.LEAF } : core.ops.range.RangeFrom Usize).start.val ≤ a2.to_slice.length := by rw [l311]; show params.LEAF.val ≤ _; omega
  refine Runs.step ?_
  step as ⟨s8, hs8, ls8⟩
  have n8 : nats s8.val = sizes.drop 258 := by rw [hs8, ← ha2, lf']; simp [nats, List.map_drop]
  have f19 : params.FOLD.val = 19 := by simp [params.FOLD]
  have nl : Named glaze_helped.session.LATE "pingo/late" := by unfold glaze_helped.session.LATE; exact named' _ (by simp)
  refine Runs.step (spec_mono (known_is c nl _ s8 params.FOLD (by omega)
    (fun u hu => sizes_small _ (List.mem_of_mem_drop (i := 258) (by rw [← n8]; exact List.mem_map_of_mem hu))) (by scalar_tac) (by omega)) fun late hl => ?_)
  rw [hv3, n8, f19] at hl
  have small : ∀ e, |(X.filled Γ.row P).entry (.inr e)| ≤ 2 ^ 100 := later_small c.row hon pass xa pub.2.2.2.2.2.1 sec.2.2.2.2.2.2.2.2.2 fun l => by
    have := List.getElem_of_eq sm (i := l.val) (by simp)
    simp only [nats, List.getElem_map, List.getElem_ofFn] at this
    rw [← this]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast UScalar.hBounds _⟩
  refine Runs.step (spec_mono (masked_all_spec c z.fixed fx y.pid b.val early.mask late _ _ _ he.2.1 hl (by simpa using hen) fun e => (small e).trans (by norm_num)) fun mk hmk => ?_)
  have emk : ints mk.val.val = order (Sum.elim ((X.filled Γ.row P).masked R).leaf ((X.filled Γ.row P).masked R).later) := by
    rw [hmk]
    congr 2
    · funext e; subst hX hR; simp only [Relation.Shared.masked, Relation.masks, Relation.Shared.map, Signer.masks, seat]; cases e <;> rfl
    · funext e; subst hR; simp only [Relation.Shared.masked, Relation.masks, Relation.Shared.map, Signer.masks, seat]; rfl
  generalize (X.filled Γ.row P).masked R = V at emk ⊢
  have lmk : (alloc.vec.Vec.deref mk.val).length = 311 := by simpa [order_length] using congrArg List.length emk
  refine Runs.step (spec_mono sizes_eq fun a3 ha3 => ?_)
  obtain ⟨w1', w2'⟩ := widths_eq c a3 ha3
  refine Runs.step (spec_mono (masked_fit_spec _ a3.to_slice _ w2' (by rw [lmk]; simp)) fun b2 hb2 => ?_)
  have fits : (∀ i < 311, Relation.Fits (entryWidths Γ)[i]! (ints mk.val.val)[i]!) ↔
      (∀ e, Relation.Fits (e.size + Γ.row.extra) (V.leaf e)) ∧ ∀ e, Relation.Fits (e.size + Γ.row.extra) (V.later e) := by
    have one (e : Relation.Entry) : (entryWidths Γ)[e.index]! = e.size + Γ.row.extra := by
      rw [← order_get Relation.Entry.size e, entryWidths, getElem!_pos _ _ (by simpa [sizes_length] using index_lt e), List.getElem_map,
        getElem!_pos _ _ (by simpa [order_length] using index_lt e)]; rfl
    refine ⟨fun g => ⟨fun e => ?_, fun e => ?_⟩, fun g i hi => ?_⟩
    · have := g _ (index_lt (.inl e)); rwa [one, emk, order_get] at this
    · have := g _ (index_lt (.inr e)); rwa [one, emk, order_get] at this
    · obtain ⟨e, rfl⟩ := index_onto i hi
      rw [one, emk, order_get]
      cases e; exacts [g.1 _, g.2 _]
  rw [w1', show a3.to_slice.length = 311 by simp, deref_val, fits] at hb2
  cases b2
  · rw [if_neg (by simp), if_neg fun g => by simpa using hb2.2 g]; exact Runs.ok rfl
  rw [if_pos rfl, if_pos (hb2.1 rfl)]
  refine Runs.some ?_
  step with (proves c.laws hw _ _ _ _ P (alloc.vec.Vec.deref mk.val) (alloc.vec.Vec.deref late.fields) _ c.row pub lmk (by simpa using hl.2.1) (by simp)).1
    (X.filled Γ.row P) (alloc.vec.Vec.deref en) kap sums (by simpa using hen) sec.2.2.2.2.1 sm as ⟨fo, hfo⟩
  have dk : k.val < 2 ^ Nat.clog 2 leaves.length := lt_of_lt_of_le (he.2.2.1 ▸ hk') (Nat.le_pow_clog (by norm_num) _)
  step with path_spec hw _ leaves (alloc.vec.Vec.deref early.nodes) k (by simpa using he.2.2.2) dk as ⟨pt, hpt⟩
  have ept : K.pathOf (input y.pid [b.val, K.party K.j]) leaves k.val = pt.val.map dig := by
    rw [he.2.2.1] at hpt; exact sure_fixed hpt
  have lpt : pt.val.length ≤ 16 := by
    have := path_length _ _ _ _ _ _ hpt
    have : Nat.clog 2 leaves.length ≤ 16 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by rw [he.2.2.1]; omega)
    simp only [List.length_map] at *
    omega
  have lsa : drawn.salts.val.val.length = K.size := by simpa [d1] using congrArg List.length d3
  step as ⟨sa, hsa⟩
  have esa : bytes sa.val = z.salt := by
    have := at_map d3 hz (by simp; omega)
    simpa [← hsa] using this
  step with write_spec c h.2.1 sa (alloc.vec.Vec.deref pt) (alloc.vec.Vec.deref mk.val) fo _ (by simp; omega) lmk
    (by simpa using fits.2 (hb2.1 rfl)) hfo as ⟨pr, hpr⟩
  have lpr : (bytes pr.val).length < 2 ^ 32 := by
    have ws := widths_sum c
    have s1 := List.sum_le_card_nsmul ((pt.val.map dig).map fun d => (List.ofFn d).length) 64 (by simp; omega)
    have s2 := List.sum_le_card_nsmul (fo.val.map fun d => (putF (fe d)).length) 32 (by simp [putF])
    rw [hpr, ← hfo.2, deref_val, List.length_append, List.length_append, List.length_append, putSigned_length, List.length_flatMap,
      List.flatMap_map, List.length_flatMap, bytes_length]
    simp only [List.length_map, smul_eq_mul] at s1 s2
    have : fo.val.length = 19 := fo.property
    have : sa.val.length = 32 := sa.property
    omega
  simp only [deref_val, esa, ← ept, emk] at hpr
  have ln : drawn.nonces.val.length = K.size := d6.length_eq.trans d1
  step with swap_spec Global drawn.nonces k (by omega) as ⟨nn, _, hnn⟩
  rw [vec_clone, bind_tc_ok]
  step as ⟨_, back, _, hb1'⟩
  subst hb1'
  refine ⟨pr, _, _, rfl, hpr, alloc.vec.Vec.set_val_eq .., he.1, rfl, rfl, hk', rfl, esn, hpr, ?_, rfl, hmt, he.2.1, hl, ?_⟩
  · exact lt_of_eq_of_lt (congrArg List.length hpr).symm lpr
  · obtain ⟨hk2, rfl⟩ := List.getElem?_eq_some_iff.1 hz
    exact hnn ▸ d6.get (by omega) hk2

end Refine.PingoHelped
