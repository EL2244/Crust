import Refine.Frazil.Proof.List.Tags
import Refine.Frazil.Proof.List.Number
import Refine.Frazil.Proof.List.Response
import Refine.Frazil.Proof.List.Seeds
/-! # Bodies in two and in three rounds -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext]

theorem challenge_eq {p j} {l : list.List} (h : Mid p j l) {i : ℕ} (hi : i < l.picks.val.length) :
    IntsAre l.picks.val[i].c.val ((opened l).challenge i) ∧ ∀ k, |(opened l).challenge i k| ≤ 1 := by
  obtain ⟨x, hx, fit⟩ := h.picks.2.2 _ (List.getElem_mem hi)
  have : (opened l).challenge i = x.pick.c := by
    funext k
    have e : ints l.picks.val[i].c.val = List.ofFn x.pick.c := hx.2.2.2.1
    simp only [Opened.challenge, opened, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, taken, e]
    rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact k.isLt), List.getElem_ofFn]
  rw [this]
  exact ⟨hx.2.2.2.1, fit.2.1⟩

/-- A list whose index goes first holds a rest for each body. -/
def Rested (p : Profile) (l : list.List) : Prop := (l.index → Pulls p 4) ∧ l.rests.val.length = if l.index then l.accept.val.length else 0
/-- After k bodies from l₀ and out₀ on. -/
def Sending (p : Profile) (l₀ : list.List) (out₀ : alloc.vec.Vec U8) (k : ℕ) (l : list.List) (out : alloc.vec.Vec U8) : Prop :=
  l = { l₀ with chain := l.chain, accept := l.accept, rests := l.rests } ∧ l.accept.val.length = l₀.accept.val.length + k ∧
    out.val.length ≤ out₀.val.length + k * 4008 ∧ Rested p l
theorem Mid.sending {p j l₀ out₀ k l out} (h : Mid p j l₀) (s : Sending p l₀ out₀ k l out) : Mid p j l := by
  rw [s.1]; exact ⟨h.signers, h.points, h.picks, h.numbers, h.shown⟩
theorem body_le {p : Profile} (h : Served p) : bodyBytes p ≤ 4000 := by
  have := wide_sizes h
  unfold bodyBytes termsBytes; split <;> omega

theorem seal_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (l : list.List) (a : stock.Ready) (reject accept : Slice U8) (start : Usize)
    (out : alloc.vec.Vec U8) (base : List U8) (terms : Bytes) (h : Mid s.share.group.profile s.share.me.val l)
    (hi : l.accept.val.length < l.picks.val.length) (ha : FitAttempt s.share.group.profile a.data) (hk : accept.val.length ≤ 64)
    (hb : start.val = base.length) (e : bytes out.val = bytes base ++ terms) (ho : out.val.length < 2 ^ 49) (hr : Rested s.share.group.profile l) :
    let y := (opened l).sealed s a.data terms (bytes reject.val) (bytes accept.val)
    list.List.seal l s a (reject, accept) start out ⦃ l' r => opened l' = y.1 ∧ l' = { l with chain := l'.chain, accept := l'.accept, rests := l'.rests } ∧
      l'.accept.val.length = l.accept.val.length + 1 ∧ bytes r.val = bytes base ++ y.2 ∧
      y.2.length ≤ terms.length + (bundles s.share.group.profile * 23 + 7) / 8 + 8 ∧ Rested s.share.group.profile l' ⦄ := by
  intro y
  have := h.picks
  obtain ⟨c1, c2⟩ := challenge_eq h hi
  have lo := grown e
  have few : l.rests.val.length ≤ 16 := by have := hr.2; split at this <;> omega
  unfold list.List.seal
  simp only [uncurry_apply_pair, Shelf.index_eq l.picks l.accept.len (by simpa using hi), bind_tc_ok]
  refine spec_bind (put_zeros_spec W l s out (by omega)) fun o0 e0 => ?_
  generalize ez : (if l.index then List.replicate 8 0 else [] : Bytes) = zs at e0
  have lz : zs.length = if l.index then 8 else 0 := by rw [← ez]; split <;> rfl
  have l0 := grown e0
  refine spec_bind (response_spec W s hs _ _ a o0 (by simpa using c1) c2 ha (by split at lz <;> omega)) fun o1 e1 => ?_
  have l1 := grown e1
  refine spec_bind (tail_mut o1 out.len (by simp; omega)) fun ⟨t1, back1⟩ ⟨f1, g1⟩ => ?_
  refine spec_bind (lock_at W s l _ accept t1 (by simp; omega) hk) fun u1 ⟨k1, m1⟩ => ?_
  have b1 := g1 u1 (by rw [m1, f1, List.length_drop])
  have z1 : bytes t1.val = zs ++ zBytes s a.data ((opened l).challenge l.accept.val.length) := by
    rw [f1, bytes_drop, e1, e0, List.append_assoc, List.drop_left' (by simp)]
  have b2 : bytes (back1 u1).val = bytes base ++ (terms ++ bytes u1.val) := by
    rw [b1, bytes_append, bytes_take, e1, e0, List.append_assoc, List.take_left' (by simp), e, List.append_assoc]
  have l2 := grown b2
  refine spec_bind (tail_mut (back1 u1) start (by omega)) fun ⟨t2, back2⟩ ⟨f2, g2⟩ => ?_
  refine spec_bind (wrap_spec l.d _ l.chain t2) fun u2 ⟨k2, m2⟩ => ?_
  have b3 := g2 u2 (by rw [m2, f2, List.length_drop])
  have b4 : bytes (back2 u2).val = bytes base ++ bytes u2.val := by rw [b3, bytes_append, bytes_take, b2, List.take_left' (by simp [hb])]
  rw [f2, bytes_drop, b2, List.drop_left' (by simp [hb]), k1, z1] at k2
  have lu : u1.val.length = o1.val.length - out.val.length := by rw [m1, f1, List.length_drop]; rfl
  refine spec_bind (keep_rest_spec W l s start out.len (back2 u2) few fun c => ?_) fun ⟨l1, o5⟩ ⟨r1, r2, r3⟩ => ?_
  · rw [if_pos c] at lz
    rw [grown b4, bytes_length, m2, f2, List.length_drop, l2, List.length_append, bytes_length, vec_len_val]; omega
  rw [vec_len_val, lo, Nat.add_assoc, b4, ← bytes_length base] at r2 r3
  rw [List.drop_length_add_append] at r2
  rw [List.take_length_add_append] at r3
  have la : (opened l).accept.length = l.accept.val.length := by simp [opened]
  have k3 : owned l1.rests.val = y.1.rests ∧ bytes o5.val = bytes base ++ y.2 := by
    simp only [r2, r3, y, Opened.sealed, la, k2, ← ez, zBytes, vec_len_val, apply_ite (bytes base ++ ·)]
    exact ⟨rfl, rfl⟩
  refine spec_bind rule_REJECT_KEY fun _ _ => ?_
  simp only [holds_eq, bind_tc_ok, if_true, uncurry_apply_pair]
  step as ⟨all, ea, _⟩
  refine spec_bind (rejected_spec l1.chain all) fun chain ec => ?_
  step as ⟨front, back, ef, lf, eb⟩
  step as ⟨copy, ey⟩
  have same : l1.accept = l.accept ∧ l1.chain = l.chain ∧ l1.index = l.index := by rw [r1]; exact ⟨rfl, rfl, rfl⟩
  refine spec_bind (push_at W _ _ (by rw [same.1]; omega)) fun v ev => (spec_ok _).2 ⟨?_, by rw [r1], by simp [ev, same.1], k3.2, ?_, same.2.2 ▸ hr.1, ?_⟩
  · have : (back copy).val = accept.val ++ List.replicate (64 - accept.val.length) 0#u8 := by
      rw [eb, ey, Array.repeat_val]; simp [List.setSlice!, min_eq_left hk, -List.reduceReplicate]
    rw [show y.1 = { y.1 with rests := owned l1.rests.val } by rw [k3.1], r1]
    simp only [y, Opened.sealed, opened, ev, ec, ea, List.map_append, List.map_singleton, this, bytes_append, bytes_length, same]
    simp [List.slice, bytes, show byte 0#u8 = 0 from rfl]
  · rw [kp_sealed_length]; split <;> omega
  · have := congrArg List.length r2
    have := hr.2
    simp only [same, ev, owned, apply_ite List.length, List.length_map, List.length_append, List.length_singleton] at *
    split_ifs at * <;> omega

theorem answer_at_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (st : stock.Stock) (l₀ l : list.List) (i : Usize)
    (out₀ out : alloc.vec.Vec U8) (k : ℕ) {x} (hm : FitStock s.share.group.profile st.val) (h2 : ¬ Three s.share.group.profile)
    (h₀ : Mid s.share.group.profile s.share.me.val l₀) (h : Sending s.share.group.profile l₀ out₀ k l out) (hi : i.val = l.accept.val.length)
    (lt : i.val < l.picks.val.length) (ho : out.val.length < 2 ^ 48) (e : (opened l).bodyTwo s st.val = some x) :
    list.List.answer_at l s st i out ⦃ r l' out' => Turn (Sending s.share.group.profile l₀ out₀ (k + 1)) l out x r l' out' ⦄ := by
  have mid := h₀.sending h
  have := mid.picks
  have := mid.numbers.1
  have := umax W
  have := wide_sizes hs.row
  have lt' : i.val < l.positions.val.length := by omega
  rw [Opened.bodyTwo, show (opened l).accept.length = i.val by simp [opened, hi], attemptAt_eq l lt'] at e
  unfold list.List.answer_at
  simp only [Shelf.index_eq _ i lt']
  generalize l.positions.val[i.val] = names at e
  obtain ⟨an, kn⟩ := names
  simp only [bind_tc_ok, uncurry_apply_pair, attempt_eq]
  generalize ea : Store.attempt st.val (ident an) = o at e
  cases o with
  | none => obtain rfl := try_inj.1 e; exact (spec_ok _).2 ⟨⟨rfl, rfl⟩, rfl⟩
  | some a =>
    obtain ⟨fit, held, small⟩ := attempt_fit hm ea
    obtain ⟨ready, batch⟩ := a
    obtain ⟨_, e1, -⟩ | ⟨_, e1, e⟩ := bind_some.1 e <;> cases try_inj.1 e1
    obtain ⟨_, e2, -⟩ | ⟨terms, e2, e⟩ := bind_some.1 e
    · obtain ⟨_, -, ⟨⟩⟩ := drawn_some.1 e2
    obtain rfl := pure_some.1 e
    have turn : batch.turn.val < s.share.group.profile.n.val := held.turn
    have small : an.index.val < 128 := small
    refine spec_bind (garblers_all W batch.turn an.index hs.row (by omega) (by omega)) fun G hG => ?_
    rw [Shelf.index_eq _ i (show i.val < l.numbers.val.length by omega), bind_tc_ok]
    refine spec_bind (pads_spec W s hs l list.BODY i mid.signers) fun pads hp => ?_
    rw [show list.BODY.val = 3 by unfold list.BODY; rfl] at hp
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine spec_bind (deref_mut_spec pads) fun ⟨u, _⟩ eu => ?_
    have two : InTwo s.share.group.profile := ⟨hs.row, h2⟩
    have steps := held.steps
    rw [ifTwo, if_neg h2] at steps
    have g := two.garblers batch.turn.val an.index.val
    have small := mid.numbers.2 _ (List.getElem_mem (show i.val < l.numbers.val.length by omega))
    rw [m₀, if_neg h2] at small
    refine spec_bind (terms_spec W _ hs.row s.share.me ready.data batch.steps.val.deref ⟨l.signers, G, _⟩ u out (y := terms) h2 mid.signers
      ⟨hG ▸ g.2.1, hG ▸ g.1⟩ small fit.data (by rwa [deref_val]) (by rwa [show u.val = pads.val from eu]) (by omega) ?_) fun ⟨_, o1⟩ ⟨e3, l3⟩ => ?_
    · rw [← drawn_ok.1 e2, hG, deref_val]
      simp [opened, nats, ident, show i.val < l.numbers.val.length by omega]
    have := grown e3
    have := body_le hs.row
    step as ⟨k0, f0⟩
    step as ⟨s0, g0⟩
    step as ⟨k1, f1⟩
    step as ⟨s1, g1⟩
    refine spec_bind (seal_spec W s hs l ready s0 s1 out.len o1 out.val terms mid (by omega) fit.data (by simp [g1]) (by simp) e3
      (by unfold bodyBytes at *; omega) h.2.2.2) fun ⟨l', r⟩ ⟨a1, a2, a3, a4, a5, a6⟩ => (spec_ok _).2 ⟨⟨by rw [a2], by rw [a2]⟩, ?_⟩
    have e0 : s0.val = (ready.keys.val[0]!).val := by rw [g0, f0, getElem!_pos ready.keys.val 0 (by simp)]; simp
    have e1 : s1.val = (ready.keys.val[1]!).val := by rw [g1, f1, getElem!_pos ready.keys.val 1 (by simp)]; simp
    rw [e0, e1] at a1 a4 a5
    refine ⟨a1, a4, by rw [a2, h.1], by rw [a3, h.2.1]; omega, ?_, a6⟩
    have := grown a4
    have := h.2.2.1
    unfold bodyBytes at *; omega

theorem answer_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (st : stock.Stock) (l : list.List) (out : alloc.vec.Vec U8) (c : ℕ) {x}
    (hm : FitStock s.share.group.profile st.val) (h2 : ¬ Three s.share.group.profile) (h : Mid s.share.group.profile s.share.me.val l)
    (hc : l.picks.val.length = l.accept.val.length + c) (ho : out.val.length < 2 ^ 47) (hr : Rested s.share.group.profile l)
    (e : (opened l).inTurn (fun o _ => o.bodyTwo s st.val) (List.range c) = some x) :
    list.List.answer l s st out ⦃ r l' out' => Turn (Sending s.share.group.profile l out c) l out x r l' out' ⦄ := by
  have := h.picks
  have := body_le hs.row
  unfold list.List.answer list.List.answer_loop
  refine spec_mono (turn_loop (List.range c) _ (fun r l out => (r, l, out)) (Sending s.share.group.profile l out) _ _ l out
    (by simpa using hc) ⟨rfl, rfl, by simp, hr⟩ e ?_ ?_ ?_) ?_
  · intro k hk i it it' l' out' x hi n j e
    simp only [List.length_range, alloc.vec.Vec.len_val] at hk hi
    simp only [list.List.answer_loop.body, n, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true]
    have p : l'.picks = l.picks := by rw [j.1]
    have := j.2.2.1
    refine spec_bind (answer_at_spec W s hs st l l' i out out' k hm h2 h j (by rw [j.2.1]; exact hi) (by rw [p]; scalar_tac)
      (by omega) e) ?_
    rintro ⟨r, l'', out''⟩ t
    exact (spec_ok _).2 ⟨_, _, _, rfl, t⟩
  · intro i it it' l out e n
    simp [list.List.answer_loop.body, n, core.result.Result.is_ok]
  · intro it it' l out r n
    simp [list.List.answer_loop.body, n]
  · rintro _ ⟨r, l', out', rfl, t⟩
    simpa using t

theorem body_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (st : stock.Stock) (l₀ l : list.List) (seeds : Seeds) (w : Waiting) {first}
    (z : Array seed_engine.k.K 8#usize) (told : U64) (out₀ out : alloc.vec.Vec U8) (k : ℕ) {x} (hm : FitStock s.share.group.profile st.val)
    (h3 : Three s.share.group.profile) (h₀ : Mid s.share.group.profile s.share.me.val l₀) (h : Sending s.share.group.profile l₀ out₀ k l out)
    (lt : l.accept.val.length < l.picks.val.length) (ho : out.val.length < 2 ^ 48) (hz : ArePowers (deg s.share.group.profile) z)
    (hx : IsSeeds s.share.group.profile s.share.me.val l.signers.val first seeds w) (ht : told.val = w.told) (hP : told.val < P)
    (hw : ∃ b, Store.kit st.val ((opened l).kitAt l.accept.val.length) = some b ∧ b.1.1 = w.kit) (e : (opened l).bodyThree s st.val w = some x) :
    list.List.body l s st seeds (z, told) out ⦃ r l' out' => Turn (Sending s.share.group.profile l₀ out₀ (k + 1)) l out x r l' out' ⦄ := by
  have mid := h₀.sending h
  have := mid.picks
  have := umax W
  have := wide_sizes hs.row
  have lt' : l.accept.val.length < l.positions.val.length := by omega
  rw [Opened.bodyThree, show (opened l).accept.length = l.accept.val.length by simp [opened], attemptAt_eq l lt'] at e
  rw [kitAt_eq l lt'] at hw
  obtain ⟨⟨⟨kit, mark⟩, batch⟩, ek, rfl⟩ := hw
  have fk := kit_fit hm ek
  unfold list.List.body
  simp only [uncurry_apply_pair, Shelf.index_eq _ l.accept.len (show l.accept.len.val < l.positions.val.length by simpa using lt'),
    alloc.vec.Vec.len_val, alloc.vec.Vec.length]
  generalize l.positions.val[l.accept.val.length] = names at e ek
  obtain ⟨an, kn⟩ := names
  simp only [bind_tc_ok, uncurry_apply_pair, attempt_eq, kit_eq, ek]
  generalize ea : Store.attempt st.val (ident an) = o at e
  cases o with
  | none => obtain rfl := try_inj.1 e; exact (spec_ok _).2 ⟨⟨rfl, rfl⟩, rfl⟩
  | some a =>
    obtain ⟨fit, -, -⟩ := attempt_fit hm ea
    obtain ⟨ready, held⟩ := a
    obtain ⟨_, e1, -⟩ | ⟨_, e1, e⟩ := bind_some.1 e <;> cases try_inj.1 e1
    obtain rfl := pure_some.1 e
    refine spec_bind (first_cell_served told hs.row hP) fun j ⟨ej, lj⟩ => ?_
    have lj' : j.val < w.kit.bits.val.length := fk.bits.1 ▸ lj
    rw [Shelf.index_eq _ j lj', bind_tc_ok]
    have small := small_served hs.row
    obtain ⟨_, -, sm⟩ := spec_imp_exists small
    refine spec_bind (embed_spec z _ sm.1 hz (fk.bits.2 _ (List.getElem_mem lj'))) fun b eb => ?_
    simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (weight_spec W s hs l w.kit.slot mid.signers.2.1 fk.slot) fun weight ew =>
      spec_bind (seeds_terms_spec seeds w b weight hs.row mid.signers hx) fun terms et => spec_bind (deref_mut_spec terms) fun ⟨u, _⟩ eu => ?_
    have eu : u.val = terms.val := eu
    have lu : terms.val.length = s.share.group.profile.t.val := by simpa [elsK, mid.signers.1] using congrArg List.length et
    refine spec_bind (put_k_spec W s hs l list.BODY l.accept.len u out mid.signers (by rw [eu]; omega) (by omega)) fun ⟨_, o1⟩ ⟨_, e3⟩ => ?_
    rw [show list.BODY.val = 3 by unfold list.BODY; rfl, eu, et, eb, ew, alloc.vec.Vec.len_val, ← ht, ← ej] at *
    obtain ⟨x0, x1, ex⟩ := List.length_eq_two.1 (show seeds.own.val.length = 2 by simp)
    have own := hx.own
    simp only [ex, elsK, List.map_cons, List.map_nil, List.cons.injEq, and_true] at own
    step as ⟨k4, f4⟩
    refine spec_bind (encodeK_spec _ _ (by simp; omega)) fun v2 g2 => ?_
    step as ⟨k5, f5⟩
    step as ⟨k6, f6⟩
    step as ⟨k7, f7⟩
    have := grown g2
    refine spec_bind (encodeK_spec _ _ (by simp at this; omega)) fun v4 g4 => ?_
    have l4 := grown g4
    simp only [with_capacity_val, List.length_nil, kBytes_len] at this l4
    step as ⟨s1, r1, _⟩
    step as ⟨s2, r2, q2⟩
    have b1 : bytes s1.val = kBytes (elK x0) := by
      rw [r1, List.slice, List.drop_zero, bytes_take, g4, g2, f4]; simp [ex]
    have b2 : bytes s2.val = kBytes (elK x0 + elK x1) := by
      rw [r2, bytes_drop, g4, g2, f7, f5, f6]; simp [ex]
    have l3 := grown e3
    rw [paddedK_length, List.length_map, mid.signers.1] at l3
    refine spec_bind (seal_spec W s hs l ready s1 s2 out.len o1 out.val _ mid lt fit.data (by rw [← bytes_length, b2]; simp) (by simp) e3
      (by omega) h.2.2.2) fun ⟨l', r⟩ ⟨a1, a2, a3, a4, a5, a6⟩ => (spec_ok _).2 ⟨⟨by rw [a2], by rw [a2]⟩, ?_⟩
    rw [b1, b2, own.1, own.2] at a1 a4 a5
    have bit : (nats w.kit.bits.val)[j.val]! = w.kit.bits.val[j.val].val := nats_at _ lj'
    refine ⟨by rw [a1, bit]; rfl, by rw [a4, bit]; rfl, by rw [a2, h.1], by rw [a3, h.2.1]; omega, ?_, a6⟩
    have := grown a4
    have := h.2.2.1
    rw [paddedK_length, List.length_map, mid.signers.1] at a5
    omega

end Refine.Frazil.Proof.Lists
