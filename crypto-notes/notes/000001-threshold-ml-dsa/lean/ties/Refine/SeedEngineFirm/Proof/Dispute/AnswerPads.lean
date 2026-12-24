import Refine.SeedEngineFirm.Proof.Dispute.AnswerRows
import Refine.SeedEngineFirm.Proof.Dispute.Pairs
import Refine.SeedEngineFirm.Proof.Dispute.Keys
/-! # A preparer's answers on pads and ties -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}
variable {a : answer.Own T} {o : Own R} {known : asks.Public T} {H : Type} {J : Held H} {held : H}

theorem mapM_next {α β : Type} {f : α → Option β} {l : List α} {k : ℕ} (hk : k < l.length) {x y} (h : (l.take k).mapM f = some x)
    (e : f l[k] = some y) : (l.take (k + 1)).mapM f = some (x ++ [y]) := by
  rw [List.take_succ_eq_append_getElem hk, List.mapM_append, h, List.mapM_cons, e]; rfl
/-- The claim on the form of a place at an entry of a bundle. -/
def formAt (C : Dead R T) (v : View R) (e : ℕ × ℕ × ℕ × ℕ) : Option Bytes := (lineOf v.P e.2.2.1).map fun k =>
  let L := line v.P k
  C.put False (formOf C v L e.2.2.2 ((reads v.P L e.2.2.2).map fun a => point C v.toSeen a.1 a.2) e.1)
theorem form_spec (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (x : Array Usize 4#usize) {e : ℕ × ℕ × ℕ × ℕ}
    (he : nats x.val = [e.1, e.2.1, e.2.2.1, e.2.2.2]) (h1 : e.1 < v.P.terms.slots.val) (h2 : e.2.2.1 < v.P.steps.val.length)
    (h3 : e.2.2.2 < (step v.P e.2.2.1).count.val) (h4 : classOf (step v.P e.2.2.1).ring = C.cls) (h5 : ¬ IsWhole (step v.P e.2.2.1).ring)
    (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 60) : answer.form I u cache x out ⦃ t r => if t then
      ∃ y, formAt C v e = some y ∧ bytes r.val = bytes out.val ++ y ∧ y.length ≤ 1312 else formAt C v e = none ⦄ := by
  unfold answer.form
  step as ⟨s, es⟩
  step as ⟨p, ep⟩
  step as ⟨i, ei⟩
  replace es : s.val = e.1 := by rw [es, ← nats_get, he]; rfl
  replace ep : p.val = e.2.2.1 := by rw [ep, ← nats_get, he]; rfl
  replace ei : i.val = e.2.2.2 := by rw [ei, ← nats_get, he]; rfl
  unfold formAt
  rw [← es, ← ep, ← ei]
  rw [← es] at h1
  rw [← ep] at h2 h3 h4 h5
  rw [← ei] at h3
  have lines := hc.2.2.2.1
  have ll : cache.lines.val.length = v.P.steps.val.length := by simpa using congrArg List.length lines
  refine spec_bind (vec_get _ p (ll ▸ h2)) fun k ek => ?_
  have ek : k.map (·.val) = lineOf v.P p.val := by
    have := congrArg (·[p.val]?) lines
    simpa [ek, ll, h2] using this
  cases k with
  | none => exact (spec_ok _).2 (by rw [← ek]; rfl)
  | some k =>
    obtain ⟨q1, q2⟩ := List.mem_filter.1 (List.mem_of_getLast? ek.symm)
    rw [List.mem_range] at q1
    obtain ⟨e1, e2⟩ := (h.facts.lines _ q1).2.2.2.2.2 _ (of_decide_eq_true q2)
    rw [e1] at h4 h5
    rw [e2] at h3
    simp only [h.laws.rings.1, bind_tc_ok]
    refine spec_bind h.toOn.base fun base hb => ?_
    rw [h.sees.1]
    refine spec_bind (line_at _ q1) fun L eL => ?_
    subst eL
    refine spec_bind (reads_spec h.words h.facts q1 i h3) fun r ⟨r1, _, r3⟩ => ?_
    refine spec_bind (points_spec h.toOn h.stored hc h4 r r1.1 r3) fun y ey => ?_
    refine spec_bind (term_spec h.toOn hc k i q1 h4 h3 r1 (c := y.deref) (by rw [deref_val]; exact ey) (by simp)) fun z ez => ?_
    have lz : z.val.length = v.P.terms.slots.val := by simpa using ez.length_eq
    refine spec_bind (vec_get _ s (lz ▸ h1)) fun w ew => ?_
    have val := ((List.forall₂_iff_get.1 ez).2 s.val (lz ▸ h1) (by simpa using h1)).2
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, if_neg h5, ← ew] at val
    have S := h.laws.smalls h.framed.terms _ hb
    refine spec_bind (S.put _ _ out (S.near _ _ val).1 ho) fun r' ⟨g1, g2⟩ => (spec_ok _).2 ?_
    exact ⟨_, by rw [← ek]; rfl, g1, g2 ▸ size_le h.laws False⟩
theorem forms_spec (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (x : Slice (Array Usize 4#usize)) {l : List (ℕ × ℕ × ℕ × ℕ)}
    (he : x.val.map (nats ·.val) = l.map fun e => [e.1, e.2.1, e.2.2.1, e.2.2.2]) (hl : l.length < 2 ^ 36)
    (ok : ∀ e ∈ l, e.1 < v.P.terms.slots.val ∧ e.2.2.1 < v.P.steps.val.length ∧ e.2.2.2 < (step v.P e.2.2.1).count.val ∧
      classOf (step v.P e.2.2.1).ring = C.cls ∧ ¬ IsWhole (step v.P e.2.2.1).ring) :
    answer.forms I u cache x (alloc.vec.Vec.new U8) ⦃ t r => if t then
      ∃ y, l.mapM (formAt C v) = some y ∧ bytes r.val = y.flatten ∧ r.val.length < 2 ^ 50 else l.mapM (formAt C v) = none ⦄ := by
  have lx : x.val.length = l.length := by simpa using congrArg List.length he
  unfold answer.forms answer.forms_loop
  refine span_loop stepsSize _ (fun k (r : alloc.vec.Vec U8) => ∃ y, (l.take k).mapM (formAt C v) = some y ∧ bytes r.val = y.flatten ∧
    r.val.length ≤ k * 1312) _ _ _ _ ⟨[], rfl, rfl, by simp⟩ ?_ ?_
  · rintro k it it' r - hk e ⟨y, g1, g2, g3⟩
    have hk : k.val < l.length := by simpa [lx] using hk
    obtain ⟨q1, q2, q3, q4, q5⟩ := ok _ (List.getElem_mem hk)
    simp only [answer.forms_loop.body, e, bind_tc_ok]
    step as ⟨z, ez⟩
    refine spec_bind (form_spec h hc z (e := l[k.val]) (by simpa [ez, lx, hk] using congrArg (·[k.val]?) he) q1 q2 q3 q4 q5 r (by omega)) ?_
    rintro ⟨_ | _, r'⟩ g
    · exact (spec_ok _).2 (.inr ⟨_, rfl, Take.mapM_none _ _ (List.getElem_mem hk) g⟩)
    · obtain ⟨w, w1, w2, w3⟩ := g
      refine (spec_ok _).2 (.inl ⟨_, rfl, _, mapM_next hk g1 w1, by rw [w2, g2]; simp, ?_⟩)
      rw [← bytes_length, w2, List.length_append, bytes_length]; omega
  · rintro it it' r e ⟨y, g1, g2, g3⟩
    simp only [answer.forms_loop.body, e, bind_tc_ok]
    rw [show max (0#usize).val x.len.val = l.length by simp [lx]] at g1 g3
    exact (spec_ok _).2 ⟨_, rfl, y, by rwa [List.take_length] at g1, g2, by omega⟩
theorem onPads_eq (p i : ℕ) : onPads C v o p i = (carrier v.P p).bind fun c => if c.load.senders.testBit o.me then
    ((entries v.P c.load ((c.first + i) % c.load.count)).mapM (formAt C v)).map fun forms =>
      forms.flatten ++ (keysOn o c.load).flatMap fun a => spotValue o.setup a.2 (siteOf v.P v.rid v.views p c i a.1) else none := rfl
theorem pads_spec (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (p i : Usize) (hp : Padded v.P p.val i.val)
    (hr : classOf (step v.P p.val).ring = C.cls) : answer.Own.pads I a u cache p i ⦃ r => r.map (bytes ·.val) = onPads C v o p.val i.val ⦄ := by
  have W := h.words
  have M := umax W
  have cap := cap_eq
  obtain ⟨m1, -, m3⟩ := h.number
  unfold answer.Own.pads
  rw [h.sees.1, onPads_eq]
  refine spec_bind (carrier_spec W h.facts p hp.1) fun r er => ?_
  generalize hk : carrier v.P p.val = k at er
  rcases er with @⟨x, c, ex⟩ | _
  swap
  · simp
  obtain ⟨-, -, f1, f2, f3, -⟩ := carrier_facts h.facts hp.1 hk
  have f0 := first_lt h.facts hp.1 hk
  have i0 := hp.2.1.trans (h.framed.sized hp.1).count
  have load := ex.load
  have vals := values_loop W h.facts hk ex i hp
  have e3 := ex.2.2.1
  obtain ⟨ls, j, f⟩ := x
  dsimp only at e3 vals load
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair, Option.bind_some]
  refine spec_bind load fun l el => ?_
  have es : l.senders.val = c.load.senders := by rw [el.2]
  have en : l.ask.count.val = c.load.count := by rw [el.2]
  step as ⟨y, ey⟩
  simp only [lift, bind_tc_ok]
  have bit := bit_one (b := y &&& 1#u32) ey rfl
  rw [es, m1] at bit
  split
  · next q => exact (spec_ok _).2 (by rw [if_neg fun k => by simp [q, k] at bit]; rfl)
  rename_i q
  rw [if_pos (by by_contra k; exact q (UScalar.eq_of_val_eq (by simpa [k] using bit)))]
  have rest : ∀ (out : alloc.vec.Vec U8), out.val.length < 2 ^ 50 → (do
      let p1 ← answer.Own.keys I a l
      let label ← answer.label u a.setup p
      let (keys1, sets) := p1
      let i7 ← core.num.Usize.div_ceil sets.len lanes.LANES
      let out1 ← answer.Own.pads_loop0 ⟨0#usize, i7⟩ v.P i ls j f out keys1 sets label
      let _ ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) keys1
      ok (some out1)) ⦃ (r : Option (alloc.vec.Vec U8)) => r.map (bytes ·.val) = some (bytes out.val ++ (keysOn o c.load).flatMap fun a =>
        spotValue o.setup a.2 (siteOf v.P v.rid v.views p.val c i.val a.1)) ⦄ := fun out ho => by
    refine spec_bind (keys_spec h el fun j k => sender_lt h.framed hp.1 (f2 ▸ k)) ?_
    rintro ⟨k, s⟩ ⟨k1, k2, k3⟩
    refine spec_bind (label_spec h.sees h.facts _ p hp.1) fun L ⟨l1, l2⟩ => ?_
    refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by simp [lanes.LANES])) fun n en => ?_
    refine spec_bind (vals k s k1 k2 L l2 n (by simpa [upto, lanes.LANES] using en) out ho) fun r er => ?_
    exact spec_bind ((wipes8.arrays _).vec _) fun _ _ => (spec_ok _).2 (by rw [Option.map_some, er, k3, l1, h.own.names.2.2])
  refine spec_bind (packed_spec el) fun t et => ?_
  split
  · next k =>
    replace k := et.1 k
    have narrow : ¬ IsWhole c.load.ring := by
      rcases (carrier_kinds h.facts hp.1 hk).2.2 with ⟨s, most, k, B, -⟩ | ⟨S, -⟩
      · rcases B.ring with (e | e | e) | ⟨n, e, -⟩ <;> simp [e, IsWhole]
      · exact (S.unpacked k).elim
    step as ⟨z, ez⟩
    step as ⟨w, ew⟩
    rw [ez, e3, en] at ew
    refine spec_bind (entries_spec W h.facts hp.1 hk el w (.inl (ew ▸ Nat.mod_lt _ f3))) fun all ⟨a1, a2, a3⟩ => ?_
    refine spec_bind (forms_spec h hc all.deref (by rw [deref_val]; exact a1) (by have := congrArg List.length a1; simp only [List.length_map] at this; omega)
      fun e m => let ⟨b1, b2, b3, b4, _⟩ := a3 e m; ⟨b1, b2, b3, by rw [b4, f1, hr], b4 ▸ narrow⟩) ?_
    rw [ew]
    rintro ⟨_ | _, out⟩ g
    · exact (spec_ok _).2 (by rw [show List.mapM _ _ = none from g]; rfl)
    · obtain ⟨y, y1, y2, y3⟩ := g
      exact spec_mono (rest out y3) fun r er => by rw [er, show List.mapM _ _ = some y from y1, y2]; rfl
  · next k =>
    have : entries v.P c.load ((c.first + i.val) % c.load.count) = [] := by
      unfold entries; split
      · exact (k (et.2 ⟨_, ‹_›⟩)).elim
      · rfl
    exact spec_mono (rest _ (by simp)) fun r er => by rw [er, this]; rfl

theorem tie_sum_spec (parts : Slice (Usize × Usize)) (k : Usize) (h : parts.val.map (fun a => (a.1.val, a.2.val)) = gaps v.P C.whole)
    (hk : k.val < (tieSums C v).length) : answer.tie_sum parts k ⦃ r => let x := (tieSums C v)[k.val]!; nats r.val = [x.1, x.2.1, x.2.2] ⦄ := by
  have lp : parts.val.length = (gaps v.P C.whole).length := by rw [← h, List.length_map]
  rw [getElem!_pos (tieSums C v) _ hk]
  unfold answer.tie_sum asks.GAP asks.MU
  dsimp only
  split
  · next c =>
    have c : k.val < parts.val.length := by simpa using c
    refine spec_bind (Slice.index_usize_spec _ _ c) ?_
    rintro ⟨x, y⟩ e
    refine spec_bind (Slice.index_usize_spec _ _ c) ?_
    rintro _ rfl
    simp only [tieSums, ← h, ← e, uncurry_apply_pair, spec_ok]
    rw [List.getElem_append_left (by simpa using c)]
    simp [nats, ← e]
  · next c =>
    have c : parts.val.length ≤ k.val := by simpa using c
    step as ⟨j, ej⟩
    unfold tieSums at hk ⊢
    rw [List.getElem_append_right (by simp; omega)]
    split_ifs at hk ⊢
    · simp [nats, ej, lp]
    · simp at hk; omega
/-- The claim on all terms of a sum. -/
def wholeSum (C : Dead R T) (v : View R) (o : Own R) (a : ℕ × ℕ × ℕ) : Option R :=
  (sumOf C v a.1 a.2.1 a.2.2).bind fun S => part C v o S (0, S.terms.length)
theorem whole_sum_spec [X : Ext] {aes} (A : Aes X aes) (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (hk : IsPublic C known v)
    (ho : IsOuter J.OuterInst held v.toSeen) (hh : IsHeld C v.toSeen J held o.carried) (n : Array Usize 3#usize) {x : ℕ × ℕ × ℕ}
    (hn : nats n.val = [x.1, x.2.1, x.2.2]) : answer.whole_sum I J u cache held known n ⦃ r c k =>
      Option.Rel C.Is r (wholeSum C v o x) ∧ IsCache c v.toSeen ∧ IsPublic C k v ⦄ := by
  unfold answer.whole_sum wholeSum
  refine spec_bind (public_sum A h.toOnTest hk hc ho n) ?_
  rintro ⟨r, k, c⟩ ⟨g1, g2, g3, g4⟩
  rw [hn] at g1 g2
  change Option.Rel _ _ (sumOf C v x.1 x.2.1 x.2.2) at g1
  change ∀ S ∈ sumOf C v x.1 x.2.1 x.2.2, _ at g2
  generalize sumOf C v x.1 x.2.1 x.2.2 = y at g1 g2
  rcases g1 with @⟨s, S, g1⟩ | _
  · simp only [uncurry_apply_pair, branch_some, bind_tc_ok, Option.bind_some]
    refine spec_bind (sum_len h.words h.laws g1 (g2 S rfl).1) fun i ei => ?_
    refine spec_bind (sum_part h.toOn h.stored g4 hh g1 (g2 S rfl) 0#usize i (by simp) ei.le) fun r er => (spec_ok _).2 ⟨?_, g4, g3⟩
    rwa [ei] at er
  · simp only [uncurry_apply_pair, branch_none, from_residual_eq, bind_tc_ok, spec_ok]
    exact ⟨.none, g4, g3⟩
theorem tie_parts_spec [X : Ext] {aes} (A : Aes X aes) (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (hk : IsPublic C known v)
    (ho : IsOuter J.OuterInst held v.toSeen) (hh : IsHeld C v.toSeen J held o.carried) :
    answer.tie_parts I J u cache held known (alloc.vec.Vec.new U8) ⦃ t c k r => IsCache c v.toSeen ∧ IsPublic C k v ∧ if t then
      ∃ y, (tieSums C v).mapM (wholeSum C v o) = some y ∧ bytes r.val = y.flatMap (C.put True) ∧ r.val.length < 2 ^ 50
      else (tieSums C v).mapM (wholeSum C v o) = none ⦄ := by
  have M := umax h.words
  have cap := cap_eq
  have top := h.facts.sums.1
  have sz := size_le h.laws True
  unfold answer.tie_parts answer.tie_parts_loop
  rw [h.sees.1]
  refine spec_bind (gaps_spec h.toOn) fun g eg => ?_
  have lg : g.val.length = (gaps v.P C.whole).length := by rw [← eg, List.length_map]
  have few : (gaps v.P C.whole).length ≤ 31 * 16 := (List.length_filter_le ..).trans (by
    rw [List.length_product, List.length_range, List.length_range]; exact Nat.mul_le_mul h.framed.n_le h.framed.slots_bounds.2)
  simp only [h.laws.rings.1, bind_tc_ok, ringEq_eq, decide_eq_true_eq]
  refine spec_bind (Pₘ := fun n => n.val = if C.whole = .F then (summed v.P).length else 0) ?_ fun n en => ?_
  · split
    · exact spec_bind (summed_spec _) fun s e => (spec_ok _).2 (by simp [e])
    · exact (spec_ok _).2 rfl
  have : n.val < 2 ^ 32 := by split_ifs at en <;> omega
  step as ⟨m, em⟩
  have : m.val < 2 ^ 33 := by simp at em; omega
  have em : m.val = (tieSums C v).length := by rw [em, en, tieSums]; split <;> simp [lg]
  refine span_loop stepsSize _ (fun k (s : sums.Cache × asks.Public T × alloc.vec.Vec U8) => IsCache s.1 v.toSeen ∧ IsPublic C s.2.1 v ∧
    ∃ y, ((tieSums C v).take k).mapM (wholeSum C v o) = some y ∧ bytes s.2.2.val = y.flatMap (C.put True) ∧ s.2.2.val.length ≤ k * 1312)
    _ _ _ _ ⟨hc, hk, [], rfl, rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨c, p, r⟩ - hk e ⟨g1, g2, y, g3, g4, g5⟩
    have hk' : k.val < (tieSums C v).length := em ▸ hk
    simp only [answer.tie_parts_loop.body, e, bind_tc_ok, h.sees.eta]
    refine spec_bind (tie_sum_spec g.deref k (by rw [deref_val]; exact eg) hk') fun x ex => spec_bind (whole_sum_spec A h g1 g2 ho hh x ex) ?_
    rw [getElem!_pos (tieSums C v) _ hk']
    rintro ⟨s, c', p'⟩ ⟨k1, k2, k3⟩
    generalize ez : wholeSum C v o _ = z at k1
    rcases k1 with @⟨s, z, k1⟩ | _
    · dsimp only at g5
      refine spec_bind (h.laws.put s r k1.1 (by omega)) fun r' ⟨e1, e2⟩ => (spec_ok _).2 (.inl ⟨_, rfl, k2, k3, _, mapM_next hk' g3 ez, ?_, ?_⟩)
      · rw [e1, g4, k1.2]; simp
      · rw [← bytes_length, e1, List.length_append, e2, bytes_length]; omega
    · exact (spec_ok _).2 (.inr ⟨_, rfl, k2, k3, Take.mapM_none _ _ (List.getElem_mem hk') ez⟩)
  · rintro it it' ⟨c, p, r⟩ e ⟨g1, g2, y, g3, g4, g5⟩
    simp only [answer.tie_parts_loop.body, e, bind_tc_ok]
    rw [show max (0#usize).val m.val = m.val by simp] at g3 g5
    exact (spec_ok _).2 ⟨_, rfl, g1, g2, y, by rwa [em, List.take_length] at g3, g4, by dsimp only at g5 ⊢; omega⟩
/-- The sum of the pads with holder l, if both send a sum place. -/
def withOne (C : Dead R T) (v : View R) (o : Own R) (l : ℕ) : Option R := let n := (shared v.P (2 ^ o.me + 2 ^ l)).length
  if n = 0 then none else some (weighedPads C v o l (0, n))
theorem with_one_spec [X : Ext] {aes} (A : Aes X aes) (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (hF : C.whole = .F) (l : Usize)
    (ne : l.val ≠ o.me) (hl : l.val < 32) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 60) : answer.Own.with_one I a u cache l out ⦃ t c r =>
      t = true ∧ IsCache c v.toSeen ∧ bytes r.val = bytes out.val ++ (withOne C v o l.val).toList.flatMap (C.put True) ∧
        r.val.length ≤ out.val.length + 1312 ⦄ := by
  obtain ⟨m1, -, m3⟩ := h.number
  have sz := size_le h.laws True
  unfold answer.Own.with_one withOne
  refine pair_of _ _ (by omega) hl (by omega) fun B eB => ?_
  rw [m1] at eB
  rw [h.sees.1]
  refine spec_bind (shared_spec h.words h.facts B) ?_
  rintro ⟨pl, bf⟩ ⟨sh, -, -⟩
  rw [eB] at sh
  simp only [uncurry_apply_pair]
  step as ⟨e, ee⟩
  replace ee : e = true ↔ pl.val = [] := by rw [ee, List.isEmpty_iff]
  split
  · next c =>
    have : sharedPlaces v.P (2 ^ o.me + 2 ^ l.val) = [] := by rw [← sh.1, ee.1 c]; rfl
    exact (spec_ok _).2 ⟨rfl, hc, by simp [shared_length, this], by omega⟩
  rename_i c
  have n0 : (shared v.P (2 ^ o.me + 2 ^ l.val)).length ≠ 0 := fun k => by
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil (sharedPlaces v.P (2 ^ o.me + 2 ^ l.val)) fun k => c (ee.2 (by simpa [k, nats] using sh.1))
    rw [shared_length, List.sum_eq_zero_iff] at k
    exact (h.framed.steps _ (h.facts.sums.2 _ (bang_mem (shared_place hi))).2.1).2.1.ne' (k _ (List.mem_map_of_mem hi))
  refine spec_bind (sh.cell pl.len (by simp)) fun n en => ?_
  rw [len_nats sh.1, before_all _ _ le_rfl, ← shared_length] at en
  simp only [lift, bind_tc_ok]
  refine spec_bind (weighed_pads_spec A h hc hF l ne hl _ (n := 1) rfl (by omega) (by simp [nats]) (by simp [nats]; omega) (by simp [nats, en])) ?_
  rintro ⟨_, c'⟩ ⟨k1, w, rfl, k2⟩
  have k2 : C.Are w.val [weighedPads C v o l.val (0, n.val)] := k2
  have lw : w.val.length = 1 := Are.length k2
  simp only [uncurry_apply_pair]
  refine spec_bind (vec_is k2 0#usize (by simp [lw])) fun t et => spec_bind (h.laws.put t out et.1 ho) fun r ⟨e1, e2⟩ => (spec_ok _).2 ⟨rfl, k1, ?_, ?_⟩
  · rw [e1, et.2, if_neg n0, ← en]; simp
  · rw [← bytes_length, e1, List.length_append, e2, bytes_length]; omega
theorem onTies_eq : onTies C v o = ((tieSums C v).mapM (wholeSum C v o)).map fun sums =>
    (sums ++ if C.whole = .F then ((listed (preparers v.P)).erase o.me).filterMap (withOne C v o) else []).flatMap (C.put True) := rfl
theorem ties_spec [X : Ext] {aes} (A : Aes X aes) (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (hk : IsPublic C known v)
    (ho : IsOuter J.OuterInst held v.toSeen) (hh : IsHeld C v.toSeen J held o.carried) :
    answer.Own.ties I J a u cache held known ⦃ r c k => r.map (bytes ·.val) = onTies C v o ∧ IsCache c v.toSeen ∧ IsPublic C k v ⦄ := by
  obtain ⟨m1, -, m3⟩ := h.number
  unfold answer.Own.ties
  rw [onTies_eq]
  refine others_of _ _ (by omega) fun L eL => ?_
  rw [m1, h.sees.1] at eL
  replace eL : nats L.val = (listed (preparers v.P)).erase o.me := eL
  refine spec_bind (tie_parts_spec A h hc hk ho hh) ?_
  rintro ⟨_ | _, c, k, out⟩ ⟨g1, g2, g3⟩
  · exact (spec_ok _).2 ⟨by rw [show List.mapM _ _ = none from g3]; rfl, g1, g2⟩
  obtain ⟨y, y1, y2, y3⟩ := g3
  rw [show List.mapM _ _ = some y from y1]
  simp only [uncurry_apply_pair, if_true, h.laws.rings.1, bind_tc_ok, ringEq_eq, decide_eq_true_eq, Option.map_some]
  split
  swap
  · exact (spec_ok _).2 ⟨by rw [List.append_nil, ← y2]; rfl, g1, g2⟩
  rename_i hF
  have few : ((listed (preparers v.P)).erase o.me).length ≤ 32 := List.erase_sublist.length_le.trans (listed_le _)
  unfold answer.Own.with_all answer.Own.with_all_loop
  refine spec_bind (Batch.Proof.list_loop ((listed (preparers v.P)).erase o.me) _ (fun p (s : sums.Cache × alloc.vec.Vec U8) => IsCache s.1 v.toSeen ∧
    bytes s.2.val = (y ++ p.filterMap (withOne C v o)).flatMap (C.put True) ∧ s.2.val.length ≤ out.val.length + p.length * 1312)
    (fun r => r.1 = true ∧ IsCache r.2.1 v.toSeen ∧
      bytes r.2.2.val = (y ++ ((listed (preparers v.P)).erase o.me).filterMap (withOne C v o)).flatMap (C.put True)) _ _
    (by simpa using len_nats eL) ⟨g1, by simpa using y2, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨c, r⟩ hi e ⟨k1, k2, k3⟩ -
    obtain ⟨ne, m⟩ := (listed_nodup _).mem_erase_iff.1 (List.getElem_mem hi)
    rw [List.length_take] at k3
    simp only [answer.Own.with_all_loop.body, e, bind_tc_ok]
    have li : i.val < L.deref.val.length := by rw [deref_val, ← nats_length, eL]; exact hi
    step as ⟨j, ej⟩
    have ej : j.val = ((listed (preparers v.P)).erase o.me)[i.val] := by simp [ej, ← eL, nats]
    refine spec_bind (with_one_spec A h k1 hF j (ej ▸ ne) (ej ▸ (mem_listed.1 m).1) r (by dsimp only at k3; omega)) ?_
    rintro ⟨_, c', r'⟩ ⟨rfl, q1, q2, q3⟩
    refine (spec_ok _).2 ⟨_, rfl, q1, ?_, by dsimp only at k3 ⊢; simp only [List.length_append, List.length_take, List.length_singleton]; omega⟩
    rw [q2, k2, List.filterMap_append, ← List.append_assoc, List.flatMap_append (ys := List.filterMap _ [_]), ← ej]
    cases e : withOne C v o j.val <;> simp [e]
  · rintro it it' ⟨c, r⟩ e ⟨k1, k2, -⟩
    simp only [answer.Own.with_all_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, k1, k2⟩
  · rintro ⟨_, c', r⟩ ⟨rfl, k1, k2⟩
    exact (spec_ok _).2 ⟨congrArg some k2, k1, g2⟩

end Refine.SeedEngineFirm.Dispute
