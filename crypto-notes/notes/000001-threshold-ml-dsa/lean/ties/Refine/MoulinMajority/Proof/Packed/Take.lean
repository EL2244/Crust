import Refine.MoulinMajority.Proof.Open.Spec
import Refine.MoulinMajority.Proof.Packed.Field
import Refine.MoulinMajority.Proof.Packed.Flow
import Rust.MoulinMajority.Funs.PackedMod
open Common MoulinMajority MoulinMajority.Check MoulinMajority.Packed
/-! # What a reply gives a party, and what a round opens under covers -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Moulin.Eng (PsAre)
section
variable {G : Setup} {role : Role} {skew : ℕ} {early : Bool} {ch : channel.Channel} {H : Here G} {l : packed.layout.Layout}
  {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (modulus b)}

theorem holds_at {v : List F} {n : ℕ} {z : Vals} (h : HoldsIn L b v n z) {i : ℕ} (hi : i < v.length) : L.good v[i] ∧ L.val v[i] = half b (z i) := by
  obtain ⟨g, e⟩ := holdsIn_iff.1 h
  refine ⟨g _ (List.getElem_mem hi), ?_⟩
  simpa [hi, h.length ▸ hi] using congrArg (·[i]?) e
theorem holds_set {v : List F} {n : ℕ} {z z' : Vals} (h : HoldsIn L b v n z) {i : ℕ} {y : F} (hy : L.good y ∧ L.val y = half b (z' i))
    (e : ∀ k, k ≠ i → half b (z k) = half b (z' k)) : HoldsIn L b (v.set i y) n z' := by
  refine holdsIn_iff.2 ⟨fun a ha => (List.mem_or_eq_of_mem_set ha).elim ((holdsIn_iff.1 h).1 a) (· ▸ hy.1), List.ext_getElem (by simp [h.length]) fun k h1 _ => ?_⟩
  simp only [List.getElem_map, List.getElem_set, List.getElem_range]
  split
  · subst_vars; exact hy.2
  · rw [(holds_at h (by simpa using h1)).2, e k (Ne.symm ‹_›)]
/-- The values of vector v in the piece y that a reply hands party j. -/
theorem placed_half (t : MoulinMajority.Task G) (j : Party G) (n : ℕ) (y : Bytes) {v : ℕ} (hv : v < 3) {b : Bool} (hb : b = decide (v = 2)) (g : ℕ) :
    let F := ((Field.packed n : MoulinMajority.Field G).pieceAt t j).1; let p := gotAt t j n (vecOf t n v)
    half b (placed t j n y (v ≠ 0) g) = if g ∈ p then half b (MoulinMajority.unpack [(b, p.length)]
      ((y.drop (Form.size (F.take v))).take (Form.size [(b, p.length)])) (p.idxOf g)) else 0 := by
  have e0 (m z k) : (MoulinMajority.unpack [(false, m)] z k).2 = 0 := by simp [MoulinMajority.unpack, cat, span]
  have e1 (m z k) : (MoulinMajority.unpack [(true, m)] z k).1 = 0 := by simp [MoulinMajority.unpack, cat, span]
  have h0 (z : Twin) : half false z = z.1 := rfl
  have h1 (z : Twin) : half true z = z.2 := rfl
  interval_cases v <;> simp at hb <;> subst hb <;> simp [placed, vectors, pieces, vecOf, Field.pieceAt, h0, h1, apply_ite Prod.fst, apply_ite Prod.snd, e0, e1, Form.size, List.drop_drop] <;>
    congr
/-- take adds what reply n hands the party in vector v. -/
theorem take_spec (S : Side L b) (hc : ChannelIs role early skew ch H) (hr : role ≠ .follower) (h : LayoutIs l H.l.task) {k k' : Link G} {d x common}
    (hd : LandedIs role k d x common) (ht : k.task = H.l.task) (hs : k.party = H.l.party) (ht' : k'.task = k.task) (hs' : k'.party = k.party)
    (n v : Usize) (h2 : 2 ≤ n.val) (h11 : n.val ≤ 11)
    (hv : v.val < 3) (hb : b = decide (v.val = 2)) (hf : k.fields[if n.val = 7 then 1 else 0]? = some (.packed n.val)) (into : Slice F) {z : Vals}
    (hz : H.l.party ∈ holders H.l.task (v.val ≠ 0) → HoldsIn L b into.val (vecOf H.l.task n.val v.val).2.2 z) :
    packed.take I ch l d n v into ⦃ r => if H.l.party ∈ holders H.l.task (v.val ≠ 0) then
      HoldsIn L b r.val (vecOf H.l.task n.val v.val).2.2 (z + k'.received x (v.val ≠ 0) H.l.party) else r = into ⦄ := by
  subst hb
  have hg := hc.group; have s := hg.sound; have m := s.max; have mem := hc.member; have me := hc.me_eq hr
  have mf := List.mem_of_getElem? hf
  obtain ⟨pv, hx, -⟩ := hd.cut
  have hh := handed_packed hd.ok hx ht' hs' (by rw [ht]; exact h.ok.packed) mf (v.val ≠ 0) H.l.party
  have fit := (piece_fits hd.ok hx mf (j := k.party) (by simp [Field.sources])).length
  have small := (hd.ok.small _ mf k.party).2.2.2
  rw [ht, hs] at hh fit small
  set y := x.pieceOf (.packed n.val) H.l.party
  set gl := gotAt H.l.task H.l.party n.val (vecOf H.l.task n.val v.val) with hgl
  set Fm := ((Field.packed n.val : MoulinMajority.Field G).pieceAt H.l.task H.l.party).1 with hF
  have fv : Fm[v.val]? = some (decide (v.val = 2), gl.length) := by
    rw [← (vecOf_fst (t := H.l.task) n.val hv).2]
    simp [hF, hgl, Field.pieceAt, vecOf, List.getElem?_eq_getElem (show v.val < (vectors H.l.task n.val).length from hv)]
  have lF : Fm.length = 3 := rfl
  have sz : Form.size (Fm.take v.val) + Form.size [(decide (v.val = 2), gl.length)] ≤ Form.size Fm := by
    obtain ⟨q, e⟩ := List.getElem?_eq_some_iff.1 fv
    conv_rhs => rw [← List.take_append_drop v.val Fm, List.drop_eq_getElem_cons q, e]
    simp [Form.size]
  replace fit : y.length = Form.size Fm := fit
  replace small : Form.size Fm ≤ 2 ^ 32 := small
  unfold packed.take
  refine spec_bind (Pₘ := fun f : Usize => f.val = if n.val = 7 then 1 else 0) ?_ fun f ef => ?_
  · split
    · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  rw [← ef] at hf
  obtain ⟨q1, q2⟩ := forall₂_at hd.fields hf
  step as ⟨c, ec⟩
  rw [← ec] at q2
  have testVal := q2.given
  rw [ht] at testVal
  obtain ⟨q3, q4⟩ := forall₂_at testVal (me ▸ party_at mem)
  step as ⟨form, eform⟩
  rw [← eform] at q4
  replace q4 : List.Forall₂ FormIs form.val Fm := shapes_form.1 q4
  have lf := q4.length_eq
  refine spec_bind (h.got_spec hg n v ch.me h2 h11 hv mem me) fun places ep => spec_bind (Pts.vec_to form v (by omega)) fun s0 e0 => ?_
  have le0 : Form.size (Fm.take v.val) = sizeOf' [(Fm.take v.val, 0)] := by simp [sizeOf']
  refine spec_bind ((shaped_form (vs := s0.val) (f := Fm.take v.val) (e0 ▸ List.forall₂_take _ q4)).len_spec (by omega)) fun start es => ?_
  refine spec_bind (hd.private_at hr hf) fun s1 e1 => ?_
  replace e1 : bytes s1.val = y := by rw [e1, hs]; simp [Field.sources, y]
  have l1 : s1.val.length = y.length := by rw [← e1, bytes_length]
  obtain ⟨q5, q6⟩ := forall₂_at q4 fv
  step as ⟨v1, ev1⟩
  refine spec_bind (Bits.form_len_spec (ev1 ▸ q6) (by omega)) fun i ei => ?_
  step as ⟨i1, ei1⟩
  step as ⟨s2, es2⟩
  have l2 : s2.val.length = Form.size [(decide (v.val = 2), gl.length)] := by rw [es2]; simp [List.slice]; omega
  refine spec_bind (S.read_spec s2 l2 (by omega)) fun vals hv' => ?_
  rw [es2, bytes_slice, e1, ei1, Nat.add_sub_cancel_left, ei, es, ← le0] at hv'
  simp only [secret_new, bind_tc_ok]
  have lp : places.val.length = gl.length := by rw [hgl, ← ep]; simp
  have nd : gl.Nodup := List.nodup_range.filter _
  set U := MoulinMajority.unpack [(decide (v.val = 2), gl.length)] ((y.drop (Form.size (Fm.take v.val))).take (Form.size [(decide (v.val = 2), gl.length)]))
  unfold packed.take_loop
  refine Circ.span_loop _ (fun a (r : Slice F) => if H.l.party ∈ holders H.l.task (v.val ≠ 0) then
    HoldsIn L (v.val = 2) r.val (vecOf H.l.task n.val v.val).2.2 (z + fun g => if g ∈ gl.take a then U (gl.idxOf g) else 0) else r = into) _ _ _ _ (by simp) ?_
    (fun a it it' r _ ha e I => ?_) fun it it' r e I => ?_
  · split_ifs with c
    · exact (hz c).congr fun g _ => by simp
    · rfl
  · have ha : a.val < gl.length := by simpa [lp] using ha
    have c : H.l.party ∈ holders H.l.task (v.val ≠ 0) := by
      by_contra c; rw [hgl, gotAt_eq, (vecOf_fst n.val hv).1, if_neg c] at ha; cases ha
    simp only [if_pos c] at I ⊢
    have pa : (places.val[a.val]'(by omega)).val = gl[a.val] := by
      have := congrArg (·[a.val]?) ep
      rwa [nats_at (by omega), ← hgl, List.getElem?_eq_getElem ha, Option.some.injEq] at this
    have lt : gl[a.val] < (vecOf H.l.task n.val v.val).2.2 := List.mem_range.1 (List.mem_of_mem_filter (List.getElem_mem ha))
    have lr := I.length; have lv := hv'.length
    have out : gl[a.val] ∉ gl.take a.val := fun u => by
      obtain ⟨k, hk, ek⟩ := List.getElem_of_mem u
      rw [List.getElem_take] at ek
      have := nd.getElem_inj_iff.1 ek; simp at hk; omega
    unfold packed.take_loop.body
    simp only [e, bind_tc_ok, secret_deref]
    step as ⟨p, ep'⟩
    have pv : p.val = gl[a.val] := by rw [ep', pa]
    step as ⟨t0, et0⟩; step as ⟨t1, et1⟩
    have g0 := holds_at I (i := p.val) (by omega); have g1 := holds_at hv' (i := a.val) (by omega)
    refine spec_bind (L.add t0 t1 (et0 ▸ g0.1) (et1 ▸ g1.1)) fun t2 ⟨g2, g3⟩ => ?_
    step as ⟨p', ep''⟩
    step as ⟨r', er'⟩
    refine ⟨_, rfl, ?_⟩
    rw [er', Slice.set_val_eq, ep'', ← ep', List.take_succ_eq_append_getElem ha]
    refine holds_set I ⟨g2, ?_⟩ fun g hg' => ?_
    · rw [g3, et0, et1, g0.2, g1.2, pv]
      simp only [Pi.add_apply, map_add, List.mem_append, List.mem_singleton, out, or_true, if_true, if_false, map_zero, add_zero, nd.idxOf_getElem]
    · rw [pv] at hg'; simp only [Pi.add_apply, List.mem_append, List.mem_singleton, hg', or_false]
  · unfold packed.take_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    split_ifs at I ⊢
    · refine I.congr fun g _ => ?_
      rw [List.take_of_length_le (by simp [lp]), Pi.add_apply, Pi.add_apply, map_add, map_add, hh, placed_half _ _ _ _ hv rfl, apply_ite (half _), map_zero]
    · exact I
end
variable {G : Setup} {X : Tables} {role : Role} {n : ℕ} {H H' : Here G} {e : prepare.Early} {d : wire.Landed} {x : Cut G} {common : Bytes}
  {γ : ℕ → Broadcast G} {o : PartyState G} {p : packed.Packed}
  {t : MoulinMajority.Task G} {i : Party G}

theorem holds_eq (p : packed.Packed) : p.holds = ok (decide (p.kept.val ≠ [])) := by
  unfold packed.Packed.holds
  cases h : p.kept.val <;> simp [alloc.vec.Vec.is_empty, h]
theorem kept_pos (t : MoulinMajority.Task G) : 0 < (count t true).1 := by simp [count]
/-- Each opened value has a cover among those that were dealt. -/
theorem cover_lt (ok : Ok t) (r : Broadcast G) {m j : ℕ} (h3 : 3 ≤ m) (h11 : m ≤ 11) (hj : j < openedIn t m) :
    coverOf t r m j < Packed.width t * coverDealings t := by
  have F := ok.facts; have R := F.rests; have w := F.width_le
  have e : Packed.width t * coverDealings t = Packed.width t * mixing t + Packed.width t * tied t + Packed.width t * ceilDiv (Packed.start t 12) (Packed.width t) := by
    rw [coverDealings]; ring
  have p := le_per_mul (Packed.start t 12) (Packed.width t) (by omega)
  have s1 := start_succ t h3; have s2 := start_mono t (show m + 1 ≤ 12 by omega)
  have a : Packed.ahead t m = if m = 5 ∨ m = 6 then polysPerVector t else 0 := rfl
  unfold openedIn at hj
  unfold coverOf
  rw [Nat.mul_add]
  split_ifs with c1 c2
  · have : mixAt t j < Packed.width t * mixing t := F.mixAt_lt c1.2
    omega
  · by_cases c : m = 6
    · subst c; have := F.tiedOf6 r j; omega
    · have z : zeroed t 11 = 2 * attemptGroups t := rfl
      obtain rfl : m = 11 := by split at a <;> omega
      rw [tiedOf11]; simp at hj a; omega
  · have z : zeroed t 11 = 2 * attemptGroups t := rfl
    split at hj
    · subst_vars; omega
    · omega
/-- The values that wait after round m are those of the claims that the round opens. -/
theorem waiting_fps {w : List U64} {v : Dealt} {r : Broadcast G} {m : ℕ} (h4 : 4 ≤ m) (h11 : m ≤ 11)
    (h : PsAre w ((waitAt t r m).map fun c => onPoints (· v) (c.pairs, c.v) - c.mask v)) :
    Fps w (showsAt t r m).length fun j => (showsAt t r m)[j]?.elim 0 fun y => onPoints (· v) (y.pairs, y.l) := by
  have e : (waitAt t r m).map (fun c => onPoints (· v) (c.pairs, c.v) - c.mask v) = (showsAt t r m).map fun y => onPoints (· v) (y.pairs, y.l) := by
    unfold waitAt showsAt
    rw [if_neg (show m ≠ 3 by omega)]
    split
    · simp only [less, leads, masked, List.map_append, List.map_map]
      congr 1
      · unfold leading; simp only [List.map_map]; refine List.map_congr_left fun p _ => ?_; dsimp only [Function.comp]; split <;> simp
      · refine List.map_congr_left fun y _ => ?_; simp [onPoints, add_sub_assoc]
    · simp [Function.comp_def]
  rw [e] at h
  have l := h.length
  rw [List.length_map] at l
  exact Fps.of l fun j hj => by simpa [List.getElem?_eq_getElem (l ▸ hj), Fp1, FpOk, fpOf] using h.get j hj
/-- The field of round m, with the claims z less their covers. -/
theorem show_spec (h : LayoutIs p.l t) (hg : GroupIs e.ch.group t) (m : Usize) (h3 : 3 ≤ m.val) (h11 : m.val ≤ 11) {r : Broadcast G}
    (h6 : m.val = 6 → LayoutIs.Lives t r e.audit.live.val) (points : alloc.vec.Vec U64) {z : List SlotRelation}
    (hp : if role = .follower then points.val = [] else z.length = openedIn t m.val ∧
      Fps points.val z.length (fun j => z[j]?.elim 0 fun y => onPoints (eval t i o) (y.pairs, y.l)) ∧
      Fps p.covers.val (Packed.width t * coverDealings t) (covers t i o)) {L : Link G} (hL : L.task = t) :
    p.show e m points ⦃ y => ∃ c, ∃ u : alloc.vec.Vec U8, y.1.val = [c] ∧ y.2.val = [u] ∧ FieldIs L c (.packed m.val) ∧
      (role ≠ .follower → bytes u.val = MoulinMajority.pack [(false, openedIn t m.val)] (covered t i r m.val z o)) ⦄ := by
  have F := h.facts; have m' := h.max; have cl := F.claims
  have sh : openedIn t m.val ≤ 2 ^ 22 := by
    by_cases c : m.val = 3
    · rw [c]; show 0 + roots t + 0 ≤ _; omega
    · have := Finset.single_le_sum (f := openedIn t) (s := Icc 4 11) (fun _ _ => Nat.zero_le _) (mem_Icc.2 ⟨show 4 ≤ m.val by omega, h11⟩); omega
  unfold packed.Packed.show packed.Packed.show_loop
  refine spec_bind (h.start_spec m h3 (by omega)) fun start hs => ?_
  simp only [secret_deref, bind_tc_ok]
  let f (j : ℕ) : Moulin.Fp := z[j]?.elim 0 fun y => onPoints (eval t i o) (y.pairs, y.l)
  refine spec_bind (Circ.span_loop _ (fun a (q : alloc.vec.Vec U64) => if role = .follower then q.val = [] else
      Fps q.val z.length fun j => if j < a then f j - covers t i o (coverOf t r m.val j) else f j)
    (fun y : prepare.Early × alloc.vec.Vec U64 => y.1 = e ∧ if role = .follower then y.2.val = [] else
      HoldsP y.2.val (openedIn t m.val) (covered t i r m.val z o)) _ _ _ (by simp) ?_
    (fun a it it' q _ ha ex I => ?_) fun it it' q ex I => ?_) fun ⟨e', q⟩ ⟨e1, e2⟩ => ?_
  · split_ifs at hp ⊢
    exacts [hp, hp.2.1]
  · have c : role ≠ .follower := fun c => by rw [if_pos c] at hp; simp [hp] at ha
    simp only [if_neg c] at hp I ⊢
    have ha : a.val < z.length := by simpa [hp.2.1.1] using ha
    have lq := I.1
    unfold packed.Packed.show_loop.body
    simp only [ex, bind_tc_ok, secret_deref, secret_deref_mut]
    refine spec_bind (fps_vec I a ha) fun y hy => spec_bind (h.cover_of_spec (r := r) _ m start a h3 h11 (by rwa [deref_val]) hs (by omega)) fun cv hc => ?_
    refine spec_bind (fps_vec hp.2.2 cv (hc ▸ cover_lt h.ok r h3 h11 (by omega))) fun u hu => spec_bind (Circ.sub_spec _ _ _ _ hy hu) fun w hw => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    refine I.put (by simpa [hc] using hw) fun j _ hj => ?_
    by_cases l : j < a.val
    · rw [if_pos l, if_pos (by omega)]
    · rw [if_neg l, if_neg (by omega)]
  · unfold packed.Packed.show_loop.body
    simp only [ex, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    split_ifs at hp I ⊢
    · exact I
    · rw [← hp.1]
      refine Fps.holds (I.congr fun j hj => ?_)
      rw [if_pos (by simpa [hp.2.1.1] using hj)]
      simp [f, covered, ofP, List.getElem?_eq_getElem hj]
  · obtain rfl : e' = e := e1
    refine spec_bind (h.field_spec hg m (by omega) h11 hL) fun c hc => ?_
    refine spec_bind (entry_role (role := role) side_p (n := openedIn t m.val) (z := covered t i r m.val z o) ?_ (by omega)) fun y hy =>
      spec_mono (single_spec c y) fun w ⟨w1, w2⟩ => ⟨c, y, w1, w2, hc, hy⟩
    rw [deref_val]; split_ifs at e2 ⊢
    exacts [e2, holdsIn_p.2 e2]
theorem entry_shown (H : Here G) (b : MoulinMajority.Message G) {m : ℕ} (hm : m ≠ 2) : H.entryAt X b (.packed m) = MoulinMajority.pack [(false, openedIn H.l.task m)] b.covered := by
  simp [Here.entryAt, packing, hm]

namespace Round
variable (R : Round X role n H H' e d x common γ o)
include R
theorem count' : H'.l.n = n + 1 := by rw [R.took.n, R.count]
theorem round : e.ch.round.val = n + 2 := by have := R.early.ch.round; have := R.early.early.1; have := R.count'; omega
theorem reply : γ (n + 1) = (H.landingAt X x common).r := by
  rw [R.later.replies _ (by omega) R.count'.ge, ← R.count]; exact (reply_took R.took R.early.early.2.2.2).2
theorem attempts : H.l.attempts = 0 := by have := R.early.early.2.1; rwa [R.took.link] at this
/-- The fields of the round whose reply has come, and those of the next round. -/
theorem fields : H.l.fields = H'.l.task.rounds.getD n [] := by rw [R.took.t]; exact fields_at R.attempts R.count
theorem fields' : H'.l.fields = H'.l.task.rounds.getD (n + 1) [] := fields_at R.early.early.2.1 R.count'
theorem old (ok : Ok H'.l.task) : H'.l.party ∈ H'.l.task.parties := by
  have := R.early.ch.member
  rwa [partyList, Task.receiverList, ok.facts.new, sort_empty, List.append_nil, mem_olds] at this
theorem lives (ok : Ok H'.l.task) (h : 2 ≤ n) : LayoutIs.Lives H'.l.task (γ 3) e.audit.live.val := by
  have n := R.count'
  have A := (R.early.audit (by omega)).1
  rw [← R.later.replies 3 (by omega) (by omega)] at A
  refine ⟨A.live, ?_⟩
  have e : (List.range H'.l.task.candidates).filter (· ∉ (γ 3).audited) = (range H'.l.task.candidates \ (γ 3).audited).sort (· ≤ ·) :=
    List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_le_range.filter _) (pairwise_sort _ _)
      ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (sort_nodup _ _)).2 (by simp))
  have := congrArg List.length A.live
  rw [e, length_sort, card_sdiff_of_subset A.card.2, A.card.1] at this
  simp [Task.candidates] at this; omega
/-- The party's points of dealt values, once the coordinator's sums have come. -/
theorem dealt (ok : Ok H'.l.task) (hn : n = 1) {b : Bool} (hb : H'.l.party ∈ holders H'.l.task b) :
    (∀ y < (Packed.count H'.l.task b).1, (Packed.points H'.l.task H'.l.party o b y).1 =
      ((ownPart H'.l.task H'.l.party o b + (H.linkAt X x common).received x b H'.l.party) y).1) ∧
    ∀ y < (Packed.count H'.l.task b).2, (Packed.points H'.l.task H'.l.party o b y).2 =
      ((ownPart H'.l.task H'.l.party o b + (H.linkAt X x common).received x b H'.l.party) y).2 := by
  have T := R.took; have c := ok.facts.counts; have k : H.l.task.slots ≠ 0 := T.t ▸ ok.packed
  have le : (Packed.count H'.l.task b).2 ≤ (Packed.count H'.l.task b).1 := by cases b; exacts [Nat.zero_le _, c.2.2.1]
  have g2 : gives H'.l.task b 2 = (Packed.count H'.l.task b).1 := if_pos rfl
  have p2 : place H'.l.task b 2 = 0 := by cases b <;> simp [place, Finset.sum_range_succ, gives_false, gives_true]
  have p3 := place_succ H'.l.task b 2; have p4 := place_mono H'.l.task b (show 2 + 1 ≤ 11 by omega)
  have key (y) (hy : y < (Packed.count H'.l.task b).1) : o.received b H'.l.party y = (H.linkAt X x common).received x b H'.l.party y := by
    have := R.later.fills T k b (y := y) (by rw [R.count, hn, ← T.t, g2]; exact hy)
    rwa [R.count, hn, ← T.t, ← T.party, p2, Nat.zero_add] at this
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · simp only [Packed.points, if_pos hb, cut, Pi.add_apply, if_pos hy, if_pos (show y < place H'.l.task b 11 by omega), key y hy, Prod.fst_add]
    exact add_comm _ _
  · simp only [Packed.points, if_pos hb, cut, Pi.add_apply, if_pos hy, key y (by omega), Prod.snd_add]
    exact add_comm _ _
/-- The party's points of the values that reply n + 1 gives. -/
theorem given (ok : Ok H'.l.task) (h2 : 2 ≤ n) (h9 : n ≤ 9) {b : Bool} (hb : H'.l.party ∈ holders H'.l.task b) {y : ℕ}
    (hy : y < gives H'.l.task b (n + 1)) : Packed.vals H'.l.task H'.l.party o b (place H'.l.task b (n + 1) + y) =
      ((H.linkAt X x common).received x b H'.l.party y).1 := by
  have T := R.took; have k : H.l.task.slots ≠ 0 := T.t ▸ ok.packed
  have g2 : gives H'.l.task b 2 = (Packed.count H'.l.task b).1 := if_pos rfl
  have p3 := place_succ H'.l.task b 2; have p4 := place_mono H'.l.task b (show 2 + 1 ≤ n + 1 by omega)
  have p5 := place_succ H'.l.task b (n + 1); have p6 := place_mono H'.l.task b (show n + 1 + 1 ≤ 11 by omega)
  have := R.later.fills T k b (y := y) (by rw [R.count, ← T.t]; exact hy)
  rw [R.count, ← T.t, ← T.party] at this
  show (Packed.points _ _ o b _).1 = _
  simp only [Packed.points, if_pos hb, cut, Pi.add_apply, if_pos (show place H'.l.task b (n + 1) + y < place H'.l.task b 11 by omega),
    if_neg (show ¬ place H'.l.task b (n + 1) + y < (Packed.count H'.l.task b).1 by omega), this, Prod.fst_add, add_zero]
theorem packed_at (ok : Ok H'.l.task) (h1 : 1 ≤ n) (h10 : n ≤ 10) : H.l.fields[if n + 1 = 7 then 1 else 0]? = some (.packed (n + 1)) := by
  rw [R.fields, rounds_eq ok.packed]
  interval_cases n <;> rfl
/-- gift gives the plain points of reply n + 1, and adds them to those for the test of degrees. -/
theorem gift_spec (hr : role ≠ .follower) (h2 : 2 ≤ n) (h9 : n ≤ 9) (h : LayoutIs p.l H'.l.task) (m : Usize) (hm : m.val = n + 1)
    (hg : Fps p.given.val (place H'.l.task false (n + 1) - (Packed.count H'.l.task false).1)
      fun y => Packed.vals H'.l.task H'.l.party o false ((Packed.count H'.l.task false).1 + y)) :
    p.gift e.ch d m ⦃ z => Fps z.1.val (gives H'.l.task false (n + 1)) (fun y => eval H'.l.task H'.l.party o (Packed.given H'.l.task false (n + 1) y)) ∧
      ∃ g : alloc.vec.Vec U64, z.2 = { p with given := g } ∧ Fps g.val (place H'.l.task false (n + 2) - (Packed.count H'.l.task false).1)
        fun y => Packed.vals H'.l.task H'.l.party o false ((Packed.count H'.l.task false).1 + y) ⦄ := by
  have ok := h.ok; have m' := h.max; have c := ok.facts.counts; have old := mem_plain.2 (R.old ok)
  have g2 : gives H'.l.task false 2 = (Packed.count H'.l.task false).1 := if_pos rfl
  have p2 : place H'.l.task false 2 = 0 := by simp [place, Finset.sum_range_succ, gives_false]
  have p3 := place_succ H'.l.task false 2; have p4 := place_mono H'.l.task false (show 2 + 1 ≤ n + 1 by omega)
  have p5 : place H'.l.task false (n + 2) = _ := place_succ H'.l.task false (n + 1)
  have p6 := place_mono H'.l.task false (show n + 2 ≤ 11 by omega); have p7 := c.2.2.2.2.2.2 false
  unfold packed.Packed.gift
  refine spec_bind (h.gives_spec m 0#usize (by omega) (by omega) (by simp)) fun g eg => spec_bind (Pts.zeros_p g) fun v hv => ?_
  simp only [secret_new, secret_deref, secret_deref_mut, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (take_spec side_p R.early.ch hr h R.landed R.took.t.symm R.took.party.symm (k' := H.linkAt X x common) rfl rfl m 0#usize
    (by omega) (by omega) (by simp) rfl (by rw [hm]; exact R.packed_at ok (by omega) (by omega)) _ (z := 0)
    fun _ => holdsIn_p.2 (Fps.holds (eg ▸ hv))) fun s hs => ?_
  rw [if_pos (by exact old), hm] at hs
  have hs' : Fps s.val (gives H'.l.task false (n + 1)) fun y => Packed.vals H'.l.task H'.l.party o false (place H'.l.task false (n + 1) + y) :=
    (holdsIn_p.1 hs).fps.congr fun y hy => by rw [R.given ok h2 h9 old hy]; simp
  refine spec_bind (secret_extend _ (fun _ => rfl) p.given _ (by have := hg.1; have := hs'.1; simp; omega)) fun r er => (spec_ok _).2 ⟨hs', r, rfl, ?_⟩
  rw [er, deref_val]
  exact (hg.append (m := gives H'.l.task false (n + 1)) (hs'.congr fun y _ => by congr 1; omega)).cast
    (m := place H'.l.task false (n + 2) - (Packed.count H'.l.task false).1) (by omega)
/-- A holder's kept points of reply 6. -/
theorem take_kept (hr : role ≠ .follower) (hn : n = 5) (hk : H'.l.party ∈ H'.l.task.signers) {l : packed.layout.Layout} (h : LayoutIs l H'.l.task)
    (into : Slice U64) (hz : Fps into.val (H'.l.task.slots * polysPerVector H'.l.task) 0) :
    packed.take field.Fp.Insts.Moulin_coreFieldScalar e.ch l d 6#usize 1#usize into ⦃ r => Fps r.val (H'.l.task.slots * polysPerVector H'.l.task)
      fun y => Packed.vals H'.l.task H'.l.party o true ((Packed.count H'.l.task true).1 + y) ⦄ := by
  have ok := h.ok; subst hn
  have p6 : place H'.l.task true (5 + 1) = (Packed.count H'.l.task true).1 := by simp [place, Finset.sum_range_succ, gives_true]
  refine spec_mono (take_spec side_p R.early.ch hr h R.landed R.took.t.symm R.took.party.symm (k' := H.linkAt X x common) rfl rfl 6#usize 1#usize
    (by simp) (by simp) (by simp) rfl (R.packed_at ok (by omega) (by omega)) _ (z := 0) fun _ => holdsIn_p.2 (Fps.holds hz)) fun s hs => ?_
  rw [if_pos (by exact mem_kept.2 hk)] at hs
  exact (holdsIn_p.1 hs).fps.congr fun y hy => by rw [← p6, R.given ok (by omega) (by omega) (mem_kept.2 hk) hy]; simp
end Round
end Refine.Moulin.Packed
