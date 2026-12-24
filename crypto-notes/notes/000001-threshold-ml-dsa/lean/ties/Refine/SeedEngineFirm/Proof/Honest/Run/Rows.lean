import Refine.SeedEngineFirm.Proof.Honest.Run.Wires
import Refine.SeedEngineFirm.Proof.Honest.Gap.Passes
/-! # The rows of places and of early places -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Run
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing now_eq)
open Whole (Steady Kit own entry_own points_at own_zero wired steady_of shows_past row_lifts ring_cases)
open Builder (Aligned RowOf LateRow)
open Full (lone)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P : Plan} {T : Table} {x : ℕ → Member} {D : Desk} {w r p q : ℕ} {o : Option (ℕ → Bytes)} {s : Step}

theorem stays_shared (H : WiredBefore T P r) (h : Stays P w) (lt : (node P w).ready.val < r) : SharedIn T P (node P w).slot.val w :=
  H w h.1 lt fun c => Safe.stays_not_drawn h (Safe.drawn_of c)
section
variable (F : FirmOk P) (run : P.run = true) (R : Aligned P) (H : WiredBefore T P r)
include F run R H
/-- The table backs the places before round r, and shares their wires. -/
theorem backs (hs : s ∈ P.steps.val) (lt : s.round.val < r) : Backs T P s ∧ (s.form.isSome → ∀ o ∈ s.out, SharedIn T P s.slot.val o.val) := by
  have B := online_of F run
  obtain ⟨p, hp, rfl⟩ := exists_step hs
  have ok := F.steps p hp
  refine ⟨fun f hf => ?_, fun hf o ho => ?_⟩
  · obtain ⟨a, c⟩ := R.places _ hs f hf
    have one w hw := stays_shared H (B.forms _ hs f hf w hw) ((Safe.free_form F hp hf hw).2.1.trans lt)
    refine ⟨fun w hw => a w hw ▸ ?_, fun w hw => one w (List.mem_append_right _ hw), ?_⟩
    · rw [List.append_assoc] at hw
      refine (List.mem_append.1 hw).elim (fun q => ?_) fun q => one w (List.mem_append_left _ q)
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 q
      obtain ⟨l, G, i, e, st⟩ := (B.masks p hp u (Option.mem_toList.1 hu)).1
      have n := (F.nodes _ l).2.2.2.2
      rw [e] at n
      exact H _ l (by omega) fun b => nomatch Whole.from_eq b ⟨G, i, .inl e, st⟩
    have two := Whole.two_f F
    have pk := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold decoded
    by_cases i : (step P p).inner.isSome
    · have := (c i).2
      simp only [i, (B.rowed _ hs).2 i, if_true, Option.isSome_none, Bool.false_eq_true, if_false]
      omega
    by_cases b : IsBare P p
    · obtain ⟨-, -, -, b1, b2, -, b3, w, b4⟩ := B.bare p b
      cases b4.symm.trans hf
      simp only [i, b1, b2, lone, Build.vec_nil, Build.card] at b3 ⊢
      simp
      omega
    · have := (B.places p hp).1.2.2.2
      rw [if_neg b] at this
      rw [if_neg i, this.1]
      unfold preparers at two
      split <;> split <;> omega
  · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨m, -, op, rd⟩ := Batch.Proof.Safe.out_facts ok ho
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 m
    rw [← (R.places _ hs f hf).1 a.val (by simp [nats, ha]), ← R.masks _ hs a ha o ho]
    exact H _ (ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1 o ho).1 (rd ▸ lt) fun ⟨_, _, e, _⟩ => by simp [op] at e
end
/-- All that a past place with a form gives. -/
structure Past (T : Table) (P : Plan) (s : Step) : Prop where
  backs : Backs T P s
  shows : Shows T s
  out : ∀ o ∈ s.out, SharedIn T P s.slot.val o.val
  wire : s.kind = .Kept → ∀ a ∈ s.mask, ∀ o ∈ s.out, ∀ u ∈ s.public, ∀ j ∈ members (preparers P),
    ((T.points j a.val).add (T.publics u.val)).There → T.points j o.val = (T.points j a.val).add (T.publics u.val)
section
variable {R : Type} [CommRing R] {V : Subring R} {Ty : Vec → Prop} {L : Round.Lens P .Short R} (kit : Kit L V Ty) (F : FirmOk P)
include kit in
theorem typed {a} (h : SharedIn T P a w) (e : (node P w).ring = .Short) : Ty (T.values w) ∧ (T.values w).Has .Short (node P w).count.val := by
  rw [SharedIn, e] at h
  have := (kit.values.1 h.1).1
  exact ⟨by rw [((L.has ..).1 this).1]; exact kit.wrap _, this⟩
include kit F
/-- The wire of a kept place has the value of the form. -/
theorem kept_value (hp : p < P.steps.val.length) (er : (step P p).ring = .Short) (kind : (step P p).kind = .Kept) {f} (ef : (step P p).form = some f)
    (A : Past T P (step P p)) (p1 : (pointsAt T.values (step P p) f).Has .Short (step P p).count.val) {o} (eo : (step P p).out = some o) :
    T.values o.val = pointsAt T.values (step P p) f := by
  have ⟨_, pos, _, _, _, _, _, _, _, _, pa, _, ma, ou, _, _, _, _, st⟩ := F.steps p hp
  obtain ⟨B, sh, out, wire⟩ := A
  replace B := (B _ ef).1
  generalize step P p = s at *
  simp only [kind] at st
  obtain ⟨⟨u, o', v, eu, eo', ev, -⟩, -⟩ := st
  cases eo.symm.trans eo'
  have val {w a} (q : IsWire P w s.ring s.count.val) (h : SharedIn T P a w) :
      Shared P .Short s.count.val a (preparers P) P.terms.f.val (T.points · w) (T.values w) := by rwa [SharedIn, q.2.1, q.2.2, er] at h
  have np : s.parts.val = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa [kind] using (pa.2 a ha).1
  have mask := val (ma u eu).1 (B _ (by simp [eu, nats]))
  have kept := val (ou o eo) (out o eo)
  have pub := sh v ev
  simp only [np, List.foldl_nil, masked, ef, eu, Option.elim_some, Vec.sub] at pub
  have hu := (kit.values.1 mask.1).1
  have ho := (kit.values.1 kept.1).1
  have pts j (hj : j ∈ members (preparers P)) := L.points_have nofun pos mask hj
  have hv : (T.publics v.val).Has .Short s.count.val := pub ▸ p1.add hu.neg
  have two := Whole.two_f F
  refine L.ext ho p1 fun r _ => ?_
  have one := (L.curve hu mask r).add (.const _ _ _ _ (L.at' (T.publics v.val) r))
  have := (L.interp F.toFramed.preparers_lt (L.curve ho kept r) (by omega)).symm.trans
    ((Finset.sum_congr rfl fun j hj => by rw [wire kind u eu o eo v ev j hj ((pts j hj).add hv).there, L.at_add (pts j hj) hv]).trans
      (L.interp F.toFramed.preparers_lt one (by omega)))
  rw [this, pub, L.at_add p1 hu.neg, L.at_neg hu]
  simp
/-- The row of an early place is zero, if the place and the place of its inner dot are past. -/
theorem late_zero {K : Line} (run : P.run = true) (hp : p < P.steps.val.length) (hq : q < P.steps.val.length) {d e y} (ed : (step P p).dot = some d)
    (ee : (step P p).inner = some e) (ef : (step P p).form = some K.form) (kd : K.dot = some { d with right.wire := y }) (kp : K.parts.val = [])
    (np : (step P p).parts.val = []) (row : Build.Rowed (step P p) K) (A : Past T P (step P p)) (ey : (step P q).out = some y) (kq : (step P q).kind = .Kept)
    (fq : (step P q).form = some (lone none)) (dq : (step P q).dot = some e) (iq : (step P q).inner = none) (A' : Past T P (step P q)) :
    (∀ u ∈ K.public, ∃ n, Values .Short n (T.publics u.val)) ∧ ∀ r < K.count.val, Whole.rowOf (own L) T.mem K r = 0 := by
  have ⟨_, _, _, _, _, _, _, _, hd, hi, _, _, _, _, _, ho, _, _, st⟩ := F.steps p hp
  have ⟨_, _, _, _, _, _, _, _, hd', _⟩ := F.steps q hq
  have sh' := Whole.form_shared F hp A.backs (by rw [ef]; rfl)
  obtain ⟨-, _, a, -, ea⟩ := (online_of F run).early _ (step_mem hp) e ee
  have fa : K.form = lone (some a) := Option.some.inj (ef.symm.trans ea)
  obtain ⟨-, er, e1, e2⟩ := hi e ee
  obtain ⟨d1, cnt, -⟩ := hd d ed
  obtain ⟨d2, cnt', -⟩ := hd' e dq
  have eq : (step P q).ring = .Short := d2.2.2.2.2.2.1.symm.trans e1.2.2.2.2.2.1
  have B := (A.backs _ ef).1
  have t1 := (typed kit (B _ (by simp [dotWires, ed])) (d1.2.2.2.2.2.1.trans er)).1
  have t2 := (typed kit (B _ (by simp [dotWires, ed, ee])) e1.2.2.2.2.2.1).1
  have t3 := (typed kit (B _ (by simp [dotWires, ed, ee])) e2.2.1).1
  have wa := (ho _ ef).1.2.2 a.val (by simp [fa, lone, formWires])
  have ha := wa.2.2 ▸ (typed kit (B a.val (by simp [fa, lone, reads, formWires])) (wa.2.1.trans er)).2
  have inner : (dotOn e (T.values e.left.wire.val) (T.values e.right.wire.val)).Has .Short (step P q).count.val := by
    rw [kit.dot (.inr rfl) e t2 t3]; exact L.wrap_has (by simp [dotLanes, cnt'])
  have zero : (Vec.zero .Short (step P q).count.val).Has .Short (step P q).count.val := by rw [L.zero]; exact L.wrap_has (by simp)
  have pq : pointsAt T.values (step P q) (lone none) = dotOn e (T.values e.left.wire.val) (T.values e.right.wire.val) := by
    simp only [pointsAt, evaluate, lone, dq, iq, eq, Build.vec_nil, List.foldl_nil, Option.elim_none, Option.elim_some]
    exact L.ext (zero.add inner) inner fun r hr => by rw [L.at_add zero inner, L.zero, Round.Lens.at', L.back]; simp [hr]
  have hy := (kept_value kit F hq eq kq fq A' (pq ▸ inner) ey).trans pq
  have t4 : Ty (T.values y.val) := by rw [hy, kit.dot (.inr rfl) e t2 t3]; exact kit.wrap _
  have outer : (dotOn d (T.values d.left.wire.val) (T.values y.val)).Has .Short (step P p).count.val := by
    rw [kit.dot (.inr rfl) d t1 t4]; exact L.wrap_has (by simp [dotLanes, cnt])
  have pp : pointsAt T.values (step P p) K.form = (T.values a.val).add (dotOn d (T.values d.left.wire.val) (T.values y.val)) := by
    simp only [pointsAt, evaluate, fa, lone, ed, ee, Build.vec_nil, List.foldl_nil, Option.elim_none, Option.elim_some, hy]
  have at' r : Whole.rowOf (own L) T.mem K r = L.at' (pointsAt T.values (step P p) K.form) r - (K.wire.elim 0 fun a => L.at' (T.values a.val) r) -
      K.public.elim 0 fun u => L.at' (T.publics u.val) r := by
    rw [pp, L.at_add ha outer, kit.dot (.inr rfl) d t1 t4, Whole.rowOf, kd, kp]
    simp only [entry_own, Check.plain, Check.dotAt, fa, lone, Option.elim_some, List.map_nil, List.sum_nil, Table.mem, Round.Lens.at', L.back]
    rw [show dotLanes { d with right.wire := y } ((own L).lanes (T.values d.left.wire.val)) ((own L).lanes (T.values y.val)) =
      dotLanes d (L.val (T.values d.left.wire.val)) (L.val (T.values y.val)) from rfl]
    ring
  obtain ⟨-, -, -, ⟨kind, a1, a2⟩ | ⟨kind, a1, a2⟩⟩ := row
  · obtain ⟨_, o, -, eo⟩ := Safe.masked_of (F.steps p hp) (.inl kind)
    refine ⟨by simp [a2], fun r _ => ?_⟩
    rw [at', a1, a2, eo, Option.elim_some, kept_value kit F hp er kind ef A (pp ▸ ha.add outer) eo]
    simp
  simp only [kind] at st
  obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 st.1.2.2
  have pub := A.shows v ev
  rw [np, List.foldl_nil] at pub
  refine ⟨fun u hu => ?_, fun r _ => ?_⟩
  · cases (a2 ▸ hu).symm.trans ev
    exact ⟨_, pub ▸ er ▸ sh'.1⟩
  simp only [masked, ef, st.1.1, Option.elim_some, Option.elim_none] at pub
  rw [at', a1, a2, ev, Option.elim_some, pub]
  simp
end

theorem rows_hold : RunRowsHold := by
  intro W X aes A Al P k T x D o r G hd H c hc t ht lt u hu
  obtain ⟨F, run⟩ := in_a_run G
  obtain ⟨setup, seed, O⟩ := G.keys.1
  obtain ⟨S, R, -⟩ := G.rules
  have I := (F.tallies.2 c hc).tests t ht
  have done (s : Step) (le : s.round.val ≤ t.weighed.val) j (hj : j ∈ members (preparers P)) : s.round.val ≤ (x j).done := by have := hd j hj; omega
  have past s (hs : s ∈ P.steps.val) (f : s.form.isSome) (le : s.round.val ≤ t.weighed.val) : Past T P s := by
    have b := backs F run R H hs (by omega)
    refine ⟨b.1, shows_past W A Al G.together G.keys hs (fun s' h e => (backs F run R H h (by rw [e]; omega)).1) f (done s le), b.2 f, ?_⟩
    obtain ⟨p, hp, rfl⟩ := exists_step hs
    obtain ⟨y, d, st, le⟩ := steady_of W A Al G.together G.keys hp (done _ le)
    exact wired S st hp le
  have out {i} (hi : i ∈ Slots.order t) {s} (hs : s ∈ P.steps.val) {y} (hy : y ∈ s.out) (m : y.val ∈ rowWires (line P i)) : s.round.val ≤ t.weighed.val := by
    obtain ⟨p, hp, rfl⟩ := exists_step hs
    exact (Batch.Proof.Safe.out_facts (F.steps p hp) hy).2.2.2 ▸ (I.rows i hi).2.1 _ m
  have rowed {i} (hi : i ∈ Slots.order t) {s} (hs : s ∈ P.steps.val) (h : Build.Rowed s (line P i)) : s.round.val ≤ t.weighed.val := by
    obtain ⟨p, hp, rfl⟩ := exists_step hs
    obtain ⟨-, -, -, ⟨kind, a, -⟩ | ⟨-, -, a⟩⟩ := h
    · obtain ⟨_, y, -, e⟩ := Safe.masked_of (F.steps p hp) (.inl kind)
      exact out hi hs e (by simp [rowWires, nats, a, e])
    · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (Safe.has_public F hp)
      exact ((F.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v e).2 ▸ ((I.rows i hi).2.2 v (a ▸ e)).1
  obtain ⟨_, _, _, C, pt, slot, mk, B⟩ := ring_cases F hc ht
  refine (B.inRing _).2 fun i hi => ?_
  obtain ⟨hi, ⟨s, hs, rp⟩ | ⟨s, hs, s', hs', d, ed, y, ey, ee, ef, kd, kp, row, kq, fq, dq, iq, -⟩⟩ := hu i hi
  · obtain ⟨a, rfl⟩ : ∃ a : Usize, a.val = i := by
      rcases List.mem_append.1 hi with c | c <;> exact let ⟨a, _, e⟩ := List.mem_map.1 c; ⟨a, e⟩
    have le := rowed hi hs rp.2.2.2.2
    have z := past s hs (by rw [rp.1]; rfl) le
    exact (B.inRing fun C _ _ => RowsHold C P (Gap.one t a) T.mem).1 (placeRows W X aes A Al P setup seed k T x D o O G.keys.2 S G.together c hc t ht _
      fun n hn => List.mem_singleton.1 (Gap.order_one a ▸ hn) ▸ ⟨hi, s, hs, rp, done s le, z.backs, z.shows, z.out⟩) a.val (by simp [Gap.order_one])
  obtain ⟨e, ee⟩ := Option.isSome_iff_exists.1 ee
  have z := past s hs (by rw [ef]; rfl) (rowed hi hs row)
  have z' := past s' hs' (by rw [fq]; rfl) (out hi hs' ey (by simp [rowWires, nats, kd]))
  have np := ((R.places s hs _ ef).2 (by rw [ee]; rfl)).1
  obtain ⟨p, hp, rfl⟩ := exists_step hs
  obtain ⟨q, hq, rfl⟩ := exists_step hs'
  have er := row.1.trans ((F.steps p hp).2.2.2.2.2.2.2.2.2.1 e ee).2.1
  have es := row.2.2.1
  have hL := line_mem ((Safe.test_facts I).1 i hi)
  simp only [es]
  refine row_lifts F hc ht B hi es er (fun w m => ?_) fun _ _ L V Ty kit => late_zero kit F run hp hq ed ee ef kd kp np row z ey kq fq (dq.trans ee) iq z'
  have := (stays_shared H (((online_of F run).lines _ hL).2.2 w m) (((I.rows i hi).2.1 w m).trans_lt lt)).1
  exact ⟨_, (Gap.row_ring (F.lines _ hL).1 (((F.lines _ hL).1.2.1 _ kd).2.2.2.2.1) es m).trans er ▸ this⟩

end Refine.SeedEngineFirm.Honest.Run
