import Refine.SeedEngineFirm.Proof.Dispute.Scans
/-! # The small calls at one row -/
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
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}

theorem slot_of (L : Line) : (core.option.Option.unwrap_or L.slot 0#usize).val = L.slot.elim 0 (·.val) := by cases L.slot <;> rfl
theorem slot_lt {P : Plan} (hP : Valid P.terms) {L : Line} (h : Slots.LineOk P L) : L.slot.elim 0 (·.val) < P.terms.slots.val ∧
    ∀ p ∈ L.public, Slots.Replied P p.val L.ring L.count.val := by
  obtain ⟨-, -, -, k⟩ := h
  cases e : L.slot with
  | none => rw [e] at k; exact ⟨hP.2.2.2.2.1, by simp [k.2.2.2.2.1]⟩
  | some s => rw [e] at k; exact ⟨k.1, k.2.2.2.2⟩
theorem bits_spec (r : Ring) : walk.bits r ⦃ n => n.val = bitsOf r ⦄ := by cases r <;> simp [walk.bits, bitsOf]
theorem bits_le {n : ℕ} {r : Ring} (h : FirmRing n r) (hn : n ≤ 22) : bitsOf r ≤ 22 := by
  rcases h with (e | e | e | e) | (e | e) | ⟨k, -, ⟨e, c⟩ | ⟨e, c⟩⟩ <;> subst e <;> simp [bitsOf]
  omega
/-- Values by slot. -/
def BySlot (C : Dead R T) (P : Plan) (w : Prop) (l : List (sums.Value T)) (f : ℕ → R) : Prop :=
  List.Forall₂ (IsValue C w) l ((List.range P.terms.slots.val).map f)
theorem BySlot.length {P w l f} (h : BySlot C P w l f) : l.length = P.terms.slots.val := by simpa using h.length_eq
theorem BySlot.at {P w l f} (h : BySlot C P w l f) {s : ℕ} (hs : s < l.length) : IsValue C w l[s] (f s) := by
  simpa using (List.forall₂_iff_get.1 h).2 s hs (by simpa [← h.length] using hs)

section
variable (h : On C I u v.toSeen) {k : ℕ} (hk : k < v.P.lines.val.length) (hr : classOf (line v.P k).ring = C.cls) {i : Usize}
  (hi : i.val < (line v.P k).count.val) {r} (hd : IsReads v.P (line v.P k) i.val r)
include h hk hr hi hd
theorem row_term_spec {c : Slice (sums.Value T)} {z} (hc : List.Forall₂ (IsValue C (IsWhole (line v.P k).ring)) c.val z)
    (hl : z.length = (reads v.P (line v.P k) i.val).length) {f : Slice T} {g} (hf : C.Are f.val g) (lg : g.length = v.P.terms.slots.val) :
    walk.row.row_term I u (line v.P k, i) r c f ⦃ t => C.Is t (rowTerm C v (line v.P k) i.val z g) ⦄ := by
  have L := h.laws
  obtain ⟨ok, fr, -⟩ := h.facts.lines k hk
  obtain ⟨sl, rp⟩ := slot_lt h.valid ok
  have mem : line v.P k ∈ v.P.lines.val := by rw [line, getElem!_pos v.P.lines.val k hk]; exact List.getElem_mem hk
  obtain ⟨o, ho, zero⟩ := L.whole.zero
  unfold walk.row.row_term walk.row.row_term_loop
  simp only [L.rings.1, bind_tc_ok, uncurry_apply_pair, lift, ho]
  refine spec_bind h.base fun base hb => ?_
  rw [h.plan]
  refine spec_bind (parts_spec h hk hr hi hd hc hl) fun row hrow => ?_
  replace hrow : BySlot C v.P _ row.val _ := hrow
  have lr := hrow.length
  have es := slot_of (line v.P k)
  generalize line v.P k = l at *
  refine spec_bind (Pₘ := fun q : alloc.vec.Vec (sums.Value T) => q.val.length = v.P.terms.slots.val ∧ ∀ s (hs : s < q.val.length), C.Is q.val[s].whole
    (partOf v.P l i.val z s - if l.slot.elim 0 (·.val) = s then l.public.elim 0 fun p => C.lane l.ring (v.x.publics p.val) i.val else 0)) ?_ ?_
  · cases e : l.public with
    | none => exact (spec_ok _).2 ⟨lr, fun s hs => by simpa using (hrow.at hs).1⟩
    | some p =>
      have rp := rp p e
      have sh := h.sees.2.2.2
      step as ⟨t, et⟩
      refine spec_bind (public_spec u.store p (sh.1 ▸ rp.1)) fun q eq => ?_
      have hq := rp.vec sh (h.facts.values l mem p e)
      rw [getElem!_pos u.store.publics.val _ (sh.1 ▸ rp.1), ← eq] at hq
      have ring := (Classical.em _).imp (L.classes _ fr hr).1 (L.classes _ fr hr).2
      refine spec_bind (value_of L h.valid hb ring (.inl rfl) hq (h.facts.shown _ rp.1) (value_bits hq fr h.facts.wires.1) hi) fun t1 h1 => ?_
      refine spec_bind (value_minus L h.valid hb (et ▸ hrow.at _) h1) fun t2 h2 => ?_
      step as ⟨_, back, _, eb⟩
      refine ⟨by simp [eb, lr], fun s hs => ?_⟩
      simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set, ← es]
      split
      · next c => subst c; exact h2.1
      · simpa using (hrow.at _).1
  rintro q ⟨lq, hq⟩
  refine index_loop _ (fun n t => C.Is t (∑ s ∈ range n, g.getD s 0 * (partOf v.P l i.val z s -
    if l.slot.elim 0 (·.val) = s then l.public.elim 0 fun p => C.lane l.ring (v.x.publics p.val) i.val else 0))) _ _ _ _ (by simp) zero ?_ ?_
  · intro s it it' t hs e ht
    have hs : s.val < q.val.length := by simpa using hs
    simp only [walk.row.row_term_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_is hf s (by rw [Are.length hf]; omega)) fun t0 h0 => ?_
    step as ⟨w, ew⟩
    refine spec_bind (L.whole.times' h0 (ew ▸ hq _ hs)) fun t1 h1 => spec_bind (L.whole.plus' ht h1) fun t2 h2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [sum_range_succ]
  · intro it it' t e ht
    simp only [walk.row.row_term_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ht.1, ht.2.trans ?_⟩
    rw [rowTerm, Slots.sum_mapIdx, lg, vec_len_val, lq]
    exact sum_congr rfl fun s hs => by simp [List.getElem?_eq_getElem (show s < g.length by simpa [lg] using hs)]
variable {c : Slice (alloc.vec.Vec (sums.Value T))} {z : List (List R)}
  (hc : AreClaims C ((reads v.P (line v.P k) i.val).map fun _ => IsWhole (line v.P k).ring) c.val z)
include hc
omit h hk hr hi hd in
theorem claims_at {j : ℕ} (hj : j < c.val.length) : List.Forall₂ (IsValue C (IsWhole (line v.P k).ring)) c.val[j].deref.val (z.getD j []) ∧
    (z.getD j []).length = (reads v.P (line v.P k) i.val).length := by
  simpa using hc.row (w := IsWhole (line v.P k).ring) (by simp) hj
theorem row_forms (hcache : IsCache cache v.toSeen) (hz : z.length ≤ 32) (n : Usize) (hn : n.val = k) : walk.row.forms I u cache (n, i) r c ⦃ f =>
    f.val.length = z.length ∧ ∀ j (hj : j < f.val.length),
      BySlot C v.P (IsWhole (line v.P k).ring) f.val[j].val (formOf C v (line v.P k) i.val (z.getD j [])) ⦄ := by
  subst hn
  have lc := hc.length_eq
  unfold walk.row.forms walk.row.forms_loop
  refine spec_mono (SeedEngineFirm.Proof.push_loop (·.val) _ (fun j (q : alloc.vec.Vec (sums.Value T)) => BySlot C v.P (IsWhole (line v.P n.val).ring) q.val
    (formOf C v (line v.P n.val) i.val (z.getD j []))) (fun _ _ => True) _ _ _ (by simp) trivial ?_ ?_) ?_
  · intro j it it' out _ hj e lo _
    have hj : j.val < c.val.length := by simpa using hj
    obtain ⟨h1, h2⟩ := claims_at hc hj
    simp only [walk.row.forms_loop.body, e, bind_tc_ok]
    step as ⟨q, eq⟩
    subst eq
    refine spec_bind (term_spec h hcache n i hk hr hi hd h1 h2) fun t ht => ?_
    step as ⟨out', eo⟩
    exact ⟨out', _, rfl, eo, ht⟩
  · intro it it' out e
    simp [walk.row.forms_loop.body, e]
  rintro f ⟨-, l, e, hl⟩
  have ll : l.length = c.val.length := by simpa using hl.length_eq
  have e : f.val = l := by simpa using e
  exact ⟨by rw [e, ll, lc], fun j hj => by simpa [e] using (List.forall₂_iff_get.1 hl).2 j (e ▸ hj) (by simpa [← ll, ← e] using hj)⟩
end

theorem walk_factor (h : OnTest C I u v) (ha : Idle C a v W) {n0 n1 n2 n3 n4 : Usize} (en : a.ask.n.val = [n0, n1, n2, n3, n4])
    (ho : (Slots.order v.t)[n2.val]? = some n0.val) (hi : n1.val < (line v.P n0.val).count.val) :
    walk.row.Walk.factor I a (line v.P n0.val) ⦃ r => C.Is r ((lines C v)[n2.val]?.elim 0 (factor C · n1.val)) ⦄ := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 ho
  have e : (Slots.order v.t)[n2.val]! = n0.val := by rw [getElem!_pos (Slots.order v.t) _ lt, e]
  obtain ⟨j, ej⟩ := h.test.drawn.1
  have := ((Slots.weights_facts h.laws.toLaws h.test.test.2.1 ej).2.2 _ lt).1
  unfold walk.row.Walk.factor
  step as ⟨m1, e1⟩
  step as ⟨m2, e2⟩
  obtain ⟨rfl, rfl⟩ : n1 = m1 ∧ n2 = m2 := by simp [e1, e2, en]
  refine spec_bind (Slots.tail_spec ha.1.1.2.2.2.1 ha.1.1.2.2.1 n2 lt (by omega)) fun _ g => spec_bind g fun w hw => ?_
  rw [← e] at hi ⊢
  rw [lines_at lt]
  exact factor_spec h (lines_at lt) hw n1 hi
theorem owner_spec {len} (h : Facts b len) (n : Usize) : walk.row.owner b.P n ⦃ r =>
    r.val = ((b.P.firm.elim [] (·.owners.val)).find? (·.1.val = n.val)).elim 0 (2 ^ ·.2.val) ⦄ := by
  have n32 : b.P.terms.n.val ≤ 31 := h.plan.1.terms.2.2.1
  unfold walk.row.owner walk.row.owner_loop
  refine spec_bind (Pₘ := fun s : Slice (Usize × Usize) => s.val = b.P.firm.elim [] (·.owners.val) ∧ ∀ p ∈ s.val, p.2.val < 32) ?_ ?_
  · unfold walk.row.owners
    cases e : b.P.firm with
    | none => exact spec_mono (empty_spec _) fun s es => by simp [es]
    | some F => exact (spec_ok _).2 ⟨by simp, fun p m => (h.owners F e p (by simpa using m)).trans_le (by omega)⟩
  rintro s ⟨es, hs⟩
  rw [← es]
  refine span_scan stepsSize _ (fun k => (s.val.take k).find? (·.1.val = n.val) = none) _ _ _ (by simp) (fun k it it' _ hk e hI => ?_) fun it it' e hI => ?_
  · have hk : k.val < s.val.length := by simpa using hk
    simp only [walk.row.owner_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec s k hk) ?_
    rintro ⟨p, q⟩ ep
    simp only [uncurry_apply_pair]
    split
    · next c =>
      have q32 := hs _ (ep ▸ List.getElem_mem hk)
      refine spec_bind (Slice.index_usize_spec s k hk) ?_
      rintro _ rfl
      rw [← ep]
      step as ⟨w, ew⟩
      refine .inr ⟨_, rfl, ?_⟩
      have := Nat.pow_lt_pow_right (show 1 < 2 by omega) q32
      rw [← List.take_append_drop k.val s.val, List.find?_append, hI, List.drop_eq_getElem_cons hk, ← ep, ew, Nat.shiftLeft_eq, U32.size_eq]
      simp [c, Nat.mod_eq_of_lt this]
    · next c =>
      refine (spec_ok _).2 (.inl ⟨rfl, ?_⟩)
      rw [List.take_succ_eq_append_getElem hk, List.find?_append, hI, ← ep]
      simpa [UScalar.eq_equiv] using c
  · simp only [walk.row.owner_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [List.take_of_length_le (by simp)] at hI; simp [hI]⟩
theorem sent_spec (h : On C I u v.toSeen) {p : ℕ} (hp : p < v.P.steps.val.length) (j s : Usize) (hj : j.val < v.P.terms.n.val)
    (hs : s.val < v.P.terms.slots.val) {c : Slice (sums.Value T)} {f} (hc : BySlot C v.P (IsWhole (step v.P p).ring) c.val f) :
    walk.row.sent I v.P.terms (step v.P p) j s c ⦃ r => IsValue C (IsWhole (step v.P p).ring) r (sent C v p j.val s.val f) ⦄ := by
  have L := h.laws
  have lc := hc.length
  have hU : (step v.P p).senders.val < 2 ^ v.P.terms.n.val :=
    ((h.framed.steps p hp).2.2.2.2.2.2.1 ▸ Nat.and_le_right).trans_lt h.staffed.2.2.2.1
  have bits := bits_le (h.facts.rings p hp) h.facts.wires.1
  unfold walk.row.sent sent
  simp only [core.option.Option.is_some]
  by_cases pk : (step v.P p).packed.isSome = true
  · simp only [pk, if_true]
    exact spec_mono (Slice.index_usize_spec c s (by rw [Slice.length, lc]; exact hs)) fun t et => et ▸ hc.at _
  simp only [if_neg pk, L.rings.1, bind_tc_ok]
  refine spec_bind (L.base h.valid _ rfl) fun base hb => spec_bind (Pₘ := fun t => IsValue C (IsWhole (step v.P p).ring) t
    (∑ k ∈ range v.P.terms.slots.val, C.weight v.P.terms (step v.P p).senders.val j.val k * f k)) ?_ fun t ht => ?_
  · unfold walk.row.over_slots walk.row.over_slots_loop
    simp only [L.rings.1, bind_tc_ok]
    refine spec_bind (L.base h.valid _ rfl) fun base hb => spec_bind (value_zero h (IsWhole (step v.P p).ring)) fun z hz => ?_
    have S := L.smalls h.valid _ hb
    refine index_loop _ (fun n t => IsValue C (IsWhole (step v.P p).ring) t
      (∑ k ∈ range n, C.weight v.P.terms (step v.P p).senders.val j.val k * f k)) _ _ _ _ (by simp) hz ?_ ?_
    · intro k it it' t hk e ht
      have hk : k.val < c.val.length := by simpa using hk
      obtain ⟨t1, t2⟩ := (value_pt L).1 ht
      obtain ⟨c1, c2⟩ := (value_pt L).1 (hc.at hk)
      simp only [walk.row.over_slots_loop.body, e, bind_tc_ok]
      refine spec_bind (S.slot k (by omega)) fun q hq => spec_bind (S.weight _ j _ _ hU hj (S.near _ _ hq)) fun w hw => ?_
      rw [← L.weight] at hw
      step as ⟨g, eg⟩
      subst eg
      refine spec_bind (S.mul _ _ _ _ (S.near _ _ hw) (S.near _ _ c2)) fun m hm => spec_bind (S.add _ _ _ _ (S.near _ _ t2) (S.near _ _ hm)) fun n hn => ?_
      refine spec_bind (L.small _ _ _ hb (S.near _ _ hw).1) fun w' hw' => ?_
      step as ⟨g, eg⟩
      subst eg
      refine spec_bind (L.whole.times' hw' c1) fun m' hm' => spec_bind (L.whole.plus' t1 hm') fun n' hn' => (spec_ok _).2 ⟨_, rfl, (value_pt L).2 ?_⟩
      rw [sum_range_succ]
      exact ⟨hn', by split <;> simp_all⟩
    · intro it it' t e ht
      simp only [walk.row.over_slots_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lc] using ht⟩
  have S := L.smalls h.valid _ hb
  refine spec_bind (Pₘ := fun q : Ring × Bool => q.1 = (step v.P p).ring ∧ (q.2 = true ↔ (step v.P p).ring = .Bit ∨ ∃ n, (step v.P p).ring = .Z n))
    (by cases (step v.P p).ring <;> simp) ?_
  rintro ⟨_, g⟩ ⟨rfl, hg⟩
  simp only [uncurry_apply_pair] at hg ⊢
  by_cases c : g = true
  swap
  · rw [if_neg c, if_neg (mt hg.2 c)]; exact (spec_ok _).2 ht
  have nw : ¬ IsWhole (step v.P p).ring := by rcases hg.1 c with e | ⟨_, e⟩ <;> simp [e, IsWhole]
  have top : C.top ≤ 2 ^ 24 := L.shape.2.2.2.2.1.trans ((Nat.pow_le_pow_right (by omega) L.shape.2.2.2.1).trans (by norm_num))
  rw [if_pos c, if_pos (hg.1 c)]
  have pt := ht.2
  rw [if_neg nw] at pt
  refine spec_bind (bits_spec _) fun n en => spec_bind (S.coordinate _ _ 0#usize n pt (by simp) (by omega)) fun q ⟨eq, lq⟩ => ?_
  have ec : (UScalar.cast .U32 q).val = q.val := by rw [UScalar.cast_val_eq]; simp; omega
  simp only [lift, bind_tc_ok]
  refine spec_bind (S.pt _ (.inr (ec ▸ lq))) fun g hg' => spec_mono (value_small L h.valid hb hg'.1.1) fun r hr => ?_
  rw [ec, eq, en] at hg' hr
  exact ⟨hr.2, by rw [if_neg nw, hr.1]; exact hg'.2 (en ▸ eq ▸ lq)⟩
theorem after_row_spec (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) {n0 n1 n2 n3 n4 : Usize}
    (en : a.ask.n.val = [n0, n1, n2, n3, n4]) (hk : n0.val < v.P.lines.val.length) (hr : classOf (line v.P n0.val).ring = C.cls)
    (hi : n1.val < (line v.P n0.val).count.val) (p : Usize) (hp : placeOf v.P n0.val = some p.val) {f : Slice (alloc.vec.Vec (sums.Value T))}
    {g : ℕ → ℕ → R} (lf : ByRank v.P f.val) (hf : ∀ j (hj : j < f.val.length), BySlot C v.P (IsWhole (line v.P n0.val).ring) f.val[j].val (g j)) :
    walk.row.Walk.after_row I a v.P (some p) f ⦃ r a' => Moves C v (toPads v W p.val n1.val ((listed (preparers v.P)).mapIdx fun j k =>
      sent C v p.val k ((line v.P n0.val).slot.elim 0 (·.val)) (g j))) r a' cache ⦄ := by
  obtain ⟨ok, -, -, -, -, pl⟩ := h.facts.lines _ hk
  obtain ⟨e1, e2⟩ := pl _ hp
  have lt : p.val < v.P.steps.val.length := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getLast? hp)).1
  have few := h.few
  have l32 := listed_le (preparers v.P)
  unfold ByRank at lf
  unfold walk.row.Walk.after_row walk.row.Walk.all_sent walk.row.Walk.all_sent_loop
  step as ⟨m0, e0⟩
  step as ⟨m1, e1'⟩
  obtain ⟨rfl, rfl⟩ : n0 = m0 ∧ n1 = m1 := by simp [e0, e1', en]
  refine spec_bind (step_at p lt) ?_
  rintro _ rfl
  refine spec_bind (line_at n0 hk) ?_
  rintro _ rfl
  simp only [lift, bind_tc_ok]
  refine spec_bind (SeedEngineFirm.Proof.push_loop (·.val) _ (fun j t => IsValue C (IsWhole (step v.P p.val).ring) t (sent C v p.val
    (listed (preparers v.P))[j]! ((line v.P n0.val).slot.elim 0 (·.val)) (g j))) (fun _ _ => True) _ _ _ (by simp) trivial ?_ ?_) ?_
  · intro j it it' out _ hj e lo _
    have hj : j.val < f.val.length := by simpa using hj
    have hj' : j.val < (listed (preparers v.P)).length := by omega
    simp only [walk.row.Walk.all_sent_loop.body, e, bind_tc_ok]
    refine spec_bind (listed_at ha.all j hj') fun k ek => ?_
    step as ⟨q, eq⟩
    subst eq
    refine spec_bind (sent_spec h.toOn lt k _ (ek ▸ h.member (List.getElem_mem hj')) (slot_of _ ▸ (slot_lt h.valid ok).1) (c := f.val[j.val].deref)
      (by simpa [e1] using hf _ hj)) fun t ht => ?_
    step as ⟨out', eo⟩
    exact ⟨out', _, rfl, eo, by rwa [getElem!_pos (listed (preparers v.P)) _ hj', ← ek, ← slot_of]⟩
  · intro it it' out e
    simp [walk.row.Walk.all_sent_loop.body, e]
  rintro s ⟨-, l, e, hl⟩
  refine pads_move h ha hc p n1 lt (e2 ▸ hi) (e1 ▸ hr) ?_ (by simp [ByRank, few])
  have ll : l.length = f.val.length := by simpa using hl.length_eq
  rw [show s.val = l by simpa using e]
  refine List.forall₂_iff_get.2 ⟨by simp; omega, fun j h1 h2 => ?_⟩
  simpa [List.getElem?_eq_getElem (show j < (listed (preparers v.P)).length by omega)] using (List.forall₂_iff_get.1 hl).2 j h1 (by simpa [ll] using h1)

end Refine.SeedEngineFirm.Dispute
