import MoulinTables.Proof.Wire.Ends.Relay.Known

/-! # A list completes, a step completes, and a position is asked for -/
noncomputable section
namespace MoulinTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {key : Key} {B : Book p} {V V' : Vault p} {M M' : Notes R}

/-- Two views of a party on one coin with as many requests are equal. -/
def Chain (B : Book p) : Prop := ∀ j v w, v ∈ B.called j → w ∈ B.called j → v.list.coin = w.list.coin → v.steps.length = w.steps.length → v = w
theorem chain_of {s : State R} (k : Kept C g key s) : Chain s.desk.book := fun j v w a b c d => by
  obtain ⟨e, f⟩ := k.chain j v w a b c
  obtain ⟨f₁, f₂⟩ := f d.le
  have st : v.steps = w.steps := f₁.eq_of_length d
  have ts : v.toss = w.toss := by
    by_cases z : v.steps = []
    · rw [(k.called j v a).2.2.2.2.2.2.2.1 z, (k.called j w b).2.2.2.2.2.2.2.1 (st ▸ z)]
    · exact f₂ z
  cases v; cases w; simp_all
/-- At rest all ready positions were asked for. While the positions of the list `n` are walked, those below `k` were. -/
def rest : Name → View p → ℕ := fun _ w => done w
def upto (n : Name) (k : ℕ) : Name → View p → ℕ := fun m w => if m = n then min (max k (sent w)) (done w) else done w

variable (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (h : B.Sound C C')
include ok hC hf h
theorem Known.complete (k : Known g C key B V M rest) {j l} (t : B.Lists j l) (ha : (B.listed j l).Agreed C l.base) (S) :
    Known g C key { (B.listed j l).note l.coin { list := l, toss := V.coins l.coin } with signed := S } V
      { M with toss := update M.toss l.coin (V.coins l.coin) } rest := by
  have un := h.untossed ok hC hf t ha
  have hj : j ∈ l.signers \ C := mem_sdiff.2 ⟨t.signs, (h.honest j (.coin l.coin) (by simp [t.coin])).1⟩
  refine ⟨fun n r e => ?_, fun l' i e => ?_⟩
  · replace e := (note_records ..).symm.trans e
    split_ifs at e with z
    · obtain rfl := Option.some.inj e
      refine ⟨l.base, fun y e => ?_, ⟨rfl, update_self ..⟩, ⟨ha, rfl, fun v a b => ?_⟩, by simp, by simp [rest, done], by simp, by simp, fun i => ?_, by simp, rfl⟩
      · rcases e with rfl | e
        · exact (h.honest j _ (by simp [t.coin])).2
        · exact (h.honest j _ (by simp [t.items y e])).2
      · rcases (listed_called ..).1 (a j (by rw [show v.list = l from b]; exact hj)) with ⟨-, rfl⟩ | e
        · exact le_rfl
        · exact (h.toLocal.fresh t e (congrArg _ b)).elim
      · refine iff_of_false (fun e => ?_) nofun
        obtain ⟨r, e, -⟩ := k.passed _ _ e
        rw [un] at e; cases e
    · obtain ⟨w, b⟩ := k.recs n r e
      have c := (h.records n r e).1
      exact ⟨w, b.frame (fun _ e => e) (fun v a => agreed_send (B := B.setMarks j _) (n := l.coin) fun u => z (by rw [← c, ← a, u])) (.grown (.refl V))
        (update_of_ne (c ▸ z) ..) (fun _ _ _ _ => rfl) fun _ => Iff.rfl⟩
  · obtain ⟨r, a, b⟩ := k.passed _ _ e
    exact ⟨r, (note_records ..).trans ((if_neg fun z => by rw [z, un] at a; cases a).trans a), b⟩

variable {j n o toss reply more chals r} (ho : B.lists j n = some o) (hd : Steps o reply more) (hc : chals.length = more) (hr : B.records n = some r)
  (ha : (B.stepped j n o toss reply more chals).Agreed C (next o toss reply more))
include ho hd hc hr ha
omit ok hC hf hr in
theorem agreed_before : B.Agreed C o.view := fun k e => by
  have h' := h.toLocal.step (toss := toss) (reply := reply) ho hd.2.1 hc
  have ot := (h.opened j n o ho).2.2.2.1
  have := ((stepped_called ..).1 (h'.before k _ (ha k e) _ _ rfl)).resolve_left fun a => by simpa using congrArg (·.steps.length) a.2
  convert this using 1
  by_cases z : o.view.steps = []
  · rw [if_pos z, ← ot z]
  · simp only [next, if_neg z]
theorem Known.masks (k : Known g C key B V M rest) (ch : Chain B) (mx : ∀ v ∈ B.called j, v.list.coin = n → v.steps.length ≤ o.view.steps.length)
    (os : o.sent = done o.view) (fl : (o.view.steps.flatMap (·.1)).length = done o.view) (gr : Grown V V')
    (pk : ∀ i c, chals[i]? = some c → PickAt g key V' o.view.list (next o toss reply more).toss (o.chals.length + i) (some c)) {D : List Fp}
    (hD : D = ((new o more).zip chals).map fun x => number key V' x.1 x.2) :
    Known g C key ((B.stepped j n o toss reply more chals).note n
      (let ok := r.true ∧ (next o toss reply more).toss = r.toss ∧ reply = (r.masks.drop o.sent).map (·.2)
      { r with masks := r.masks ++ chals.zip D, true := ok, ready := if ok then o.chals.length else r.ready })) V'
      (M.masks (next o toss reply more) D) (upto n 0) := by
  obtain ⟨rl, rm⟩ := h.aligned ho hd.2.1 hc hr ha
  obtain ⟨oc, oi, ol, ot, -⟩ := h.opened j n o ho
  obtain ⟨os', oh, ov, -⟩ := h.called j _ oc
  have hj : j ∈ o.view.list.signers \ C := mem_sdiff.2 ⟨os', oh⟩
  set v := next o toss reply more with hv
  have dv : done v = o.chals.length := (done_next ..).trans ol.symm
  have tv : (v.steps.map (·.2)).sum = o.chals.length + more := (total_next ..).trans (by rw [ol])
  have ln : (new o more).length = more := by simp only [List.length_take, List.length_drop]; have := hd.2.1; omega
  have lD : D.length = more := by simp [hD, ln, hc]
  have mk {i : ℕ} {x : Position} (e : o.view.list.positions[i]? = some x) (c : Masked v i) : (M.masks v D).mask x.kit = D.getD (i - done v) 0 := by
    have u : ∃ i, Masked v i ∧ (position v i).kit = x.kit := ⟨i, c, by rw [position_at (v := v) e]⟩
    have lt : u.choose < o.view.list.positions.length := u.choose_spec.1.2.trans_le (tv ▸ hd.2.1)
    have a := Listing.at_kit (List.getElem?_eq_getElem lt)
    rw [← position_at (v := v) (List.getElem?_eq_getElem lt), u.choose_spec.2] at a
    exact (dif_pos u).trans (by rw [a.unique ov.2.2.2.2 (Listing.at_kit e)])
  have old {m r'} {i : ℕ} {x : Position} (e : B.records m = some r') (a : r'.list.positions[i]? = some x) (b : i < r'.masks.length) :
      (M.masks v D).mask x.kit = M.mask x.kit := dif_neg fun ⟨i', c, d⟩ => by
    have lt : i' < o.view.list.positions.length := c.2.trans_le (tv ▸ hd.2.1)
    have a' := Listing.at_kit (List.getElem?_eq_getElem lt)
    rw [← position_at (v := v) (List.getElem?_eq_getElem lt), d] at a'
    exact absurd ((h.unmasked ok hC hf ho hd.2.1 hc hr ha (dv ▸ c.1) (tv ▸ c.2) a').1 m r' i e (Listing.at_kit a)) (not_le.2 b)
  refine ⟨fun m r' e => ?_, fun l i e => ?_⟩
  · replace e := (note_records ..).symm.trans e
    split_ifs at e with z
    swap
    · obtain ⟨w, b⟩ := k.recs m r' e
      have c := (h.records m r' e).1
      exact ⟨w, by
        rw [upto, if_neg z]
        exact b.frame (fun _ e => e) (fun u a => agreed_send (B := B.setMarks j _) (n := n) fun s => z (by rw [← c, ← a, s]; exact oi)) (.grown gr) rfl
          (fun _ _ a b => old e a b) fun _ => Iff.rfl⟩
    obtain rfl := Option.some.inj e
    obtain ⟨w, b⟩ := k.recs n r hr
    have ag := agreed_before h ho hd hc ha
    have wj : w ∈ B.called j := b.top.1 j (by rw [b.top.2.1, rl]; exact hj)
    have wc : w.list.coin = n := by rw [b.top.2.1, rl, oi]
    obtain rfl : w = o.view := ch j _ _ wj oc (wc.trans oi.symm) (le_antisymm (mx _ wj wc) (b.top.2.2 _ ag rl.symm))
    have b := b.frame (B' := B) (fun _ e => e) (fun _ _ => Iff.rfl) (.grown gr) (M' := M.masks v D) rfl (fun _ _ a b => old hr a b) fun _ => Iff.rfl
    have le : done o.view ≤ r.masks.length := by rw [rm, ol]; exact done_total _
    have lo {k : ℕ} (hk : k < r.masks.length) : (r.masks ++ chals.zip D)[k]? = r.masks[k]? := List.getElem?_append_left hk
    have rp (k : ℕ) : reported v k = if k < done o.view then reported o.view k else reply.getD (k - done o.view) 0 := by
      simp only [reported, hv, List.flatMap_append, List.flatMap_singleton, List.getD_eq_getElem?_getD, List.getElem?_append, fl]
      split_ifs <;> rfl
    have tr : (r.true ∧ v.toss = r.toss ∧ reply = (r.masks.drop o.sent).map (·.2)) ↔
        v.toss = r.toss ∧ ∀ k < done v, ∀ y, (r.masks ++ chals.zip D)[k]? = some y → reported v k = y.2 := by
      constructor
      · rintro ⟨a, c, d⟩
        refine ⟨c, fun k hk y e => ?_⟩
        rw [lo (rm ▸ dv ▸ hk)] at e
        rw [rp]
        split_ifs with u
        · rcases b.truth.1 a with s | s
          · simp [done, s] at u
          · exact s.2 k u y e
        · simp [d, os, List.getD_eq_getElem?_getD, show done o.view + (k - done o.view) = k by omega, e]
      · rintro ⟨c, d⟩
        refine ⟨b.truth.2 ((Classical.em _).imp id fun s => ⟨by rw [← c]; exact (if_neg s).symm, fun k hk y e => ?_⟩), c, List.ext_getElem? fun i => ?_⟩
        · rw [← d k (by omega) y ((lo (by omega)).trans e), rp, if_pos hk]
        · have l₁ := hd.1
          by_cases u : i < reply.length
          · have lt : o.sent + i < r.masks.length := by omega
            have := d (o.sent + i) (by omega) _ ((lo lt).trans (List.getElem?_eq_getElem lt))
            rw [rp, if_neg (by omega), show o.sent + i - done o.view = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem u] at this
            rw [List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem u]
            exact congrArg some this
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    refine ⟨v, b.made, b.toss, ⟨ha, rl.symm, fun u a c => ?_⟩, tr.trans (by simp [hv]), ⟨fun a => ⟨(if_pos a).trans dv.symm, fun c => ?_⟩, fun a c => ?_⟩,
      fun i x y a c => ?_, fun k hk x y a c => b.asked k hk x y a ?_, b.passed, fun a => ?_,
      by simp only [List.length_append, List.length_zip, hc, lD, min_self, rm]; exact tv.symm⟩
    · rcases (stepped_called ..).1 (a j (by rw [show u.list = r.list from c, rl]; exact hj)) with ⟨-, rfl⟩ | s
      · exact le_rfl
      · exact (mx u s (by rw [show u.list = r.list from c, rl, oi])).trans (by simp [hv])
    · rw [upto, if_pos z, max_eq_right (Nat.zero_le _), min_eq_left (sent_le v), sent_next]; exact (b.ready.1 a.1).2 c
    · refine Eq.trans ?_ (if_neg a).symm
      by_cases u : r.true
      · rw [(b.ready.1 u).1]; exact (b.ready.1 u).2 c
      · exact b.ready.2 u c
    · by_cases u : i < r.masks.length
      · obtain ⟨c₁, c₂, c₃⟩ := b.masks i x y a ((lo u).symm.trans c)
        refine ⟨c₁, c₂, ?_⟩
        rwa [show v.toss = o.view.toss from if_neg fun s => by simp [rm, ol, View.total, s] at u]
      · replace c : (chals.zip D)[i - r.masks.length]? = some y := (List.getElem?_append_right (not_lt.1 u)).symm.trans c
        obtain ⟨c₁, c₂⟩ := List.getElem?_zip_eq_some.1 c
        have lt : i - r.masks.length < more := hc ▸ (List.getElem?_eq_some_iff.1 c₁).1
        replace a : o.view.list.positions[i]? = some x := rl ▸ a
        have nx : (new o more)[i - r.masks.length]? = some x := by
          rw [List.getElem?_take, if_pos lt, List.getElem?_drop, ← a]; congr 1; omega
        have dd : D[i - r.masks.length]? = some (number key V' x y.1) := by
          rw [hD, List.getElem?_map, (List.getElem?_zip_eq_some (z := (x, y.1))).2 ⟨nx, c₁⟩]; rfl
        refine ⟨Option.some.inj (c₂.symm.trans dd), ?_, ?_⟩
        · rw [mk a ⟨by omega, by omega⟩, dv, ← rm, List.getD_eq_getElem?_getD, c₂]; rfl
        · have := pk _ _ c₁
          rwa [← rm, show r.masks.length + (i - r.masks.length) = i by omega, ← rl] at this
    · obtain ⟨-, -, -, -, -, s₁, s₂, -⟩ := h.records n r hr
      exact (lo (by have : k < r.asked := hk; omega)).symm.trans c
    · rw [upto, if_pos z, max_eq_right (Nat.zero_le _), min_eq_left (sent_le v), sent_next]; exact b.under a.1
  · obtain ⟨r', a, b⟩ := k.passed _ _ e
    by_cases z : l.coin = n
    · obtain rfl : r' = r := Option.some.inj (by rw [← a, z, hr])
      exact ⟨_, (note_records ..).trans (if_pos z), b⟩
    · exact ⟨r', (note_records ..).trans ((if_neg z).trans a), b⟩

section Ask
omit ok hC hf ho hd hc hr ha
variable {W : Desk R} {v : View p} {cs : List Chal} {i : ℕ} (ch : Chain B) (hj : j ∈ v.list.signers \ C) (ag : B.Agreed C v)
  (mx : ∀ u ∈ B.called j, u.list.coin = v.list.coin → u.steps.length ≤ v.steps.length) (pk : Picked g key V v cs)
include ch hj ag mx
/-- The record of a list whose last step is complete. -/
theorem Known.at {e} (k : Known g C key B V M e) : ∃ r, B.records v.list.coin = some r ∧ r.list = v.list ∧
    Rec g C key B V M r v (e v.list.coin v) := by
  obtain ⟨-, -, va, -⟩ := h.called j v (ag j hj)
  obtain ⟨r, e, rl⟩ := h.complete v.list va fun k e => (h.called k _ (ag k e)).2.2.2.1
  obtain ⟨w, b⟩ := k.recs _ r e
  have wj : w ∈ B.called j := b.top.1 j (by rw [b.top.2.1, rl]; exact hj)
  have wc : w.list.coin = v.list.coin := by rw [b.top.2.1, rl]
  obtain rfl : w = v := ch j _ _ wj (ag j hj) wc (le_antisymm (mx _ wj wc) (b.top.2.2 _ ag rl.symm))
  exact ⟨r, e, rl, b⟩
omit h ch hj ag mx
include pk in
theorem Rec.chal {r t} (b : Rec g C key B V M r v t) {i : ℕ} {x y} (hx : r.list.positions[i]? = some x) (hy : r.masks[i]? = some y) (lt : i < v.total) :
    cs.getD i 0 = y.1 := by
  obtain ⟨s, a, c⟩ := (b.masks i x y hx hy).2.2 x hx
  have lt' : i < cs.length := pk.1 ▸ lt
  obtain ⟨s', a', c'⟩ := pk.2 i lt'
  rw [← b.top.2.1] at hx a c
  rw [position_at hx, ← Option.some.inj (a.symm.trans a'), c] at c'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt', Option.some.inj c']; rfl
include h pk in
/-- A position is live exactly if it is the next one to be asked for. -/
theorem Rec.live {r} (b : Rec g C key B V M r v i) (hr : B.records v.list.coin = some r)
    (sh : v.total ≤ v.list.positions.length) (hi : Released v i) : (listJob key W V v.list cs).Live v i ↔ r.true ∧ r.passed = none := by
  have dt := done_total v
  have st : v.steps ≠ [] := fun e => by simpa [done, e] using hi.2
  have at' {k : ℕ} (hk : k < done v) : ∃ x y, v.list.positions[k]? = some x ∧ r.list.positions[k]? = some x ∧ r.masks[k]? = some y ∧
      (listJob key W V v.list cs).number v k = y.2 := by
    have a := List.getElem?_eq_getElem (hk.trans_le (dt.trans sh))
    have c := List.getElem?_eq_getElem (show k < r.masks.length from b.total ▸ hk.trans_le dt)
    have a' := (congrArg (·.positions[k]?) b.top.2.1).symm.trans a
    exact ⟨_, _, a, a', c, by rw [job_number a, b.chal pk a' c (hk.trans_le dt), ← (b.masks k _ _ a' c).1]⟩
  have tr : r.true ↔ v.toss = (listJob key W V v.list cs).coin ∧ ∀ k < done v, reported v k = (listJob key W V v.list cs).number v k := by
    rw [b.truth, or_iff_right st, b.toss.1, ← b.top.2.1]
    refine and_congr_right' (forall₂_congr fun k hk => ?_)
    obtain ⟨x, y, -, -, c, d⟩ := at' hk
    exact ⟨fun e => (e y c).trans d.symm, fun e y' c' => by rw [e, d, Option.some.inj (c.symm.trans c')]⟩
  obtain ⟨-, -, -, -, -, s₁, -, s₂⟩ := h.records _ r hr
  rw [Job.Live, ← and_assoc, ← tr]
  refine and_congr_right fun t => ?_
  have ps {k : ℕ} (hk : k < r.asked) : (listJob key W V v.list cs).Passes v k ↔ r.passed = some k := by
    have lt : k < done v := by have := (b.ready.1 t).1; omega
    obtain ⟨x, y, a, a', c, d⟩ := at' lt
    rw [job_passes a, (tr.1 t).2 k lt, d]; exact b.asked k hk x y a' c
  refine ⟨fun e => ?_, fun e k hk => by rw [ps (by rw [(b.ready.1 t).2 e]; exact hk), e]; nofun⟩
  by_contra u
  obtain ⟨k, u⟩ := Option.ne_none_iff_exists'.1 u
  have := s₂ k u; have := b.under t
  exact e k (by omega) ((ps (by omega)).2 u)
theorem upto_ends (n : Name) {w : View p} (hw : done w ≤ 16) (m) : upto n 16 m w = rest m w := by
  have := sent_le w
  simp only [upto, rest]; split_ifs <;> omega
/-- A bound that differs only where a report was false or a position has passed. -/
theorem Known.shift {e e'} (k : Known g C key B V M e) (he : ∀ n r w, B.records n = some r → Rec g C key B V M r w (e n w) →
    e n w ≤ e' n w ∧ (r.true → r.passed = none → e' n w = e n w)) : Known g C key B V M e' :=
  ⟨fun n r a => (k.recs n r a).imp fun w b => { b with
    ready := ⟨fun t => ⟨(b.ready.1 t).1, fun c => ((he n r w a b).2 t c).symm ▸ (b.ready.1 t).2 c⟩, b.ready.2⟩
    under := fun t => (b.under t).trans (he n r w a b).1 }, k.passed⟩
include h in
/-- The record after an answer. -/
theorem Known.ask {r x y} (k : Known g C key B V M (upto v.list.coin i)) (hr : B.records v.list.coin = some r) (b : Rec g C key B V M r v i)
    (hi : Released v i) (t : r.true) (np : r.passed = none) (hx : r.list.positions[i]? = some x) (hy : r.masks[i]? = some y) {β} (z : Option β)
    (hz : z.isSome ↔ Pass V x y.2) (kn : Knows M M') (ps : M'.passed = if z.isSome then insert (v.list, i) M.passed else M.passed) :
    Known g C key (B.note v.list.coin { r with asked := r.asked + 1, passed := z.map fun _ => r.asked }) V M' (upto v.list.coin (i + 1)) := by
  have ra : r.asked = i := (b.ready.1 t).2 np
  have pm (l i') : (l, i') ∈ M'.passed ↔ (l, i') ∈ M.passed ∨ z.isSome ∧ l = r.list ∧ i' = i := by
    rw [ps, b.top.2.1]; split_ifs with e <;> simp [e, or_comm]
  refine ⟨fun m r' e => ?_, fun l i' e => ?_⟩
  · replace e := (note_records ..).symm.trans e
    split_ifs at e with u
    · obtain rfl := Option.some.inj e
      have up : upto v.list.coin (i + 1) m v = i + 1 := by have := hi.1; have := hi.2; simp only [upto, if_pos u]; omega
      refine ⟨v, ?_⟩
      rw [up]
      refine ⟨b.made, by rw [kn.toss]; exact b.toss, b.top, b.truth, ⟨fun _ => ⟨(b.ready.1 t).1, fun _ => congrArg (· + 1) ra⟩, fun a => (a t).elim⟩,
        by rw [kn.mask]; exact b.masks, fun k hk x' y' a c => ?_, fun i' => ?_, fun _ => (congrArg (· + 1) ra).le, b.total⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · rw [b.asked k hk x' y' a c, np]
          cases z <;> simp; omega
        · rw [ra] at a c
          obtain rfl := Option.some.inj (a.symm.trans hx); obtain rfl := Option.some.inj (c.symm.trans hy)
          rw [← hz]; cases z <;> simp
      · rw [pm, b.passed, np, ra]; cases z <;> simp [eq_comm]
    · obtain ⟨w, c⟩ := k.recs m r' e
      have d := (h.records m r' e).1
      refine ⟨w, ?_⟩
      rw [upto, if_neg u] at c ⊢
      exact c.frame (fun _ e => e) (fun _ _ => Iff.rfl) (.grown (.refl V)) (by rw [kn.toss]) (fun _ _ _ _ => by rw [kn.mask]) fun i' =>
        (pm ..).trans (or_iff_left fun s => u (by rw [← d, s.2.1, b.top.2.1]))
  · have one : ∃ r', B.records l.coin = some r' ∧ r'.list = l := ((pm ..).1 e).elim (k.passed _ _) fun s => ⟨r, by rw [s.2.1, ← b.top.2.1, hr], s.2.1.symm⟩
    obtain ⟨r', a, c⟩ := one
    by_cases u : l.coin = v.list.coin
    · obtain rfl : r' = r := Option.some.inj (by rw [← a, u, hr])
      exact ⟨_, (note_records ..).trans (if_pos u), c⟩
    · exact ⟨r', (note_records ..).trans ((if_neg u).trans a), c⟩
end Ask

end MoulinTables.Wire.Ends.Relay
