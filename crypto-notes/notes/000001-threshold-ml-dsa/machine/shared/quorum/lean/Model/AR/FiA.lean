import Model.AR.TwA
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {P Q : RProc K} {rid : Y} {ns ns' : Id → Y} {cts cts' : Id → K.CT}

structure Fst (c : Cx) (s : RWorld K) (x : SB K) (P : RProc K) (rid : Y) (ns : Id → Y) (cts : Id → K.CT) : Prop where
  st : Static c s x P
  hrid : P.rid = some rid
  ku : ∃ th, KeysUp c x P ns cts P.rc rid th P.pk P.rk
structure SoF (c : Cx) (x : SB K) : Prop where
  so : Sound x
  felt : ∀ q ∈ x.2.L.n.corrupted, Corrupted c.U q
theorem Base.sof (B : Base c s x) : SoF c x := ⟨B.sound, B.felt⟩
theorem fi_others {U : Setup} {j : Id} : j ∈ others U P ↔ j ∈ (U.par P.hd).places ∧ j ≠ P.i := by simp [others]
theorem fi_key_others {U : Setup} {j : Id} (ok : (U.par P.hd).Ok) (h : j ∈ keyPlaces (U.par P.hd) P.i) : j ∈ others U P := by
  unfold keyPlaces at h; split at h
  · cases h
  · exact S_others (List.mem_filter.1 h).1 (by simpa using (List.mem_filter.1 h).2)
  · rename_i k; split at h
    · rename_i o
      refine fi_others.2 ⟨List.mem_append_right _ h, fun e => ?_⟩
      have := (ok.N_ok k).2.2.1 j h; have := ok.S_old _ o; subst e; omega
    · exact h
theorem fi_key_symm {R : Par} {i j : Id} (ok : R.Ok) (hi : i ∈ R.places) (h : j ∈ keyPlaces R i) (ne : j ≠ i) : i ∈ keyPlaces R j := by
  unfold keyPlaces at h ⊢; split at h
  · cases h
  · rename_i k
    have := hi; unfold Par.places at this; rw [ok.N_nil (by rw [k]; decide) (fun p => by have := p.1; rw [k] at this; cases this), List.append_nil] at this
    exact List.mem_filter.2 ⟨this, by simpa using ne.symm⟩
  · rename_i k
    have dj : ∀ a ∈ R.S, a ∉ R.N := fun a h1 h2 => by have := (ok.N_ok k).2.2.1 a h2; have := ok.S_old _ h1; omega
    split at h
    · rename_i o; rw [if_neg fun q => dj j q h]; exact List.mem_filter.2 ⟨hi, by simpa using ne.symm⟩
    · rename_i o; split
      · exact (List.mem_append.1 hi).resolve_left o
      · exact List.mem_filter.2 ⟨hi, by simpa using ne.symm⟩
theorem fi_lohi {i j : Id} (h : j ≠ i) : lo j i = lo i j ∧ hi j i = hi i j := by
  unfold lo hi; have : j.val ≠ i.val := fun e => h (Fin.ext e)
  by_cases a : i < j <;> by_cases b : j < i <;> simp only [a, b, if_true, if_false, and_self] <;> exfalso <;>
    simp only [Fin.lt_def] at a b <;> omega
theorem fi_flip {i j : Id} (h : j ≠ i) : j < i ↔ ¬ i < j := by
  have : j.val ≠ i.val := fun e => h (Fin.ext e)
  simp only [Fin.lt_def]; omega
theorem Fst.same (so : Sound x) (h : Fst c s x P rid ns cts) (h' : Fst c s x Q rid ns' cts') :
    Q.hd = P.hd ∧ Q.name = P.name ∧ ∀ j ∈ (c.U.par P.hd).places, ns' j = ns j := by
  obtain ⟨_, k⟩ := h.ku; obtain ⟨_, k'⟩ := h'.ku
  obtain ⟨e1, e2, e3⟩ := PCall.rid.inj (k'.hrid.inj so k.hrid)
  rw [e1] at e3; exact ⟨e1, e2, List.map_inj_left.1 e3⟩
theorem Fst.draw (so : Sound x) (h : Fst c s x P rid ns cts) {dr e per z} (a : look x.1.priv (dr, .nonce e per) = some z)
    (b : z.y = ns P.i) : x.1.name P.sv = .der dr (.sv e per) := by
  obtain ⟨_, k⟩ := h.ku
  obtain ⟨per', seed, k', z', _, _, a4, a5, a6, _⟩ := h.st.draw
  obtain ⟨f1, f2, f3⟩ := (so.nonce _ _ _ _ a).2 _ _ _ _ a5 (b.trans (k.own.trans a6.symm))
  rw [a4, f1, f2, f3]
theorem Fst.nonce (h : Fst c s x P rid ns cts) : ∃ dr e per z, look x.1.priv (dr, .nonce e per) = some z ∧ z.y = ns P.i ∧
    x.1.name P.sv = .der dr (.sv e per) := by
  obtain ⟨_, k⟩ := h.ku
  obtain ⟨per', seed, k', z', _, _, a4, a5, a6, _⟩ := h.st.draw
  exact ⟨_, _, _, z', a5, a6.trans k.own.symm, a4⟩
theorem fi_stands (st : Static c s x P) {j : Id} (hj : j ∈ (c.U.par P.hd).places) (hc : (c.U.par P.hd).C j = false) :
    ¬ Corrupted c.U (partyAt P.hd j) := fun q => by
  have lt : (partyAt P.hd j).2.val < (c.U.com (partyAt P.hd j).1).N := by
    have old : ∀ a ∈ P.hd.S, j = oldId a → (partyAt P.hd j).2.val < (c.U.com (partyAt P.hd j).1).N := fun a ha e => by
      subst e; unfold partyAt; rw [dif_pos (show (oldId a).val < 128 from a.isLt)]; exact st.admit.2.1 a ha
    rcases List.mem_append.1 hj with m | m
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 m; exact old a ((W_pre _).subset ha) e.symm
    · have m : j ∈ (if P.hd.kind = .reshare then (c.U.com P.hd.newDesc).parties.map newId else (P.hd.S.drop P.hd.W.length).map oldId) := m
      split at m <;> obtain ⟨a, ha, e⟩ := List.mem_map.1 m
      · subst e; unfold partyAt; rw [dif_neg (by simp [newId])]
        have := _root_.of_decide_eq_true (List.mem_filter.1 ha).2
        simpa [newId] using this
      · exact old a (List.mem_of_mem_drop ha) e.symm
  rw [C_eq, Cmt.bad, decide_eq_true lt, show _ = true from q] at hc; cases hc
def CxOf (x : SB K) (P : RProc K) (cx : Nat ⊕ Y) : Prop :=
  ∃ tk, Hs x (.task P.hd P.name) tk ∧ cx = if P.hd.kind = .keygen then .inl P.hd.desc else .inr tk
theorem Fst.shape (sf : SoF c x) (h : Fst c s x P rid ns cts) {j : Id} (hj : j ∈ keyPlaces (c.U.par P.hd) P.i)
    (hc : (c.U.par P.hd).C j = false) : ∃ a n u cx ct, CxOf x P cx ∧
      look x.1.encs ((x.1.name P.sv, P.hd, P.name), P.i, j, .inl (partyAt P.hd j)) = some (ct, .base a) ∧ DecAt x P.p (cts j) n ∧
      HalfN x n (.pair j P.i cx (if P.i < j then ct else cts j) (if P.i < j then cts j else ct)) u ∧
      x.1.name (P.pk j) = .pair (if P.i < j then .base a else u) (if P.i < j then u else .base a) (lo P.i j) (hi P.i j) cx
        (if P.i < j then ct else cts j) (if P.i < j then cts j else ct) := by
  have so := sf.so
  obtain ⟨_, k⟩ := h.ku
  have pl := (fi_others.1 (fi_key_others h.st.ok hj)).1
  rw [← h.st.cts_places] at hj
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hj
  obtain ⟨tk, a0, a⟩ := k.new
  obtain ⟨_, n, a2, pm⟩ := a e he
  obtain ⟨_, _, _, _, _, _, a6, _, _, a7⟩ := h.st.draw
  obtain ⟨_, tg, b2, _, b3⟩ := a7 e he
  have b3 := b3.resolve_right fun q => by rw [hc] at q; cases q.1
  subst b3
  have cb := so.coldB b2 (fun q => fi_stands h.st pl hc (sf.felt _ q)) fun q => by
    dsimp only at q; rw [a6] at q
    have := h.st.slot.2; rw [show _ = true from sf.felt _ q] at this; cases this
  obtain ⟨u, v, a3, a4, a5⟩ := (pm.cold (.inl cb)).1
  obtain ⟨m, _, em⟩ := so.made _ (so.enc _ _ _ _ _ b2).1
  dsimp only at em; rw [em] at a3 b2
  have eu : u = .base m := a3
  subst eu
  refine ⟨m, n, v, _, e.2.1, ⟨tk, a0, rfl⟩, b2, a2, a4, a5.trans ?_⟩
  unfold lo hi; by_cases q : P.i < e.1 <;> simp only [q, if_true, if_false]
theorem CxOf.fn {cx cx'} (h : CxOf x P cx) (h' : CxOf x Q cx') (e1 : Q.hd = P.hd) (e2 : Q.name = P.name) : cx' = cx := by
  obtain ⟨t, a, rfl⟩ := h; obtain ⟨t', a', rfl⟩ := h'
  rw [e1, e2] at a'; rw [e1, a.fn a']
theorem Fst.true_iff (sf : SoF c x) (h : Fst c s x P rid ns cts) {j : Id} (hj : j ∈ keyPlaces (c.U.par P.hd) P.i)
    (hc : (c.U.par P.hd).C j = false) : TrueKey c.U x P rid j ↔ TrueCt x.1 (P.hd, P.name) (ns j) j P.i P.p (cts j) := by
  have so := sf.so
  obtain ⟨a, n, u, cx, ct, _, _, _, _, e⟩ := h.shape sf hj hc
  obtain ⟨_, k⟩ := h.ku
  constructor
  · rintro ⟨ns₁, a', b', cx', l, r, g1, g2, g3⟩
    have := (PCall.rid.inj (g1.inj so k.hrid)).2.2
    rw [List.map_inj_left.1 this j (fi_others.1 (fi_key_others h.st.ok hj)).1] at g3
    rw [e] at g2; injection g2 with _ _ _ _ _ q1 q2
    rw [← q1, ← q2] at g3
    by_cases q : P.i < j <;> simpa only [q, if_true, if_false] using g3
  · intro t
    refine ⟨ns, _, _, _, _, _, k.hrid, e, ?_⟩
    by_cases q : P.i < j <;> simpa only [q, if_true, if_false] using t
theorem fi_dec (so : Sound x) {k i j p ct m n} (e : look x.1.encs (k, i, j, .inl p) = some (ct, m)) (d : DecAt x p ct n) : n = m := by
  have mem := (so.enc _ _ _ _ _ e).1
  have d := d.2; unfold decN at d; split at d
  · rename_i f hf
    have q := List.find?_some hf; simp only [decide_eq_true_eq] at q
    have := so.made_inj _ (List.mem_of_find?_eq_some hf) _ mem (.inl q.2)
    rw [this] at d; exact (Option.some.inj d).symm
  · rename_i hf; exact absurd (List.find?_eq_none.1 hf _ mem) (by simp)
theorem Fst.true_same (sf : SoF c x) (h : Fst c s x P rid ns cts) (h' : Fst c s x Q rid ns' cts') (ei : Q.i = P.i) {j : Id}
    (hj : j ∈ keyPlaces (c.U.par P.hd) P.i) (hc : (c.U.par P.hd).C j = false) (t : TrueKey c.U x P rid j) (t' : TrueKey c.U x Q rid j) :
    x.1.name (Q.pk j) = x.1.name (P.pk j) := by
  have so := sf.so
  obtain ⟨e1, e2, e3⟩ := h.same so h'
  have ep : Q.p = P.p := by rw [h.st.party, h'.st.party, e1, ei]
  have hj' : j ∈ keyPlaces (c.U.par Q.hd) Q.i := by rw [e1, ei]; exact hj
  have hc' : (c.U.par Q.hd).C j = false := by rw [e1]; exact hc
  obtain ⟨dr, e, per, z, n₁, g1, g2, g3⟩ := (h.true_iff sf hj hc).1 t
  obtain ⟨dr', e', per', z', n₂, k1, k2, k3⟩ := (h'.true_iff sf hj' hc').1 t'
  rw [e3 j (fi_others.1 (fi_key_others h.st.ok hj)).1] at k2
  obtain ⟨f1, f2, f3⟩ := (so.nonce _ _ _ _ g1).2 _ _ _ _ k1 (g2.trans k2.symm)
  subst f1 f2 f3
  rw [e1, e2, ei, ep, g3] at k3
  have ec : cts' j = cts j := (Prod.mk.inj (Option.some.inj k3)).1.symm
  obtain ⟨a, n, u, cx, ct, b1, b2, b3, b4, b5⟩ := h.shape sf hj hc
  obtain ⟨a', n', u', cx', ct', d1, d2, d3, d4, d5⟩ := h'.shape sf hj' hc'
  obtain ⟨dq, eq, pq, zq, q1, q2, q3⟩ := h.nonce
  rw [h'.draw so q1 (by rw [q2, ei, e3 _ h.st.place]), ← q3, e1, e2, ei, b2] at d2
  obtain ⟨r1, r2⟩ := Prod.mk.inj (Option.some.inj d2)
  have ex := b1.fn d1 e1 e2
  rw [ep, ec] at d3; cases Option.some.inj (b3.2.symm.trans d3.2)
  rw [ei, ec, ← r1, ex] at d4
  rw [d5, b5, ei, ec, ← r1, ← r2, ex, b4.fn d4]
theorem Fst.true_pair (sf : SoF c x) (h : Fst c s x P rid ns cts) (h' : Fst c s x Q rid ns' cts')
    (hj : Q.i ∈ keyPlaces (c.U.par P.hd) P.i) (t : TrueKey c.U x P rid Q.i) (t' : TrueKey c.U x Q rid P.i) :
    x.1.name (Q.pk P.i) = x.1.name (P.pk Q.i) := by
  have so := sf.so
  obtain ⟨e1, e2, e3⟩ := h.same so h'
  have ne := (fi_others.1 (fi_key_others h.st.ok hj)).2
  have hj' : P.i ∈ keyPlaces (c.U.par Q.hd) Q.i := by rw [e1]; exact fi_key_symm h.st.ok h.st.place hj ne
  have hc : (c.U.par P.hd).C Q.i = false := e1 ▸ h'.st.hon
  have hc' : (c.U.par Q.hd).C P.i = false := e1 ▸ h.st.hon
  obtain ⟨dr, e, per, z, n₁, g1, g2, g3⟩ := (h.true_iff sf hj hc).1 t
  obtain ⟨dr', e', per', z', n₂, k1, k2, k3⟩ := (h'.true_iff sf hj' hc').1 t'
  obtain ⟨a, n, u, cx, ct, b1, b2, b3, b4, b5⟩ := h.shape sf hj hc
  obtain ⟨a', n', u', cx', ct', d1, d2, d3, d4, d5⟩ := h'.shape sf hj' hc'
  rw [h.draw so k1 (k2.trans (e3 _ h.st.place)), ← e1, ← e2, ← h'.st.party, k3] at b2
  rw [h'.draw so g1 (g2.trans (e3 _ (e1 ▸ h'.st.place)).symm), e1, e2, ← h.st.party, g3] at d2
  obtain ⟨r1, r2⟩ := Prod.mk.inj (Option.some.inj b2); obtain ⟨r3, r4⟩ := Prod.mk.inj (Option.some.inj d2)
  have u1 := fi_dec so g3 b3; have u2 := fi_dec so k3 d3
  rw [u1, r4] at b4; rw [u2, r2] at d4
  have w1 : u = .base a' := b4
  have w2 : u' = .base a := d4
  rw [d5, b5, w1, w2, b1.fn d1 e1 e2, r1, ← r3, (fi_lohi ne).1, (fi_lohi ne).2]
  by_cases q : P.i < Q.i
  · simp only [q, show ¬ Q.i < P.i from fun w => (fi_flip ne).1 w q, if_true, if_false]
  · simp only [q, (fi_flip ne).2 q, if_true, if_false]
theorem Fst.one_key (sf : SoF c x) (h : Fst c s x P rid ns cts) (h' : Fst c s x Q rid ns' cts') {j j' : Id}
    (hj : j ∈ keyPlaces (c.U.par P.hd) P.i) (hc : (c.U.par P.hd).C j = false) (hj' : j' ∈ keyPlaces (c.U.par Q.hd) Q.i)
    (hc' : (c.U.par Q.hd).C j' = false) (e : x.1.name (Q.pk j') = x.1.name (P.pk j)) :
    (Q.i = P.i ∧ j' = j ∧ (TrueKey c.U x Q rid j' ↔ TrueKey c.U x P rid j)) ∨ TrueKey c.U x P rid j := by
  have so := sf.so
  obtain ⟨e1, e2, e3⟩ := h.same so h'
  obtain ⟨a, n, u, cx, ct, _, _, _, _, b5⟩ := h.shape sf hj hc
  obtain ⟨a', n', u', cx', ct', _, d2, _, _, d5⟩ := h'.shape sf hj' hc'
  have ne := (fi_others.1 (fi_key_others h.st.ok hj)).2
  have ne' := (fi_others.1 (fi_key_others h'.st.ok hj')).2
  rw [b5, d5] at e; injection e with _ _ q1 q2 _ q3 q4
  by_cases ei : Q.i = P.i
  · have ej : j' = j := by rw [ei] at q1 q2 ne'; rcases lohiL P.i j with a | a <;> rcases lohiL P.i j' with b | b <;> simp_all
    subst ej
    have ec : cts' j' = cts j' := by rw [ei] at q3 q4; by_cases q : P.i < j' <;> simp_all
    refine .inl ⟨ei, rfl, ?_⟩
    rw [h.true_iff sf hj hc, h'.true_iff sf hj' hc', e1, e2, ei, ec, e3 _ (fi_others.1 (fi_key_others h.st.ok hj)).1, h'.st.party,
      h.st.party, e1, ei]
  · have ej : Q.i = j ∧ j' = P.i := by rcases lohiL P.i j with a | a <;> rcases lohiL Q.i j' with b | b <;> simp_all
    obtain ⟨rfl, rfl⟩ := ej
    have ec : ct' = cts Q.i := by
      by_cases q : P.i < Q.i
      · simpa only [q, show ¬ Q.i < P.i from fun w => (fi_flip ne).1 w q, if_true, if_false] using q4
      · simpa only [q, (fi_flip ne).2 q, if_true, if_false] using q3
    obtain ⟨dq, eq, pq, zq, q5, q6, q7⟩ := h'.nonce
    rw [q7, e1, e2, ← h.st.party, ec] at d2
    exact .inr ((h.true_iff sf hj hc).2 ⟨dq, eq, pq, zq, _, q5, q6.trans (e3 _ (e1 ▸ h'.st.place)), d2⟩)

end E2E.AR
