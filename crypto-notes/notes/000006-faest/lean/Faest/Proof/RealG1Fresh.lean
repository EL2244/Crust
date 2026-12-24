import Faest.Proof.RealG1Log
import Faest.Proof.RealG1Tail
import Faest.Proof.RealG1Body
import Faest.Proof.Encode
/-! A fresh signing query: real signer against the tree world. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

theorem xor3 {n : Nat} (a k : BitVec n) : (a ^^^ k) ^^^ a = k := by
  rw [BitVec.xor_comm a k, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem bad1_of_hid (hP : ParamsOK C.P) {k pk} {st : St C} {q} (hq : q ∈ st.log)
    (h : C.Hid k pk st.recs q) : C.G1Bad k st := by
  obtain ⟨r, hr, rfl | ⟨e, he, rfl⟩⟩ := h
  · exact .inr (mem_candidates_H3 _ hq)
  · have := mem_candidates_H5 (ms := st.recs.map (·.masks)) (by have := hP.nmult_lt; omega)
      (List.mem_map_of_mem hr) hq
    rw [xor3] at this; exact .inr this

theorem getD_masks (l : List C.Key) (d : C.Key) {e} (he : e < l.length) :
    (l.map (· ^^^ d)).getD e 0 = l.getD e 0 ^^^ d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]

theorem hid_finish {k pk mu rho a1 a2 a3} {t : Transcript C} {st : St C}
    (hl : t.labels.length = C.P.nmult) (q : Query) :
    C.Hid k pk (C.g1Finish mu rho a1 a2 a3 t st).2.recs q ↔
      C.Hid k pk st.recs q ∨ q = ⟨.H3, C.zH3 pk.x k mu rho⟩ ∨ C.HidT k t q := by
  have e1 : (∃ e, e < C.P.nmult ∧ q = ⟨.H5, C.h5Input t.iv e
      ((t.labels.map (· ^^^ t.d.setWidth _)).getD e 0 ^^^ k)⟩) ↔ C.HidT k t q :=
    exists_congr fun e => and_congr_right fun he => by rw [getD_masks _ _ (hl ▸ he)]
  simp only [Hid, g1Finish, List.mem_cons, exists_eq_or_imp, e1]
  constructor
  · rintro (h | h); exact .inr h; exact .inl h
  · rintro (h | h); exact .inr h; exact .inl h

theorem finish_bad (hP : ParamsOK C.P) {k pk mu rho a1 a2 a3} {t : Transcript C} {st : St C}
    (hl : t.labels.length = C.P.nmult) (hlen : ∀ r ∈ st.recs, r.masks.vals.length = C.P.nmult)
    (h : (∃ q ∈ st.log, C.Hid k pk st.recs q ∨ q = ⟨.H3, C.zH3 pk.x k mu rho⟩ ∨ C.HidT k t q) ∨
      ∃ q, C.Hid k pk st.recs q ∧ C.HidT k t q) :
    C.G1Bad k (C.g1Finish mu rho a1 a2 a3 t st).2 := by
  rcases h with ⟨q, hq, h⟩ | ⟨q, ⟨r, hr, h1⟩, e, he, rfl⟩
  · exact bad1_of_hid hP (pk := pk) (q := q) hq ((hid_finish hl q).2 h)
  · rcases h1 with h1 | ⟨e', he', h1⟩
    · cases h1
    · have hn := hP.nmult_lt
      obtain ⟨h2, rfl, h4⟩ := h5Input_inj (by omega) (by omega) (Query.mk.inj h1).2
      have h5 : t.labels.getD e 0 ^^^ t.d.setWidth _ = r.masks.vals.getD e 0 := by
        have := congrArg (· ^^^ k) h4
        simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this
      left
      simp only [g1Finish, Bool.or_eq_true, List.any_eq_true]
      refine .inr (.inr ⟨r, hr, ?_⟩)
      simp only [Masks.clash, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
      have l1 : e < (t.labels.map (· ^^^ t.d.setWidth C.P.lam)).length := by simp; omega
      have l2 : e < r.masks.vals.length := by rw [hlen r hr]; exact he
      refine ⟨h2, (_, _), List.mem_of_getElem (i := e) (h := by simp at l1 ⊢; omega) List.getElem_zip, ?_⟩
      rw [← getD_masks _ _ (hl ▸ he)] at h5
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2] using h5

theorem defined_of_lookup {Hd cR g} {st : St C} (h : C.RelC Hd cR st g) {q : Query}
    (ht : q.tag = .H21 ∨ q.tag = .H22 ∨ q.tag = .H23) (hq : cR.lookup q ≠ none) : q ∈ st.defined := by
  have hn : ¬ Hd q := fun hd => by
    rcases h.hdTag q hd with e | e <;> rcases ht with e' | e' | e' <;> simp [e] at e'
  rw [h.view q hn] at hq
  unfold St.defined
  cases hp : st.prog.lookup q with
  | some a => exact List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) (mem_of_lookup hp))
  | none =>
    cases hg : g.lookup q with
    | none => simp [hp, hg] at hq
    | some a =>
      rcases h.logged q a hg with e | e | e
      · rcases ht with e' | e' | e' <;> simp [e] at e'
      · rcases ht with e' | e' | e' <;> simp [e] at e'
      · exact List.mem_append_left _ e

theorem finish_def {k Hd cR g mu rho a1 a2 a3} {t : Transcript C} {st : St C} (h : C.RelC Hd cR st g)
    (hd : C.Def mu (a1.setWidth _) (a2.setWidth _) t cR) :
    C.G1Bad k (C.g1Finish mu rho a1 a2 a3 t st).2 := by
  left
  simp only [g1Finish, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
  rcases hd with hd | hd | ⟨q, h1, h2, h3⟩
  · exact .inr (.inl (.inl (.inl (defined_of_lookup h (.inl rfl) hd))))
  · exact .inr (.inl (.inl (.inr (defined_of_lookup h (.inr (.inl rfl)) hd))))
  · exact .inr (.inl (.inr ⟨q, defined_of_lookup h (.inr (.inr h1)) h3, by simp [h1, h2]⟩))

theorem q3_tag {ch2 t a3 q a} (h : (q, a) ∈ C.q3Of ch2 t a3) : q.tag = .H23 := by
  simp only [q3Of, List.mem_map] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := h
  cases h; rfl

theorem q3_nodup (ch2 t) {a3 : List C.Ans} (h : a3.length ≤ 2 ^ 32) : KeysNodup (C.q3Of ch2 t a3) := by
  unfold KeysNodup q3Of
  rw [List.map_map, List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  simp only [List.length_zipIdx] at hi hj
  simp only [Function.comp, List.getElem_zipIdx, Nat.zero_add] at e
  have := ofNat32_inj (by omega) (by omega) (z3_vec_inj (Query.mk.inj e).2).2.2.2
  omega

theorem lookup_reverse {m} {c : Cache m} (h : KeysNodup c) (q : Query) : c.reverse.lookup q = c.lookup q := by
  have h' : KeysNodup c.reverse := by
    unfold KeysNodup at *; rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.2 h
  cases e : c.lookup q with
  | some a => exact h'.lookup_of_mem (List.mem_reverse.2 (mem_of_lookup e))
  | none =>
    rw [lookup_eq_none_iff'] at *
    exact fun a ha => e a (List.mem_reverse.1 ha)

theorem finish_rel {k pk cR g mu rho a1 a2 a3} {t : Transcript C} {st : St C}
    (hl : t.labels.length = C.P.nmult) (h3 : a3.length ≤ 2 ^ 32)
    (h : C.RelC (fun q => C.Hid k pk st.recs q ∨ q = ⟨.H3, C.zH3 pk.x k mu rho⟩ ∨ C.HidT k t q) cR st g) :
    C.RelC (C.Hid k pk (C.g1Finish mu rho a1 a2 a3 t st).2.recs)
      ((C.q3Of (a2.setWidth _) t a3).reverse ++ (C.q2Of (a1.setWidth _) t, a2) :: (C.q1Of mu t, a1) :: cR)
      (C.g1Finish mu rho a1 a2 a3 t st).2 g := by
  have n3 : ∀ q : Query, q.tag ≠ .H23 → (C.q3Of (a2.setWidth _) t a3).lookup q = none := fun q hq =>
    lookup_eq_none_iff'.2 fun a ha => hq (q3_tag ha)
  have n12 : C.q1Of mu t ≠ C.q2Of (a1.setWidth _) t := fun e => by cases e
  refine ⟨fun q hq => ?_, fun q hq => h.hdTag q ((hid_finish hl q).1 hq), fun q a hq => ?_, h.logged⟩
  · have hv := h.view q fun e => hq ((hid_finish hl q).2 e)
    show _ = (((C.q1Of mu t, a1) :: (C.q2Of (a1.setWidth _) t, a2) ::
      (C.q3Of (a2.setWidth _) t a3 ++ st.prog)).lookup q).or _
    rw [List.lookup_append, lookup_reverse (q3_nodup _ _ h3)]
    by_cases e1 : q = C.q1Of mu t
    · subst e1
      rw [n3 _ (by simp [q1Of]), lookup_cons_ne n12, lookup_cons_self, lookup_cons_self]; rfl
    · by_cases e2 : q = C.q2Of (a1.setWidth _) t
      · subst e2
        rw [n3 _ (by simp [q2Of]), lookup_cons_ne e1, lookup_cons_self, lookup_cons_self]; rfl
      · rw [lookup_cons_ne e2, lookup_cons_ne e1, lookup_cons_ne e1, lookup_cons_ne e2,
          List.lookup_append, hv, Option.or_assoc]
  · have hq : ((C.q1Of mu t, a1) :: (C.q2Of (a1.setWidth _) t, a2) ::
      (C.q3Of (a2.setWidth _) t a3 ++ st.prog)).lookup q = some a := hq
    by_cases e1 : q = C.q1Of mu t
    · exact .inl (e1 ▸ rfl)
    · by_cases e2 : q = C.q2Of (a1.setWidth _) t
      · exact .inr (.inl (e2 ▸ rfl))
      · rw [lookup_cons_ne e1, lookup_cons_ne e2, List.lookup_append] at hq
        cases e : (C.q3Of (a2.setWidth _) t a3).lookup q with
        | some b => exact .inr (.inr (q3_tag (mem_of_lookup e)))
        | none => rw [e] at hq; exact h.progTag q a hq

theorem simLe_fresh (hC : C.OK) {k pk mu rho cR g} {st : St C}
    (h : C.RelC (C.Hid k pk st.recs) cR st g)
    (hlen : ∀ r ∈ st.recs, r.masks.vals.length = C.P.nmult)
    (hfresh : ∀ r ∈ st.recs, ¬(r.mu = mu ∧ r.rho = rho)) (hnb : ¬ C.G1Bad k st) :
    SimLe (fun x y => x.1 = y.1.1 ∧ C.RelC (C.Hid k pk y.1.2.recs) x.2 y.1.2 y.2 ∧
        y.1.2.signed = st.signed ∧ ∃ r, y.1.2.recs = r :: st.recs ∧ r.mu = mu ∧ r.rho = rho ∧
          r.sig = x.1 ∧ r.masks.vals.length = C.P.nmult)
      (fun y => C.G1Bad k y.1.2)
      (Faest.run (C.signPost k pk mu rho) cR) (Faest.run (C.fresh1 k pk mu rho st) g) := by
  have h3 : cR.lookup ⟨.H3, C.zH3 pk.x k mu rho⟩ = none := by
    have hn : ¬ C.Hid k pk st.recs ⟨.H3, C.zH3 pk.x k mu rho⟩ := by
      rintro ⟨r, hr, e | ⟨_, _, e⟩⟩
      · have := zH3_inj (Query.mk.inj e).2; exact hfresh r hr ⟨this.2.1.symm, this.2.2.symm⟩
      · cases e
    rw [h.view _ hn]
    cases hp : st.prog.lookup ⟨.H3, C.zH3 pk.x k mu rho⟩ with
    | some a => have := h.progTag _ _ hp; simp at this
    | none =>
      cases hg : g.lookup ⟨.H3, C.zH3 pk.x k mu rho⟩ with
      | none => rfl
      | some a =>
        rcases h.logged _ _ hg with e | e | e
        · cases e
        · cases e
        · exact absurd (.inr (mem_candidates_H3 _ e)) hnb
  intro f₁ f₂ b1 b2 hR hB
  show wp _ _ _ ≤ wp _ _ _
  unfold signPost fresh1
  rw [wp_bind]
  refine Rat.le_trans (wp_mono _ _ fun x => tail_le k pk mu x.1 x.2 f₁ b1) ?_
  rw [wp_avg_comm, wp_bind, wp_bits]
  refine avg_mono fun a1 => ?_
  rw [wp_avg_comm, wp_bind, wp_bits]
  refine avg_mono fun a2 => ?_
  rw [wp_expect_comm, wp_bind, wp_sampleUntil]
  refine expect_mono_on (sampleUntil_length _ _) fun a3 ha3 => ?_
  rw [wp_bind]
  have hall := body1_all k pk mu (C.chalOf a3) (a1.setWidth _) (a2.setWidth _) st g
  have hs := simLe_body hC (pk := pk) (rho := rho) h h3 (C.chalOf a3) (a1.setWidth _) (a2.setWidth _)
  classical
  refine Rat.le_trans (hs _ (fun y => if C.Frame st y.1.2 ∧ y.1.1.labels.length = C.P.nmult then
    f₂ (C.g1Finish mu rho a1 a2 a3 y.1.1 y.1.2, y.2) else 1) ?_ ?_ ?_ ?_) ?_
  · intro x; dsimp only; split
    · exact ⟨by decide, Rat.le_refl⟩
    · exact b1 _
  · intro y; split
    · exact b2 _
    · exact ⟨by decide, Rat.le_refl⟩
  · rintro x ⟨⟨t, st'⟩, g'⟩ ⟨ht, hrel, hfr⟩
    dsimp only at ht hrel hfr ⊢
    rw [← ht]
    by_cases hl : t.labels.length = C.P.nmult
    · rw [ite_eq_left (c := C.Frame st st' ∧ _) ⟨hfr, hl⟩]
      split
      · rename_i hd; rw [hB _ (finish_def hrel hd)]; exact Rat.le_refl
      · rw [← hfr.2.1] at hrel
        refine hR _ (C.g1Finish mu rho a1 a2 a3 t st', g') ⟨rfl, finish_rel hl ha3 hrel, hfr.2.2.1, _,
          by rw [← hfr.2.1]; rfl, rfl, rfl, rfl, ?_⟩
        simp [hl]
    · rw [ite_eq_right (c := C.Frame st st' ∧ _) (fun e => hl e.2)]; split
      · exact Rat.le_refl
      · exact (b1 _).2
  · rintro ⟨⟨t, st'⟩, g'⟩ hb
    dsimp only at hb ⊢
    split
    · rename_i hy
      rw [← hy.1.2.1] at hb hlen
      exact hB _ (finish_bad hC.params hy.2 hlen hb)
    · rfl
  · refine wp_mono_on hall fun y hy => ?_
    rw [ite_eq_left hy]; exact Rat.le_refl

end Ctx
end Faest
