import Faest.QProof.SufFSC
/-! The invariant along the flagged game. -/
namespace Faest
open Prog
section
variable {m d : Nat} {α β : Type} {H : Fn m}
theorem sfG_bind (p : QProg (FRO m) m d α) (g : α → QProg (FRO m) m d β) (c E) (Q : β → Cache m → Cache m → Prop) :
    (p.bind g).AllLogG H c E Q ↔ p.AllLogG H c E fun a c' E' => (g a).AllLogG H c' E' Q := by
  induction p generalizing c E with
  | pure a => exact Iff.rfl
  | unif n k ih => exact forall_congr' fun i => ih i c E
  | query q k ih =>
    simp only [QProg.bind, QProg.AllLogG]
    split
    · exact forall_congr' fun a => ih _ _ _
    · exact ih _ _ _
  | gate U h k ih => exact ih c E
  | measure b k ih => exact forall_congr' fun i => ih i c E
  | qquery x put h k ih => exact ih c E

theorem sfG_mono {p : QProg (FRO m) m d α} {c E} {Q Q' : α → Cache m → Cache m → Prop}
    (h : p.AllLogG H c E Q) (hq : ∀ a c i, Q a c i → Q' a c i) : p.AllLogG H c E Q' := by
  induction p generalizing c E with
  | pure a => exact hq _ _ _ h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih =>
    simp only [QProg.AllLogG] at h ⊢
    split
    · rename_i e; rw [ite_eq_left e] at h; exact fun a => ih _ (h a)
    · rename_i e; rw [ite_eq_right e] at h; exact ih _ h
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun i => ih i (h i)
  | qquery x put _ k ih => exact ih h
end

namespace Ctx
variable {C : Ctx} {d : Nat} {H : Fn C.P.M}

theorem sfG_run {α} (st : QSt C) {p : Prog C.O α} {P : α → Prop} (hp : All P p) {c} (E) (hc : LogOK H c) :
    (QProg.ofProg (C.sfRun st p) : QProg (FRO C.P.M) C.P.M d α).AllLogG H c E fun a c' E' =>
      E' = E ∧ LogOK H c' ∧ (∀ e ∈ c, e ∈ c') ∧ P a ∧ (NoCoin p → evalIn (st.prog ++ c') p = some a) := by
  unfold sfRun qrun
  induction p generalizing c with
  | pure a => exact ⟨rfl, hc, fun _ h => h, hp, fun _ => rfl⟩
  | unif n k ih => exact fun i => sfG_mono (ih i (hp i) hc) fun _ _ _ x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, fun h => h.elim⟩
  | query q k ih =>
    simp only [Prog.lift, override_false]
    cases e : st.prog.lookup q with
    | some a =>
      have := ih a (hp a) hc
      simp only [override_false] at this
      refine sfG_mono this fun b c' _ x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, fun n => ?_⟩
      simp only [evalIn, lookup_app, e, Option.some_or, Option.bind_some]
      exact x.2.2.2.2 (n a)
    | none =>
      have := ih (H q) (hp _) (hc.cons q)
      simp only [override_false] at this
      refine sfG_mono this fun b c' _ x =>
        ⟨x.1, x.2.1, fun e he => x.2.2.1 e (List.mem_cons_of_mem _ he), x.2.2.2.1, fun n => ?_⟩
      have := x.2.1.lookup (x.2.2.1 _ (List.mem_cons_self ..))
      simp only [evalIn, lookup_app, e, Option.none_or, this, Option.bind_some]
      exact x.2.2.2.2 (n _)

theorem sf_ext {c c' : Cache C.P.M} (h : LogOK H c') (hs : ∀ e ∈ c, e ∈ c') : Ext c c' :=
  ext_app [] h hs

theorem SfInv.ext {st : QSt C} {c c' E} (h : SfInv H st c E) (hc : LogOK H c') (hs : ∀ e ∈ c, e ∈ c') :
    SfInv H st c' E :=
  ⟨hc, h.gh, h.tag, fun e he t a => by
    obtain ⟨r, hr, σ, a1, a2, a3, iv, uh, com, b1, b2, vt, a0, g4, gu, gc, x⟩ := h.src e he t a
    have x' := sf_ext hc hs
    exact ⟨r, hr, σ, a1, a2, a3, iv, uh, com, b1, b2, vt, a0, (evalIn_ext x' g4).1, (evalIn_ext x' gu).1,
      (evalIn_ext x' gc).1, x⟩⟩

theorem sf_noCoin_rest (mu δ) (ω : SfC C) : NoCoin (C.sfRest mu δ ω) :=
  (noCoin_hash _ _ _).bind fun _ => (noCoin_uhash _).bind fun _ => (noCoin_reconstruct' ..).bind fun _ =>
    (noCoin_mapList (fun _ => noCoin_hash _ _ _) _).bind fun _ => trivial

theorem sf_all_coins (δ) : All (fun ω : SfC C => ω.nodes.length = (C.revealed δ).length) (C.sfCoins δ) := by
  unfold sfCoins
  repeat refine all_bind.2 (all_of_forall (fun _ => ?_) _)
  simp

theorem SfInv.fin (hP : ParamsOK C.P) {st : QSt C} {c E} (h : SfInv H st c E) (pk mu a1 a2) {a3 ω y}
    (hl : ω.nodes.length = (C.revealed (sufδ a3)).length)
    (hlast : ∀ a i, (a, i) ∈ a3.zipIdx → C.admissible (a.setWidth _) = true →
      i = a3.length - 1 ∧ a = a3.getLastD 0)
    (hb : evalIn (st.prog ++ c) (C.sfRest mu (sufδ a3) ω) = some y) :
    SfInv H (C.sfFin pk mu a1 a2 a3 ω y st).2 c
      ((C.sfQ2 (sufδ a3) a1 ω y, a2) :: (C.sfQ1 mu ω y, a1) :: E) := by
  unfold sfRest at hb
  simp only [evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at hb
  obtain ⟨iv, e1, uh, e2, rc, e3, kn, -, rfl⟩ := hb
  have e3 := suf_evalIn_recon e3
  rw [h.up (sf_no_hash (by decide) (by decide) (by decide) _ _)] at e1
  rw [h.up (sf_no_uhash _)] at e2
  rw [h.up (sf_no_coms _)] at e3
  have t3 : ∀ ch t, ∀ e ∈ C.sfQ3 ch t a3, e.1.tag = .H23 := fun _ _ e he => by
    obtain ⟨⟨b, i⟩, _, rfl⟩ := List.mem_map.1 he; rfl
  refine ⟨h.log, fun q => ?_, fun e he => ?_, fun e he ht ha => ?_⟩
  · simp only [sfFin, List.cons_append]
    generalize hq1 : C.sfQ1 mu ω (iv, uh, rc, kn) = q1
    generalize hq2 : C.sfQ2 (sufδ a3) a1 ω (iv, uh, rc, kn) = q2
    have t1 : q1.tag = .H21 := hq1 ▸ rfl
    have t2 : q2.tag = .H22 := hq2 ▸ rfl
    have ne : q1 ≠ q2 := fun e => by rw [e, t2] at t1; cases t1
    by_cases x1 : q = q1
    · subst x1; rw [lookup_cons_ne ne]; simp [sf12, t1]
    by_cases x2 : q = q2
    · subst x2; rw [lookup_cons_ne x1]; simp [sf12, t2]
    simp only [lookup_cons_ne x1, lookup_cons_ne x2, h.gh]
    split
    · rename_i k
      rw [lookup_app, (lookup_eq_none_iff' (c := C.sfQ3 _ _ a3)).2 fun a hm => ?_]; · rfl
      have := t3 _ _ _ hm
      simp [sf12, show q.tag = _ from this] at k
    · rfl
  · simp only [sfFin, List.cons_append, List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | he
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (t3 _ _ _ he))
    · exact h.tag e he
  · simp only [sfFin, List.cons_append, List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | he
    · cases ht
    · cases ht
    · obtain ⟨⟨b, i⟩, hm, rfl⟩ := List.mem_map.1 he
      obtain ⟨rfl, rfl⟩ := hlast b i hm ha
      dsimp only at ha
      have hT := ((admissible_iff hP _).1 ha).2
      have hδ : sufδ a3 = ((a3.getLastD 0).setWidth C.P.lam).setWidth _ := ite_eq_left ha
      refine ⟨_, List.mem_cons_self, sufSig0 a3 _, ite_eq_left ha, rfl, ?_, iv, uh, rc.com, a1, a2, _, _, e1, e2, ?_,
        List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · exact openingOk_pad _ (hδ ▸ hl) hT
      · rw [hδ] at e3 hl
        rw [← openedKeys_pad iv _ hl hT] at e3; exact e3
    · obtain ⟨r, hr, σ, b1, b2, b3, iv, uh, com, c1, c2, vt, a0, g4, gu, gc, m1, m2, x⟩ := h.src e he ht ha
      have up : ∀ y, ∀ z ∈ st.prog, z ∈ (C.sfFin pk mu a1 a2 a3 ω y st).2.prog := fun y z hz =>
        List.mem_append_right _ hz
      exact ⟨r, List.mem_cons_of_mem _ hr, σ, b1, b2, b3, iv, uh, com, c1, c2, vt, a0, g4, gu, gc,
        up _ _ m1, up _ _ m2, x⟩

theorem sfG_or (hP : ParamsOK C.P) (pk q) {st : QSt C} {c E} (h : SfInv H st c E) :
    (QProg.ofProg (C.sfOr pk q st) : QProg (FRO C.P.M) C.P.M d _).AllLogG H c E
      fun r c' E' => SfInv H r.2 c' E' := by
  have tr : ∀ {α} (p : Prog C.O α), All (fun _ => True) p := fun p => all_of_forall (fun _ => trivial) p
  cases q with
  | ro q =>
    simp only [sfOr, QProg.ofProg_bind, sfG_bind]
    exact sfG_mono (sfG_run st (tr _) E h.log) fun _ _ _ x => x.1 ▸ h.ext x.2.1 x.2.2.1
  | sign msg =>
    simp only [sfOr, sfSign, QProg.ofProg_bind, sfG_bind]
    refine sfG_mono (sfG_run st (tr _) E h.log) fun mu c1 _ ⟨e, l1, s1, _⟩ => ?_
    subst e
    refine sfG_mono (sfG_run st (sampleUntil_last _) _ l1) fun a3 c2 _ ⟨e, l2, s2, hl, _⟩ => ?_
    subst e
    refine sfG_mono (sfG_run st (sf_all_coins _) _ l2) fun ω c3 _ ⟨e, l3, s3, hn, _⟩ => ?_
    subst e
    refine sfG_mono (sfG_run st (tr _) _ l3) fun y c4 _ ⟨e, l4, s4, _, hb⟩ => ?_
    subst e
    intro a1 a2
    exact (h.ext l4 fun e he => s4 e (s3 e (s2 e (s1 e he)))).fin hP pk mu a1 a2 hn hl (hb (sf_noCoin_rest _ _ _))

theorem sfG_sim (hP : ParamsOK C.P) (pk) {α} (B : QProg C.WSig C.P.M d α) {st : QSt C} {c E}
    (h : SfInv H st c E) :
    (B.simulate (C.sfOr pk) C.sfOv st).AllLogG H c E fun r c' E' => SfInv H r.2 c' E' := by
  induction B generalizing st c E with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i h
  | query q k ih =>
    simp only [QProg.simulate, sfG_bind]
    exact sfG_mono (sfG_or hP pk q h) fun r _ _ x => ih r.1 x
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun r => ih r h
  | qquery x put _ k ih => exact ih h

end Ctx
end Faest
