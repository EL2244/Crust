import Model.AR.CutDefs
import Model.AR.BnA
import Model.AR.FmB
/-! The planned answers that a corruption reveals. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {p : Party} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {o : Shown} {w : IW}

theorem cut_fill {e : Sl} {ω : Om} {v : Big} (h : Has e ω v) : fillO e ω (blank e v) = v := by
  obtain ⟨a, b, d, f⟩ := v
  cases e <;> simp only [fillO, blank, Prod.mk.injEq, true_and, and_true] <;> exact funext h
theorem cut_learn : ∀ (l : List ((Nat × Id) × GK K × Sl)) (z : RW K),
    (∀ e ∈ l, e.2.1 ∈ z.used ∧ ∃ a, look z.Γ e.2.1 = some a ∧ look σ.rest e.2.1 = some (blank e.2.2 a) ∧
      Has e.2.2 ((look o.1 e.1).getD zeroOm) a) →
    Tri c No (.ret ()) (eachM (fun e : (Nat × Id) × GK K × Sl => match look σ.rest e.2.1 with
      | some z => learn e.2.1 (fillO e.2.2 ((look o.1 e.1).getD zeroOm) z) | none => .fail) l) x z
      fun _ y _ v => y = x ∧ v = { z with known := v.known } ∧ ∀ k, k ∈ v.known ↔ k ∈ z.known ∨ k ∈ l.map (·.2.1)
  | [], z, _ => Tri.ret ⟨rfl, rfl, fun k => by simp⟩
  | e :: l, z, h => by
    obtain ⟨a1, a, a2, a3, a4⟩ := h e List.mem_cons_self
    unfold eachM; rw [a3]; dsimp only; rw [cut_fill a4]
    refine Tri.bindR (Tri.learnR a1 a2) fun _ v q => ?_
    subst q
    refine Tri.bindR (cut_learn l _ fun d hd => h d (List.mem_cons_of_mem _ hd)) fun _ v ⟨q1, q2⟩ => Tri.ret ⟨rfl, by rw [q1], fun k => ?_⟩
    rw [q2]; simp only [List.mem_cons, List.map_cons]; grind
theorem cut_plans (h : Same x z) (U : Setup) : plansOf U σ z.x.1 p = plansOf U σ x.1 p := by
  unfold plansOf planS kix planB planD; rw [bn_name h]
theorem cut_slot {b : ISt K} {ρ : Rec K} {e} (he : e ∈ planB b ρ) : ∃ a, e.2 = .b ρ.P.i a := by
  unfold planB at he; split at he
  · rw [List.mem_singleton.1 he]; exact ⟨_, rfl⟩
  · split at he
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 he; exact ⟨_, rfl⟩
    · cases he
theorem cut_hon (h : c.U.Can p) : ¬ Corrupted c.U p := fun q => by
  have := h.2.1; unfold Corrupted AX.Cor at q; rw [q] at this; cases this
/-- The slice of place j holds a pinned group. -/
theorem cut_has {cur} (I : Inv0 c cur s x σ z) (C : CorOut c p s x σ z.w o w) {P u ρ} (co : Core c s x P u ρ) {ω q t}
    (e : z.w.2.2.2[σ.num ρ.rid]? = some (some (c.U.par P.hd, ω, q, t))) {a v j} (pn : Pinned q a) (h : Has a ω v)
    (hn : ∀ b ∈ a.ends, b ∈ (c.U.par P.hd).hon (c.U.par P.hd).places) (hj : j ∈ a.ends) (hp : partyAt P.hd j = p) :
    Has a ((look o.1 (σ.num ρ.rid, j)).getD zeroOm) v := by
  obtain ⟨-, r2, _, _, r3, -⟩ := (I.says co).rid
  refine (C.eng _ _ _ _ ω q t r3 r2 e).2 a v j pn h hn hj hp co.static.ok fun k d => ?_
  have := co.static.admit.2.2.2
  rw [k] at this
  have := this.2.1
  rw [d] at this; exact Nat.lt_irrefl _ this
theorem cut_plan_ok (I : Inv c none s x σ z) (hp : c.U.Can p) (C : CorOut c p s x σ z.w o w) : ∀ e ∈ plansOf c.U σ x.1 p,
    e.2.1 ∈ z.used ∧ ∃ a, look z.Γ e.2.1 = some a ∧ look σ.rest e.2.1 = some (blank e.2.2 a) ∧ Has e.2.2 ((look o.1 e.1).getD zeroOm) a := by
  intro e he
  have I0 := I.toInv0
  rcases List.mem_append.1 he with he | he
  · obtain ⟨Q, hQ, he⟩ := List.mem_flatMap.1 he
    obtain ⟨d, hd, he⟩ := List.mem_filterMap.1 he
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 he
    have j1 := List.mem_of_find?_eq_some hj
    have j2 : partyAt Q.hd j = p := by have := List.find?_some hj; exact of_decide_eq_true this
    obtain ⟨P, u, ρ, co, -, eQ⟩ := I.two Q hQ
    have r1 : Q.rid = some ρ.rid := by rw [eQ]; exact (I0.says co).rid.1
    have eh : Q.hd = P.hd := by rw [eQ]; rfl
    have ei : Q.i = P.i := by rw [eQ]; rfl
    simp only [r1, Option.getD_some] at hd ⊢
    obtain ⟨-, ω, q, t, en, pins, pl⟩ := I.eng Q _ ⟨hQ, r1⟩
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨a1, v, a2, a3, a4⟩ := pl d hd
      obtain ⟨y, y1, y2, y3, y4, y5⟩ := planS_slot I0.ground hQ hd
      have pn := pins y y2 y3 y4 y5
      rw [eh] at en j2 y3 y4
      refine ⟨a1, v, a2, a4, cut_has I0 C co en ?_ a3 ?_ j1 j2⟩
      · rcases y1 with y1 | y1 <;> rw [y1] <;> exact pn
      · rcases y1 with y1 | y1 <;> rw [y1] <;> intro b hb <;> simp only [Sl.ends, List.mem_cons, List.not_mem_nil, or_false] at hb <;>
          rcases hb with rfl | rfl <;> assumption
    · cases bl : look σ.blk (ρ.rid, Q.i) with
      | none => rw [bl] at hd; cases hd
      | some l =>
        rw [bl] at hd
        obtain ⟨⟨P', m', ρ', ⟨⟨_, rg⟩, -⟩, -, b3, -, rfl⟩, all⟩ := I.blk _ _ _ bl
        obtain ⟨a1, pb, v, a2, a3, a4⟩ := all _ _ _ _ en d hd
        obtain ⟨a, ea⟩ := cut_slot hd
        obtain ⟨_, co'⟩ := rg.sent.core'
        have e1 : ρ'.P.i = P.i := by rw [(I0.says co').entry, ← ei, ← b3]; rfl
        rw [e1] at ea; rw [eh] at en j2; rw [ei] at pb
        refine ⟨a1, v, a2, a4, cut_has I0 C co en (by rw [ea]; exact pb) a3 ?_ j1 j2⟩
        rw [ea]; intro b hb; rw [List.mem_singleton.1 hb]; exact tw_mem_hon.2 ⟨co.static.place, co.static.hon⟩
  · obtain ⟨⟨n, ρ⟩, g1, he⟩ := List.mem_flatMap.1 he
    replace g1 : look σ.recs n = some ρ := mem_firsts.1 g1
    dsimp only at he
    split at he
    case isFalse => cases he
    rename_i g
    obtain ⟨g2, g3, g4⟩ := g
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    obtain ⟨P, m, hs, rg⟩ := (I.recs n ρ g1).resolve_right fun q => cut_hon hp (g2 ▸ q.2)
    obtain ⟨_, co⟩ := rg.sent.core'
    obtain ⟨m', hm⟩ := Option.isSome_iff_exists.1 g4
    obtain ⟨P', hs', ρ', rg'⟩ := (I.true_msg n m' hm).resolve_right (rg.name ▸ I0.base.not_gone co rg.sealed)
    obtain rfl : ρ' = ρ := Option.some.inj (rg'.entry.symm.trans g1)
    obtain ⟨rfl, rfl, -⟩ := I0.base.one_rec rg.sent rg'.sent
    obtain ⟨a1, all⟩ := I.wides P m ρ' ⟨⟨hs, rg.name ▸ rg⟩, rg.name ▸ hm⟩ g3 d hd
    obtain ⟨Q, hQ, -, q2, -, -, q5, -⟩ := rg.anc
    have sy := I0.says co
    obtain ⟨-, ω, q, t, en, -⟩ := I.eng Q ρ'.rid ⟨hQ, q5.trans sy.rid.1⟩
    rw [q2] at en
    obtain ⟨pb, v, a2, a3, a4⟩ := all _ _ _ _ en
    obtain ⟨a, ea⟩ := cut_slot hd
    have e1 : ρ'.P.i = P.i := by rw [sy.entry]; rfl
    have e2 : ρ'.P.p = P.p := by rw [sy.entry]; rfl
    dsimp only
    rw [e1] at ea ⊢
    refine ⟨a1, v, a2, a4, cut_has I0 C co en (by rw [ea]; exact pb) a3 ?_ (by rw [ea]; exact List.mem_singleton.2 rfl)
      (co.static.party.symm.trans (e2.symm.trans g2))⟩
    rw [ea]; intro b hb; rw [List.mem_singleton.1 hb]; exact tw_mem_hon.2 ⟨co.static.place, co.static.hon⟩
theorem cut_teach {c' : Cx} (I : Inv c none s x σ z) (hp : c.U.Can p) (C : CorOut c p s x σ z.w o w) :
    Tri c' No (.ret ()) (teachO σ o (plansOf c.U σ z.x.1 p)) x { z with w := w } fun _ y _ v =>
      y = x ∧ Taught c p s x σ z v ∧ v.w = w := by
  unfold teachO; rw [cut_plans I.same]
  refine Tri.bindR (cut_learn _ _ (cut_plan_ok (z := z) I hp C)) fun _ v ⟨q1, q2⟩ => Tri.ret ⟨rfl, ⟨?_, by rw [q1]; exact ⟨rfl, rfl⟩,
    fun k h => (q2 k).2 (.inl h), fun e h => (q2 _).2 (.inr (List.mem_map_of_mem h)), fun k h => ?_⟩, by rw [q1]⟩
  · have S := I.same
    rw [q1]; exact ⟨S.tau.trans C.rest.2.1.symm, S.rest, S.pend, S.fail, S.gamE, S.early⟩
  · rcases (q2 k).1 h with h | h
    · exact .inl h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact .inr (.inl (cut_plan_ok I hp C e he).1)

end E2E.AR
