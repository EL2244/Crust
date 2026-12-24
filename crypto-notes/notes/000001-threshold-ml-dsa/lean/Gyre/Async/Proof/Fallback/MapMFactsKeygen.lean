import Gyre.Async.Proof.Fallback.StageOwn
import Gyre.Async.Proof.Signing.MapStepFactsKeygen
set_option linter.unusedSectionVars false
namespace Gyre.Async.Checks
open Gyre.Async.Opening
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {x : Proc P A} {s : Sid P A} {st st' : Step} {j : ℕ} {pf : Proof P A}
variable {pub pub' : Pub P A}

theorem mulSend_proved {salts : List ℕ} {r : Res P A} (h : c.actMulSend .none x s st salts = some r)
    (hp : .proved s st 2 j pf ∈ r.facts) : ∃ sh pub, c.live x s = some (j, sh) ∧ c.gate .none x s st 2 = some pub ∧
      .used s st 2 pub ∈ r.facts ∧ pf = c.proofOn .none s pub st j (c.myPt x s) salts := by
  simp only [Ctx.actMulSend, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨y, hy, pub, hg, -, rfl⟩ := h
  rcases List.mem_cons.1 hp with e | hp
  · cases e
  rcases List.mem_cons.1 hp with e | hp
  · obtain ⟨-, -, -, rfl, rfl⟩ := Fact.proved.inj e
    exact ⟨y.2, pub, hy, hg, List.mem_cons_self, rfl⟩
  · exfalso
    split_ifs at hp <;> simp [proved_not_toAll] at hp
theorem proved_two (hG : c.Good) (hR : c.From .none σ) : c.NoLuck σ → ∀ s st j pf, σ.Had (.proved s st 2 j pf) →
    ∃ pub salts, σ.Had (.used s st 2 pub) ∧ pf = c.proofOn .none s pub st j (c.truePt s j) salts := by
  induction hR with
  | refl h => exact fun _ _ _ _ _ ⟨x, hx, _⟩ => by simp [h.1] at hx
  | @tail σ σ' hab hstep ih =>
    rintro hN s st j pf ⟨x', hx', hy⟩
    obtain ⟨act, hs⟩ := hstep
    have hN0 := Basic.noLuck_step hs hN
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx'
    rcases Basic.mem_origin hs hi hy with ⟨x, hx, k⟩ | ⟨x, fs, hx, hA, k⟩
    · obtain ⟨pub, salts, h1, h2⟩ := ih hN0 s st j pf ⟨x, List.mem_of_getElem? hx, k⟩
      exact ⟨pub, salts, Basic.had_step hs h1, h2⟩
    · have hx0 := (Basic.running_some.1 hx).1
      have take : ∀ {q m}, .proved s st 2 j pf ∉ c.take .none (c.auth σ) x q m := fun {q m} k => by
        cases m with
        | frame fr => rcases Basic.takeFrame_kinds _ k with ⟨H, e⟩ | e <;> cases e
        | give s j v => cases (Output.takeGive_mem k).1
        | obj q' b => simp [Ctx.take] at k
      cases act with
      | approve b t =>
        obtain ⟨-, -, rfl⟩ := hA
        simp at k
      | loc b l =>
        obtain ⟨rfl, r, hr, rfl⟩ := hA
        obtain ⟨a, rfl⟩ := Rows.arith_of_kind (Basic.act_kinds hr _ k) (by simp [Basic.factKind])
        obtain ⟨sh, salts, rfl, -, -⟩ := Rows.calc_beside (au := c.auth σ) hr _ k rfl
        obtain ⟨sh', pub, hl, hg, hu, rfl⟩ := mulSend_proved hr k
        have hm := List.mem_of_getElem? hx0
        have H := Rows.premises hG hab hN0
        refine ⟨pub, salts, ?_, proofOn_congr (used_agree H hm (Basic.live_some hl).2 (gate_used H hm hg)) ..⟩
        obtain ⟨x0, r0, k1, k2, rfl⟩ := Basic.step_loc hs
        rw [hx] at k1
        cases k1
        rw [hr] at k2
        cases k2
        exact ⟨_, List.mem_set (List.getElem?_eq_some_iff.1 hx0).1 _, List.mem_append_left _ hu⟩
      | arrive b idx =>
        obtain ⟨-, g, -, -, rfl⟩ := hA
        exact absurd k take
      | inject b q g =>
        obtain ⟨-, -, rfl⟩ := hA
        exact absurd k take
      | _ => exact hA.elim
theorem proofOn_salts (pt) (salts : List ℕ) {g : ℕ → ℕ}
    (h : (c.proofOn .none s pub st j pt salts).hashes.map (·.2) = s.positions.map g) :
    c.proofOn .none s pub st j pt salts = c.proofOn .none s pub st j pt (s.positions.map g) := by
  have e : ∀ l ∈ s.positions, salts.getD (l - 1) 0 = (s.positions.map g).getD (l - 1) 0 := fun l hl => by
    simp only [Ctx.proofOn, Ctx.mkProof, List.map_map] at h
    have h1 : salts.getD (l - 1) 0 = g l := List.map_inj_left.1 h l hl
    have h2 := List.mem_range'_1.1 hl
    rw [h1, List.getD_eq_getElem _ _ (by simp only [Sid.positions, List.length_map, List.length_range']; omega)]
    simp only [Sid.positions, List.getElem_map, List.getElem_range', one_mul]
    congr 1
    omega
  have e2 (v : ℕ → List A) : (s.positions.map fun l => (v l, salts.getD (l - 1) 0)) =
      s.positions.map fun l => (v l, (s.positions.map g).getD (l - 1) 0) := List.map_congr_left fun l hl => by rw [e l hl]
  simp only [Ctx.proofOn, Ctx.mkProof, e2]
theorem dealsM_unique (hD : σ.OneDecision) (h : c.PrescribedM .none σ s st pub) (h' : c.PrescribedM .none σ s st' pub') :
    pub.deals = pub'.deals := by
  have l := readsM_length h.2.2
  have l' := readsM_length h'.2.2
  have tk : ∀ k, k ≤ pub.deals.length → k ≤ pub'.deals.length → pub.deals.take k = pub'.deals.take k := by
    intro k h1 h2
    apply List.ext_getElem (by simp only [List.length_take]; omega)
    intro i k1 k2
    simp only [List.length_take] at k1 k2
    simp only [List.getElem_take]
    exact deals_compat hD h.2.1 h'.2.1 (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
  rw [← tk 2 (by split_ifs at l <;> omega) (by split_ifs at l' <;> omega), ← l] at l'
  have es := tk _ (le_refl _) l'.ge
  rwa [List.take_length, List.take_of_length_le l'.le] at es
theorem held_count (hR : c.From .none σ) {b : ℕ} {D : Stmts P A} (h : σ.Had (.held (.deal s b D))) :
    s.t ≤ (Ctx.counted .none s b D).length := by
  obtain ⟨x, hx, k⟩ := h
  have hL := (Basic.loc_reachF c σ hR x hx).1
  obtain ⟨s', k', e, -, ⟨ht, -⟩, -⟩ := hL _ (hL _ k).1
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
  exact ht

variable (hG : c.Good) (hR : c.From .none σ) (hN : c.NoLuck σ)
include hG hR hN
theorem used_prescM (h : σ.Had (.used s st 2 pub)) : c.PrescribedM .none σ s st pub :=
  ((Ctx.noLuck_usedPrescribedF (Rows.rowsF c) hG σ hR hN s st 2 pub h).resolve_left fun k => absurd k.1 (by decide)).2
theorem one_proof_run {run : ℕ} {pf' : Proof P A} (h : σ.Had (.proved s st run j pf) ∨ σ.Had (.proofHeld s st run j pf))
    (h' : σ.Had (.proved s st run j pf') ∨ σ.Had (.proofHeld s st run j pf')) : pf = pf' := by
  have H := Rows.premises hG hR hN
  rcases h with h | h <;> rcases h' with h' | h'
  · exact proved_unique H.inv H.oneProc h h'
  · obtain ⟨-, -, -, -, -, hh⟩ := proved_position H.inv h
    exact proved_unique H.inv H.oneProc h (held_proved H.inv h' hh)
  · obtain ⟨-, -, -, -, -, hh⟩ := proved_position H.inv h'
    exact proved_unique H.inv H.oneProc (held_proved H.inv h hh) h'
  · exact H.oneProof.1 _ _ _ _ _ _ h h'
theorem proved_true_two (hu : σ.Had (.used s st 2 pub)) (hp : σ.Had (.proved s st 2 j pf)) :
    c.honest s j = true ∧ j ∈ s.members ∧ ∃ salts, pf = c.proofOn .none s pub st j (c.truePt s j) salts := by
  have H := Rows.premises hG hR hN
  obtain ⟨x, hx, -, sh, hj, hh⟩ := proved_position H.inv hp
  obtain ⟨pub', salts, h1, h2⟩ := proved_two hG hR hN s st j pf hp
  obtain rfl := prescM_unique hG H.oneDec (used_prescM hG hR hN h1) (used_prescM hG hR hN hu)
  exact ⟨hh, Dealing.joined_member (Dealing.inv_reachF hG hR) hx hj, salts, h2⟩
theorem held_two (hp : σ.Had (.proofHeld s st 2 j pf)) :
    j ∈ s.members ∧ (c.honest s j = true → σ.Had (.proved s st 2 j pf)) := by
  have H := Rows.premises hG hR hN
  refine ⟨?_, held_proved H.inv hp⟩
  obtain ⟨x, hx, k⟩ := hp
  have k1 : .proofEchoed s st 2 j pf ∈ x.mem := H.inv.facts x hx _ k
  obtain ⟨k2, -⟩ := H.inv.facts x hx _ k1
  rcases (mem_inv c σ hR x hx).ok _ k2 trivial with ⟨sh, hj, -⟩ | ⟨hj, -⟩
  · exact Dealing.joined_member (Dealing.inv_reachF hG hR) hx hj
  · exact hj
end Gyre.Async.Checks
