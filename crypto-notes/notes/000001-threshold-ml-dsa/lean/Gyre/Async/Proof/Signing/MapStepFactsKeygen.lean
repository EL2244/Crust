import Gyre.Async.Proof.Model.WholeGameMem
import Gyre.Async.Proof.Signing.StageRows
import Gyre.Async.Statement.Plan.Use
set_option linter.unusedSectionVars false
namespace Gyre.Async.Checks
open Gyre.Async.Opening
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {x : Proc P A} {s : Sid P A} {st : Step} {j : ℕ} {pf : Proof P A}

theorem calc_proved {au : P → Signed P A → Bool} {a : Calc P A} {r : Res P A} (h : c.actCalc .none au x a = some r)
    (hp : .proved s st 1 j pf ∈ r.facts) :
    (∃ sh, .joined s j sh ∈ x.mem) ∧ (j ∈ s.members → .got s j (.check st pf) ∈ r.facts) := by
  cases a
  all_goals simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
    Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
    Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Basic.none_apply,
    Bool.false_or, Bool.false_eq_true, if_false, Bool.and_eq_true] at h
  case check s' st' =>
    obtain ⟨y, hy, pub, -, dg, -, -, rfl⟩ := h
    obtain ⟨⟩ := (List.mem_cons.1 hp).resolve_right proved_not_toAll
    exact ⟨⟨y.2, (live_spec hy).2⟩, fun hj => List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hj, if_pos rfl⟩)⟩
  all_goals
    exfalso
    repeat' (first | subst h | obtain ⟨_, h⟩ := h)
    simp only [List.mem_cons, List.mem_append, List.cons_append, List.mem_map, List.mem_ite_nil_left,
      List.mem_ite_nil_right, List.not_mem_nil, proved_not_toAll, reduceCtorEq, false_or, or_false, and_false,
      exists_false, Fact.proved.injEq, OfNat.one_ne_ofNat, false_and] at hp
  all_goals
    first
      | (split_ifs at hp <;> simp [proved_not_toAll] at hp)
      | (obtain ⟨k, -, hp⟩ := hp; split_ifs at hp)

theorem proved_got (hG : c.Good) : ∀ σ, c.From .none σ → ∀ (a : ℕ) x, σ.procs[a]? = some x →
    ∀ s st j pf, .proved s st 1 j pf ∈ x.mem → .got s j (.check st pf) ∈ x.mem := by
  refine Basic.reach_inductF c .none (fun _ hs a x hx => by simp [hs.1] at hx) ?_
  intro σ σ' act hσ ih hs a x' hx' s st j pf hf
  cases hn : σ.procs[a]? with
  | none =>
    rw [(Basic.step_new hs hn hx').2.2.1] at hf
    cases hf
  | some x =>
    rcases Basic.step_row hs hn hx' with rfl | ⟨_, _, rfl⟩ | ⟨_, fs, rfl, hA⟩ | ⟨w, e, _, _, _, rfl⟩
    · exact ih a _ hn _ _ _ _ hf
    · exact ih a x hn _ _ _ _ hf
    · rcases List.mem_append.1 hf with k | k
      · refine List.mem_append_left _ ?_
        have take : ∀ {q m}, .proved s st 1 j pf ∉ c.take .none (c.auth σ) x q m := fun {q m} k => by
          cases m with
          | frame fr => rcases Basic.takeFrame_kinds _ k with ⟨H, e⟩ | e <;> cases e
          | give s j v => cases (Output.takeGive_mem k).1
          | obj q' b => simp [Ctx.take] at k
        cases act with
        | approve b t =>
          obtain ⟨-, -, rfl⟩ := hA
          simp at k
        | loc b l =>
          obtain ⟨-, r, hr, rfl⟩ := hA
          have hk := Basic.act_kinds hr _ k
          rcases l with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | (_ | _ | _ | _ | _) | _ | _ | _ | _ <;>
            try (exfalso; simp [Basic.actKinds, Basic.dealKinds, Basic.outKinds, Basic.factKind] at hk; done)
          obtain ⟨⟨sh, hj⟩, h2⟩ := calc_proved (au := c.auth σ) hr k
          exact h2 (Dealing.joined_member (Dealing.inv_reachF hG hσ) (List.mem_of_getElem? hn) hj)
        | arrive b idx =>
          obtain ⟨-, g, -, -, rfl⟩ := hA
          exact absurd k take
        | inject b q g =>
          obtain ⟨-, -, rfl⟩ := hA
          exact absurd k take
        | _ => exact hA.elim
      · exact List.mem_append_right _ (ih a x hn _ _ _ _ k)
    · exact ih a x hn _ _ _ _ hf

theorem mem_inv (c : Ctx K A P) : ∀ σ, c.From .none σ → ∀ x ∈ σ.procs, Whole.Mem.Inv c x.mem := by
  refine Basic.reach_inductF c .none (fun _ hs x hx => by simp [hs.1] at hx) fun σ σ' act _ I h x' hx' => ?_
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
  cases hn : σ.procs[a]? with
  | none =>
    rw [(Basic.step_new h hn ha).2.2.1]
    exact ⟨by simp, by simp⟩
  | some x =>
    have hM := I x (List.mem_of_getElem? hn)
    rcases Basic.step_row h hn ha with rfl | ⟨_, _, rfl⟩ | ⟨_, fs, rfl, hA⟩ | ⟨w, e, _, _, _, rfl⟩
    · exact hM
    · exact hM
    · cases act with
      | approve b t =>
        obtain ⟨-, -, rfl⟩ := hA
        exact hM.add (List.forall_mem_singleton.2 trivial) fun _ _ _ k => by simp at k
      | loc b l =>
        obtain ⟨-, r, hr, rfl⟩ := hA
        exact Whole.Mem.act_ok hM hr
      | arrive b idx =>
        obtain ⟨-, g, -, -, rfl⟩ := hA
        exact Whole.Mem.take_ok hM
      | inject b q g =>
        obtain ⟨-, -, rfl⟩ := hA
        exact Whole.Mem.take_ok hM
      | _ => exact hA.elim
    · exact hM

variable (hG : c.Good) (hR : c.From .none σ)
include hG hR

theorem held_deal {D : Stmts P A} (h : σ.Had (.held (.deal s 1 D))) : σ.Joined s ∧ c.committeeOk s.committee = true ∧
    2 * s.f + 1 ≤ (Ctx.counted .none s 1 D).length ∧ Plan.Allowed s (c.shape .none s 1 D) := by
  obtain ⟨x, hx, k⟩ := h
  have hL := (Basic.loc_reachF c σ hR x hx).1
  obtain ⟨s', k', e, ⟨j, sh, hj⟩, ⟨ht, hset, -⟩, -⟩ := hL _ (hL _ k).1
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨⟨-, -, hm⟩, hr⟩ := (Dealing.inv_reachF hG hR).facts x hx _ k s 1 D rfl
  have hf : 2 * s.f + 1 ≤ s.t := (Basic.committeeOk_spec hr).2.2.1.2.1
  refine ⟨⟨j, sh, x, hx, hj⟩, hr, hf.trans ht, ?_⟩
  simp only [memberSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hset
  obtain ⟨hnd, hsub⟩ := hset
  have hmem : s.members.Nodup := List.Nodup.filter _ (List.nodup_range' (s := 1) (n := s.n))
  have h1 : (Ctx.counted Faults.none s 1 D).length ≤ s.m := List.length_filterMap_le _ _
  have h2 : D.length ≤ s.m := by simpa [Sid.m] using (List.subperm_of_subset hnd hsub).length_le
  have h3 : ∀ p, Ctx.sayers s D p ≤ D.length := fun p => by
    have := (List.subperm_of_subset (l₂ := D.map (·.1))
      (hmem.filter fun h => D.any fun z => decide (z.1 = h) && p z.2) fun j hj => by
        obtain ⟨z, hz, e⟩ := List.any_eq_true.1 (List.mem_filter.1 hj).2
        exact List.mem_map.2 ⟨z, hz, of_decide_eq_true (Bool.and_eq_true_iff.1 e).1⟩).length_le
    simpa [Ctx.sayers] using this
  obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos (l := Ctx.counted Faults.none s 1 D) (lt_of_lt_of_le (by omega) ht)
  have h4 : s.t ≤ D.length :=
    (Dealing.countedAt_spec (Dealing.counted_mem hd).2).2.elim (fun h => hm.trans (h.trans (h3 _))) fun h => h.trans (h3 _)
  have e : eta s (Ctx.counted Faults.none s 1 D) = (Ctx.counted Faults.none s 1 D).length - s.f := by
    unfold eta
    rfl
  rw [Ctx.shape, yieldOf_none, e]
  exact Plan.allowed_of_counts (by omega) ⟨ht, h1⟩ ⟨h4, h2⟩

theorem one_digest {dg dg' : Digest P A} (h : σ.Had (.digestHeld dg)) (h' : σ.Had (.digestHeld dg'))
    (e1 : dg.sid = dg'.sid) (e2 : dg.st = dg'.st) : dg = dg' :=
  (c.always_oneDigestF c.always_oneProcessF c.always_joinedOkF hG σ hR).1 dg dg' h h' e1 e2

variable (hN : c.NoLuck σ)
include hN

theorem used_presc {pub : Pub P A} (h : σ.Had (.used s st 1 pub)) : c.Prescribed .none σ s st pub :=
  ((Ctx.noLuck_usedPrescribedF (Rows.rowsF c) hG σ hR hN s st 1 pub h).resolve_right fun k => absurd k.1 (by decide)).2

theorem one_proof {pf' : Proof P A} (h : σ.Had (.proved s st 1 j pf) ∨ σ.Had (.proofHeld s st 1 j pf))
    (h' : σ.Had (.proved s st 1 j pf') ∨ σ.Had (.proofHeld s st 1 j pf')) : pf = pf' := by
  have H := Rows.premises hG hR hN
  rcases h with h | h <;> rcases h' with h' | h'
  · exact proved_unique H.inv H.oneProc h h'
  · obtain ⟨-, -, -, -, -, hh⟩ := proved_position H.inv h
    exact proved_unique H.inv H.oneProc h (held_proved H.inv h' hh)
  · obtain ⟨-, -, -, -, -, hh⟩ := proved_position H.inv h'
    exact proved_unique H.inv H.oneProc (held_proved H.inv h hh) h'
  · exact H.oneProof.1 _ _ _ _ _ _ h h'

theorem proved_check {pub : Pub P A} (hu : σ.Had (.used s st 1 pub)) (hp : σ.Had (.proved s st 1 j pf)) :
    c.honest s j = true ∧ j ∈ s.members ∧ ∃ dg, σ.Had (.digestHeld dg) ∧ dg.sid = s ∧ dg.st = st ∧
      pf = c.checkOn .none s pub st j dg (c.truePt s j) := by
  have H := Rows.premises hG hR hN
  obtain ⟨x, hx, k, sh, hj, hh⟩ := proved_position H.inv hp
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨-, -, -, ⟨pub', dg, p1, p2, p3, -, p5, p6⟩, -⟩ :=
    H.inv.facts x hx _ (proved_got hG σ hR a x ha _ _ _ _ k) rfl hh
  obtain rfl := presc_unique hG H.oneDec p1.1 (used_presc hG hR hN hu)
  exact ⟨hh, Dealing.joined_member (Dealing.inv_reachF hG hR) hx hj, dg, p2, p3, p5, p6⟩

theorem held_check {pub : Pub P A} (hu : σ.Had (.used s st 1 pub)) (hp : σ.Had (.proofHeld s st 1 j pf)) :
    j ∈ s.members ∧ (c.shapeOn .none s pub).proved = true ∧
      (∃ dg, σ.Had (.digestHeld dg) ∧ dg.sid = s ∧ dg.st = st ∧ pf.dg = some dg) ∧
      (c.honest s j = true → σ.Had (.proved s st 1 j pf)) := by
  have H := Rows.premises hG hR hN
  have hv := held_proved H.inv hp
  obtain ⟨x, hx, k⟩ := hp
  have k1 : .proofEchoed s st 1 j pf ∈ x.mem := H.inv.facts x hx _ k
  obtain ⟨k2, pub', p1, p2⟩ := H.inv.facts x hx _ k1
  obtain rfl := presc_unique hG H.oneDec p1.one.1 (used_presc hG hR hN hu)
  have M := mem_inv c σ hR x hx
  obtain ⟨-, -, dg, d1, d2, d3, d4⟩ := (M.ok _ k1).1 rfl
  refine ⟨?_, p2, ⟨dg, ⟨x, hx, d2⟩, d3, d4, d1⟩, hv⟩
  rcases M.ok _ k2 trivial with ⟨sh, hj, -⟩ | ⟨hj, -⟩
  · exact Dealing.joined_member (Dealing.inv_reachF hG hR) hx hj
  · exact hj
end Gyre.Async.Checks
