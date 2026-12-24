import Mathlib
import Gyre.Async.Proof.Signing.From
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rows
open Gyre.Async.Basic Gyre.Async.Opening
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {au : P → Signed P A → Bool} {x : Proc P A} {a : Calc P A} {r : Res P A}

def Beside (c : Ctx K A P) (x : Proc P A) (a : Calc P A) (r : Res P A) : Fact P A → Prop
  | .proofHeld s st run j pf => x.firstProof s st run j = some pf
  | .made s _ pay => ∀ st run pf, proves pay = some (st, run, pf) → ∃ j sh, c.live x s = some (j, sh) ∧ .proved s st run j pf ∈ r.facts
  | .got s j pay => ∀ st run pf, proves pay = some (st, run, pf) → .proved s st run j pf ∈ r.facts
  | .proved s st run j pf => run = 2 → ∃ sh salts, a = .mulSend s st salts ∧ c.live x s = some (j, sh) ∧
      pf.hashes.map (·.2) = s.positions.map fun k => salts.getD (k - 1) 0
  | _ => True
theorem beside_toAll {s : Sid P A} {j : ℕ} {pay : ℕ → Pay P A} (h : ∀ l, proves (pay l) = none) :
    ∀ y ∈ toAll s j pay, Beside c x a r y := fun y hy => by
  obtain ⟨l, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := Basic.mem_toAll hy <;> intro st run pf e <;> rw [h] at e <;> cases e
theorem beside_proof {s : Sid P A} {y : ℕ × Share A} {pay : Pay P A} {st run pf} (hy : c.live x s = some y)
    (h : proves pay = some (st, run, pf)) (hm : .proved s st run y.1 pf ∈ r.facts) :
    ∀ z ∈ toAll s y.1 fun _ => pay, Beside c x a r z := fun z hz => by
  obtain ⟨l, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := Basic.mem_toAll hz <;> intro st' run' pf' e <;> rw [h] at e <;> cases e
  · exact hm
  · exact ⟨y.1, y.2, hy, hm⟩
theorem calc_beside (h : c.actCalc Faults.none au x a = some r) : ∀ y ∈ r.facts, Beside c x a r y := by
  cases a
  case check s st =>
    simp only [Ctx.actCalc, Ctx.actCheck, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨y, hy, pub, -, dg, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨nofun, beside_proof hy rfl List.mem_cons_self⟩
  case mulSend s st salts =>
    simp only [Ctx.actCalc, Ctx.actMulSend, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨y, hy, pub, -, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨fun _ => ⟨y.2, salts, rfl, hy, by
      simp only [Ctx.mkProof, List.map_map]; rfl⟩, fun z hz => ?_⟩⟩
    by_cases h0 : c.stepVals Faults.none s pub st (c.myPt x s) = []
    · rw [if_pos h0] at hz
      rw [List.mem_singleton.1 (List.mem_ite_nil_right.1 hz).2]; trivial
    · rw [if_neg h0] at hz
      exact (List.mem_append.1 hz).elim (beside_toAll (fun _ => rfl) z)
        (beside_proof hy rfl (List.mem_cons_of_mem _ List.mem_cons_self) z)
  case proofHold s st run j =>
    simp only [Ctx.actCalc, Ctx.actProofHold, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨y, -, pf, hpf, -, rfl⟩ := h
    exact fun z hz => by rw [List.mem_singleton.1 hz]; exact hpf
  all_goals
    simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
      Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actTake, Ctx.actFallback,
      Ctx.actProofEcho, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
      Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    repeat' (first
      | (subst h)
      | (obtain rfl := Option.some.inj h)
      | (split at h)
      | (obtain ⟨_, _, h⟩ := h)
      | (obtain ⟨_, h⟩ := h)
      | (cases h))
    all_goals
      simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.not_mem_nil,
        false_imp_iff, implies_true, and_true]
    all_goals
      repeat' (first | trivial | exact beside_toAll fun _ => rfl | constructor | intro _ | split)

theorem arith_of_kind {b : Local P A} {n : ℕ} (h : n ∈ actKinds b) (hn : n = 24 ∨ n = 108 ∨ n = 208 ∨ n = 17) :
    ∃ a, b = .arith a := by
  cases b with
  | deal a => cases a <;> simp [actKinds, dealKinds] at h <;> omega
  | out a => cases a <;> simp [actKinds, outKinds] at h <;> omega
  | arith a => exact ⟨a, rfl⟩
  | _ => simp [actKinds] at h; omega
theorem kind_of_proves {pay : Pay P A} {z} (h : proves pay = some z) : payKind pay = 8 := by
  cases pay <;> first | rfl | cases h

def Kept (x : Proc P A) : Fact P A → Prop
  | .proofHeld s st run j pf => ∃ pay, proves pay = some (st, run, pf) ∧ .got s j pay ∈ x.mem
  | .made s _ pay => ∀ st run pf, proves pay = some (st, run, pf) →
      ∃ j sh, .joined s j sh ∈ x.mem ∧ .proved s st run j pf ∈ x.mem
  | .got s j pay => ∀ st run pf, proves pay = some (st, run, pf) →
      .proved s st run j pf ∈ x.mem ∨ ∃ i sh, i ≠ j ∧ .joined s i sh ∈ x.mem
  | _ => True
theorem Kept.mono {x' : Proc P A} (hm : ∀ y ∈ x.mem, y ∈ x'.mem) {y : Fact P A} (h : Kept x y) : Kept x' y := by
  cases y <;> try trivial
  · exact fun st run pf e => (h st run pf e).imp fun j ⟨sh, h1, h2⟩ => ⟨sh, hm _ h1, hm _ h2⟩
  · exact fun st run pf e => (h st run pf e).imp (hm _) fun ⟨i, sh, h1, h2⟩ => ⟨i, sh, h1, hm _ h2⟩
  · exact h.imp fun _ ⟨h1, h2⟩ => ⟨h1, hm _ h2⟩
theorem firstProof_got {s : Sid P A} {st run j pf} (h : x.firstProof s st run j = some pf) :
    ∃ pay, proves pay = some (st, run, pf) ∧ .got s j pay ∈ x.mem := by
  obtain ⟨pay, hp, e⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hm, hn⟩ := frame_mem hp
  refine ⟨pay, ?_, hm⟩
  split_ifs at hn <;> cases pay <;> simp_all [Pay.name, proves]
theorem take_kept {q : P} {m : Msg P A} : ∀ y ∈ c.take Faults.none au x q m, Kept x y := by
  intro y hy
  cases m with
  | frame fr =>
    rcases takeFrame_kinds y hy with ⟨H, rfl⟩ | rfl
    · trivial
    · intro st run pf _
      simp only [Ctx.take, Ctx.takeFrame] at hy
      split at hy
      · rename_i hc
        simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨z, hz, -, hne⟩, -⟩, -⟩ := hc
        exact Or.inr ⟨z.1, z.2, hne.symm, (live_some hz).2⟩
      · cases hy
  | give s j v => rw [(Output.takeGive_mem hy).1]; trivial
  | obj q' b => simp [Ctx.take] at hy
theorem kept_from : ∀ σ, c.From Faults.none σ → ∀ (i : ℕ) x, σ.procs[i]? = some x → ∀ y ∈ x.mem, Kept x y := by
  refine reach_inductF c Faults.none (fun _ hs i x hx => by simp [hs.1] at hx) ?_
  intro σ σ' act _ ih hs i x' hx' y hy
  have later : ∀ {x : Proc P A}, σ.procs[i]? = some x → ∀ y ∈ x.mem, y ∈ x'.mem := fun hx y hy => by
    obtain ⟨x'', k1, k2⟩ := step_later hs hx
    rw [hx'] at k1
    cases k1
    exact k2.mem y hy
  rcases mem_origin hs hx' hy with ⟨x, hx, k⟩ | ⟨x, fs, hx, hA, k⟩
  · exact (ih i x hx y k).mono (later hx)
  · have hx0 := (running_some.1 hx).1
    cases act with
    | approve a0 t =>
      obtain ⟨-, -, rfl⟩ := hA
      rw [List.mem_singleton.1 k]
      trivial
    | loc a0 b =>
      obtain ⟨rfl, r, hr, rfl⟩ := hA
      have hk := act_kinds hr _ k
      have new : ∀ z ∈ r.facts, z ∈ x'.mem := fun z hz => by
        obtain ⟨x0, r0, k1, k2, rfl⟩ := step_loc hs
        rw [hx] at k1
        cases k1
        rw [hr] at k2
        cases k2
        have hlt : a0 < σ.procs.length := (List.getElem?_eq_some_iff.1 hx0).1
        simp only [State.add, List.getElem?_set_self hlt, Option.some.injEq] at hx'
        rw [← hx']
        exact List.mem_append_left _ hz
      cases y <;> try trivial
      · intro st run pf e
        obtain ⟨a, rfl⟩ := arith_of_kind hk (by simp [factKind, kind_of_proves e])
        obtain ⟨j, sh, h1, h2⟩ := calc_beside (au := c.auth σ) hr _ k st run pf e
        exact ⟨j, sh, later hx0 _ (live_some h1).2, new _ h2⟩
      · intro st run pf e
        obtain ⟨a, rfl⟩ := arith_of_kind hk (by simp [factKind, kind_of_proves e])
        exact Or.inl (new _ (calc_beside (au := c.auth σ) hr _ k st run pf e))
      · obtain ⟨a, rfl⟩ := arith_of_kind hk (by simp [factKind])
        exact (firstProof_got (calc_beside (au := c.auth σ) hr _ k)).imp fun _ ⟨h1, h2⟩ => ⟨h1, later hx0 _ h2⟩
    | arrive a0 idx =>
      obtain ⟨-, m, -, -, rfl⟩ := hA
      exact (take_kept y k).mono (later hx0)
    | inject a0 q m =>
      obtain ⟨-, -, rfl⟩ := hA
      exact (take_kept y k).mono (later hx0)
    | _ => exact hA.elim
theorem got_made (hR : c.From Faults.none σ) (hx : x ∈ σ.procs) {s : Sid P A} {j : ℕ} {pay : Pay P A} {st run pf}
    (hg : .got s j pay ∈ x.mem) (hp : proves pay = some (st, run, pf)) (hj : c.honest s j = true) :
    σ.Had (.proved s st run j pf) := by
  have kept : ∀ w ∈ σ.procs, ∀ y ∈ w.mem, Kept w y := fun w hw => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hw
    exact kept_from σ hR i w hi
  rcases frame_sourceF c hR hx hg (by rintro rfl; cases hp) hj with ⟨sh, h1⟩ | ⟨w, hw, -, ⟨sh, h1⟩, l, -, -, h2⟩
  · rcases kept x hx _ hg st run pf hp with h | ⟨i, sh', hne, h2⟩
    · exact ⟨x, hx, h⟩
    · exact absurd ((loc_reachF c σ hR x hx).2.joined s _ _ _ _ h2 h1).1 hne
  · obtain ⟨i, sh', h3, h4⟩ := kept w hw _ h2 st run pf hp
    obtain ⟨rfl, -⟩ := (loc_reachF c σ hR w hw).2.joined s _ _ _ _ h3 h1
    exact ⟨w, hw, h4⟩
theorem held_made (hR : c.From Faults.none σ) {s : Sid P A} {st run j pf} (hp : σ.Had (.proofHeld s st run j pf))
    (hj : c.honest s j = true) : σ.Had (.proved s st run j pf) := by
  obtain ⟨x, hx, hm⟩ := hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨pay, h1, h2⟩ := kept_from σ hR i x hi _ hm
  exact got_made hR hx h2 h1 hj
end Gyre.Async.Rows
