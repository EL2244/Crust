import Gyre.Async.Proof.Model.HidingLuck
import Gyre.Async.Proof.Signing.StageRows
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rows
open Gyre.Async.Basic Gyre.Async.Opening
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ σ' : State P A} {act : Act P A}

def NoLuckOff (c : Ctx K A P) (σ : State P A) : Prop :=
  (∀ s b sts, σ.Had (.echoed (.deal s b sts)) → ∀ d ∈ Ctx.counted Faults.none s b sts, ¬ c.Lucky s d.1 d.2) ∧
  (∀ dg, σ.Had (.tookSums dg) → ¬ c.LuckySums dg) ∧
  (∀ s st j pf, σ.Had (.tookCheck s st j pf) → ¬ c.LuckyCheck s st j pf) ∧
  ∀ s st j k Ds pf xs, σ.Had (.took s st j k Ds pf xs) → c.honest s j = false → ¬ c.LuckyVec s st j k Ds pf xs

theorem calc_king {au : P → Signed P A → Bool} {x : Proc P A} {a : Calc P A} {r : Res P A}
    (h : c.actCalc Faults.none au x a = some r) {s : Sid P A} {st : Step} {j k : ℕ} {Ds : List (Stmts P A)}
    {pf : Proof P A} {xs : List A} (hm : .took s st j k Ds pf xs ∈ r.facts) :
    ∃ sh pub m, c.live x s = some (k, sh) ∧ c.mulOn Faults.none x s st 2 = some pub ∧ pub.deals = Ds ∧
      c.takeVec Faults.none x s st k Ds m j = some (pf, xs) := by
  have no : ∀ {s' : Sid P A} {i : ℕ} {pay : ℕ → Pay P A}, Fact.took s st j k Ds pf xs ∉ toAll s' i pay := by
    intro s' i pay hz
    obtain ⟨l, -, e⟩ := List.mem_map.1 hz
    split at e <;> cases e
  cases a
  case mulKing s' st' js m =>
    simp only [Ctx.actCalc, Ctx.actMulKing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq] at h
    obtain ⟨y, hy, pub, hp, zs, hz, -, rfl⟩ := h
    simp only [List.mem_cons, List.mem_append, List.mem_map, no, or_false, reduceCtorEq, false_or,
      Fact.took.injEq] at hm
    obtain ⟨z, hzs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
    exact ⟨y.2, pub, m, hy, hp, rfl, (takes_spec hz).1 z hzs⟩
  all_goals
    exfalso
    simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
      Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
      Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec,
      Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    repeat' (first
      | (subst h)
      | (obtain rfl := Option.some.inj h)
      | (split at h)
      | (obtain ⟨_, _, h⟩ := h)
      | (obtain ⟨_, h⟩ := h)
      | (cases h))
    all_goals simp [no, ite_eq_iff] at hm

theorem took_origin (h : c.step Faults.none act σ = some σ') {s : Sid P A} {st : Step} {j k : ℕ}
    {Ds : List (Stmts P A)} {pf : Proof P A} {xs : List A} (ht : σ'.Had (.took s st j k Ds pf xs)) :
    σ.Had (.took s st j k Ds pf xs) ∨ ∃ (a : ℕ) (x : Proc P A) (sh : Share A) (pub : Pub P A) (m : ℕ), σ.procs[a]? = some x ∧
      c.live x s = some (k, sh) ∧ c.mulOn Faults.none x s st 2 = some pub ∧ pub.deals = Ds ∧
      c.takeVec Faults.none x s st k Ds m j = some (pf, xs) := by
  obtain ⟨x', hx', hj⟩ := ht
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hx'
  rcases mem_origin h ha hj with ⟨x, hx, hm⟩ | ⟨x, fs, hx, hA, hm⟩
  · exact .inl ⟨x, List.mem_of_getElem? hx, hm⟩
  · have hx0 := (running_some.1 hx).1
    cases act with
    | approve a0 t =>
      obtain ⟨-, -, rfl⟩ := hA
      simp at hm
    | loc a0 b =>
      obtain ⟨-, r, hr, rfl⟩ := hA
      have hk := act_kinds hr _ hm
      cases b with
      | arith b =>
        obtain ⟨sh, pub, m, k⟩ := calc_king (show c.actCalc Faults.none (c.auth σ) x b = some r from hr) hm
        exact .inr ⟨a, x, sh, pub, m, hx0, k⟩
      | deal a => cases a <;> simp [factKind, actKinds, dealKinds] at hk
      | out a => cases a <;> simp [factKind, actKinds, outKinds] at hk
      | _ => simp [factKind, actKinds] at hk
    | arrive a0 idx =>
      obtain ⟨-, m, -, -, rfl⟩ := hA
      simpa [factKind] using take_kinds _ hm
    | inject a0 q m =>
      obtain ⟨-, -, rfl⟩ := hA
      simpa [factKind] using take_kinds _ hm
    | start => exact hA.elim
    | stop => exact hA.elim
    | read => exact hA.elim

theorem honest_take (H : Premises c σ) {a : ℕ} {x : Proc P A} (hx : σ.procs[a]? = some x) {s : Sid P A} {st : Step}
    {j k m : ℕ} {sh : Share A} {pub : Pub P A} {pf : Proof P A} {xs : List A} (hl : c.live x s = some (k, sh))
    (hp : c.mulOn Faults.none x s st 2 = some pub) (ht : c.takeVec Faults.none x s st k pub.deals m j = some (pf, xs))
    (hj : c.honest s j = true) : ¬ c.LuckyVec s st j k pub.deals pf xs := by
  rintro ⟨vals, hv, -, -, -, -, -, -, hne⟩
  have hk := (live_spec hl).2
  have hM := (mulOn_run H (List.mem_of_getElem? hx) hk hp).1.two
  obtain ⟨⟨salt, hg, -⟩, -⟩ := takeVec_spec ht
  obtain ⟨pub', hp', e⟩ := got_true H hx hk hg rfl hj
  rw [prescM_unique H.good H.oneDec hp' hM] at e
  have hT := (mulTrue_of_presc hM.1).1
  rw [deal_first] at hT
  obtain rfl : vals = pub.vals := Hiding.mulTrue_vals c (Hiding.preReadsPre_of_good c H.good) hv hT
  exact hne (view_mul hM.2.1 hM.1.2 ▸ e)

theorem noLuck_of_off (hG : c.Good) (hR : c.From Faults.none σ) (hN : NoLuckOff c σ) : c.NoLuck σ := by
  induction hR with
  | refl h => exact ⟨hN.1, hN.2.1, hN.2.2.1, fun _ _ _ _ _ _ _ ⟨x, hx, _⟩ => by simp [h.1] at hx⟩
  | @tail a b hab hstep ih =>
    obtain ⟨act, hact⟩ := hstep
    have hNa := ih ⟨fun _ _ _ hH => hN.1 _ _ _ (had_step hact hH), fun _ hH => hN.2.1 _ (had_step hact hH),
      fun _ _ _ _ hH => hN.2.2.1 _ _ _ _ (had_step hact hH),
      fun _ _ _ _ _ _ _ hH => hN.2.2.2 _ _ _ _ _ _ _ (had_step hact hH)⟩
    refine ⟨hN.1, hN.2.1, hN.2.2.1, fun s st j k Ds pf xs ht => ?_⟩
    cases hj : c.honest s j
    · exact hN.2.2.2 s st j k Ds pf xs ht hj
    · rcases took_origin hact ht with h | ⟨i, x, sh, pub, m, hx, hl, hp, rfl, hv⟩
      · exact hNa.2.2.2 s st j k Ds pf xs h
      · exact honest_take (premises hG hab hNa) hx hl hp hv hj
end Gyre.Async.Rows
