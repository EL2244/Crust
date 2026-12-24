import Gyre.Async.Proof.Fallback.StageOwn
import Gyre.Async.Quantum.Proof.Hashed.KeepVals
open Gyre.Async.Dealing Gyre.Async.Rename
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Lifts
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Hashed.Keep
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
structure Pull (c : Ctx K A P) (σ : State P A) : Prop where
  one : σ.OneProcess
  position : ∀ x ∈ σ.procs, ∀ s j sh, .joined s j sh ∈ x.mem →
    Mv.position x.party s = j ∧ j ∈ s.members ∧ c.committeeOk s.committee = true ∧ c.honest s j = true
  net : ∀ y ∈ σ.net, c.cor y.p = false
  source : ∀ x ∈ σ.procs, ∀ s h pay, .got s h pay ∈ x.mem → pay ≠ .hello → c.honest s h = true →
    (∃ sh, .joined s h sh ∈ x.mem) ∨ ∃ w ∈ σ.procs, (∃ sh, .joined s h sh ∈ w.mem) ∧ ∃ l sh, .joined s l sh ∈ x.mem ∧ .made s l pay ∈ w.mem
  held : ∀ x ∈ σ.procs, ∀ s st run j pf, .proofHeld s st run j pf ∈ x.mem →
    (∃ pay, Opening.proves pay = some (st, run, pf) ∧ .got s j pay ∈ x.mem) ∧ (c.honest s j = true → σ.Had (.proved s st run j pf))
  counted : ∀ x ∈ σ.procs, ∀ s b i H, countedHere .none x s b i = some H → c.committeeOk s.committee = true ∧
    (c.honest s i = true → 1 ≤ i → Dealing.Dealt σ s i H)
  first : ∀ x ∈ σ.procs, ∀ s i H, .first s i H ∈ x.mem → ∃ j sh, .joined s j sh ∈ x.mem
  once : ∀ x ∈ σ.procs, ∀ s i H H', .first s i H ∈ x.mem → .first s i H' ∈ x.mem → H.b = H'.b → H = H'
  failed : ∀ x ∈ σ.procs, ∀ s b i q, .failed s b i q ∈ x.mem → c.honest s i = false
  sender : ∀ x ∈ σ.procs, ∀ s h pay, .got s h pay ∈ x.mem → h ≠ 0 ∧ ∃ j sh, .joined s j sh ∈ x.mem
  sized : ∀ x ∈ σ.procs, ∀ s j sh, .joined s j sh ∈ x.mem →
    (s.hd.kind ≠ .sign → c.committeeOk s.hd.target = true) ∧ s.t ≤ s.m ∧ s.m ≤ s.t + s.a
theorem got_position (c : Ctx K A P) : ∀ σ, c.Reachable .none σ → ∀ (a : ℕ) x, σ.procs[a]? = some x → ∀ s h pay,
    .got s h pay ∈ x.mem → h ≠ 0 ∧ ∃ j sh, .joined s j sh ∈ x.mem := by
  refine Basic.reach_induct c .none (fun _ _ h => nomatch h) fun σ σ' act hr I h a x' hx' s i pay hz => ?_
  have nz {q} (e : s.party i = some q) : i ≠ 0 := by have := (mem_positions.1 (party_position e)).1; omega
  cases hx : σ.procs[a]? with
  | none => rw [(Basic.step_new h hx hx').2.2.1] at hz; cases hz
  | some x =>
    rcases Basic.step_row h hx hx' with rfl | ⟨-, -, rfl⟩ | ⟨-, fs, rfl, hA⟩ | ⟨w, e, -, -, -, rfl⟩
    · exact I a _ hx s i pay hz
    · exact I a x hx s i pay hz
    · suffices i ≠ 0 ∧ ∃ j sh, Fact.joined s j sh ∈ x.mem from
        this.imp_right fun k => k.imp fun _ k => k.imp fun _ k => List.mem_append_right _ k
      rcases List.mem_append.1 hz with hz | hz
      · have take : ∀ {q m}, fs = c.take .none (c.auth σ) x q m → i ≠ 0 ∧ ∃ j sh, Fact.joined s j sh ∈ x.mem := fun e => by
          obtain ⟨-, -, -, -, -, ⟨y, hy, -⟩, k, -⟩ := Basic.take_got (e ▸ hz)
          exact ⟨nz (of_decide_eq_true k), _, _, (Basic.live_some hy).2⟩
        cases act with
        | approve b t => rw [hA.2.2, List.mem_singleton] at hz; cases hz
        | loc b l =>
          obtain ⟨-, r, hr', rfl⟩ := hA
          obtain ⟨y, hy, rfl⟩ := Basic.act_got_own hr' hz
          exact ⟨nz (Basic.party_positionIn ((Basic.loc_reach c _ hr _ (List.mem_of_getElem? hx)).1 _ (Basic.live_some hy).2).1),
            _, _, (Basic.live_some hy).2⟩
        | arrive b idx => exact hA.2.elim fun _ e => take e.2.2
        | inject b q m => exact take hA.2.2
        | _ => exact hA.elim
      · exact I a x hx s i pay hz
    · exact I a x hx s i pay hz
variable {O : Opn P A} {c c' : Ctx K A P} {σ : State P A} {x : Proc P A}
theorem mem_fact [Inj O] {y : Fact P A} : O.fact x.party y ∈ (O.proc x).mem ↔ y ∈ x.mem :=
  List.mem_map_of_injective (fact_inj x.party)
theorem proc_of {w : Proc P A} (h : w ∈ (O.state σ).procs) : ∃ x ∈ σ.procs, w = O.proc x :=
  (List.mem_map.1 h).imp fun _ e => ⟨e.1, e.2.symm⟩
theorem proves_pay {s j pay st run pf} (h : Opening.proves (O.pay s j pay) = some (st, run, O.pf s st run j pf)) [Inj O] :
    Opening.proves pay = some (st, run, pf) := by
  cases pay <;> simp only [Opn.pay, Opening.proves, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h ⊢
  all_goals obtain ⟨rfl, rfl, h⟩ := h; exact ⟨rfl, rfl, pf_inj _ _ _ _ h⟩
theorem pull (R : O.Rel c c') (hG : c'.Good) (hr : c'.Reachable .none (O.state σ)) : Pull c σ := by
  have := inj_of R
  have hF : c'.From .none (O.state σ) := by
    generalize O.state σ = z at hr
    induction hr with
    | refl => exact .refl ⟨rfl, rfl, fun _ h => nomatch h⟩
    | tail _ hs ih => exact .tail ih hs
  have I := Dealing.inv_reach hG hr
  have inP {x} (hx : x ∈ σ.procs) : O.proc x ∈ (O.state σ).procs := List.mem_map_of_mem hx
  have hon : c'.honest = c.honest := by rw [R.same]; rfl
  have cor : c'.cor = c.cor := by rw [R.same]; rfl
  have ros : c'.committeeOk = c.committeeOk := by rw [R.same]; rfl
  have posn : ∀ x ∈ σ.procs, ∀ s j sh, .joined s j sh ∈ x.mem →
      Mv.position x.party s = j ∧ j ∈ s.members ∧ c.committeeOk s.committee = true ∧ c.honest s j = true := fun x hx s j sh h => by
    have h1 := (Basic.loc_reach c' _ hr _ (inP hx)).1 _ (mem_fact.2 h)
    have h2 := I.facts _ (inP hx) _ (mem_fact.2 h)
    refine ⟨congrArg (·.getD 0) h1.1, List.mem_filter.2 ⟨party_position h2.1, by rw [h2.2.2.2.1]; rfl⟩, ros ▸ h2.2.1, ?_⟩
    have := I.honest _ (inP hx)
    rw [cor] at this
    simp only [Ctx.honest, h2.1, Option.any_some]
    exact (Bool.not_eq_true' _).mpr this
  refine ⟨fun a b x y hx hy s j sh j' sh' h1 h2 => Basic.oneProcess_of c' hr a b (O.proc x) (O.proc y)
      (by simp [Opn.state, hx]) (by simp [Opn.state, hy]) s j sh j' sh' (mem_fact.2 h1) (mem_fact.2 h2), posn, fun y hy => ?_,
    fun x hx s h pay hg hp hh => ?_, fun x hx s st run j pf hm => ⟨?_, fun hj => ?_⟩, fun x hx s b i H hc => ?_, fun x hx s i H hm => ?_,
    fun x hx s i H H' h1 h2 e => hd_inj ((I.once _ (inP hx)).1 s i _ _ (mem_fact.2 h1) (mem_fact.2 h2) e),
    fun x hx s b i q hm => ?_, fun x hx s h pay hm => ?_, fun x hx s j sh hm => ?_⟩
  · obtain ⟨w, hw, hp, -⟩ := Basic.net_reach c' _ hr ⟨y.pid, y.p, (y.x.1, O.msg y.x.2)⟩ (List.mem_map_of_mem hy)
    exact cor ▸ (hp ▸ I.honest w (List.mem_of_getElem? hw) : c'.cor y.p = false)
  · rcases Basic.frame_sourceF c' hF (inP hx) (mem_fact.2 hg) (fun e => hp (pay_inj s h (e.trans rfl))) (hon ▸ hh) with
      ⟨sh, h1⟩ | ⟨w, hw, -, ⟨sh, h1⟩, l, sh', h2, h3⟩
    · exact .inl ⟨sh, (mem_fact (y := .joined ..)).1 h1⟩
    · obtain ⟨w, hw', rfl⟩ := proc_of hw
      clear hw
      rename' hw' => hw
      have h1 := (mem_fact (y := .joined ..)).1 h1
      refine .inr ⟨w, hw, ⟨sh, h1⟩, l, sh', (mem_fact (y := .joined ..)).1 h2, (mem_fact (O := O)).1 ?_⟩
      simp only [Opn.fact, (posn w hw s h sh h1).1]
      exact h3
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (inP hx)
    obtain ⟨pay, h1, h2⟩ := Rows.kept_from _ hF i _ hi _ (mem_fact.2 hm)
    obtain ⟨y, hy, e⟩ := List.mem_map.1 h2
    cases y <;> simp only [Opn.fact, reduceCtorEq, Fact.got.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨_, proves_pay h1, hy⟩
  · obtain ⟨w, hw, h⟩ := Rows.held_made hF ⟨_, inP hx, mem_fact.2 hm⟩ (hon ▸ hj)
    obtain ⟨w, hw', rfl⟩ := proc_of hw
    clear hw
    rename' hw' => hw
    exact ⟨w, hw, (mem_fact (y := .proved ..)).1 h⟩
  · have h1 : countedHere .none (O.proc x) s b i = some (O.hd H) := by rw [countedHere_proc, hc]; rfl
    obtain ⟨sts, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨h4, h5⟩ := I.facts _ (inP hx) _ (Dealing.gateDeal_mem h2) s b sts rfl
    refine ⟨ros ▸ h5, fun hi h1 => ?_⟩
    obtain ⟨w, hw, ks, sh, h6, h7⟩ := Dealing.counted_dealt I h4 h5 h1 h3 (hon ▸ hi)
    obtain ⟨w, hw', rfl⟩ := proc_of hw
    clear hw
    rename' hw' => hw
    exact ⟨w, hw, ks, sh, (mem_fact (y := .joined ..)).1 h6, (mem_fact (y := .dealt ..)).1 h7⟩
  · obtain ⟨⟨j, sh, h, -⟩, -⟩ := I.facts _ (inP hx) _ (mem_fact.2 hm)
    exact ⟨j, sh, (mem_fact (y := .joined ..)).1 h⟩
  · exact hon ▸ Dealing.failed_corrupt I (inP hx) (decide_eq_true (mem_fact.2 hm)) fun σ' h => c'.always_oneDecision hG σ' h
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (inP hx)
    obtain ⟨h1, j, sh, h2⟩ := got_position c' _ hr n _ hn _ _ _ (mem_fact.2 hm)
    exact ⟨h1, j, sh, (mem_fact (y := .joined ..)).1 h2⟩
  · obtain ⟨-, h2, h3, -⟩ := c'.always_joinedOk hG _ hr s ⟨j, sh, _, inP hx, mem_fact.2 hm⟩
    exact ⟨ros ▸ h2, (Basic.openOk_spec h3).2.2⟩
end Gyre.Async.Hashed.Lifts
