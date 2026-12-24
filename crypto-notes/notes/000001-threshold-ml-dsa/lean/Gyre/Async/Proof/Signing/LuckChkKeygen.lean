import Gyre.Async.Proof.Model.LuckCheck
import Gyre.Async.Proof.Signing.From
import Gyre.Async.Proof.Signing.StageInside
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Luck.Own
open Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Hiding
open scoped Classical
variable {K L A P : Type} [CommRing K] [Field L] [Fintype L] [DecidableEq L] [CommRing A] [Algebra K A] [Algebra L A]
  [DecidableEq A] [DecidableEq P]
variable (c : Ctx K A P) (s : Sid P A) (st : Step) (j : ℕ) (dg : Digest P A) (vals : List (Step × List A))

def x : Wire → A := c.wires Faults.none s (Chk.pub dg vals) (c.truePt s j)
def xb (t : ℕ) : A := evL (x c s j dg vals) (digestWeights c (some dg) t • (tripleAt (listOf c s (Chk.η c s dg) vals st) t).1)
def yb (t : ℕ) : A := evL (x c s j dg vals) (tripleAt (listOf c s (Chk.η c s dg) vals st) t).2.1
def S0 (u : A) : A := evL (x c s j dg vals) (chkSum c s (Chk.η c s dg) (Chk.pub dg vals) st j (some dg) u)
def shown (mk : ℕ → Wire) (v : List A) (n : ℕ) : A := x c s j dg vals (mk n) + v.getD n 0
variable {m : ℕ} (u : A) (mk : ℕ → Wire) (v : List A) (r : Fin m → L)
def Round (k : Fin m) (z : L) : Prop := ∃ vals, c.MulTrue s dg.deal st vals ∧
  pS (half c) m (S0 c s st j dg vals u) (fun _ => shown c s j dg vals mk v) k r ≠
    tS m (xb c s st j dg vals) (yb c s st j dg vals) k r ∧
  pS (half c) m (S0 c s st j dg vals u) (fun _ => shown c s j dg vals mk v) (k + 1) (Function.update r k z) =
    tS m (xb c s st j dg vals) (yb c s st j dg vals) (k + 1) (Function.update r k z)
def End (ζ : L) : Prop := ∃ vals, c.MulTrue s dg.deal st vals ∧
  pS (half c) m (S0 c s st j dg vals u) (fun _ => shown c s j dg vals mk v) m r ≠
    tS m (xb c s st j dg vals) (yb c s st j dg vals) m r ∧
  Meets (half c) m (xb c s st j dg vals) (yb c s st j dg vals) (S0 c s st j dg vals u)
    (fun _ => shown c s j dg vals mk v) (x c s j dg vals (mk (2 * m + 2))) (x c s j dg vals (mk (2 * m + 3))) r ζ
variable {c}

theorem round_card (hR : PreReadsPre c) (h2 : 2 * half c = 1) (k : Fin m) :
    (Finset.univ.filter (Round c s st j dg u mk v r k)).card ≤ 2 := by
  by_cases h : ∃ vals, c.MulTrue s dg.deal st vals
  · obtain ⟨vals, hv⟩ := h
    refine le_trans (Deal.card_mono fun z hz => ?_) (round_call (x := xb c s st j dg vals) (y := yb c s st j dg vals)
      (S0 := S0 c s st j dg vals u) (g := fun _ => shown c s j dg vals mk v) h2 (fun _ _ _ _ _ => ⟨rfl, rfl⟩) k r)
    obtain ⟨vals', hv', hz⟩ := hz
    obtain rfl := mulTrue_vals c hR hv hv'
    exact hz
  · rw [Finset.filter_eq_empty_iff.2 fun z _ hz => h (hz.imp fun _ e => e.1)]
    simp

theorem end_card (hR : PreReadsPre c) (h2 : 2 * half c = 1) : (Finset.univ.filter (End c s st j dg u mk v r)).card ≤ 2 := by
  by_cases h : ∃ vals, c.MulTrue s dg.deal st vals
  · obtain ⟨vals, hv⟩ := h
    refine le_trans (Deal.card_mono fun z hz => ?_) (end_call (x := xb c s st j dg vals) (y := yb c s st j dg vals)
      (S0 := S0 c s st j dg vals u) (g := fun _ => shown c s j dg vals mk v) h2 (x c s j dg vals (mk (2 * m + 2)))
      (x c s j dg vals (mk (2 * m + 3))) r)
    obtain ⟨vals', hv', hz⟩ := hz
    obtain rfl := mulTrue_vals c hR hv hv'
    exact hz
  · rw [Finset.filter_eq_empty_iff.2 fun z _ hz => h (hz.imp fun _ e => e.1)]
    simp

variable {s st j dg u mk v r}
theorem Round.reads {v' : List A} {r' : Fin m → L} {k : Fin m} {z : L} (h : Round c s st j dg u mk v r k z)
    (hr : ∀ b : Fin m, b.1 < k.1 → r b = r' b) (hv : ∀ n < 2 * k.1 + 2, v.getD n 0 = v'.getD n 0) :
    Round c s st j dg u mk v' r' k z := by
  obtain ⟨vals, hm, h1, h3⟩ := h
  have hup : ∀ b : Fin m, b.1 < k.1 + 1 → Function.update r k z b = Function.update r' k z b := by
    intro b hb
    by_cases hbk : b = k
    · subst hbk
      simp
    · rw [Function.update_of_ne hbk, Function.update_of_ne hbk]
      exact hr b (by have : b.1 ≠ k.1 := fun e => hbk (Fin.ext e); omega)
  have hd : ∀ i ≤ k.1 + 1, ∀ q q' : Fin m → L, (∀ b : Fin m, b.1 < i → q b = q' b) →
      pS (half c) m (S0 c s st j dg vals u) (fun _ => shown c s j dg vals mk v) i q =
        pS (half c) m (S0 c s st j dg vals u) (fun _ => shown c s j dg vals mk v') i q' := by
    intro i hi q q' hq
    simp only [pS]
    rw [Deal.sumAfter_point _ m _ _ i (q' := lift (A := A) q') fun b hb => by simp only [lift]; rw [hq b hb]]
    exact Deal.sumAfter_values _ m _ i fun n hn => by simp only [shown]; rw [hv n (by omega)]
  rw [hd k (by omega) r r' hr, tS_local k r r' hr] at h1
  rw [hd (k + 1) le_rfl _ _ hup, tS_local (k + 1) _ _ hup] at h3
  exact ⟨vals, hm, h1, h3⟩

theorem lucky_calls {hs : List (List A × ℕ)} {ts : List A} {ζ : L} {c' : Ctx K A P} {cm cf} (hc : c' = chkSwap c cm cf)
    (hlen : ∀ vals k, st = .pre k → (c.circ.prods s (Chk.η c s dg) vals k).length ≤ 2 ^ m)
    (hf : ∀ vals e y, (cf s (Chk.η c s dg) (Chk.pub dg vals) st j ⟨some dg, hs, ts, v⟩ e).ev y = ends (half c) m (lift r)
      (algebraMap L A ζ) (fun t => evL y (digestWeights c (some dg) t • (tripleAt (listOf c s (Chk.η c s dg) vals st) t).1))
      (fun t => evL y (tripleAt (listOf c s (Chk.η c s dg) vals st) t).2.1)
      (evL y (chkSum c s (Chk.η c s dg) (Chk.pub dg vals) st j (some dg) (ts.headD 0)))
      (fun n => y (mk n) + v.getD n 0) (y (mk (2 * m + 2))) (y (mk (2 * m + 3))) e)
    (hL : c'.LuckyCheck s st j ⟨some dg, hs, ts, v⟩) :
    (∃ k, Round c s st j dg (ts.headD 0) mk v r k (r k)) ∨ End c s st j dg (ts.headD 0) mk v r ζ := by
  subst hc
  obtain ⟨dg', vals, hdg, -, -, hmul, -, hmeet, hne⟩ := hL
  cases hdg
  have hm : c.MulTrue s dg.deal st vals := mulTrue_of_same (needsOn_swap _ _ _) (stepVals_swap _ _ _)
    (truePt_swap _ _ _) (mode_swap _ _ _) (shape_swap _ _ _) hmul
  rw [chkOn_swap, truePt_swap] at hne
  have hM : Meets (half c) m (xb c s st j dg vals) (yb c s st j dg vals) (S0 c s st j dg vals (ts.headD 0))
      (fun _ => shown c s j dg vals mk v) (x c s j dg vals (mk (2 * m + 2))) (x c s j dg vals (mk (2 * m + 3))) r ζ := by
    simp only [Ctx.endsOn, if_true, Ctx.chkEnds] at hmeet
    rw [shapeOn_one, shape_swap, endsMeet_range, wires_swap, truePt_swap] at hmeet
    have e := hf vals
    simp only [Chk.η, Chk.pub] at e
    rw [e, e, e] at hmeet
    exact hmeet
  have hS : S0 c s st j dg vals (ts.headD 0) ≠ ∑ t ∈ Finset.range (2 ^ m), xb c s st j dg vals t * yb c s st j dg vals t := by
    obtain ⟨k, rfl⟩ := pre_of_mul _ hm.2.2
    intro heq
    apply hne
    have e := chkSum_diff c s (Chk.η c s dg) (Chk.pub dg vals) k j dg (ts.headD 0) (x c s j dg vals) hm.2.2 (hlen vals k rfl)
    have e3 : S0 c s (.pre k) j dg vals (ts.headD 0) - ∑ t ∈ Finset.range (2 ^ m),
        xb c s (.pre k) j dg vals t * yb c s (.pre k) j dg vals t = 0 := by rw [heq, sub_self]
    simp only [Ctx.chkOn, Ctx.stepVals, shapeOn_one]
    exact sub_eq_zero.1 (e.symm.trans e3)
  rcases first_lucky hS _ _ r ζ hM with ⟨k, h1, h3⟩ | h
  · exact Or.inl ⟨k, vals, hm, h1, by rwa [Function.update_eq_self]⟩
  · exact Or.inr ⟨vals, hm, h⟩

theorem luckySums_dig {cm cf} {n : ℕ} {θ : Fin n → L} (hw : ∀ v, c.digestW dg v = algebraMap L A (digestWeight n θ v))
    (h : (chkSwap c cm cf).LuckySums dg) : (withDigest c n θ).LuckySums dg := by
  obtain ⟨vals, hm, h⟩ := h
  have hm : c.MulTrue dg.sid dg.deal dg.st vals := mulTrue_of_same (needsOn_swap _ _ _) (stepVals_swap _ _ _)
    (truePt_swap _ _ _) (mode_swap _ _ _) (shape_swap _ _ _) hm
  refine ⟨vals, mulTrue_of_same (needsOn_dig c n θ).symm (stepVals_dig c n θ).symm (truePt_dig c n θ).symm
    (mode_dig c n θ).symm (shape_dig c n θ).symm hm, ?_⟩
  rw [stepVals_swap, truePt_swap, show (chkSwap c cm cf).digestW dg = (withDigest c n θ).digestW dg from funext hw] at h
  rw [stepVals_dig, truePt_dig]
  exact h

theorem took_joined : ∀ σ, c.From Faults.none σ → ∀ y, σ.Had y → (∃ dg, y = .tookSums dg) ∨ (∃ st j pf, y = .tookCheck s st j pf) →
    y.OfSid s → σ.Joined s := by
  refine Basic.reach_inductF c Faults.none (fun _ hs y ⟨x, hx, _⟩ => by simp [hs.1] at hx) ?_
  rintro σ σ' act - ih h y ⟨x', hx', hy⟩ hk hs
  have later : σ.Joined s → σ'.Joined s := fun ⟨j, sh, z, hz, hj⟩ => by
    obtain ⟨a, ha⟩ := List.getElem?_of_mem hz
    obtain ⟨z', k1, k2⟩ := Basic.step_later h ha
    exact ⟨j, sh, z', List.mem_of_getElem? k1, k2.mem _ hj⟩
  have h17 : Basic.factKind y = 17 := by rcases hk with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hx'
  rcases Base.origin h ha hy (by omega) with ⟨x, hx, hm⟩ | ⟨t, -, rfl⟩ | ⟨x, b, r, hx, -, hr, hm⟩
  · exact later (ih y ⟨x, List.mem_of_getElem? hx, hm⟩ hk hs)
  · cases h17
  · have hb := Basic.act_kinds hr _ hm
    rw [h17] at hb
    cases b with
    | arith b =>
      obtain ⟨z, hl, hA⟩ := Calc.adds (show c.actCalc Faults.none (c.auth σ) x b = some r from hr)
      obtain rfl : b.sid = s := by
        have := hA.sid _ hm
        rcases hk with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact this.symm.trans hs
        · exact this.symm
      exact later ⟨_, _, x, List.mem_of_getElem? (Basic.running_some.1 hx).1, (Basic.live_some hl).2⟩
    | deal b => cases b <;> simp [Basic.actKinds, Basic.dealKinds] at hb
    | out b => cases b <;> simp [Basic.actKinds, Basic.outKinds] at hb
    | _ => simp [Basic.actKinds] at hb
end Gyre.Async.Luck.Own
