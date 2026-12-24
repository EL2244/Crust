import Gyre.Async.Proof.Model.OpeningServe
import Gyre.Async.Proof.Model.OutputList
import Gyre.Async.Statement.Model.Knowledge

set_option linter.unusedSectionVars false

namespace Gyre.Async
namespace Join
open Gyre.Async.Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
  {s : Sid P A} {D : Stmts P A} {ms ms' : List ℕ} {acks : Option (Acks A)}

theorem needsOn_spec {vals : List (Step × List A)} {st : Step} {j : ℕ} {L : List Step}
    (h : c.needsOn Faults.none s D ms vals st = some (j, L)) :
    L = c.needList Faults.none s (c.shape Faults.none s 1 D) (valsAt vals) st ∧
      c.servedBy Faults.none s (c.shape Faults.none s 1 D) (msgAt ms) (valsAt vals) st = some j := by
  have e : Ctx.valuation (fun u => vals.lookup u) = valsAt vals := rfl
  simp only [Ctx.needsOn, Ctx.needs, e] at h
  split at h
  · obtain ⟨i, h1, h2⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨rfl, h1⟩
  · cases h

theorem msgAt_agree (hc : Compat ms ms') (i m m' : ℕ) (h : msgAt ms i = some m) (h' : msgAt ms' i = some m') :
    m = m' := by
  unfold msgAt at h h'
  split_ifs at h h'
  exact hc _ _ _ h h'

theorem trueOpen_unique (hc : Compat ms ms') : ∀ {st : Step} {xs : List A}, c.TrueOpen Faults.none s D ms acks st xs →
    ∀ {xs' : List A}, c.TrueOpen Faults.none s D ms' acks st xs' → xs = xs' := by
  intro st xs h
  induction h with
  | @mk st vals j xs hv hj hT hx ih =>
    intro xs' h'
    cases h' with
    | @mk _ vals' j' _ hv' hj' hT' hx' =>
      obtain ⟨k1, k2⟩ := needsOn_spec hv
      obtain ⟨k1', k2'⟩ := needsOn_spec hv'
      have hb : Both (valsAt vals) (valsAt vals') (vals.map (·.1)) (vals'.map (·.1)) :=
        fun u hu hu' => ih _ (valsAt_mem hu) (hT' _ (valsAt_mem hu'))
      rw [k1, k1'] at hb
      have e : vals = vals' := Output.list_eq_of_fst (k1.trans ((needList_congr hb).1.trans k1'.symm))
        fun y hy y' hy' e => ih y hy (e ▸ hT' y' hy')
      obtain rfl : j = j' := servedBy_agree (msgAt_agree hc) hb k2 k2'
      rw [hx, hx', e, Ctx.pubAt, Ctx.pubAt, take_eq_of_compat hc hj hj']

theorem index_unique (hc : Compat ms ms') {st st' : Step} {r j j' : ℕ} {vals vals' : List (Step × List A)}
    (hr : st.attemptNo = some r) (hr' : st'.attemptNo = some r)
    (hv : c.needsOn Faults.none s D ms vals st = some (j, vals.map (·.1)))
    (hv' : c.needsOn Faults.none s D ms' vals' st' = some (j', vals'.map (·.1)))
    (hT : ∀ y ∈ vals, c.TrueOpen Faults.none s D ms acks y.1 y.2)
    (hT' : ∀ y ∈ vals', c.TrueOpen Faults.none s D ms' acks y.1 y.2) : j = j' := by
  obtain ⟨k1, k2⟩ := needsOn_spec hv
  obtain ⟨k1', k2'⟩ := needsOn_spec hv'
  have hb : Both (valsAt vals) (valsAt vals') (vals.map (·.1)) (vals'.map (·.1)) :=
    fun u hu hu' => trueOpen_unique hc (hT _ (valsAt_mem hu)) (hT' _ (valsAt_mem hu'))
  rw [k1, k1'] at hb
  rw [servedBy_attempt hr', ← live_eq hr hr' hb] at k2'
  exact serves_agree (msgAt_agree hc) (signs_eq hr hr' hb (le_refl _)).2 ((servedBy_attempt hr).1 k2).2 k2'.2

end Join
end Gyre.Async
