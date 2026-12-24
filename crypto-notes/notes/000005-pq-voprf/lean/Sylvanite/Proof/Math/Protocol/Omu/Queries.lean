import Sylvanite.Spec.Math.Protocol.Omu.Queries
import Sylvanite.Spec.Reductions
import Sylvanite.Proof.Math.Oracle.Basic
/-! The number of symbol queries that the reductions make. -/
namespace Sylvanite
namespace Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type}

theorem Ends.bind {P : α → Prop} {P' : β → Prop} {c : Comp Q R α} {f : α → Comp Q R β}
    (h : c.Ends P) (hf : ∀ a, P a → (f a).Ends P') : (c >>= f).Ends P' := by
  induction h with
  | pure a ha => exact hf a ha
  | query q k _ ih => exact .query _ _ ih
  | sample p k _ ih => exact .sample _ _ ih

theorem Ends.triv (c : Comp Q R α) : c.Ends fun _ => True := by
  induction c with
  | pure a => exact .pure _ trivial
  | query q k ih => exact .query _ _ ih
  | sample p k ih => exact .sample _ _ ih

theorem Ends.bind' {P' : β → Prop} (c : Comp Q R α) {f : α → Comp Q R β}
    (hf : ∀ a, (f a).Ends P') : (c >>= f).Ends P' := (Ends.triv c).bind fun a _ => hf a

theorem Ends.mono {P P' : α → Prop} {c : Comp Q R α} (h : c.Ends P) (hP : ∀ a, P a → P' a) :
    c.Ends P' := by
  simpa using h.bind (f := Comp.pure) fun a ha => Ends.pure a (hP a ha)

theorem Cost.bind_ends {w : Q → ℕ} {P : α → Prop} {c : Comp Q R α} {f : α → Comp Q R β} {n m : ℕ}
    (h : Cost w c n) (hP : c.Ends P) (hf : ∀ a, P a → Cost w (f a) m) :
    Cost w (c >>= f) (n + m) := by
  induction h with
  | pure a n => cases hP with | pure _ ha => exact (hf a ha).mono (Nat.le_add_left _ _)
  | query q k n _ ih =>
    cases hP with | query _ _ hk => exact Cost.query' (fun r => ih r (hk r)) (by omega)
  | sample p k n _ ih => cases hP with | sample _ _ hk => exact .sample _ _ _ fun b => ih b (hk b)

theorem Ends.sim_measure {ι : Type} {w : Q → ℕ} {h : ∀ q, σ → Comp Q' R' (R q × σ)}
    (μ : σ → ι → ℕ) (hμ : ∀ q s, (h q s).Ends fun o => ∀ i, μ o.2 i ≤ μ s i + w q)
    {c : Comp Q R α} {n : ℕ} (hc : Cost w c n) (s : σ) :
    (c.sim h s).Ends fun o => ∀ i, μ o.2 i ≤ μ s i + n := by
  induction hc generalizing s with
  | pure a n => exact .pure _ fun i => Nat.le_add_right _ _
  | query q k n _ ih =>
    exact (hμ q s).bind fun o ho => (ih o.1 o.2).mono fun a ha i => by
      have := ha i; have := ho i; omega
  | sample p k n _ ih => exact .sample _ _ fun b => ih b s
end Comp

namespace Suite
open Sylvanite.Comp
variable {S : Suite}

theorem forFin_qbound {Q R α} : ∀ {n : ℕ} (c : Fin n → Comp Q R α),
    (∀ i, (c i).QBound 1) → (forFin c).QBound n
  | 0, _, _ => .pure _ _
  | n + 1, _, h => (h 0).bind' (m := n)
      (fun _ => (forFin_qbound _ fun i => h i.succ).bind (m := 0) fun _ => .pure _ _) (by omega)

theorem symbol_qbound (h μ γ) : (S.symbol h μ γ).QBound 1 := by
  unfold symbol; split
  · exact .pure _ _
  · exact (Cost.ask _).map _

theorem checkSym_qbound (kid tag input out L) : (S.checkSym kid tag input out L).QBound 1 := by
  refine .sample _ _ _ ?_
  rintro ⟨_ | h, L⟩
  · exact .pure _ _
  refine .sample _ _ _ ?_
  rintro ⟨x, L⟩
  refine Cost.query' (n := 0) (fun F => ?_) le_rfl
  change Cost _ (if _ then _ else _) _
  split
  · exact .pure _ _
  · exact Cost.coin _ _

theorem checkAll_qbound (kid tag) : ∀ l L, (S.checkAll kid tag l L).QBound l.length
  | [], _ => .pure _ _
  | io :: l, L => (checkSym_qbound kid tag io.1 io.2 L).bind' (m := l.length)
      (fun o => (checkAll_qbound kid tag l o.2).map _) (by simp [add_comm])

theorem extOracle_cost (ext : S.Ext) (k : S.Pub) (q s) :
    (S.extOracle ext k q s).QBound ((S.P.nMain + S.P.nChk) * q.wE + q.wV) := by
  cases q with
  | hash q => exact (Cost.coin _ _).map _
  | check tag input out => exact ((checkSym_qbound ..).map _).mono (by simp [OQ.wV])
  | eval tag req =>
    refine .sample _ _ _ ?_
    rintro ⟨_ | h, L⟩
    · exact .pure _ _
    refine .sample _ _ _ ?_
    rintro ⟨_ | _, L⟩
    · exact .pure _ _
    exact (forFin_qbound _ fun j => symbol_qbound ..).bind' (m := 0)
      (fun c => .sample _ _ _ fun _ => .pure _ _) (by simp [OQ.wE])

theorem extOracle_cnt (ext : S.Ext) (k : S.Pub) (q s) :
    (S.extOracle ext k q s).Ends fun o => ∀ t, o.2.cnt t ≤ s.cnt t + q.wE := by
  cases q with
  | hash q => exact Ends.bind' _ fun _ => .pure _ fun _ => le_rfl
  | check tag input out => exact Ends.bind' _ fun _ => .pure _ fun _ => le_rfl
  | eval tag req =>
    refine .sample _ _ ?_
    rintro ⟨_ | h, L⟩
    · exact .pure _ fun _ => Nat.le_add_right _ _
    refine .sample _ _ ?_
    rintro ⟨_ | _, L⟩
    · exact .pure _ fun _ => Nat.le_add_right _ _
    refine Ends.bind' (forFin _) fun c => .sample _ _ fun _ => .pure _ fun t => ?_
    by_cases ht : t = tag <;> simp [ht, OQ.wE]

/-- Symbol queries: one per slot of each request, one per verification, one per forged pair. -/
def symQueries (S : Suite) (qE qV : ℕ) : ℕ :=
  qE * (S.P.nMain + S.P.nChk) + qV + (qE * S.P.nMain + 1)

theorem extPlay_qbound {A : S.OmuAdv} {qH qE qV : ℕ} (hA : A.Bounded qH qE qV) (ext k L) :
    (S.extPlay A ext k L).QBound (S.symQueries qE qV) := by
  obtain ⟨-, hE, hV⟩ := hA k.pk k.π
  have h1 := Cost.sim (extOracle_cost ext k) ((hE.smul (S.P.nMain + S.P.nChk)).add hV)
    ⟨fun _ => 0, fun _ _ => none, L⟩
  have h2 := Ends.sim_measure ExtState.cnt (extOracle_cnt ext k) hE ⟨fun _ => 0, fun _ _ => none, L⟩
  unfold symQueries
  rw [mul_comm qE]
  refine h1.bind_ends h2 ?_
  rintro ⟨fg, s⟩ hs
  dsimp only
  split
  · next h =>
    refine (checkAll_qbound ..).mono ?_
    rw [h.1]
    have := hs fg.1
    simp only [zero_add] at this
    gcongr
  · exact .pure _ _

theorem Setup.play_qbound (C : S.Setup) {qH qE qV : ℕ} (hA : C.A.Bounded qH qE qV) (A mat) :
    (C.play A mat).QBound (S.symQueries qE qV) := by
  refine .sample _ _ _ fun _ => .sample _ _ _ fun seed => .sample _ _ _ fun raw => .sample _ _ _ fun ρ =>
    .sample _ _ _ fun z => .sample _ _ _ ?_
  rintro ⟨_ | π, Lpk⟩
  · exact .pure _ _
  exact .sample _ _ _ fun o => extPlay_qbound hA ..

theorem Setup.playUniform_qbound (C : S.Setup) {qH qE qV : ℕ} (hA : C.A.Bounded qH qE qV) :
    C.playUniform.QBound (S.symQueries qE qV) :=
  .sample _ _ _ fun _ => .sample _ _ _ fun _ => .sample _ _ _ fun _ => .sample _ _ _ fun _ =>
    C.play_qbound hA ..

/-- The PRF distinguisher's number of oracle queries. -/
theorem Setup.redPrf_qbound (C : S.Setup) {qH qE qV : ℕ} (hA : C.A.Bounded qH qE qV) :
    C.redPrf.QBound (S.symQueries qE qV) :=
  .sample _ _ _ fun _ => Cost.subst (fun _ => Cost.ask _) (C.playUniform_qbound hA)

end Suite
end Sylvanite
