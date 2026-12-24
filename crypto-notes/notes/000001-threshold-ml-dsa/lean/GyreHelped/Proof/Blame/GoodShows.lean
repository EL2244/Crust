import GyreHelped.Proof.Blame.GoodMore
/-! # Public blame: a step whose tests pass goes through

For each ask that an honest party owes an answer, the answer that it gives when its tests pass. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common

variable {N r : ℕ} {f : Final N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r} {i : Fin N}

theorem shows_bind (hb : f.st[b]? = some B) {β : Binding}
    (h : i ∈ B.S \ f.Γ.C ∧ B.cert (some i) = none ∧ (B.honest → β ∈ B.requests) ∧
      (∀ β' ∈ B.bindings i, β'.counter < β.counter) ∧ B.top i ≤ β.first) : f.Shows (.bind b i β) (· = .taken) := by
  refine Always.law (P := fun y : Step N r × _ => y.1 = .taken) ?_
  simp only [parties, hb]
  rw [if_pos h]
  rfl

theorem shows_first (hfd : find f.st b a = some (B, t)) {β : Binding} (hh : (B.bindings i).head? = some β)
    (h : i ∈ B.S \ f.Γ.C ∧ B.cert (some i) = none ∧ t.under i = none ∧ β.first ≤ a ∧ B.Bound f.Γ β ∧
      (B.honest → t.started = some β)) : f.Shows (.first b a i) fun o => ∃ ms, o = .sends ms := by
  refine Always.law (P := fun y : Step N r × _ => ∃ ms, y.1 = .sends ms) ?_
  simp only [parties, hfd, hh]
  rw [if_pos h]
  exact (Always.any _).bind fun _ _ => ⟨_, rfl⟩

theorem shows_second (hfd : find f.st b a = some (B, t)) {β : Binding} (hu : t.under i = some β) {s₀ s : Vec 6 Fq × Tag r}
    (hr : received B t .digits i s₀ = some s) (h : B.cert (some i) = none ∧ t.took i .digits = none)
    (hs : s.2 = sumTag B t i .digits 0 s.1) : f.Shows (.second b a i s₀) fun o => ∃ ms, o = .sends ms := by
  refine Always.law (P := fun y : Step N r × _ => ∃ ms, y.1 = .sends ms) ?_
  simp only [parties, hfd, hu, hr]
  rw [if_pos h, if_pos ⟨hs, trivial⟩]
  exact (Always.any _).bind fun _ _ => (Always.any _).bind fun _ _ => ⟨_, rfl⟩

theorem shows_third (hfd : find f.st b a = some (B, t)) {β : Binding} (hu : t.under i = some β) {E : Vec 6 Fq}
    (hE : t.took i .digits = some E) {n₀ s₂ r₀ s₃ : Vec 6 Fq × Tag r} (hr₂ : received B t .nonce i n₀ = some s₂)
    (hr₃ : received B t .rounding i r₀ = some s₃) (h : B.cert (some i) = none ∧ t.took i .nonce = none)
    (h₂ : s₂.2 = sumTag B t i .nonce (t.chalOf f.Γ i) s₂.1) (h₃ : s₃.2 = sumTag B t i .rounding (t.chalOf f.Γ i) s₃.1)
    (hp : Passes t.d f.Γ.t (t.chalOf f.Γ i) (f.Γ.view t.d (t.chalOf f.Γ i) E s₂.1 s₃.1)) :
    f.Shows (.third b a i n₀ r₀) fun o => ∃ ms, o = .sends ms := by
  refine Always.law (P := fun y : Step N r × _ => ∃ ms, y.1 = .sends ms) ?_
  simp only [parties, hfd, hu, hE, hr₂, hr₃]
  rw [if_pos h, if_pos ⟨h₂, h₃, trivial, trivial⟩, if_pos (show Passes ((t.take i .nonce s₂.1).take i .rounding s₃.1).d _ _
    (f.Γ.view ((t.take i .nonce s₂.1).take i .rounding s₃.1).d _ _ _ _) from hp)]
  exact (Always.any _).bind fun _ _ => ⟨_, rfl⟩

theorem shows_fourth (hfd : find f.st b a = some (B, t)) {β : Binding} (hu : t.under i = some β) {m : Msg N r}
    (hm : t.sent i .mask = some m) {v : Gyre.Online.View} (hv : t.viewOf f.Γ i = some v) {s₀ s : Vec 6 Fq × Tag r}
    (hr : received B t .mask i s₀ = some s) (h : B.cert (some i) = none ∧ t.took i .mask = none)
    (hs : s.2 = sumTag B t i .mask 0 s.1) : f.Shows (.fourth b a i s₀) fun o => ∃ x, o = .outputs x := by
  refine Always.law (P := fun y : Step N r × _ => ∃ x, y.1 = .outputs x) ?_
  simp only [parties, hfd, hu, hm, hv, hr]
  rw [if_pos h, if_pos ⟨hs, trivial⟩]
  exact ⟨_, rfl⟩

theorem shows_deliver (hfd : find f.st b a = some (B, t)) {row : Row} (hi : i ∉ f.Γ.C)
    (hc : rowChal row (t.chalOf f.Γ i) = rowChal row (t.chal0 f.Γ B.S)) {m : Msg N r} (hm : t.sent i row = some m)
    (h : B.honest ∧ B.cert none = none ∧ i ∈ B.S ∧ t.Due f.Γ B.S row ∧ t.got i row = none)
    (hs : m.2.2 = shareTag B t i row (rowChal row (t.chal0 f.Γ B.S)) m.1 m.2.1) (m₀ : Msg N r) :
    f.Shows (.deliver b a row i m₀) (· = .taken) := by
  refine Always.law (P := fun y : Step N r × _ => y.1 = .taken) ?_
  simp only [parties, hfd, if_neg hi, if_pos hc, hm]
  rw [if_pos h, if_pos hs]
  rfl
end GyreHelped.Blame
