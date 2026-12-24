import Sylvanite.Proof.Math.Quantum.ThinSys
import Sylvanite.Proof.Math.Final.AvoidNizk
/-! The verifier, as a program, does not depend on answers that it does not use. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Merkle Quantum
open Sylvanite.Comp hiding pure
variable {T : Type} {RT : T → Type}

theorem bind_ends_congr {α β} {P : α → Prop} {c : Comp T RT α} (h : c.Ends P) {f g : α → Comp T RT β}
    (e : ∀ a, P a → f a = g a) : c >>= f = c >>= g := by
  induction h with
  | pure a ha => exact e a ha
  | query q k _ ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k _ ih => exact congrArg (Comp.sample p) (funext ih)

section
variable {D : Type} {f g : ℕ → D → D → Comp T RT D} {N : ℕ} (h : ∀ i < N, f i = g i)
include h

theorem rootLevel_prog (cur : List (ℕ × D)) (s : List D) (hc : ∀ x ∈ cur, x.1 < N) :
    rootLevel f cur s = rootLevel g cur s ∧
      (rootLevel g cur s).Ends fun o => ∀ p, o = some p → ∀ x ∈ p.1, x.1 < N := by
  have par : ∀ {i}, i < N → ∀ a c, parent f i a c = parent g i a c := fun hi a c => by
    unfold parent; rw [h _ (by omega)]
  have step : ∀ {i d} {o : Option (List (ℕ × D) × List D)}, i < N →
      (∀ p, o = some p → ∀ x ∈ p.1, x.1 < N) →
      ∀ p, (o.map fun o => ((i / 2, d) :: o.1, o.2)) = some p → ∀ x ∈ p.1, x.1 < N := by
    intro i d o hi ho p e
    obtain ⟨o', e', rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [List.forall_mem_cons]; exact ⟨by omega, ho _ e'⟩
  fun_induction rootLevel f cur s with
  | case1 s => exact ⟨rfl, .pure _ (by rintro _ ⟨⟩; simp)⟩
  | case2 => exact ⟨rfl, .pure _ nofun⟩
  | case3 x c s =>
    have := hc x (by simp)
    exact ⟨by rw [par this]; rfl, Ends.bind' _ fun d => .pure _ (by rintro _ ⟨⟩; simp; omega)⟩
  | case4 x y r s hx ih =>
    have := hc x (by simp)
    obtain ⟨e1, e2⟩ := ih fun z hz => hc z (by simp [hz])
    rw [rootLevel.eq_def g]; dsimp only; rw [if_pos hx, h (x.1 / 2) (by omega), e1]
    exact ⟨rfl, Ends.bind' _ fun d => e2.bind fun o ho => .pure _ (step this ho)⟩
  | case5 x y r hx =>
    rw [rootLevel.eq_def g]; dsimp only; rw [if_neg hx]; exact ⟨rfl, .pure _ nofun⟩
  | case6 x y r hx c s ih =>
    have := hc x (by simp)
    obtain ⟨e1, e2⟩ := ih fun z hz => hc z (List.mem_cons_of_mem _ hz)
    rw [rootLevel, if_neg hx, par this, e1]
    exact ⟨rfl, Ends.bind' _ fun d => e2.bind fun o ho => .pure _ (step this ho)⟩

theorem climb_prog (k : ℕ) (cur : List (ℕ × D)) (s : List D) (hc : ∀ x ∈ cur, x.1 < N) :
    climb f k cur s = climb g k cur s := by
  induction k generalizing cur s with
  | zero => rfl
  | succ k ih =>
    obtain ⟨e1, e2⟩ := rootLevel_prog h cur s hc
    simp only [climb]; rw [e1]
    refine bind_ends_congr e2 ?_
    rintro (_ | o) ho
    exacts [rfl, ih _ _ (ho o rfl)]
end

variable {St Wit Coins Msg Part Leaf X D : Type} {P : Iop St Wit Coins Msg Part Leaf X}
  {enc : ℕ → Msg → Prop} {H H' : ∀ q, Ans St Msg Leaf D X q}
  (h : Near P.grind P.pos enc ⟨fun q => H (.inl q), fun q => H (.inr q)⟩
    ⟨fun q => H' (.inl q), fun q => H' (.inr q)⟩) (hf : P.Fit enc)
  {ι ι' : ∀ q, Comp T RT (Ans St Msg Leaf D X q)}
  (e : ∀ q, H (.inl q) = H' (.inl q) → ι (.inl q) = ι' (.inl q))
  (x : ∀ q, ι (.inr q) = .pure (H (.inr q))) (x' : ∀ q, ι' (.inr q) = .pure (H' (.inr q)))
include h e x x'

theorem replay_prog (h₀ xs ms) (hl : xs.length + ms.length ≤ 2 ^ 32)
    (hm : ∀ i m, ms[i]? = some m → enc (xs.length + i) m) :
    Iop.replay ⟨fun q => ι (.inl q), fun q => ι (.inr q)⟩ h₀ xs ms =
      Iop.replay ⟨fun q => ι' (.inl q), fun q => ι' (.inr q)⟩ h₀ xs ms := by
  induction ms generalizing h₀ xs with
  | nil => rfl
  | cons mi ms ih =>
    simp only [List.length_cons] at hl
    simp only [Iop.replay]
    rw [x, x', show H (.inr (.chal xs.length h₀)) = H' _ from h.chal _ (by omega) _,
      e _ (h.absorb xs.length (by omega) _ _ (hm 0 _ rfl))]
    congr 1; funext a; congr 1; funext b
    exact ih _ _ (by simp; omega) fun i m e => by
      simpa [Nat.add_assoc, Nat.add_comm 1] using hm (i + 1) m e

include hf in
theorem verify_prog [DecidableEq D] (st) {π : Proof Msg Part D} (hl : π.msgs.length = P.n)
    (hm : ∀ i m, π.msgs[i]? = some m → enc i m) (hn : π.nonce < 2 ^ 32) :
    (P.verify romOracle st π).subst ι = (P.verify romOracle st π).subst ι' := by
  have r : ∀ ι : ∀ q, Comp T RT (Ans St Msg Leaf D X q), Oracle.Rel
      (Sim.ofHom (fun x => x.subst ι) (fun _ => rfl) fun _ _ => subst_bind ..) romOracle
      ⟨fun q => ι (.inl q), fun q => ι (.inr q)⟩ := fun _ => ⟨fun _ => subst_ask .., fun _ => subst_ask ..⟩
  refine ((r ι).verify P st π).trans (Eq.trans ?_ ((r ι').verify P st π).symm)
  have hN := hf.logN
  simp only [Iop.verify]
  rw [e _ (h.init _)]
  congr 1; funext h₀
  rw [e _ (h.root _ _)]
  congr 1; funext h₁
  rw [replay_prog h e x x' _ [] _ (by simpa [hl] using hf.n) (by simpa using hm)]
  congr 1; funext hx
  obtain ⟨g1, g2⟩ : P.grind (H (.inr (.query hx.1 π.nonce))) = P.grind (H' (.inr (.query hx.1 π.nonce))) ∧
    P.pos (H (.inr (.query hx.1 π.nonce))) = P.pos (H' (.inr (.query hx.1 π.nonce))) := h.query _ _ hn
  rw [x, x']
  simp only [← pure_def, pure_bind]
  rw [g1, g2]
  split
  · rfl
  rename_i S hS
  have hp := hf.pos _ S hS
  have hz : ∀ ip ∈ S.zip π.parts, ip.1 < 2 ^ P.logN := fun ip hi => hp _ (List.of_mem_zip hi).1
  generalize S.zip π.parts = l at hz
  have e1 : ∀ k : ℕ × Part → Leaf, (l.mapM fun ip => (do
        let d ← ι (.inl (.leaf (2 ^ P.logN + ip.1) (k ip))); pure (ip.1, d) : Comp T RT (ℕ × D))) =
      (l.mapM fun ip => (do
        let d ← ι' (.inl (.leaf (2 ^ P.logN + ip.1) (k ip))); pure (ip.1, d) : Comp T RT (ℕ × D))) ∧
      (l.mapM fun ip => (do
        let d ← ι' (.inl (.leaf (2 ^ P.logN + ip.1) (k ip))); pure (ip.1, d) : Comp T RT (ℕ × D))).Ends
        fun o => ∀ y ∈ o, y.1 < 2 ^ P.logN := fun k => by
    induction l with
    | nil => exact ⟨rfl, .pure _ (by simp)⟩
    | cons a l ih =>
      have := hz a (by simp)
      obtain ⟨i1, i2⟩ := ih fun z hz' => hz z (by simp [hz'])
      simp only [List.mapM_cons]
      rw [e _ (h.leaf _ (by omega) _), i1]
      exact ⟨rfl, Ends.bind (P := fun y => y.1 = a.1) (Ends.bind' _ fun _ => .pure _ rfl) fun y hy =>
        i2.bind fun o ho => .pure _ (by simpa [hy, this] using ho)⟩
  obtain ⟨i1, i2⟩ := e1 fun ip => P.derive st π.msgs hx.2 ip.1 ip.2
  rw [i1]
  refine bind_ends_congr i2 fun o ho => ?_
  unfold Merkle.root
  rw [climb_prog (N := 2 ^ 32) (g := fun i a b => ι' (.inl (.node i a b)))
    (fun i hi => by funext a b; exact e _ (h.node i hi a b)) _ _ _ (by
      simp only [List.forall_mem_map]; intro y hy; have := ho y hy; omega)]

end Sylvanite.Nizk
