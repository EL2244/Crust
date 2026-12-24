import Common.Tools.Coupled
/-! Couplings of two programs under two hosts. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open scoped ENNReal

section Pairs
variable {Q Q' σ σ' α α' β β' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → PMF (R x × σ))
  (h' : (x : Q') → σ' → PMF (R' x × σ'))
/-- Two programs under two hosts are coupled along `P`, which reads results and states. -/
def Pair (P : α × σ → α' × σ' → Prop) (p : Prog Q R α) (s : σ) (p' : Prog Q' R' α') (s' : σ') : Prop :=
  Coupled P 1 0 (lawWith h p s) (lawWith h' p' s')
variable {h h'} {P P' : α × σ → α' × σ' → Prop} {P₂ : β × σ → β' × σ' → Prop} {p : Prog Q R α} {p' : Prog Q' R' α'} {s : σ} {s' : σ'}
namespace Pair
theorem pure {a : α} {a' : α'} (r : P (a, s) (a', s')) : Pair h h' P (pure a) s (pure a') s' := Coupled.pure r
theorem mono (c : Pair h h' P p s p' s') (e : ∀ r r', P r r' → P' r r') : Pair h h' P' p s p' s' := Coupled.mono c e le_rfl le_rfl
theorem bind {f : α → Prog Q R β} {f' : α' → Prog Q' R' β'} (c : Pair h h' P p s p' s')
    (k : ∀ r r', P r r' → Pair h h' P₂ (f r.1) r.2 (f' r'.1) r'.2) : Pair h h' P₂ (p >>= f) s (p' >>= f') s' := by
  have := Coupled.bind c k
  rw [mul_one, add_zero] at this
  rwa [Pair, lawWith_seq, lawWith_seq]
theorem map {f : α → β} {f' : α' → β'} (c : Pair h h' (fun r r' => P₂ (f r.1, r.2) (f' r'.1, r'.2)) p s p' s') :
    Pair h h' P₂ (f <$> p) s (f' <$> p') s' := c.bind fun _ _ e => .pure e
/-- One draw on both sides. -/
theorem sample (l : PMF α) : Pair h h' (fun r r' => r.1 = r'.1 ∧ r.2 = s ∧ r'.2 = s') (sample l) s (sample l) s' :=
  Coupled.map ((Coupled.refl l).mono (fun _ _ e => ⟨e, rfl, rfl⟩) le_rfl le_rfl)
theorem ite {c : Prop} [Decidable c] {q : Prog Q R α} {q' : Prog Q' R' α'} (a : c → Pair h h' P p s p' s')
    (b : ¬ c → Pair h h' P q s q' s') : Pair h h' P (if c then p else q) s (if c then p' else q') s' := by
  split
  exacts [a ‹_›, b ‹_›]
/-- A coupling may also read what holds on the support of the first run. -/
theorem support {I : α × σ → Prop} (c : Pair h h' P p s p' s') (i : ∀ r ∈ (lawWith h p s).support, I r) :
    Pair h h' (fun r r' => P r r' ∧ I r) p s p' s' := fun F F' h1 hF => by
  refine le_trans (mean_mono _ fun r hr => ?_) (c (fun r => if I r then F r else 0) F' (fun r => ?_) fun r r' e => ?_)
  · rw [if_pos (i r hr)]
  · split
    exacts [h1 r, zero_le_one]
  · split
    exacts [hF r r' ⟨e, ‹_›⟩, zero_le]
/-- Two distributions that are images of one distribution. -/
theorem of_images {γ : Type} (l : PMF γ) (f : γ → α × σ) (f' : γ → α' × σ') (e : lawWith h p s = l.map f) (e' : lawWith h' p' s' = l.map f')
    (r : ∀ z, P (f z) (f' z)) : Pair h h' P p s p' s' := by
  rw [Pair, e, e']
  exact .map ((Coupled.refl l).mono (fun a _ e => e ▸ r a) le_rfl le_rfl)
end Pair
/-- One program under two hosts that are related call by call. -/
theorem Pair.run {k : (x : Q) → σ' → PMF (R x × σ')} {I : σ → σ' → Prop}
    (step : ∀ x s s', I s s' → Coupled (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) 1 0 (h x s) (k x s')) (p : Prog Q R α) {s s'} (hs : I s s') :
    Pair h k (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) p s p s' := by
  induction p using Prog.induction_do generalizing s s' with
  | hp a => exact .pure ⟨rfl, hs⟩
  | hs γ l f ih => exact (Pair.sample l).bind fun r r' e => by rw [← e.1, e.2.1, e.2.2]; exact ih _ hs
  | hc x f ih =>
    refine Pair.bind (P := fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) ?_ fun r r' e => by rw [← e.1]; exact ih _ e.2
    rw [Pair, lawWith_call, lawWith_call]; exact step x s s' hs
/-- One program whose calls two related programs answer. -/
theorem Pair.via {Z : Type} {V : Z → Type} {g : (z : Z) → Prog Q R (V z)} {g' : (z : Z) → Prog Q' R' (V z)} {I : σ → σ' → Prop}
    (step : ∀ z s s', I s s' → Pair h h' (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (g z) s (g' z) s') (p : Prog Z V α) {s s'} (hs : I s s') :
    Pair h h' (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (p.via g) s (p.via g') s' := by
  rw [Pair, lawWith_via, lawWith_via]
  exact Pair.run step p hs
/-- A program with no calls. -/
theorem Pair.quiet (p : Prog Empty (fun _ => Unit) α) :
    Pair h h' (fun r r' => r.1 = r'.1 ∧ r.2 = s ∧ r'.2 = s') (p.via (·.elim)) s (p.via (·.elim)) s' :=
  Pair.via (I := fun a b => a = s ∧ b = s') (fun z => z.elim) p ⟨rfl, rfl⟩
end Pairs

end ExactSeeds.Robust.Proof
