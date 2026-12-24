import RobustTables.Proof.Rate.Down.Commit
import RobustTables.Proof.Ends
import RobustTables.Proof.Ahead.Whole
import RobustTables.Proof.After

/-! # From the holders on messages to the ideal steps, for any sampler and any test -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Ends Boards
open MoulinTables.Wire.Ends (State Keeps)
open MoulinTables.Wire.Ends.Relay (Tied sumsOf)
open MoulinCores.Wire.Relay (both spent_zero)
namespace Down
variable {p : Profile} {X : Firm p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {D : Draws p} {N : Drawing X.R}
  (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (hD : Sums C C' key D N)
include ok hC hf hD

/-- Each move keeps the relation between the caller and the translator. -/
theorem keeps (z : Bytes ⊕ X.Low) (a : RobustTables.Ends.Relay.Left X) (b : RobustTables.Ends.Relay.Right X) (r : RobustTables.Ends.Relay.Rel g C C' key a b) :
    Coupled (fun r r' => r.1 = r'.1 ∧ RobustTables.Ends.Relay.Rel g C C' key r.2 r'.2) 1 0
      (aboveOf g N C C' Q key (truthful C' (lockBoard C C')) z a) (lowerOn g C C' Q key D z b) := by
  have K := Wire.Ends.partKeeps p X.R C C' Q g key
  by_cases hz : ∀ j a, z ≠ .inr (.wire (.commit j a))
  · rw [aboveOf_eq g C C' Q key N _ z hz, lowerOn_eq g C C' Q key D z hz]
    exact RobustTables.Ends.Relay.step partSide partPeek partBase ok hC hf K z a b r
  push Not at hz
  obtain ⟨j, x, rfl⟩ := hz
  obtain ⟨⟨U, S, s⟩, Bd, T, ⟨⟩⟩ := a
  obtain ⟨⟨_, _, M⟩, _, ⟨_, said⟩, B, _⟩ := b
  obtain ⟨e₁, e₂, e₃, e₄, e₅, t, h, d⟩ := r
  dsimp only at e₁ e₂ e₃ e₄ e₅ t h d
  subst e₁ e₂ e₃ e₄ e₅
  refine Coupled.map ?_
  simp only [RobustTables.Ends.outerHost, lowerHost, lowerMove_wire, outerLow, if_pos (show Lets _ s.desk (.commit j x) from trivial), lawWith_map, truthful, below_raise, ← relay_below]
  by_cases hw : s.desk.Waits j x
  swap
  · simp only [outerBy, Wire.relay, if_neg hw, Firm.relayed, via_pure, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, t, h, d⟩
  have u := h.used j _ (by rw [hw.1]; nofun)
  have side (T) := partSide p X N C C' Q key g _ (Wire.Ends.Relay.below g C C') (Wire.Ends.Relay.below_post g C C') (.commit j x) _ S s (Bd, T, ()) t.inv.1 h trivial
  refine Coupled.map (((and_left (to_middle ok hC hf K t _ hD hw) (side _)).trans (from_middle ok hC hf _ ⟨t.keyed, t.sound, d⟩ hw (h.apart _ u) u)).mono
    ?_ (by simp) (by simp))
  rintro ⟨⟨r, s'⟩, Bd', T', ⟨⟩⟩ ⟨_, _, ⟨_, said'⟩, _⟩ ⟨⟨⟨_, W', M'⟩, _, B', V'⟩, ⟨⟨e₁, e₂, e₃, e₄, t'⟩, h'⟩, f₁, f₂, f₃, f₄, d'⟩
  dsimp only at e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄ t' h' d'
  subst e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, t', h' t'.inv.1, d'.said⟩

/-- Beside the last board the caller reads only what the ideal steps show. -/
theorem relay {α : Type} (A : X.LowPlayer α) (test : Set Name → (p.Party → Set (View p)) → Vault p → P Prop) :
    under' g (run' (truthful C' (lockBoard C C')) (outer N C C' Q key A fun _ W V => test W.desk.book.committed W.desk.book.called V)) ≤
      under' g (do let r ← (baseCode C C' Q (lower C C' Q A)).serve (keepBy key D) {}; test r.1.2.2.committed r.1.2.2.called r.2) := by
  have K := Wire.Ends.partKeeps p X.R C C' Q g key
  rw [run_outer, base_run g C C' Q key D A fun B V => test B.committed B.called V]
  have c := Coupled.run (Inv := fun _ => RobustTables.Ends.Relay.Rel g C C' key) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
    (fun x u w n _ r => (keeps (Q := Q) ok hC hf hD x u w r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (spent_zero A)
    (s := (({}, fun _ _ => none, {}), {}, fun _ => none, ())) (t := (({}, {}, {}), fun _ => none, ({}, fun _ => none), {}, {}))
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨K.first, ⟨_, rfl, fun _ => Iff.rfl⟩, .first ok hC hf, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨nofun, nofun⟩, nofun⟩,
      Side.first g key, nofun⟩
  have := c (fun r => under' g (test r.2.1.2.2.desk.book.committed r.2.1.2.2.desk.book.called r.2.1.2.2.vault))
    (fun r => under' g (test r.2.2.2.2.1.committed r.2.2.2.2.1.called r.2.2.2.2.2)) (fun _ => PMF.coe_le_one _ _)
    fun r r' ⟨_, _, i⟩ => by
      obtain ⟨ρ, e₀, -⟩ := i.2.2.2.2.2.1.book
      rw [e₀, i.2.2.2.2.1]; exact le_rfl
  rwa [pow_zero, one_mul, mul_zero, add_zero] at this
omit ok hC hf hD

variable (key) in
/-- The sums of the noises that the sampler gives on the shares of a split. -/
def drawsOf (ν : Shares → PMF Pair) : Draws p := fun a C u n => (each p.N fun l => if l ∈ C then pure 0 else
  ν (fun i => some (u.unit₁ l i * Row.three.k₁ * n.x.1 i + u.base₁ l i).val, fun i => some (u.unit₂ l i * Row.three.k₂ * n.x.2 i + u.base₂ l i).val)).map
    fun y => sumsOf C key n.mask y a
theorem sums_drawsOf {ε : ℝ} (hR : X.R.Ok ε) (ν : Shares → PMF Pair) : Sums C C' key (drawsOf key ν) (sampled (R := X.R) C' ν) := fun m a n => by
  have e₁ (j i) : (m.split C' a).unit₁ j i * Row.three.k₁ * n.x.1 i + (m.split C' a).base₁ j i = m.share₁ C' a n.x.1 j i :=
    (Wire.Ends.Real.share_eq C' X.R.pts₁ X.R.up₁ X.R.pr₁ hR.linear.1 ..).symm
  have e₂ (j i) : (m.split C' a).unit₂ j i * Row.three.k₂ * n.x.2 i + (m.split C' a).base₂ j i = m.share₂ C' a n.x.2 j i :=
    (Wire.Ends.Real.share_eq C' X.R.pts₂ X.R.up₂ X.R.pr₂ hR.linear.2.2.1 ..).symm
  simp only [drawsOf, sampled, e₁, e₂]
theorem pr_random (x : P Prop) : (Env.random fun _ : Bytes => unif Out).Pr x = Pr x := by
  rw [Env.Pr, Pr, Env.law_random, law_eq_lazy]
end Down
open _root_.RobustTables.Rate.Down

theorem down : Down := by
  intro p X C C' Q ε ν key α A h h' m F calls
  have ok := F.ok.profile; have rings := F.ok.rings
  have c₁ := (aheadStep p X C C' Q ε ν key α A (fun _ _ _ => pure True) (.random fun _ => unif Out) h h' m F calls).2
  have c₂ := (afterStep p X C C' Q ε ν key α _ (fun _ _ _ => pure True) (.random fun _ => unif Out) h h' m F c₁).2
  obtain ⟨n, l, r⟩ := partCounts p X C C' Q α _ _ _ _ c₂
  refine ⟨drawsOf key ν, lower C C' Q (after C C' (ahead C C' ν A)), ⟨?_, ?_⟩, fun test => ?_⟩
  · rwa [show 544 * (2 * m) = 1088 * m by ring] at l
  · rwa [show 33 * (2 * m) = 66 * m by ring] at r
  let last : X.Test α := fun _ W V => test W.desk.book.committed W.desk.book.called V
  have e₁ := (aheadStep p X C C' Q ε ν key α A last (.random fun _ => unif Out) h h' m F calls).1
  have e₂ := (afterStep p X C C' Q ε ν key α _ last (.random fun _ => unif Out) h h' m F c₁).1
  rw [pr_random, pr_random] at e₁ e₂
  have s₁ := Join.pr_le fun g => partReal Real.partAhead partSide partPeek p X (sampled C' ν) C C' Q key g α (after C C' (ahead C C' ν A)) last
  rw [moveBy_sampled] at s₁
  have s₂ := stepPads' p X C C' ε (outer (sampled C' ν) C C' Q key (after C C' (ahead C C' ν A)) last) ok rings F.sub F.card
  have s₃ := stepLocks' p X C C' ε (outer (sampled C' ν) C C' Q key (after C C' (ahead C C' ν A)) last) _ ok rings F.sub F.card (n _ key last)
  have s₄ := Join.pr_le fun g => Down.relay (g := g) (Q := Q) ok F.sub F.card.le (sums_drawsOf (key := key) rings ν) (after C C' (ahead C C' ν A)) test
  refine e₁.trans ((add_le_add (e₂.trans (s₁.trans (s₂.trans (s₃.trans (add_le_add s₄ le_rfl))))) le_rfl).trans (le_of_eq ?_))
  push_cast; ring

end RobustTables.Rate
