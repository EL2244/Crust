import Seed.Proof.EpochRealForgeWin
/-! # Forged posts and roots -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Exec
variable {w : World} {c : Phase.Real.Code w.keys.keys w.Dg} {N B B' L : ℕ} {ε η η' γ : ℝ}
abbrev strict (seeds : Bool) (y : w.Seeds × w.KeysDraws) := ideal seeds (phaseKeys y.1.1) y.1.1 y.1.2 y.2
abbrev replies (h : w.Seeds × w.KeysDraws → (x : w.Inner) → w.State → x.Reply × w.State) :
    Tree.Rep (w.Seeds × w.KeysDraws) w.Call Call.Reply := fun y xs x => (outer (h y) x (after (h y) xs)).1
theorem chance_inner (h : w.Seeds × w.KeysDraws → (x : w.Inner) → w.State → x.Reply × w.State) (𝒜 : w.Adversary) (E) :
    chance h ([], {}) (inner 𝒜) E = (Tree.prob (replies h) 𝒜 fun a y xs =>
      E (a, (after (h y) xs).1.2) y (after (h y) xs).2).toReal :=
  chance_served h _ front only_all _ _ 𝒜 E
instance : Fintype (w.KeysDraws × w.Seeds) := .ofFinite _
def answerO (seeds : Bool) (y : w.Seeds) : (u : w.Inner) → List w.SeedCall →
    KeysOpen.Adversary w.keys w.Dg w.Sd w.Cn w.Lb (u.Reply × List w.SeedCall) := fun u xs => match u with
  | .seed x => pure (Session.Real.xAnswer (signing (phaseKeys y.1)) seeds w.kem y.2 xs x, x :: xs)
  | .begin r v _ => (·, xs) <$> call (KeysOpen.Call.begin (left r (phaseKeys y.1) y.2 xs) v)
  | .keys x => (·, xs) <$> call (KeysOpen.Call.play x)
  | .seal x => (·, xs) <$> call (KeysOpen.Call.seal x)
  | .sign π m c => pure (w.key.sign (w.key.keygen (y.1 π)).2 m c, xs)
  | .secret π => pure (y.1 π, xs)
theorem open_eq (seeds : Bool) (𝒜 : w.Adversary) (E) : KeysOpen.play w.kem (toOpen seeds 𝒜) E =
    (Tree.prob (replies (strict seeds)) 𝒜 fun a y xs => E (a, (after (strict seeds y) xs).1.2) y.2
      (after (strict seeds y) xs).2.2).toReal := by
  have h := chance_joined (D := w.Seeds) (σ := fun _ => List w.SeedCall) inferInstance (KeysOpen.serve w.kem) {}
    (fun _ => answerO seeds) (fun _ => []) (fun _ r => r.1) (fun z => strict seeds (z.2, z.1)) (fun z x s t => by
      cases x <;> first | rfl | (rw [answerO, lawWith_map, lawWith_call, PMF.pure_map]; rfl))
    (inner 𝒜) (toOpen seeds 𝒜) (fun _ => rfl) E
  rw [← chance_inner (strict seeds) 𝒜 fun a y σ => E a y.2 σ.2, Tree.chance_any,
    ← Tree.prob_comp (Ω' := w.KeysDraws × w.Seeds) ((Equiv.prodComm _ _).trans (Equiv.prodPUnit _).symm)]
  exact h
theorem like_after (hl : w.keys.keys.limit = w.f) {seeds : Bool} {y : w.Seeds × w.KeysDraws} {xs : List w.Call}
    (h : ¬ ∃ π, Hit seeds π y xs) : (after (lax seeds y) xs).1 = (after (strict seeds y) xs).1 ∧
      Like (after (lax seeds y) xs).1.2 (after (lax seeds y) xs).2 (after (strict seeds y) xs).2 ∧
      ∀ x ys, x :: ys <:+ xs → replies (strict seeds) y ys x = replies (lax seeds) y ys x := by
  induction xs with
  | nil => exact ⟨rfl, ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr (List.Subset.refl _)⟩, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, b, c⟩ := ih fun ⟨π, z, zs, g⟩ => h ⟨π, z, zs, g.1.trans (List.suffix_cons _ _), g.2⟩
    obtain ⟨e1, e2⟩ := like_front (inv_after hl xs) b x fun π g => h ⟨π, x, xs, List.suffix_rfl, g⟩
    have r1 : after (lax seeds y) (x :: xs) = (outer (lax seeds y) x (after (lax seeds y) xs)).2 := rfl
    have r2 : after (strict seeds y) (x :: xs) = (outer (strict seeds y) x (after (strict seeds y) xs)).2 := rfl
    rw [r1, r2]
    simp only [outer, ← a]
    refine ⟨congrArg Prod.snd e1, e2, fun z zs g => (List.suffix_cons_iff.1 g).elim (fun g => ?_) (c z zs)⟩
    cases g
    simp only [replies, outer, ← a]
    exact (congrArg Prod.fst e1).symm
theorem forge_close (hw : w.Ok N B B' L ε η η' γ) (seeds : Bool) (𝒜 : w.Adversary) (D : Bool → Bool → Prop) :
    |play seeds 𝒜 (fun b e _ => D b e.2.2.1) - KeysOpen.play w.kem (toOpen seeds 𝒜) fun a d _ => D a.1 d.2.2.1| ≤
      forge seeds 𝒜 := by
  rw [play, chance_inner, open_eq]
  refine (close_along (good := fun y xs => ¬ ∃ π, Hit seeds π y xs)
    (fun xs y g => (like_after hw.keys.limit g).2.2) (fun _ _ _ _ => Iff.rfl) 𝒜).trans ?_
  simpa only [not_not] using hit_le seeds 𝒜
theorem forge_root (hw : w.Ok N B B' L ε η η' γ) (seeds : Bool) (𝒜 : w.Adversary) :
    play seeds 𝒜 (fun _ e σ => KeysOpen.FalseKeys w.kem e.1 σ.2) ≤ forge seeds 𝒜 +
      KeysOpen.play w.kem (toOpen seeds 𝒜) (fun _ d σ => KeysOpen.FalseKeys w.kem d.1 σ) +
      KeysOpen.play w.kem (toOpen seeds 𝒜) fun a _ _ => a.2 = true := by
  rw [play, chance_inner, open_eq, open_eq, add_assoc]
  refine le_trans ?_ (add_le_add (hit_le seeds 𝒜) (Tree.toReal_or' _ _ _ _))
  refine (Tree.toReal_mono' _ _ fun _ y xs h => (Classical.em (∃ π, Hit seeds π y xs)).imp_right (And.intro h)).trans
    ((Tree.toReal_or' _ _ _ _).trans (add_le_add le_rfl (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) ?_)))
  refine Tree.good_le (good := fun y xs => ¬ ∃ π, Hit seeds π y xs) (fun _ y => y) (fun _ => Set.injOn_id _)
    (fun xs y g => (like_after hw.keys.limit g).2.2) (fun _ xs y g ⟨n, h1, t, h2, h3⟩ => ?_) 𝒜
  obtain ⟨a, b, -⟩ := like_after hw.keys.limit g
  exact b.2.2.2.2.symm.imp (fun f => ⟨n, b.2.1 ▸ h1, t, f h2, b.2.2.2.1.2.2.2.2.2 ▸ h3⟩) fun f => a ▸ f
end Seed.EpochReal.World
