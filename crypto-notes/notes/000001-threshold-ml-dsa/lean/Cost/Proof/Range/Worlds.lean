import Cost.Proof.Range.Cert
import Cost.Proof.Range.Held
/-! # Further oracles in two groups -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (left beside aside_beside)
variable {Q Q' Z Z₁ Z₂ α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type}

theorem aside_via (ν : (z : Z) → PMF (V z)) (f : (x : Q) → Prog Q' R' (R x)) (p : Prog (Q ⊕ Z) (Two R V) α) : (aside ν p).via f =
    aside ν (p.via fun | .inl x => (f x).via (left V) | .inr z => call (R := Two R' V) (.inr z)) := by
  rw [aside, aside, Common.via_map, Common.via_serve, Common.serve_via]
  refine congrArg (fun h => Prod.fst <$> p.serve h _) (funext fun x => funext fun T => ?_)
  rcases x with x | z
  · exact ((Common.via_map ..).trans (congrArg _ (Common.via_call ..))).trans (Nilas.keeps_left ν (f x) T).symm
  · rw [Common.serve_call, keeps_own, keeps_own]; cases T z <;> rfl
/-- The points of `Z` are those of `Z₁` and of `Z₂`, with their laws. -/
structure Grouped (ν : (z : Z) → PMF (V z)) (ν₁ : (z : Z₁) → PMF (V₁ z)) (ν₂ : (z : Z₂) → PMF (V₂ z)) where
  (e : Z₁ ⊕ Z₂ → Z) (inj : Injective e) (same : ∀ y, V (e y) = Two V₁ V₂ y)
  (law₁ : ∀ z, (ν (e (.inl z))).map (cast (same (.inl z))) = ν₁ z) (law₂ : ∀ z, (ν (e (.inr z))).map (cast (same (.inr z))) = ν₂ z)
variable {ν : (z : Z) → PMF (V z)} {ν₁ : (z : Z₁) → PMF (V₁ z)} {ν₂ : (z : Z₂) → PMF (V₂ z)}
def Grouped.ask (S : Grouped ν ν₁ ν₂) (y : Z₁ ⊕ Z₂) : Prog (Q ⊕ Z) (Two R V) (Two V₁ V₂ y) := cast (S.same y) <$> call (R := Two R V) (.inr (S.e y))
def Grouped.sort (S : Grouped ν ν₁ ν₂) : (x : (Q ⊕ Z₁) ⊕ Z₂) → Prog (Q ⊕ Z) (Two R V) (Two (Two R V₁) V₂ x)
  | .inl (.inl x) => call (R := Two R V) (.inl x) | .inl (.inr z) => S.ask (.inl z) | .inr z => S.ask (.inr z)
theorem Grouped.aside (S : Grouped ν ν₁ ν₂) (p : Prog ((Q ⊕ Z₁) ⊕ Z₂) (Two (Two R V₁) V₂) α) : Ladder.Same (Common.aside ν (p.via S.sort)) (Common.aside ν₁ (Common.aside ν₂ p)) := by
  have key : ∀ T T₁ T₂, (∀ z, (T (S.e (.inl z))).map (cast (S.same (.inl z))) = T₁ z) → (∀ z, (T (S.e (.inr z))).map (cast (S.same (.inr z))) = T₂ z) →
      Alike (Prod.fst <$> (p.via S.sort).serve (keeps ν) T) (Prod.fst <$> (Prod.fst <$> p.serve (keeps ν₂) T₂).serve (keeps ν₁) T₁) := by
    induction p with
    | ret a => exact fun _ _ _ _ _ => .refl _
    | draw l k ih => exact fun T T₁ T₂ a b => Alike.draw l fun y _ => ih y T T₁ T₂ a b
    | ask x k ih =>
      intro T T₁ T₂ a b
      have off {y y' : Z₁ ⊕ Z₂} (h : y' ≠ y) (v) : update T (S.e y) v (S.e y') = T (S.e y') := update_of_ne (fun e => h (S.inj e)) ..
      rcases x with (x | z) | z
      · exact Alike.ask (R := R) x fun r => ih r T T₁ T₂ a b
      · change Alike (Prod.fst <$> (keeps (V := R) ν (.inr (S.e (.inl z))) T).bind fun r => ((k (cast (S.same (.inl z)) r.1)).via S.sort).serve (keeps ν) r.2)
          (Prod.fst <$> (keeps (V := R) ν₁ (.inr z) T₁).bind fun r => (Prod.fst <$> (k r.1).serve (keeps ν₂) T₂).serve (keeps ν₁) r.2)
        rw [keeps_own, keeps_own, ← a z, ← S.law₁ z]
        cases T (S.e (.inl z))
        · refine Alike.map _ _ fun v _ => ih _ _ _ _ (fun z' => ?_) fun z' => (congrArg _ (off (y := .inl z) (y' := .inr z') nofun _)).trans (b z')
          by_cases u : z' = z
          · subst u; simp only [update_self]; rfl
          · dsimp only; rw [off fun e => u (Sum.inl.inj e), update_of_ne u, a]
        · exact ih _ T T₁ T₂ a b
      · change Alike (Prod.fst <$> (keeps (V := R) ν (.inr (S.e (.inr z))) T).bind fun r => ((k (cast (S.same (.inr z)) r.1)).via S.sort).serve (keeps ν) r.2)
          (Prod.fst <$> (Prod.fst <$> (keeps (V := Two R V₁) ν₂ (.inr z) T₂).bind fun r => (k r.1).serve (keeps ν₂) r.2).serve (keeps ν₁) T₁)
        rw [keeps_own, keeps_own, ← b z, ← S.law₂ z]
        cases T (S.e (.inr z))
        · refine Alike.map _ _ fun v _ => ih _ _ _ _ (fun z' => (congrArg _ (off (y := .inr z) (y' := .inl z') nofun _)).trans (a z')) fun z' => ?_
          by_cases u : z' = z
          · subst u; simp only [update_self]; rfl
          · dsimp only; rw [off fun e => u (Sum.inr.inj e), update_of_ne u, b]
        · exact ih _ T T₁ T₂ a b
  exact fun σ h s => (key _ _ _ (fun _ => rfl) fun _ => rfl).lawWith_eq h s
/-- The calls of a forger with further oracles, in two orders. -/
def mingled : (x : (Bytes ⊕ Bytes) ⊕ Z) → Prog ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Two (Two (fun _ => Out) fun _ => Option Sig) V x)
  | .inl (.inl y) => call (R := Two (Two _ V) _) (.inl (.inl y)) | .inl (.inr m) => call (R := Two (Two _ V) fun _ => Option Sig) (.inr m)
  | .inr z => call (R := Two (Two _ V) _) (.inl (.inr z))
def sorted : (x : (Bytes ⊕ Z) ⊕ Bytes) → Prog ((Bytes ⊕ Bytes) ⊕ Z) (Two (Two (fun _ => Out) fun _ => Option Sig) V) (Two (Two (fun _ => Out) V) (fun _ => Option Sig) x)
  | .inl (.inl y) => call (R := Two (Two _ _) V) (.inl (.inl y)) | .inl (.inr z) => call (R := Two (Two _ _) V) (.inr z)
  | .inr m => call (R := Two (Two _ fun _ => Option Sig) V) (.inl (.inr m))
theorem euf_mingled [∀ z, Countable (V z)] (L : ℕ) (B : Instance → Prog ((Bytes ⊕ Bytes) ⊕ Z) (Two (Two (fun _ => Out) fun _ => Option Sig) V) (Bytes × Sig)) :
    (stock L).euf World.rom.env (fun pk => aside ν (B pk)) = (World.romWith ν).euf65 false L fun pk => (B pk).via mingled := by
  let I := (World.romWith ν).mldsa false Stock.key L 55
  have o (sk) : beside V ((stock L).oracle sk) = fun y s => (mingled y).serve (I.oracle sk) s := by
    funext y s
    rcases y with (y | m) | y
    · rfl
    · exact ((Common.via_map ..).trans (congrArg _ (Common.via_sign' ..))).trans (Common.serve_call (R := Two (Two _ V) fun _ => Option Sig) (I.oracle sk) (.inr m) s).symm
    · rfl
  refine .trans ?_ (Common.Ladder.pr_aside ν _).symm
  refine congrArg World.rom.Pr (.trans (aside_beside ν (stock L).keygen (fun k => B k.1) (fun k => (stock L).oracle k.2) (fun _ => []) fun k r =>
    (stock L).verify k.1 r.1.1 r.1.2 >>= fun v => pure (v ∧ r.1.1 ∉ r.2.map Prod.fst)).symm (congrArg (aside _) (congrArg₂ Prog.bind rfl (funext fun k => ?_))))
  exact congrArg₂ Prog.bind ((congrArg (Prog.serve · _ _) (o _)).trans (Common.serve_via ..).symm)
    (funext fun r => (Common.via_bind ..).trans (congrArg (Prog.bind · _) (Common.via_accepts' ..)))
theorem euf_sorted [∀ z, Countable (V z)] (L : ℕ) (B : Instance → Prog ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Sig)) :
    (World.romWith ν).euf65 false L B = World.rom.euf65 false L fun pk => aside ν ((B pk).via sorted) := by
  refine .trans (congrArg _ (funext fun pk => ?_)) (euf_mingled (ν := ν) L _).symm
  refine (Common.via_self _).symm.trans (.trans (congrArg (Prog.via · _) (funext ?_)) (Common.via_via ..).symm)
  rintro ((y | z) | m) <;> rfl
/-- A solver around a forger that keeps oracles of its own. -/
theorem run_aside {I Q₀ α₀ I' α' : Type} {R₀ : Q₀ → Type} (P : Plays I Q₀ R₀ α₀ I' Q R α') (B : I → Prog (Q₀ ⊕ Z) (Two R₀ V) α₀) (i : I') :
    P.run (fun j => aside ν (B j)) i = aside ν ((P.first i).via (left V) >>= fun y => (B y.1).serve (beside V P.host) y.2 >>= fun r => (P.last r.1 r.2).via (left V)) :=
  (aside_beside ν (P.first i) (fun y => B y.1) (fun _ => P.host) (·.2) fun _ r => P.last r.1 r.2).symm
end Cost.Range
