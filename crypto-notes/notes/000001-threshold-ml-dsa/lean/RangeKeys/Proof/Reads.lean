import RangeKeys.Proof.Show
import Common.Hops.Proof.Table
/-! # Pads read by digest: the box `factoring true` is the reduction's own pair of tables -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Q' Z Z' α β : Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

instance cellCountable : ∀ z : Cell G, Countable (Cell.Ans G z)
  | .inl _ => inferInstanceAs (Countable Out)
  | .inr (.cm ..) => inferInstanceAs (Countable Dig)
  | .inr (.pad ..) => inferInstanceAs (Countable (Cover G))
  | .inr (.sealed _) => inferInstanceAs (Countable (Dig × Cover G))
  | .inr (.points _) => inferInstanceAs (Countable (Fin G.f → Dealt))
  | .inr (.vec _) => inferInstanceAs (Countable Pair)
instance twoCountable [∀ z, Countable (V z)] [∀ z, Countable (V' z)] : ∀ z, Countable (Two V V' z)
  | .inl z => inferInstanceAs (Countable (V z))
  | .inr z => inferInstanceAs (Countable (V' z))
abbrev Values (G : Setting) := (y : ToSigner G ⊕ Own G) → Two ShortLived.Move.Reply Own.Ans y
/-- The values that code of the reduction reads through `route`. -/
def valuesOf (c : (z : Cell G) → Cell.Ans G z) : Values G
  | .inl (.hash x) => c (.inl x)
  | .inl (.key ..) | .inl (.open ..) | .inl (.answer _) => none
  | .inr z => c (.inr z)
theorem fixed_route (T : (y : Q' ⊕ Cell G) → Two R' (Cell.Ans G) y) (p : Lower G α) :
    fixed T (p.via route) = fixed (valuesOf fun z => T (.inr z)) p :=
  fixed_via' T _ _ (fun | .inl (.hash _) | .inl (.key ..) | .inl (.open ..) | .inl (.answer _) | .inr _ => rfl) p
variable (g : Values G) (fresh : Label G → Op → Dig × Cover G) (E : Fin G.f ↪ Party G)
/-- The answer of `G`, from the lots shown or else from `fresh`. -/
def answerOf (u : Shown G) (e : Label G) (op : Op) : Dig × Cover G :=
  ((u e).filter (·.1 = op)).elim (fresh e op) fun y => ((sealOf g e).1, y.2)
/-- The host of the games 3 to 5 of the plan, at fixed tables. -/
def idealHost (A : Mat) : (y : Need G ⊕ Bytes) → Shown G → PMF (Wants G y × Shown G)
  | .inl (.commit e op), u => .pure (answerOf g fresh u e op, u)
  | .inl (.test e op), u => .pure (some (answerOf g fresh u e op), u)
  | .inl x, u => meaning g E A x u
  | .inr x, u => .pure (g (.inl (.hash x)), u)
def idealLaw (a : Rho × Mat) (𝒜 : Adversary G) : PMF Bool :=
  (lawWith (idealHost g fresh E a.2) (core a false 𝒜) fun _ => none).map Prod.fst
theorem sem_answerG (e : Label G) (op : Op) (u) : sem g (answerG e op) u =
    .pure (answerOf g (fun e op => (g (.inr (.cm e op)), g (.inr (.pad e (g (.inr (.cm e op))))))) u e op, u) := by
  rw [answerG, sem_bind, sem_get, PMF.pure_bind, answerOf]
  cases (u e).filter (·.1 = op) <;> rfl
theorem fixed_answerF (T : (y : (Label G × Op) ⊕ Cell G) → Two (Fresh G) (Cell.Ans G) y) (e op u) :
    fixed T (answerF e op u) = .pure (answerOf (valuesOf fun z => T (.inr z)) (fun e op => T (.inl (e, op))) u e op) := by
  rw [answerF, answerOf]
  cases (u e).filter (·.1 = op) <;> rfl
variable {E} {w : ℕ}
/-- A run of `core` at a fixed table, under a host that means `idealHost` on valid needs. -/
theorem fixed_core (hG : G.Fit E w) (a : Rho × Mat) (𝒜 : Adversary G) (T : (z : Z) → V z)
    (S : (y : Need G ⊕ Bytes) → Shown G → Prog Z V (Wants G y × Shown G))
    (h : ∀ y u, Sum.elim Need.Valid (fun _ => True) y → fixed T (S y u) = idealHost g fresh E a.2 y u) :
    fixed T (Prod.fst <$> (core a false 𝒜).serve S fun _ => none) = idealLaw g fresh E a 𝒜 := by
  rw [Hop.fixed_map, fixed_serve', lawWith_only h (core_valid hG a false 𝒜), idealLaw]
/-- The code of `reading` at the matrix `a`. -/
def readingAt (E : Fin G.f ↪ Party G) (𝒜 : Adversary G) (a : Rho × Mat) : Under (Fresh G) (Cell.Ans G) Bool :=
  Prod.fst <$> (core a false 𝒜).serve (serving cellH (fun A x u => match x with
    | .commit e op => (·, u) <$> answerF e op u
    | .test e op => (fun o => (some o, u)) <$> answerF e op u
    | x => (simulated E A none x u).via route) a.2) (fun _ => none : Shown G)
theorem fixed_reading (hG : G.Fit E w) (𝒜 : Adversary G) (a) (T : (y : (Label G × Op) ⊕ Cell G) → Two (Fresh G) (Cell.Ans G) y) :
    fixed T (readingAt E 𝒜 a) = idealLaw (valuesOf fun z => T (.inr z)) (fun e op => T (.inl (e, op))) E a 𝒜 := by
  refine fixed_core _ _ hG a 𝒜 T _ fun y u hy => ?_
  rcases y with x | x
  · have hs := sem_simulated (valuesOf fun z => T (.inr z)) E a.2 x hy u
    cases x with
    | commit e op => exact (Hop.fixed_map ..).trans (by rw [fixed_answerF, PMF.pure_map]; rfl)
    | test e op => exact (Hop.fixed_map ..).trans (by rw [fixed_answerF, PMF.pure_map]; rfl)
    | _ => exact (fixed_route T _).trans hs
  · rfl
/-- The law reads `H`, the digests and bodies, the points and the short vectors alone. -/
theorem idealLaw_congr {g g' : Values G} (h1 : ∀ x, g (.inl (.hash x)) = g' (.inl (.hash x))) (h2 : sealOf g = sealOf g')
    (h3 : pointsOf g = pointsOf g') (h4 : vecOf g = vecOf g') (a 𝒜) : idealLaw g fresh E a 𝒜 = idealLaw g' fresh E a 𝒜 := by
  have e1 : padOf g = padOf g' := by funext A e; rw [padOf, padOf, h2, h4]
  have e2 : opPart g = opPart g' := by funext E u e l; rw [opPart, opPart, h3]
  have e3 : vecPart g = vecPart g' := by funext E e l; rw [vecPart, vecPart, h3, h4]
  have e4 : vecsPart g = vecsPart g' := by funext E κ π w l; rw [vecsPart, vecsPart, e3]
  have : idealHost g fresh E a.2 = idealHost g' fresh E a.2 := by
    funext y u; rcases y with x | x
    · cases x <;> simp only [idealHost, meaning, answerOf, h1, h2, h3, h4, e1, e2, e3, e4]
    · simp only [idealHost, h1]
  rw [idealLaw, idealLaw, this]
/-- The code of `idealGame false` at the matrix `a`. -/
def openAt (E : Fin G.f ↪ Party G) (𝒜 : Adversary G) (a : Rho × Mat) : Under Nothing (Cell.Ans G) Bool :=
  Prod.fst <$> (core a false 𝒜).serve (serving cellH (fun A x u => match false, x with
    | false, .test e op => ((some <$> answerG e op : Sim G _) u).via route
    | _, x => (simulated E A none x u).via route) a.2) (fun _ => none : Shown G)
theorem fixed_open (hG : G.Fit E w) (𝒜 : Adversary G) (a) (c : (z : Cell G) → Cell.Ans G z) :
    fixed c (raise (openAt E 𝒜 a)) = idealLaw (valuesOf c)
      (fun e op => (c (.inr (.cm e op)), c (.inr (.pad e (c (.inr (.cm e op))))))) E a 𝒜 := by
  let T : (y : Empty ⊕ Cell G) → Two Nothing (Cell.Ans G) y := fun | .inl e => e.elim | .inr z => c z
  refine (fixed_via' c _ T (fun y => by rcases y with e | z; exacts [e.elim, rfl]) _).trans
    (fixed_core _ _ hG a 𝒜 _ _ fun y u hy => ?_)
  rcases y with x | x
  · have hs := sem_simulated (valuesOf c) E a.2 x hy u
    cases x with
    | commit e op => exact (fixed_route T _).trans (sem_answerG (valuesOf c) ..)
    | test e op =>
      exact (fixed_route T _).trans ((sem_map (valuesOf c) ..).trans (by rw [sem_answerG, PMF.pure_map]; rfl))
    | _ => exact (fixed_route T _).trans hs
  · rfl
/-- A box with no state and no draw, at a fixed table. -/
theorem fixed_under (T : (z : Z ⊕ Z') → Two V V' z) (h : (x : Q') → Unit → Prog Z' V' (R' x × Unit)) (b : (x : Q') → R' x)
    (e : ∀ x, fixed (fun z => T (.inr z)) (h x ()) = .pure (b x, ())) (p : Under R' V α) :
    fixed T (Prod.fst <$> p.serve (Hop.under V h) ()) = fixed (fun | .inl x => b x | .inr z => T (.inl z)) p := by
  rw [Hop.fixed_map, fixed_serve', fixed_eq_lawWith]
  congr 2; funext y s
  rcases y with x | z
  · exact (fixed_via' T _ (fun z => T (.inr z)) (fun _ => rfl) _).trans (e x)
  · rfl
theorem serve_draw {σ : Type} (l : PMF β) (f : β → Under R' V α) (h : (y : Q' ⊕ Z) → σ → Prog Z' V' (Two R' V y × σ)) (s : σ) :
    Prod.fst <$> (sample l >>= f).serve h s = .draw l fun b => Prod.fst <$> (f b).serve h s := rfl
theorem chance_reading {τ : Type} (𝒜 : Adversary G) (ν' : (z : Z') → PMF (V' z)) (s : τ)
    (h : (x : Label G × Op) → τ → Prog Z' V' (Fresh G x × τ)) :
    (Hop.box ν' s h fun _ => True).chance ((reading E).run 𝒜) = (((unif (Rho × Mat)).bind fun a => lazy (laws (Cell.law G) ν')
      (Prod.fst <$> (readingAt E 𝒜 a).serve (Hop.under _ h) s) fun _ => none) true).toReal :=
  box_aside _ ν' s h (judged_run ..)
theorem bind_le {l : PMF α} {f f' : α → PMF Bool} (h : ∀ a, f a true ≤ f' a true) :
    (l.bind f true).toReal ≤ (l.bind f' true).toReal :=
  ENNReal.toReal_mono (PMF.apply_ne_top _ _) (by
    rw [PMF.bind_apply, PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _)

/-- The cells of the box: digests by label and opening, and pads by label and digest. -/
abbrev Split (G : Setting) := SmallRange.Cell (Label G × Op) Dig fun _ : Label G => Cover G
instance : ∀ z, Countable (Split G z) | .inl _ => inferInstanceAs (Countable Dig) | .inr _ => inferInstanceAs (Countable (Cover G))
def toSplit : Cell G → Cell G ⊕ (Label G × Op) ⊕ Label G × Dig
  | .inr (.cm e op) => .inr (.inl (e, op))
  | .inr (.pad e d) => .inr (.inr (e, d))
  | z => .inl z
def ofSplit : (z : Cell G) → Two (Cell.Ans G) (Split G) (toSplit z) → Cell.Ans G z
  | .inl _, v | .inr (.cm ..), v | .inr (.pad ..), v | .inr (.sealed _), v | .inr (.points _), v | .inr (.vec _), v => v
theorem toSplit_injective : Injective (toSplit (G := G)) := by
  rintro (x | ⟨e, op⟩ | ⟨e, d⟩ | e | e | e) (x' | ⟨e', op'⟩ | ⟨e', d'⟩ | e' | e' | e') h <;> simp_all [toSplit]
theorem reads : Reads := by
  intro G E w hG 𝒜
  rw [factorBox, factoring, chance_reading, idealGame, game_aside _ _ _ (judged_run ..)]
  refine bind_le fun a => ?_
  refine le_of_le_of_eq (lazy_le_of_fixed _ fun T => le_of_eq ?_) (congrArg (· true)
    (Moment.tables.1 _ _ _ _ _ (Cell.law G) _ toSplit ofSplit _ toSplit_injective fun z => ?_))
  · rw [fixed_under T _ (fun x => (T (.inr (.inl x)), T (.inr (.inr (x.1, T (.inr (.inl x))))))) fun _ => rfl,
      fixed_reading hG, fixed_via' T _ (fun z => ofSplit z (T (toSplit z))) fun _ => rfl]
    refine congrArg (· true) (Eq.trans ?_ (fixed_open hG 𝒜 a fun z => ofSplit z (T (toSplit z))).symm)
    exact idealLaw_congr (g := valuesOf fun z => T (.inl z)) (g' := valuesOf fun z => ofSplit z (T (toSplit z))) _
      (fun _ => rfl) rfl rfl rfl a 𝒜
  · rcases z with x | ⟨e, op⟩ | ⟨e, d⟩ | e | e | e <;> exact PMF.map_id _
end RangeKeys
