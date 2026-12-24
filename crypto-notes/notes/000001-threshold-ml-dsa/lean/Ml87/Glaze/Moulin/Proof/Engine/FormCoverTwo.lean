import Ml87.Glaze.Moulin.Proof.Engine.FormAlg
import Ml87.Glaze.Moulin.Proof.Engine.FormCoverStep
import Ml87.Glaze.Moulin.Proof.Engine.FormEnds
-- A copy of `Moulin.Proof.Engine.FormCoverTwo`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding.Cover
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)

attribute [local irreducible] family elt hidden Scene.exchange Scene.finish opening toss drawn secrets
  pos cen poly onCo co upload six nth cut near cell uncell lift fold challenge
def added (v : Fin 86 → O) : Field G → O
  | .line .ca => D.plain (coverW v 0) .ca + coverE (G := G) v 0 .ca | .cm g => D.hide (coverW v 0) g
  | .line (.cb g) => D.plain (coverW v 0) (.cb g) + coverE (G := G) v 0 (.cb g) | _ => 0
section
unseal nth
theorem nth_add {n : ℕ} (f g : Fin n → O) (i : ℕ) : nth (f + g) i = nth f i + nth g i := by
  unfold nth; split_ifs <;> simp
theorem nth_sub {n : ℕ} (f g : Fin n → O) (i : ℕ) : nth (f - g) i = nth f i - nth g i := by
  unfold nth; split_ifs <;> simp
theorem nth_smul {n : ℕ} (u : O) (f : Fin n → O) (i : ℕ) : nth (u • f) i = u * nth f i := by
  unfold nth; split_ifs <;> simp
end
theorem low_add (x y : O) (g : Fin 42) : low (x + y) g = low x g + low y g := strand_add _ _ _ _
theorem coverW_add (A B : Fin 86 → O) (w w' : Part G → O) : coverW A w + coverW B w' = coverW (A + B) (w + w') := by
  funext p; cases p <;> first | rfl | exact (nth_add _ _ _).symm
theorem coverE_add (A B : Fin 86 → O) (e e' : Relation G → O) : coverE A e + coverE B e' = coverE (A + B) (e + e') := by
  funext l; cases l <;> first | rfl | exact (nth_add _ _ _).symm
theorem strand_zero' (d i : ℕ) : strand d i 0 = 0 := by
  simpa using strand_smul d i 0 0
theorem plain_add (w w' : Part G → O) (l : Relation G) : D.plain (w + w') l = D.plain w l + D.plain w' l := by
  cases l with
  | ua i e => simp only [Scene.plain, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  | ub g =>
    simp only [Scene.plain, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    split_ifs <;> rw [strand_add, smul_add] <;> ring
  | ca => simp only [Scene.plain, Pi.add_apply, mul_add]
  | cb g => simp only [Scene.plain, Pi.add_apply, mul_add, low_add, smul_add]; ring
  | ko r => simp only [Scene.plain, Pi.add_apply, mul_add, smul_add]; ring
  | cl c => simp only [Scene.plain, add_zero]
theorem hide_add (w w' : Part G → O) (g : Fin 42) : D.hide (w + w') g = D.hide w g + D.hide w' g := by
  simp only [Scene.hide, Pi.add_apply, mul_add, low_add]; ring
theorem override_add (A v : Fin 86 → O) (x : FirstDraws G) :
    override (A + (1 : ℤ) • v) x = { x with w := coverW A x.w + coverW v 0, e := coverE A x.e + coverE v 0 } := by
  rw [one_smul, coverW_add, coverE_add, add_zero, add_zero]; rfl
theorem first_cover (A v : Fin 86 → O) (x : FirstDraws G) :
    D.first (override A x) (added D v) = D.first (override (A + (1 : ℤ) • v) x) := by
  rw [override_add]
  funext f
  rcases f with (l | k | r | r | g | p | l | p)
  · rcases l with (⟨i, e⟩ | g | _ | g | _ | _)
    · change pos Q0 (D.plain (coverW A x.w) (.ua i e) + coverE A x.e (.ua i e) + 0) =
        pos Q0 (D.plain (coverW A x.w + coverW v 0) (.ua i e) + (coverE A x.e + coverE (G := G) v 0) (.ua i e) + 0)
      refine congrArg (pos Q0) ?_
      rw [plain_add]
      simp [Scene.plain, coverW, coverE]
    · change pos Q0 (D.plain (coverW A x.w) (.ub g) + coverE A x.e (.ub g) + 0) =
        pos Q0 (D.plain (coverW A x.w + coverW v 0) (.ub g) + (coverE A x.e + coverE (G := G) v 0) (.ub g) + 0)
      refine congrArg (pos Q0) ?_
      rw [plain_add]
      simp [Scene.plain, coverW, coverE, strand_zero']
    · change pos Q0 (D.plain (coverW A x.w) .ca + coverE A x.e .ca + (D.plain (coverW v 0) .ca + coverE (G := G) v 0 .ca)) =
        pos Q0 (D.plain (coverW A x.w + coverW v 0) .ca + (coverE A x.e + coverE (G := G) v 0) .ca + 0)
      rw [plain_add, Pi.add_apply]; refine congrArg (pos Q0) ?_; ring
    · change pos Q0 (D.plain (coverW A x.w) (.cb g) + coverE A x.e (.cb g) +
          (D.plain (coverW v 0) (.cb g) + coverE (G := G) v 0 (.cb g))) =
        pos Q0 (D.plain (coverW A x.w + coverW v 0) (.cb g) + (coverE A x.e + coverE (G := G) v 0) (.cb g) + 0)
      rw [plain_add, Pi.add_apply]; refine congrArg (pos Q0) ?_; ring
    · rfl
    · rfl
  · change (if k ∈ D.cts then upload (D.s.a k * x.w .sk + x.nz k + 0) else 0) =
      (if k ∈ D.cts then upload (D.s.a k * (x.w .sk + 0) + x.nz k + 0) else 0)
    rw [add_zero (x.w .sk)]
  · change pos QK (D.s.ka r * x.w .sk + x.e0 r + 0) = pos QK (D.s.ka r * (x.w .sk + 0) + x.e0 r + 0)
    rw [add_zero (x.w .sk)]
  · change pos QK (Γ • (x.w .sk) - D.s.ka r * x.w .uk + x.e1 r + 0) =
      pos QK (Γ • (x.w .sk + 0) - D.s.ka r * (x.w .uk + 0) + x.e1 r + 0)
    rw [add_zero (x.w .sk), add_zero (x.w .uk)]
  · change pos Q (D.hide (coverW A x.w) g + Fin.append (six x.ym) x.gm g + D.hide (coverW v 0) g) =
      pos Q (D.hide (coverW A x.w + coverW v 0) g + Fin.append (six x.ym) x.gm g + 0)
    rw [hide_add]; refine congrArg (pos Q) ?_; ring
  · rfl
  · rfl
  · rfl
theorem front_override (A : Fin 86 → O) (x : FirstDraws G) (m : Field G → O) :
    D.front j (override A x) m = (fun F => { F with w := coverW A F.w }) <$> D.front j x m := by
  unfold Scene.front
  simp only [map_bind, map_pure]
  refine bind_congr fun r1 => bind_congr fun ga => bind_congr fun c => bind_congr fun r2 => bind_congr fun _ => ?_
  refine bind_congr fun u => bind_congr fun pm => bind_congr fun r3 => bind_congr fun r4 => ?_
  refine congrArg pure ?_
  refine congrArg (fun w => (⟨_, _, w, _, _, _, _, _⟩ : Front G)) ?_
  funext p; cases p <;> rfl
theorem map_zero' : D.map (0 : Part G → O) = 0 := by
  have h := map_add D 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h
theorem lift_zero' (φ : ℕ → ℤ) : lift φ 0 = 0 := by
  have h := lift_add φ 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h
theorem lift_neg' (φ : ℕ → ℤ) (y : O) : lift φ (-y) = -lift φ y := by
  rw [eq_neg_iff_add_eq_zero, ← lift_add, neg_add_cancel, lift_zero']
theorem hide_zero (g : Fin 42) : D.hide (0 : Part G → O) g = 0 := by
  have h := hide_add D 0 0 g
  rw [add_zero] at h
  exact left_eq_add.mp h
theorem added_eq (v : Fin 86 → O) : D.b (added D v) = D.map (coverW v 0) + coverE v 0 := by
  funext l
  cases l with
  | ua i e =>
    change (0 : O) = D.plain (coverW v 0) (.ua i e) + 0
    simp [Scene.plain, coverW]
  | ub g =>
    change (0 : O) = D.plain (coverW v 0) (.ub g) + 0
    simp [Scene.plain, coverW, strand_zero']
  | ca => rfl
  | cb g => rfl
  | ko r =>
    change (0 : O) = D.plain (coverW v 0) (.ko r) + 0
    simp [Scene.plain, coverW]
  | cl c =>
    have hs : D.secret (coverW v 0) = D.secret 0 := by funext s; cases s <;> rfl
    have h0 : shownSide (added D v) = 0 := by funext s; cases s <;> rfl
    have hz := congrFun (map_zero' D) (.cl c)
    change D.Ξ c (fun g => -D.hide 0 (g.castAdd 36)) (D.secret 0) 0 (fun _ => 0) - D.hide 0 (c.natAdd 6) = 0 at hz
    change (0 : O) - D.hide (coverW v 0) (c.natAdd 6) - (if c.val < 12 then
        D.Ξ c (fun g => D.hide (coverW v 0) (g.castAdd 36)) (shownSide (added D v)) 0 0 else 0) =
      D.Ξ c (fun g => -D.hide (coverW v 0) (g.castAdd 36)) (D.secret (coverW v 0)) 0 (fun _ => 0) -
        D.hide (coverW v 0) (c.natAdd 6) + 0
    rw [hs, h0]
    simp only [hide_zero, neg_zero, sub_zero] at hz
    unfold Scene.Ξ at hz ⊢
    split_ifs at hz ⊢ with hc
    · simp only [lift_zero', Finset.sum_const_zero, zero_add] at hz
      simp only [hz, lift_neg', Finset.sum_neg_distrib, Pi.zero_apply, lift_zero', Finset.sum_const_zero]
      ring
    · rw [hz]; ring
theorem added_congr {D D' : Scene G} (h : D'.s = D.s) (v : Fin 86 → O) : added D' v = added D v := by
  funext f; unfold added; split <;> simp only [Scene.plain, Scene.hide, h]
theorem ends_front (x : FirstDraws G) (m : Field G → O) : Ends (fun F => F.D.s = D.s) (D.front j x m).run := by
  unfold Scene.front
  refine ends_bind (ends_fly D j 1 _) ?_
  rintro ⟨r1, D1⟩ h1
  refine ends_bind (ends_true _) fun ga _ => ends_bind (ends_true _) fun c _ => ends_bind (ends_fly D1 j 2 _) ?_
  rintro ⟨r2, D2⟩ h2
  refine ends_bind (ends_true _) fun _ _ => ends_bind (ends_true _) fun u _ => ends_bind (ends_true _) fun pm _ => ?_
  refine ends_bind (ends_products _ j _ _) ?_
  rintro ⟨r3, D3⟩ h3
  refine ends_bind (ends_middle _ j _ _ _ _) ?_
  rintro ⟨kept, D4⟩ h4
  have e1 : D1.s = D.s := (congrArg Scene.s h1 :)
  have e2 : D2.s = D1.s := (congrArg Scene.s h2 :)
  have e3 : D3.s = D2.s := (congrArg Scene.s h3 :)
  have e4 : D4.s = D3.s := (congrArg Scene.s h4 :)
  exact ends_pure (e4.trans (e3.trans (e2.trans e1)))
theorem back_cover (F : Front G) (x : FirstDraws G) (m : Field G → O) (A v g : Fin 86 → O) (mw : Part G → O) (me : Relation G → O)
    (c : Coins G) : let γ := challenge c.2.2; let X := A + (1 : ℤ) • v
    Alike (Front.back j { F with w := coverW A F.w } (override A x) m (coverW (g - γ • A) mw)
        (coverE (g - γ • A) me - γ • F.D.b (added F.D v)) (pure c))
      (Front.back j { F with w := coverW X F.w } (override X x) m (coverW (g - γ • X) mw) (coverE (g - γ • X) me) (pure c)) := by
  intro γ X
  have hX : X = A + v := by simp only [X, one_smul]
  unfold Front.back
  refine Alike.bind (.refl _) fun _ => Alike.bind (.refl _) fun cu => Alike.bind (.refl _) fun ga => ?_
  extract_lets mw1 me1 m61 mw2 me2 m62
  have h1 : mw1 = mw2 + γ • coverW v 0 := by
    funext p
    cases p <;> simp only [mw1, mw2, hX, coverW, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      nth_sub, nth_smul, nth_add] <;> ring
  have h2 : me1 = me2 + γ • (coverE v 0 - F.D.b (added F.D v)) := by
    funext l
    cases l
    case ko r => exact (add_zero _).symm.trans (congrArg _ (mul_zero γ).symm)
    all_goals
      simp only [me1, me2, hX, coverE, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        nth_sub, nth_smul, nth_add]
      ring
  have h3 : F.D.map mw1 + me1 = F.D.map mw2 + me2 := by
    rw [h1, h2, map_add, map_mul _ (In_gamma _), added_eq, smul_sub, smul_add]; abel
  have h6 : m61 = m62 := by
    funext f
    cases f
    case tau l => exact congrArg (tau · l) h3
    case line l => cases l <;> rfl
    all_goals rfl
  have hz : mw1 + γ • coverW A F.w = mw2 + γ • coverW X F.w := by
    rw [h1, add_assoc, ← smul_add, coverW_add, zero_add, hX, add_comm v A]
  rw [h6]
  refine Alike.bind (.refl _) fun r => ?_
  simp only [pure_bind]
  refine (Alike.opening c _).trans (Alike.trans ?_ (Alike.opening c _).symm)
  refine Alike.bind (.refl _) fun _ => Alike.bind (.refl _) fun _ => Alike.of_eq ?_
  exact congrArg (fun z => r.2.finish j γ (m + m62) z F.pr >>= fun _ => pure F.kept) hz
end Moulin.Engine.Hiding.Cover
