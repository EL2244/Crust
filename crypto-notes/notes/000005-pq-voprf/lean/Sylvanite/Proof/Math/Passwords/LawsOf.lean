import Sylvanite.Proof.Math.Passwords.Keys
import Sylvanite.Proof.Math.Passwords.ToolsFlat
/-! `Laws` from `Effect.Peeks` and `HLaws`. -/
open ENNReal MeasureTheory
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Sylvanite.Comp Privacy
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512

section
variable {B Z Y α : Type} {RB : B → Type} {RZ : Z → Type} {RY : Y → Type}
  [DecidableEq B] [∀ q, Fintype (RB q)] [∀ q, Nonempty (RB q)] [DecidableEq Z] [∀ q, Fintype (RZ q)]
  [∀ q, Nonempty (RZ q)] [DecidableEq Y] [∀ q, Fintype (RY q)] [∀ q, Nonempty (RY q)]

/-- Substituting `k` for the calls of a program leaves its output distribution unchanged. -/
structure Renames (k : ∀ q, Comp (Z ⊕ Y) (SumR RZ RY) (RB q)) : Prop where
  out : ∀ {α : Type} (d : Comp B RB α), out (unif _) (d.subst k) [] = out (unif RB) d []

variable {k : ∀ q, Comp (Z ⊕ Y) (SumR RZ RY) (RB q)}

theorem Renames.pr (h : Renames k) (d : Comp B RB α) (E) : Pr (Sylvanite.out (unif RB) d []) E =
    ∫⁻ Φ, Pr (Sylvanite.out (unif RY) (d.subst fun q => (k q).subst (fixC Φ)) []) E ∂fnLaw RZ := by
  simp only [← h.out d, pr_out_fix, subst_subst]

theorem meas_cond (d : Comp B RB α) (E) : @Measurable _ _ (@MeasurableSpace.pi _ RZ fun _ => ⊤) _ fun Φ =>
    Pr (out (unif RY) (d.subst fun q => (k q).subst (fixC Φ)) []) E := by
  simpa only [subst_subst] using meas_out_fix (d.subst k) E

theorem Renames.le (h : Renames k) {d : Comp B RB α} {E ε}
    (hp : ∀ Φ, Pr (Sylvanite.out (unif RY) (d.subst fun q => (k q).subst (fixC Φ)) []) E ≤ ε) :
    Pr (Sylvanite.out (unif RB) d []) E ≤ ε := by
  rw [h.pr]; exact (lintegral_mono hp).trans_eq (by simp)

theorem Renames.near {B' Y' : Type} {RB' : B' → Type} {RY' : Y' → Type} [DecidableEq B']
    [∀ q, Fintype (RB' q)] [∀ q, Nonempty (RB' q)] [DecidableEq Y'] [∀ q, Fintype (RY' q)]
    [∀ q, Nonempty (RY' q)] {k' : ∀ q, Comp (Z ⊕ Y') (SumR RZ RY') (RB' q)} (h : Renames k)
    (h' : Renames k') {d : Comp B RB α} {d' : Comp B' RB' α} {n ε}
    (hp : ∀ Φ, AtMostTimes n ε (Sylvanite.out (unif RY) (d.subst fun q => (k q).subst (fixC Φ)) [])
      (Sylvanite.out (unif RY') (d'.subst fun q => (k' q).subst (fixC Φ)) [])) :
    AtMostTimes n ε (Sylvanite.out (unif RB) d []) (Sylvanite.out (unif RB') d' []) := fun E => by
  rw [h.pr, h'.pr]
  refine (lintegral_mono fun Φ => hp Φ E).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp)]; simp

theorem Renames.close {B' Y' : Type} {RB' : B' → Type} {RY' : Y' → Type} [DecidableEq B']
    [∀ q, Fintype (RB' q)] [∀ q, Nonempty (RB' q)] [DecidableEq Y'] [∀ q, Fintype (RY' q)]
    [∀ q, Nonempty (RY' q)] {k' : ∀ q, Comp (Z ⊕ Y') (SumR RZ RY') (RB' q)} (h : Renames k)
    (h' : Renames k') {d : Comp B RB α} {d' : Comp B' RB' α} {ε}
    (hp : ∀ Φ, Close ε (Sylvanite.out (unif RY) (d.subst fun q => (k q).subst (fixC Φ)) [])
      (Sylvanite.out (unif RY') (d'.subst fun q => (k' q).subst (fixC Φ)) [])) :
    Close ε (Sylvanite.out (unif RB) d []) (Sylvanite.out (unif RB') d' []) := Close.of_le fun E => by
  rw [h.pr, h'.pr]
  refine (lintegral_mono fun Φ => (hp Φ E).1).trans_eq ?_
  rw [lintegral_add_right _ measurable_const]; simp
end

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} {P G₁ G A α : Type}
  {RP : P → Type} [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]

abbrev ZR (O : Type) (RP : P → Type) : Point ⊕ P → Type := SumR (fun _ => O) RP

open Classical in
/-- What an operation reads at the points. -/
noncomputable def seenPt (blank : O) (Φ : ∀ z, ZR O RP z) (L : Point → Prop) (p : Point) : O :=
  if L p then blank else Φ (.inl p)

/-! ### Collisions and search -/

def kH : ∀ q : X ⊕ P, Comp ((Point ⊕ P) ⊕ Bytes) (SumR (ZR O RP) H) (SumR (RX O) RP q)
  | .inl (.inl s) => Comp.ask (R := SumR (ZR O RP) H) (.inr s)
  | .inl (.inr p) => Comp.ask (R := SumR (ZR O RP) H) (.inl (.inl p))
  | .inr p => Comp.ask (R := SumR (ZR O RP) H) (.inl (.inr p))

theorem renames_kH : Renames (kH (O := O) (RP := RP)) := ⟨fun d => out_rename _
  (fun q q' => q' = Sum.elim (Sum.elim .inr (.inl ∘ .inl)) (.inl ∘ .inr) q)
  (by rintro ((a | a) | a) ((b | b) | b) _ rfl h <;> simp_all)
  (by rintro ((a | a) | a) <;> exact ⟨_, rfl, id, (id_map _).symm, PMF.map_id _⟩) d⟩

noncomputable def trH (Φ : ∀ z, ZR O RP z) : ∀ q : ((ef.model blank).E ⊕ X) ⊕ P,
    Comp (HSig ef) (HAns ef) (SumR (SumR (ef.model blank).RE (RX O)) RP q)
  | .inl (.inl e) => Comp.ask (R := HAns ef) (.inl (e.1, seenPt blank Φ e.2))
  | .inl (.inr (.inl s)) => hblk ef s
  | .inl (.inr (.inr p)) => .pure (Φ (.inl p))
  | .inr p => .pure (Φ (.inr p))

theorem flat_kH (Φ) (c : (ef.model blank).Adv P RP α) :
    out (unif H) ((ef.flat blank c).subst fun q => (kH q).subst (fixC Φ)) [] = hrun ef (c.subst (trH Φ)) := by
  rw [hrun, sim_subst, Effect.flat, subst_map, subst_sim]
  congr 3; funext q t
  rcases q with (e | s | p) | p
  · refine Eq.trans ?_ (bind_pure' _).symm
    refine (subst_subst _ _ ((ef.impl e.1 t).subst (masked blank e.2))).trans
      ((subst_subst _ _ (ef.impl e.1 t)).trans (congrArg (subst · (ef.impl e.1 t)) (funext fun x => ?_)))
    rcases x with s | p
    · rfl
    · simp only [masked, atPoints, seenPt]; split_ifs <;> rfl
  all_goals rfl

theorem cost_trH (Φ : ∀ z, ZR O RP z) {c : (ef.model blank).Adv P RP α} {T} (h : Hashes c T) :
    (c.subst (trH Φ)).Cost (Sum.elim (fun e => ef.cost e.1) fun _ => 1) T :=
  Cost.subst (by
    rintro ((e | s | p) | p)
    exacts [Cost.ask (R := HAns ef) _, Cost.ask (R := HAns ef) _, .pure _ _, .pure _ _]) h

/-! ### Keys -/
variable [DecidableEq G₁] [DecidableEq G] [Fintype A] [Nonempty A] (e : G₁ → G)

def kG : ∀ q : X ⊕ (G₁ ⊕ P), Comp ((Point ⊕ P) ⊕ (G ⊕ Bytes)) (SumR (ZR O RP) (SumR (fun _ => A) H))
    (SumR (RX O) (SumR (fun _ => A) RP) q)
  | .inl (.inl s) => Comp.ask (R := SumR (ZR O RP) (SumR (fun _ => A) H)) (.inr (.inr s))
  | .inl (.inr p) => Comp.ask (R := SumR (ZR O RP) (SumR (fun _ => A) H)) (.inl (.inl p))
  | .inr (.inl g) => Comp.ask (R := SumR (ZR O RP) (SumR (fun _ => A) H)) (.inr (.inl (e g)))
  | .inr (.inr p) => Comp.ask (R := SumR (ZR O RP) (SumR (fun _ => A) H)) (.inl (.inr p))

theorem renames_kG (he : Function.Injective e) : Renames (kG (O := O) (RP := RP) (A := A) e) :=
  ⟨fun d => out_rename _
    (fun q q' => q' = Sum.elim (Sum.elim (.inr ∘ .inr) (.inl ∘ .inl))
      (Sum.elim (.inr ∘ .inl ∘ e) (.inl ∘ .inr)) q)
    (by rintro ((a | a) | a | a) ((b | b) | b | b) _ rfl h <;> simp_all [he.eq_iff])
    (by rintro ((a | a) | a | a) <;> exact ⟨_, rfl, id, (id_map _).symm, PMF.map_id _⟩) d⟩

noncomputable def trG (Φ : ∀ z, ZR O RP z) : ∀ q : ((ef.model blank).E ⊕ X) ⊕ (G₁ ⊕ P),
    GProg ef G (fun _ => A) (SumR (SumR (ef.model blank).RE (RX O)) (SumR (fun _ => A) RP) q)
  | .inl (.inl o) => Comp.ask (R := SumR (fun _ => A) (HAns ef)) (.inr (.inl (o.1, seenPt blank Φ o.2)))
  | .inl (.inr (.inl s)) => Comp.ask (R := SumR (fun _ => A) (HAns ef)) (.inr (.inr s))
  | .inl (.inr (.inr p)) => .pure (Φ (.inl p))
  | .inr (.inl g) => Comp.ask (R := SumR (fun _ => A) (HAns ef)) (.inl (e g))
  | .inr (.inr p) => .pure (Φ (.inr p))

theorem flat_kG (Φ) (c : (ef.model blank).Adv (G₁ ⊕ P) (SumR (fun _ => A) RP) α) :
    ((ef.flat blank c).subst fun q => (kG e q).subst (fixC Φ)) = gflat ef (c.subst (trG e Φ)) := by
  rw [gflat, sim_subst, Effect.flat, subst_map, subst_sim]
  congr 2; funext q t
  rcases q with (o | s | p) | g | p
  · refine Eq.trans ?_ (bind_pure' _).symm
    refine (subst_subst _ _ ((ef.impl o.1 t).subst (masked blank o.2))).trans
      ((subst_subst _ _ (ef.impl o.1 t)).trans (Eq.trans (congrArg (subst · (ef.impl o.1 t))
        (funext fun x => ?_)) (subst_subst _ _ (ef.impl o.1 t)).symm))
    rcases x with s | p
    · rfl
    · simp only [masked, atPoints, seenPt]; split_ifs <;> rfl
  all_goals rfl

theorem near_model {U Rest : Type} [DecidableEq U] [DecidableEq Rest] {ins : Rest → A → Bytes} {T N n : ℕ}
    {δ : ℝ≥0∞} (h : ∀ c : GProg ef (U × Rest) (fun _ => Block) α, c.Cost (wG ef) T →
      c.Cost (Sum.elim (fun _ => 1) fun _ => 0) N →
      AtMostTimes n δ (out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) []) (out (unif _) (gflat ef c) []))
    {c : (ef.model blank).Adv ((U × Rest) ⊕ P) (SumR (fun _ => Block) RP) α} (hT : Hashes c T)
    (hN : Calls c (Sum.elim (fun _ => 1) fun _ => 0) N) :
    AtMostTimes n δ (runP _ (c.subst (keyed _ ins))) (runP _ c) := by
  rw [runP_eq_out, runP_eq_out]
  refine (renames_kG (fun u : U => (u, ())) fun _ _ h => (Prod.mk.inj h).1).near
    (renames_kG id Function.injective_id) fun Φ => ?_
  rw [flat_kG, flat_kG]
  convert h (c.subst (trG id Φ)) ?_ ?_ using 2
  · rw [← gflat_sim, show ∀ c' : GProg ef (U × Unit) (fun _ => A) (α × Unit),
      Prod.fst <$> gflat ef c' = gflat ef (Prod.fst <$> c') from fun _ => by simp [gflat]]
    congr 1
    clear hT hN h
    induction c with
    | pure a => rfl
    | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
    | query q k ih =>
      rcases q with (o | s | p) | ⟨u, r⟩ | p
      · exact congrArg (Comp.query _) (funext ih)
      · exact congrArg (Comp.query _) (funext ih)
      · exact ih _
      · exact congrArg (Comp.query _) (funext fun a => congrArg (Comp.query _) (funext ih))
      · exact ih _
  · exact Cost.subst (by
      rintro ((o | s | p) | g | p)
      exacts [Cost.ask (R := SumR _ (HAns ef)) _, Cost.ask (R := SumR _ (HAns ef)) _, .pure _ _,
        Cost.ask (R := SumR _ (HAns ef)) _, .pure _ _]) hT
  · exact Cost.subst (by
      rintro ((o | s | p) | g | p)
      exacts [Cost.ask (R := SumR _ (HAns ef)) _, Cost.ask (R := SumR _ (HAns ef)) _, .pure _ _,
        Cost.ask (R := SumR _ (HAns ef)) _, .pure _ _]) hN

theorem keys_model {U Rest : Type} [DecidableEq U] [DecidableEq Rest] {ins : Rest → A → Bytes} {T N : ℕ}
    {δ : ℝ≥0∞} (h : ∀ c : GProg ef (U × Rest) (fun _ => Block) α, c.Cost (wG ef) T →
      c.Cost (Sum.elim (fun _ => 1) fun _ => 0) N →
      Close δ (out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) []) (out (unif _) (gflat ef c) []))
    {c : (ef.model blank).Adv ((U × Rest) ⊕ P) (SumR (fun _ => Block) RP) α} (hT : Hashes c T)
    (hN : Calls c (Sum.elim (fun _ => 1) fun _ => 0) N) :
    Close δ (runP _ (c.subst (keyed _ ins))) (runP _ c) := Close.of_le fun E => by
  simpa using near_model (n := 1) (fun c a b E => by simpa using (h c a b E).1) hT hN E

theorem laws_of {f g} {L : Loss} (hp : ef.Peeks f) (hf : Concave f g) (hH : HLaws ef L)
    (hL : ∀ (T N : ℕ) lam, g T (T * ((N + 1) * lam)) + (N + 1) ^ 2 * lam ≤ L.keys T N lam)
    (hA : ∀ (T : ℕ) p a, f T (T * p) a ≤ 2 * a + L.one T p 0) :
    Laws (ef.model blank) L where
  keys _ _ _ hi hl _ T N hT hN := (keys_model (fun _ => keys_flat hi hl hp hf) hT hN).mono (hL T N _)
  keys' _ _ h1 h2 _ T N hT hN := (keys_model (fun _ => keys_flat' h1 h2 hp hf) hT hN).mono
    (le_self_add.trans (hL (T + N) N _))
  amp _ _ h1 h2 _ T N hT hN := near_model (n := 2) (fun _ a b => keys_flat_of (Ψ := AtMostTimes 2 _)
    (fun _ a b => keys_near h1 h2 hp hf a b fun _ _ e _ _ => e.trans (by simpa using hA (T + N) _ _)) a b) hT hN
  fin _ lam h1 h2 _ T N J hJ hT hN := by
    have m {a} : f (T + N) ((T + N : ℕ) * (Fintype.card _ * lam)) a ≤ f (T + N) ((T + N : ℕ) * ((J + 1) * lam)) a :=
      hf.mono _ (by gcongr; exact_mod_cast hJ) le_rfl
    exact ⟨Close.of_le fun E => by
        simpa using near_model (n := 1) (fun _ a b => keys_near h1 h2 hp hf a b fun _ _ e x y => by
          simpa using (hf.add (e.trans m) x y).trans (add_le_add le_rfl (le_self_add.trans (hL (T + N) J _)))) hT hN E,
      near_model (n := 2) (fun _ a b => keys_near h1 h2 hp hf a b fun _ _ e _ _ => (e.trans m).trans (hA (T + N) _ _)) hT hN⟩
  coll c T hT := by
    rw [runP_eq_out, ← pr_true_eq]
    refine renames_kH.le fun Φ => ?_
    rw [flat_kH, pr_true_eq]
    convert hH.coll _ T (cost_trH Φ hT) using 2
    simp only [subst_bind]; rfl
  search good lam hg c T hT := by
    rw [runP_eq_out]
    refine renames_kH.le fun Φ => ?_
    rw [flat_kH]
    convert hH.search good lam hg _ T (cost_trH Φ hT) using 2
    simp only [subst_bind]; rfl

end Sylvanite.Pw
