import Sylvanite.Proof.Math.Passwords.LawsOf
import Sylvanite.Proof.Math.Passwords.RevealDefs
/-! Keys, collisions and search when operations see revealed secrets. -/
open ENNReal MeasureTheory
namespace Sylvanite.Pw
open Final Final.Uc Sylvanite.Comp Privacy
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} {U Rest P α : Type}
  {RP : P → Type} [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]

theorem gflat_map {G : Type} {RG : G → Type} {β : Type} (f : α → β) (c : GProg ef G RG α) :
    gflat ef (f <$> c) = f <$> gflat ef c := by simp [gflat]

theorem hrun_map {β : Type} (f : α → β) (c : Comp (HSig ef) (HAns ef) α) :
    hrun ef (f <$> c) = (hrun ef c).map f := by
  simp [hrun, out, PMF.map_comp, Function.comp_def]

theorem gflat_fix (c : GProg ef P RP α) (Γ) :
    out (unif H) ((gflat ef c).subst (fixC Γ)) [] = hrun ef (c.subst (fixC Γ)) := by
  rw [hrun, sim_subst, gflat, subst_map, subst_sim]
  congr 3; funext q t
  rcases q with p | q
  · rfl
  · exact ((subst_subst _ _ (hlower ef q t)).trans (subst_ask_id _)).trans (bind_pure' _).symm

theorem gflat_le {c : GProg ef P RP α} {E ε} (h : ∀ Γ, Pr (hrun ef (c.subst (fixC Γ))) E ≤ ε) :
    Pr (out (unif _) (gflat ef c) []) E ≤ ε := by
  rw [pr_out_fix]; simp only [gflat_fix]; exact (lintegral_mono h).trans_eq (by simp)

theorem cost_fixC {c : GProg ef P RP α} {T} (h : c.Cost (wG ef) T) (Γ) :
    (c.subst (fixC Γ)).Cost (Sum.elim (fun e => ef.cost e.1) fun _ => 1) T :=
  h.subst (by rintro (p | q); exacts [.pure _ _, Cost.ask (R := HAns ef) q])

section Keys
variable {G₁ G A J R' K : Type} [DecidableEq G₁] [DecidableEq G] [Fintype A] [Nonempty A] (e : G₁ → G)

def kP : ∀ q : (G₁ ⊕ P) ⊕ Bytes, Comp (P ⊕ (G ⊕ Bytes)) (SumR RP (SumR (fun _ => A) H))
    (SumR (SumR (fun _ => A) RP) H q)
  | .inl (.inl g) => Comp.ask (R := SumR RP (SumR (fun _ => A) H)) (.inr (.inl (e g)))
  | .inl (.inr p) => Comp.ask (R := SumR RP (SumR (fun _ => A) H)) (.inl p)
  | .inr s => Comp.ask (R := SumR RP (SumR (fun _ => A) H)) (.inr (.inr s))

theorem renames_kP (he : Function.Injective e) : Renames (kP (RP := RP) (A := A) e) :=
  ⟨fun d => out_rename _
    (fun q q' => q' = Sum.elim (Sum.elim (.inr ∘ .inl ∘ e) .inl) (.inr ∘ .inr) q)
    (by rintro ((a | a) | a) ((b | b) | b) _ rfl h <;> simp_all [he.eq_iff])
    (by rintro ((a | a) | a) <;> exact ⟨_, rfl, id, (id_map _).symm, PMF.map_id _⟩) d⟩

def trP (Γ : ∀ p, RP p) : ∀ q : (G₁ ⊕ P) ⊕ HSig ef,
    GProg ef G (fun _ => A) (SumR (SumR (fun _ => A) RP) (HAns ef) q)
  | .inl (.inl g) => Comp.ask (R := SumR (fun _ => A) (HAns ef)) (.inl (e g))
  | .inl (.inr p) => .pure (Γ p)
  | .inr q => Comp.ask (R := SumR (fun _ => A) (HAns ef)) (.inr q)

theorem gflat_kP (Γ) (c : GProg ef (G₁ ⊕ P) (SumR (fun _ => A) RP) α) :
    ((gflat ef c).subst fun q => (kP e q).subst (fixC Γ)) = gflat ef (c.subst (trP e Γ)) := by
  rw [gflat, gflat, sim_subst, subst_map, subst_sim]
  congr 2; funext q t
  rcases q with (g | p) | q
  · rfl
  · rfl
  · exact (subst_subst _ _ (hlower ef q t)).trans (bind_pure' _).symm

def gkeyed (ins : R' → A → Bytes) : ∀ q : ((J × R') ⊕ P) ⊕ HSig ef,
    GProg ef (J ⊕ P) (SumR (fun _ => A) RP) (SumR (SumR (fun _ => Block) RP) (HAns ef) q)
  | .inl (.inl (j, r)) => Comp.query (R := SumR (SumR (fun _ => A) RP) (HAns ef)) (.inl (.inl j)) fun a =>
      Comp.ask (R := SumR (SumR (fun _ => A) RP) (HAns ef)) (.inr (.inr (ins r a)))
  | .inl (.inr p) => Comp.ask (R := SumR (SumR (fun _ => A) RP) (HAns ef)) (.inl (.inr p))
  | .inr q => Comp.ask (R := SumR (SumR (fun _ => A) RP) (HAns ef)) (.inr q)

theorem keys_G [DecidableEq J] [DecidableEq R'] {f g} (hp : ef.Peeks f) (hf : Concave f g)
    {ins : R' → A → Bytes} {π : A → K} {lam : ℝ≥0∞}
    (hi : ∀ r a r' a', ins r a = ins r' a' → r = r' ∧ π a = π a')
    (hl : ∀ k, Pr (PMF.uniformOfFintype A) (π · = k) ≤ lam)
    {c : GProg ef ((J × R') ⊕ P) (SumR (fun _ => Block) RP) α} {T N : ℕ} (hT : c.Cost (wG ef) T)
    (hN : c.Cost (Sum.elim (Sum.elim (fun _ => 1) fun _ => 0) fun _ => 0) N) :
    Close (g T (T * ((N + 1) * lam)) + (N + 1) ^ 2 * lam)
      (out (unif _) (gflat ef (c.subst (gkeyed ins))) []) (out (unif _) (gflat ef c) []) := by
  refine (renames_kP (fun u : J => (u, ())) fun _ _ h => (Prod.mk.inj h).1).close
    (renames_kP id Function.injective_id) fun Γ => ?_
  rw [gflat_kP, gflat_kP]
  convert keys_flat hi hl hp hf (c := c.subst (trP id Γ)) (T := T) (N := N) ?_ ?_ using 2
  · rw [← gflat_sim, ← gflat_map]
    congr 1
    clear hT hN
    induction c with
    | pure a => rfl
    | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
    | query q k ih =>
      rcases q with (⟨u, r⟩ | p) | q
      · exact congrArg (Comp.query _) (funext fun a => congrArg (Comp.query _) (funext ih))
      · exact ih _
      · exact congrArg (Comp.query _) (funext ih)
  · exact Cost.subst (by
      rintro ((g | p) | q)
      exacts [Cost.ask (R := SumR _ (HAns ef)) _, .pure _ _, Cost.ask (R := SumR _ (HAns ef)) _]) hT
  · exact Cost.subst (by
      rintro ((g | p) | q)
      exacts [Cost.ask (R := SumR _ (HAns ef)) _, .pure _ _, Cost.ask (R := SumR _ (HAns ef)) _]) hN
end Keys

variable [DecidableEq U] [DecidableEq Rest] (ins : Rest → O → Bytes) (idx : Rest → U)

abbrev ZV (O U Rest : Type) : Point ⊕ U ⊕ Rest → Type :=
  SumR (fun _ => O) (SumR (fun _ => O) fun _ => Block)

def kV : ∀ q : Base U Rest P, Comp ((Point ⊕ U ⊕ Rest) ⊕ (P ⊕ Bytes)) (SumR (ZV O U Rest) (SumR RP H))
    (BaseR O RP q)
  | .inl (.inl s) => Comp.ask (R := SumR (ZV O U Rest) (SumR RP H)) (.inr (.inr s))
  | .inl (.inr p) => Comp.ask (R := SumR (ZV O U Rest) (SumR RP H)) (.inl (.inl p))
  | .inr (.inl u) => Comp.ask (R := SumR (ZV O U Rest) (SumR RP H)) (.inl (.inr (.inl u)))
  | .inr (.inr (.inl r)) => Comp.ask (R := SumR (ZV O U Rest) (SumR RP H)) (.inl (.inr (.inr r)))
  | .inr (.inr (.inr p)) => Comp.ask (R := SumR (ZV O U Rest) (SumR RP H)) (.inr (.inl p))

theorem renames_kV : Renames (kV (O := O) (U := U) (Rest := Rest) (RP := RP)) := ⟨fun d => out_rename _
  (fun q q' => q' = Sum.elim (Sum.elim (.inr ∘ .inr) (.inl ∘ .inl))
    (Sum.elim (.inl ∘ .inr ∘ .inl) (Sum.elim (.inl ∘ .inr ∘ .inr) (.inr ∘ .inl))) q)
  (by rintro ((a | a) | a | a | a) ((b | b) | b | b | b) _ rfl h <;> simp_all)
  (by rintro ((a | a) | a | a | a) <;> exact ⟨_, rfl, id, (id_map _).symm, PMF.map_id _⟩) d⟩

open Classical in
/-- The value at a point under a view. -/
noncomputable def ptAt (blank : O) (F : Point → O) (κ : U → O) (V : U → Prop) (pt : Point → Src U)
    (p : Point) : O :=
  match pt p with
  | .blank => blank
  | .orig => F p
  | .sec u => if V u then κ u else blank

open Classical in
noncomputable def vG (Φ : ∀ z, ZV O U Rest z) : ∀ q : KSig ef U Rest P, (U → Prop) →
    GProg ef P RP (KAns ef RP q × (U → Prop))
  | .inl (.inl e), V => (·, V) <$> Comp.ask (R := SumR RP (HAns ef))
      (.inr (.inl (e.1, ptAt blank (fun p => Φ (.inl p)) (fun u => Φ (.inr (.inl u))) V e.2)))
  | .inl (.inr (.inl s)), V => (·, V) <$> Comp.ask (R := SumR RP (HAns ef)) (.inr (.inr s))
  | .inl (.inr (.inr p)), V => .pure (Φ (.inl p), V)
  | .inr (.inl (.hash r)), V => (·, V) <$>
      Comp.ask (R := SumR RP (HAns ef)) (.inr (.inr (ins r (Φ (.inr (.inl (idx r)))))))
  | .inr (.inl (.reveal W)), V => .pure ((), fun u => W u ∨ V u)
  | .inr (.inl (.read u)), V => .pure (if V u then Φ (.inr (.inl u)) else blank, V)
  | .inr (.inr p), V => (·, V) <$> Comp.ask (R := SumR RP (HAns ef)) (.inl p)

theorem seenHash_false (V : U → Prop) (s) : seenHash (O := O) (RP := RP) ins idx false V s = oracleAt s :=
  dif_neg (by simp)

theorem krun_eq (b : Bool) (c : Comp (KSig ef U Rest P) (KAns ef RP) α) : krun ef blank ins idx b c =
    out (unif _) (Prod.fst <$> c.sim (kstep ef blank ins idx b) (ef.t₀, fun _ => False)) [] := by
  rw [out, run_map, PMF.map_comp]; rfl

theorem step_kV (Φ) (q : KSig ef U Rest P) (t V) :
    ((kstep ef blank ins idx false q (t, V)).subst fun q => (kV (RP := RP) q).subst (fixC Φ)) =
      (fun o => (o.1.1, o.2, o.1.2)) <$> (vG (blank := blank) ins idx Φ q V).sim (glower ef) t := by
  rcases q with (e | s | p) | (r | W | u) | p
  · simp only [kstep, vG, subst_map, sim_map, sim_ask, glower, hlower, liftR, subst_subst, Functor.map_map]
    congr 2; funext x
    rcases x with s | p
    · simp only [seenAt, seenHash_false]; rfl
    · simp only [seenAt, atPoints, ptAt]
      cases e.2 p with
      | sec u => dsimp only; split_ifs <;> rfl
      | _ => rfl
  · simp only [kstep, seenAt, seenHash_false]; rfl
  · rfl
  · rfl
  · rfl
  · simp only [kstep, vG]; split_ifs <;> rfl
  · rfl

theorem flat_kV (Φ) (c : Comp (KSig ef U Rest P) (KAns ef RP) α) :
    ((Prod.fst <$> c.sim (kstep ef blank ins idx false) (ef.t₀, fun _ => False)).subst fun q =>
      (kV q).subst (fixC Φ)) = gflat ef (Prod.fst <$> c.sim (vG (blank := blank) ins idx Φ) fun _ => False) := by
  rw [gflat, sim_map, subst_map, subst_sim]
  generalize ef.t₀ = t, (fun _ : U => False) = V
  induction c generalizing t V with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b t V)
  | query q k ih => simp only [sim_query, sim_bind, map_bind, step_kV, bind_map_left, ih]

theorem cost_vG (Φ) {c : Comp (KSig ef U Rest P) (KAns ef RP) α} {T} (h : c.Cost (kw ef) T) (V) :
    (Prod.fst <$> c.sim (vG (blank := blank) ins idx Φ) V).Cost (wG ef) T :=
  (h.sim (by
    rintro ((e | s | p) | (r | W | u) | p) V <;>
      first | exact .pure _ _ | exact (Cost.ask (R := SumR RP (HAns ef)) _).map _) V).map _

theorem vlaws_of {f g} {L : Loss} {lossR} (hp : ef.Peeks f) (hf : Concave f g) (hH : HLaws ef L)
    (hL : ∀ (T N : ℕ) lam, g T (T * ((N + 1) * lam)) + (N + 1) ^ 2 * lam ≤ L.keys T N lam)
    (hR : KeysR ef blank lossR) (h1 : KeyOne ef blank L.one) : VLaws ef blank L lossR where
  keysR := hR
  one := h1
  keys {U Rest U' R' A K P α RP _ _ _ _ _ _ _ _ _} ins idx ins' π lam hi hl c T N hT hN := by
    rw [krun_eq, krun_eq]
    refine (renames_kV.close renames_kV fun Φ => ?_).mono (hL T N lam)
    rw [flat_kV, flat_kV]
    convert keys_G hp hf hi hl (cost_vG ins idx Φ hT fun _ => False) (N := N) ?_ using 3
    · clear hT hN
      generalize (fun _ : U => False) = V
      induction c generalizing V with
      | pure a => rfl
      | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b V)
      | query q k ih =>
        rcases q with (e | s | p) | (r | W | u) | ⟨u, r⟩ | p <;> first
          | exact ih _ _
          | exact congrArg (Comp.query _) (funext fun a => ih a V)
          | exact congrArg (Comp.query _) (funext fun a => congrArg (Comp.query _) (funext fun b => ih b V))
    · exact (hN.sim (by
        rintro ((e | s | p) | (r | W | u) | q | p) V <;>
          first | exact .pure _ _ | exact (Cost.ask (R := SumR _ (HAns ef)) _).map _) _).map _
  coll ins idx c T hT := by
    rw [krun_eq, ← pr_true_eq]
    refine renames_kV.le fun Φ => ?_
    rw [flat_kV]
    refine gflat_le fun Γ => ?_
    rw [pr_true_eq]
    convert hH.coll _ T (cost_fixC (cost_vG (blank := blank) ins idx Φ hT fun _ => False) Γ) using 2
    simp only [sim_bind, map_bind, subst_bind, subst_map, bind_map_left]; rfl
  search ins idx tgt good lam hg c T hT := by
    rw [krun_eq]
    refine renames_kV.le fun Φ => ?_
    rw [flat_kV]
    refine gflat_le fun Γ => ?_
    have := hH.search (good (Γ tgt)) lam (hg _) _ T
      (cost_fixC (cost_vG (blank := blank) ins idx Φ hT fun _ => False) Γ)
    refine le_trans (le_of_eq ?_) this
    refine Eq.trans ?_ (Pr_map _ (fun o : Bytes × Block => (Γ tgt, o)) fun o => good o.1 o.2.1 o.2.2)
    rw [← hrun_map]
    congr 2
    simp only [sim_bind, map_bind, subst_bind, subst_map, bind_map_left]; rfl

end Sylvanite.Pw
