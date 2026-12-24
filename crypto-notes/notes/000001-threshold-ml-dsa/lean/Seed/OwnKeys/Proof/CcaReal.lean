import Seed.OwnKeys.Proof.CcaRun
import Seed.OwnKeys.Proof.Parts
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys
open Classical Common Finset Seed.Tree
open scoped ENNReal
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W)
  [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd]

/-- The slot of an unopened party is its own, or there is none. -/
theorem slot_unopened (y : Fresh N V W L Lb Sd C) (ek : Fin N → EK) (ct : Fin N → C × W) {s : State N W Lb EK} (hs : Inv s)
    {j : Fin N} (hj : j ∉ s.opened) :
    simSlot k y ek ct s j = ((simView y ek s).bind fun tb => tb.entry j).map fun _ => ct j := by
  unfold simSlot simView State.view
  cases e1 : s.salt with
  | none => rfl
  | some a =>
    cases e2 : s.table with
    | none => rfl
    | some t =>
      cases e3 : t.1 j with
      | none => simp [e3]
      | own => have : s.Owns j := ⟨t, e2, e3⟩
               simp [e3, this]
      | other e => exact absurd (hs.other t e2 j e e3) hj

def mix (j : Fin N) (d : Sd × W × W) (y : Fresh N V W L Lb Sd C) : Fresh N V W L Lb Sd C :=
  {y with seed := Function.update y.seed j d.1, a := (y.a.1, Function.update y.a.2 j d.2.1)}
theorem simSlot_mix (j : Fin N) (d) (y : Fresh N V W L Lb Sd C) (ek ct) {s : State N W Lb EK} (hs : Inv s) (hj : j ∉ s.opened) :
    simSlot k (mix j d y) ek ct s = simSlot k y ek ct s := by
  funext i
  by_cases e : i = j
  · subst e; rw [slot_unopened k _ _ _ hs hj, slot_unopened k _ _ _ hs hj]; rfl
  · simp only [simSlot, mix, Function.update_of_ne e]; rfl
theorem simH_mix (j : Fin N) (d) (y : Fresh N V W L Lb Sd C) (ek ct) {s : State N W Lb EK} (hs : Inv s) (hj : j ∉ s.opened) :
    simH x k (mix j d y) ek ct s = simH x k y ek ct s := by
  refine Hashes.ext' (fun _ => rfl) (fun p => ?_) (fun _ => rfl) (fun _ => rfl) fun p => ?_
  · show (if _ then Function.update y.seed j d.1 p.2.1 else _) = if _ then y.seed p.2.1 else _
    refine if_ctx_congr Iff.rfl (fun h => Function.update_of_ne (fun e : p.2.1 = j => hj (e ▸ h.1)) _ _) fun _ => rfl
  · simp only [simH, simSlot_mix k j d y ek ct hs hj]; rfl
theorem simulate_mix (j : Fin N) (d) (y : Fresh N V W L Lb Sd C) (ek ct dec) {s : State N W Lb EK} (hs : Inv s)
    (hj : j ∉ s.opened) (u : Call N V W L Lb EK C) :
    simulate x k (mix j d y) ek ct dec s u = simulate x k y ek ct dec s u := by
  have h := simH_mix x k j d y ek ct hs hj
  have h' : simSealed k (mix j d y) ek ct s = simSealed k y ek ct s := by
    simp only [simSealed, simSlot_mix k j d y ek ct hs hj]; rfl
  cases u with
  | verdict l b S g dd =>
    rw [simulate_verdict, simulate_verdict]
    unfold simKeys
    rw [h, h']; rfl
  | challenge l M₀ M₁ => exact congrArg (Option.map (·.2)) h'
  | seed p => exact congrFun (congrArg Hashes.seed h) p
  | wrap p => exact congrFun (congrArg Hashes.wrap h) p
  | _ => rfl

def mixEquiv (j : Fin N) : Run N V W L Lb Sd C ≃ Fresh N V W L Lb Sd C × (Sd × W × W) where
  toFun ω := (mix j ω.1 ω.2, ω.2.seed j, ω.2.a.2 j, ω.1.2.2)
  invFun z := ((z.1.seed j, z.1.a.2 j, z.2.2.2), mix j z.2 z.1)
  left_inv ω := by simp [mix]
  right_inv z := by simp [mix]

theorem share_run (E : Sd × W → Prop) : (#{ω : Run N V W L Lb Sd C | E (ω.1.1, ω.1.2.1)} : ℝ) /
    Fintype.card (Run N V W L Lb Sd C) = share E := by
  let e : Run N V W L Lb Sd C ≃ (Sd × W) × (W × Fresh N V W L Lb Sd C) :=
    ⟨fun ω => ((ω.1.1, ω.1.2.1), ω.1.2.2, ω.2), fun z => ((z.1.1, z.1.2, z.2.1), z.2.2), fun _ => rfl, fun _ => rfl⟩
  have h : #{ω : Run N V W L Lb Sd C | E (ω.1.1, ω.1.2.1)} =
      #((univ.filter E) ×ˢ (univ : Finset (W × Fresh N V W L Lb Sd C))) := card_equiv e fun ω => by simp [e]
  rw [h, card_product, card_univ, Fintype.card_congr e, Fintype.card_prod (Sd × W), share, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

theorem hitK_le' (𝒜 : Adversary N V W L Lb Sd EK C) (j : Fin N) :
    (prob (ideal x k) 𝒜 fun _ ω xs => Ever xs fun ys => hitK k ω ys j).toReal ≤
      k.cca (toCca x k 𝒜 j) true + k.fails := by
  let rep0 : Rep (Fresh N V W L Lb Sd C) (Call N V W L Lb EK C) (Call.Reply Sd) := fun y => ideal x k (0, y)
  have h1 : (prob (ideal x k) 𝒜 fun _ ω xs => Ever xs fun ys => hitK k ω ys j) =
      prob rep0 𝒜 fun _ y xs => Any (hitAt j (ctOf k y j)) xs := by
    rw [← prob_comp (Equiv.prodComm V _) rep0]
    congr 1
  let fail : Sd × W → Prop := fun d =>
    k.decaps (k.keygen d.1).2 (k.encaps (k.keygen d.1).1 d.2).1 ≠ (k.encaps (k.keygen d.1).1 d.2).2
  rw [h1, ← prob_comp (mixEquiv j) rep0, cca_eq, show k.fails = share fail from rfl, ← share_run (N := N) (V := V) (L := L)
    (Lb := Lb) (C := C)]
  have h2 : prob (fun z => rep0 (mixEquiv j z).1) 𝒜 (fun _ z xs => Any (hitAt j (ctOf k (mixEquiv j z).1 j)) xs) ≤
      prob (runAt x k j true) 𝒜 (fun _ ω xs => Any (hitAt j (pairOf k true ω.1)) xs) +
        (#{ω : Run N V W L Lb Sd C | fail (ω.1.1, ω.1.2.1)} : ℝ≥0∞) / Fintype.card (Run N V W L Lb Sd C) := by
    unfold prob
    rw [← ENNReal.add_div, card_filter, Nat.cast_sum, ← sum_add_distrib]
    refine ENNReal.div_le_div_right (sum_le_sum fun ω _ => ?_) _
    by_cases hf : fail (ω.1.1, ω.1.2.1)
    · rw [if_pos hf, Nat.cast_one]; exact (val_le_one _ _ _ _).trans le_add_self
    rw [if_neg hf, Nat.cast_zero, add_zero]
    have e1 : ekOf k (mix j ω.1 ω.2) = keyAt k ω.2 j (k.keygen ω.1.1).1 := by
      funext i
      by_cases e : i = j
      · subst e; simp [ekOf, keyAt, mix]
      · simp [ekOf, keyAt, mix, e]
    have e2 : ctOf k (mix j ω.1 ω.2) = ctAt k ω.2 j (k.keygen ω.1.1).1 (pairOf k true ω.1) := by
      funext i
      unfold ctOf; rw [e1]
      by_cases e : i = j
      · subst e; simp [ctAt, keyAt, mix, pairOf]
      · simp [ctAt, mix, e]
    have e3 : decOf k (mix j ω.1 ω.2) = decAt k ω.2 j fun z =>
        if z = (pairOf k true ω.1).1 then (pairOf k true ω.1).2 else k.decaps (k.keygen ω.1.1).2 z := by
      funext i
      by_cases e : i = j
      · subst e
        funext z
        simp only [decOf, decAt, mix, Function.update_self]
        split_ifs with hz
        · rw [hz]; exact not_not.1 hf
        · rfl
      · simp [decOf, decAt, mix, e]
    have e4 : ctOf k (mixEquiv j ω).1 j = pairOf k true ω.1 := by
      show ctOf k (mix j ω.1 ω.2) j = _
      rw [e2]; simp [ctAt]
    beta_reduce
    rw [e4]
    refine val_until _ _ _ _ (fun xs => j ∈ (st xs).opened) (fun ys u h => ?_) (fun ys u h => opened_mono u _ h)
      (fun _ _ h => h) (fun ys u hs _ => ?_) _ _
    · cases u <;> first | exact h.2 | exact h.elim
    · show simulate x k (mix j ω.1 ω.2) (ekOf k (mix j ω.1 ω.2)) (ctOf k (mix j ω.1 ω.2)) (decOf k (mix j ω.1 ω.2)) _ u = _
      rw [e1, e2, e3, simulate_mix x k j _ _ _ _ _ (inv_st _) hs]; rfl
  have hne : (#{ω : Run N V W L Lb Sd C | fail (ω.1.1, ω.1.2.1)} : ℝ≥0∞) / Fintype.card (Run N V W L Lb Sd C) ≠ ∞ :=
    ENNReal.div_ne_top (by simp) (by simp)
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prob_ne_top _ _ _, hne⟩) h2).trans_eq ?_
  rw [ENNReal.toReal_add (prob_ne_top _ _ _) hne, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr!
end Seed.OwnKeys
