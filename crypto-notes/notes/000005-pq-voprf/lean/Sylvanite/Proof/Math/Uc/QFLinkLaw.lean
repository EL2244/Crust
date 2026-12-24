import Sylvanite.Proof.Math.Uc.QFLeftDefs
import Sylvanite.Spec.Lemmas.Math.Quantum.ChainFix
import Sylvanite.Proof.Math.Quantum.ChainOnline
/-! An oracle read through links, with some inputs answered by a random function, is random. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum.Links
open Sylvanite.Comp hiding pure
variable {Y Lk α : Type} {R₂ : Y → Type} (V : Links Y)

theorem eval_link (η : ∀ y, R₂ y) (H : ∀ y, VR R₂ Lk y) (y : Y) :
    (V.link η y).eval H = PMF.pure (V.shown η H y) := by
  unfold link shown
  split_ifs
  · rfl
  · cases V.needs y <;> simp [PMF.pure_map]

/-- The fixed inputs go to a second oracle. -/
def link₂ (y : Y) : Comp (VY Y Lk ⊕ Y) (SumR (VR R₂ Lk) R₂) (R₂ y) :=
  if V.fixed y then ask (R := SumR (VR R₂ Lk) R₂) (.inr y) else
  match V.needs y with
  | none => Prod.fst <$> ask (R := SumR (VR R₂ Lk) R₂) (.inl (y, none))
  | some c => ask (R := SumR (VR R₂ Lk) R₂) (.inl (c, none)) >>= fun o =>
      Prod.fst <$> ask (R := SumR (VR R₂ Lk) R₂) (.inl (y, some o.2))

theorem fix_link₂ (η : ∀ y, R₂ y) (y : Y) :
    (V.link₂ (Lk := Lk) y).subst (Nizk.fixQ η) = V.link η y := by
  unfold link₂ link
  split_ifs
  · simp [Nizk.fixQ]
  · cases V.needs y <;> simp [Nizk.fixQ]

def pre (y : Y) : Comp Y R₂ (R₂ y) :=
  match V.needs y with
  | none => ask y
  | some c => .query c fun _ => ask y

variable [DecidableEq Y] [DecidableEq Lk] [∀ y, Fintype (R₂ y)] [∀ y, Nonempty (R₂ y)] [Fintype Lk]
  [Nonempty Lk]

theorem out_pre (c : Comp Y R₂ α) (L) :
    Sylvanite.out (unif R₂) (c.subst V.pre) L = Sylvanite.out (unif R₂) c L := by
  induction c generalizing L with
  | pure a => rfl
  | sample p k ih => simp only [subst, out_sample, ih]
  | query q k ih =>
    have h : ∀ L, Sylvanite.out (unif R₂) (.query q fun r => (k r).subst V.pre) L =
        Sylvanite.out (unif R₂) (.query q k) L := fun L => by simp only [out_query, ih]
    rw [← h L, subst_query, pre]
    cases V.needs q with
    | none => rfl
    | some c => exact (out_query _ c _ L).trans (out_ro _ c _ L)

/-- The link under which `y` is stored, if it is known. -/
def slot (L' : Log (VY Y Lk) (VR R₂ Lk)) (y : Y) : Option (Option Lk) :=
  match V.needs y with
  | none => some none
  | some c => (L'.get (c, none)).map fun o => some o.2

structure Shows (L : Log Y R₂) (s : Log (VY Y Lk) (VR R₂ Lk) × Log Y R₂) : Prop where
  fixed : ∀ y, V.fixed y = true → L.get y = s.2.get y
  rest : ∀ y, V.fixed y = false →
    L.get y = (V.slot s.1 y).bind fun l => (s.1.get (y, l)).map Prod.fst
  first : ∀ y c k, V.needs y = some c → s.1.get (c, none) = none → s.1.get (y, some k) = none

variable {V}

theorem Shows.read {L s} (h : V.Shows (R₂ := R₂) (Lk := Lk) L s) {y l} (hy : V.fixed y = false)
    (hl : V.slot s.1 y = some l) :
    Lift (α := R₂ y × _) (β := (R₂ y × Lk) × _)
      (fun o o' => o.1 = o'.1.1 ∧ V.Shows o.2 (o'.2, s.2) ∧ o'.2.get (y, l) = some o'.1) 0
      (ro (unif R₂) y L) (ro (unif (VR R₂ Lk)) (y, l) s.1) := by
  have hq := h.rest y hy
  rw [hl, Option.bind_some] at hq
  cases e : s.1.get (y, l) with
  | some o =>
    rw [ro_of_some _ (r := o.1) (hq.trans (by rw [e]; rfl)), ro_of_some _ e]
    exact .pure ⟨rfl, h, e⟩
  | none =>
    rw [ro_of_none _ (hq.trans (by rw [e]; rfl)), ro_of_none _ e]
    refine .map_iff ((Lift.of_eq_map (ε := 0) (Sample.uniform_map_fst (β := Lk)).symm).mono
      ?_ le_rfl)
    rintro _ o rfl
    refine ⟨rfl, ⟨fun y' h' => ?_, fun y' h' => ?_, fun y' c k hc hn => ?_⟩, Log.get_cons_self ..⟩
    · rw [Log.get_cons_ne (by rintro rfl; simp [hy] at h'), h.fixed _ h']
    · by_cases e' : y' = y
      · subst e'
        have : V.slot (⟨(y', l), o⟩ :: s.1) y' = some l := by
          rw [← hl]; unfold slot
          cases hc : V.needs y' with
          | none => rfl
          | some c =>
            simp only
            rw [Log.get_cons_ne]
            rintro ⟨⟩
            simp [V.top _ _ hc] at hc
        rw [this, Option.bind_some, Log.get_cons_self, Log.get_cons_self]; rfl
      · have ne : ∀ l', Log.get (⟨(y, l), o⟩ :: s.1) (y', l') = s.1.get (y', l') := fun l' =>
          Log.get_cons_ne (fun e => e' (congrArg Prod.fst e)) ..
        rw [Log.get_cons_ne e', h.rest _ h']
        simp only [ne]
        unfold slot
        cases hc : V.needs y' with
        | none => rfl
        | some c =>
          simp only
          by_cases e'' : ((c, none) : VY Y Lk) = (y, l)
          · cases e''
            rw [Log.get_cons_self, e]
            simp [h.first _ _ _ hc e]
          · rw [Log.get_cons_ne e'']
    · have hn' : s.1.get (c, none) = none := by
        by_cases e'' : ((c, none) : VY Y Lk) = (y, l)
        · cases e''; simp at hn
        · rwa [Log.get_cons_ne e''] at hn
      rw [Log.get_cons_ne, h.first _ _ _ hc hn']
      rintro ⟨⟩
      simp [slot, hc, hn'] at hl

theorem Shows.step {L s} (h : V.Shows (R₂ := R₂) (Lk := Lk) L s) (y) :
    Lift (fun o o' => o.1 = o'.1 ∧ V.Shows o.2 o'.2) 0 ((V.pre y).run (ro (unif R₂)) L)
      ((V.link₂ y).run (prodH (ro (unif (VR R₂ Lk))) (ro (unif R₂))) s) := by
  unfold pre link₂
  cases hy : V.fixed y with
  | true =>
    have hn : V.needs y = none := by
      cases e : V.needs y with
      | none => rfl
      | some c => simp [(V.free _ _ e).1] at hy
    simp only [hn, if_true, run_ask, prodH]
    have hq := h.fixed y hy
    cases e : s.2.get y with
    | some o => rw [ro_of_some _ (hq.trans e), ro_of_some _ e, PMF.pure_map]; exact .pure ⟨rfl, h⟩
    | none =>
      rw [ro_of_none _ (hq.trans e), ro_of_none _ e, PMF.map_comp]
      refine .of_map _ _ _ fun o _ => ⟨rfl, fun y' h' => ?_, fun y' h' => ?_, h.first⟩
      · by_cases e' : y' = y
        · subst e'; simp
        · simp only [Function.comp]; rw [Log.get_cons_ne e', Log.get_cons_ne e', h.fixed _ h']
      · rw [Log.get_cons_ne (by rintro rfl; simp [hy] at h')]; exact h.rest _ h'
  | false =>
    cases hc : V.needs y with
    | none =>
      simp only [Bool.false_eq_true, if_false, run_ask, run_map, prodH, PMF.map_comp]
      exact .map_right ((h.read hy (by simp [slot, hc])).mono (fun _ _ e => ⟨e.1, e.2.1⟩) le_rfl)
    | some c =>
      simp only [Bool.false_eq_true, if_false, run_ask, run_map, run_bind, run_query, prodH,
        PMF.map_comp, PMF.bind_map]
      rw [← add_zero (0 : ℝ≥0∞)]
      refine (h.read (l := none) (V.free _ _ hc).2 (by simp [slot, V.top _ _ hc])).bind
        fun o _ o' _ e => ?_
      simp only [Function.comp_def, run_map, run_ask, prodH, PMF.map_comp]
      exact .map_right ((e.2.1.read (l := some o'.1.2) hy (by simp [slot, hc, e.2.2])).mono
          (fun _ _ e => ⟨e.1, e.2.1⟩) le_rfl)

variable (V Lk) in
theorem mean_link (C : Comp Y R₂ α) {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) :
    Mean (fun η => Ex (Sylvanite.out (unif (VR R₂ Lk)) (C.subst (V.link η)) []) f)
      (Ex (Sylvanite.out (unif R₂) C []) f) := by
  have := Nizk.mean_right (C.subst (V.link₂ (Lk := Lk))) hf []
  simp only [Log.overlay_nil, subst_subst, fix_link₂] at this
  convert this using 1
  rw [← V.out_pre, Sylvanite.out, run_subst, run_subst]
  exact (congrArg (Ex · f) (run_fst_eq V.Shows (fun q _ _ h => h.step q) C (s := []) (t := ([], []))
    ⟨fun _ _ => rfl, fun y _ => by cases slot (R₂ := R₂) (Lk := Lk) V ([], []).1 y <;> rfl, fun _ _ _ _ _ => rfl⟩)).trans
    (ex_map ..)

end Sylvanite.Quantum.Links
