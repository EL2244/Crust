import Frm.ConRevDef
namespace Frm.Con
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Sig
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (P : Pol Pt) (Z : Shr Pt K)
  (uY : List HY)

abbrev KK (Pt In X : Type) := Sess Pt In → Option (Pt → X)
noncomputable def lawK (k : KK Pt In X) (s : Sess Pt In) : Dist (Option (Pt → X)) :=
  match k s with | some v => .pure (some v) | none => (coins S (hon P s.2.1)).map some
noncomputable def pend (k : KK Pt In X) (l : List (Sess Pt In)) : Dist (KK Pt In X) := prodF (lawK S P k) (fun _ => none) l
def fill (kk : KK Pt In X) (u : CrSt Pt In X Y HX HY) : CrSt Pt In X Y HX HY := ({ u.1 with k := kk }, u.2)
structure Inv (t : RSt Pt In X Y) (l : List (Sess Pt In)) : Prop where
  nd : l.Nodup
  st : ∀ s i, t.st s i ≠ .idle → s ∈ l
  k : ∀ s, t.k s ≠ none → s ∈ l
  op : ∀ s i d, t.st s i = .shown d → t.k s ≠ none

variable {S P}
theorem pend_some {k kk : KK Pt In X} {l} (h : (pend S P k l).Supp kk) {s} (hs : s ∈ l) {v} (e : k s = some v) : kk s = some v := by
  have := prodF_supp h s hs
  simp only [lawK, e] at this; exact supp_pure this
theorem pend_is {k kk : KK Pt In X} {l} (h : (pend S P k l).Supp kk) {s} (hs : s ∈ l) : kk s ≠ none := by
  have := prodF_supp h s hs
  unfold lawK at this; split at this
  · rw [supp_pure this]; simp
  · obtain ⟨x, -, e⟩ := supp_map this; rw [e]; simp
theorem put_eq {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : put g a b = setAt g a b :=
  funext fun x => by by_cases c : x = a <;> simp [put, setAt, c]
theorem pend_draw {k : KK Pt In X} {l} (hn : l.Nodup) {s} (hs : s ∈ l) (e : k s = none) (G : KK Pt In X → Rat) :
    (pend S P k l).E G = (coins S (hon P s.2.1)).E fun v => (pend S P (put k s (some v)) l).E G := by
  unfold pend
  rw [prodF_extract _ _ hn hs none G]
  simp only [lawK, e, E_map]
  refine E_congr _ fun v => ?_
  rw [prodF_extract _ _ hn hs none G]
  simp only [lawK, put_self, E_pure]
  refine prodF_congr _ (fun j _ => ?_) _
  by_cases c : j = s
  · subst c; rw [setAt_self, setAt_self]; exact fun _ => rfl
  · rw [setAt_ne _ _ c, setAt_ne _ _ c]; simp only [lawK, put_ne _ _ c]; exact fun _ => rfl
theorem Inv.to {t : RSt Pt In X Y} {l} (h : Inv t l) {s} (hs : s ∈ l) (i : Pt) (g : Stage Pt Y) (hg : ∀ d, g = .shown d → t.k s ≠ none) :
    Inv (t.to s i g) l := by
  refine ⟨h.nd, fun s' j c => ?_, h.k, fun s' j d c => ?_⟩
  · by_cases e : s' = s
    · exact e ▸ hs
    · exact h.st s' j (by simpa only [RSt.to, put_ne _ _ e] using c)
  · by_cases e : s' = s
    · subst e
      by_cases e' : j = i
      · subst e'; exact hg d (by simpa only [RSt.to, put_self] using c)
      · exact h.op _ j d (by simpa only [RSt.to, put_self, put_ne _ _ e'] using c)
    · exact h.op s' j d (by simpa only [RSt.to, put_ne _ _ e] using c)

abbrev Stab (f : CrSt Pt In X Y HX HY → Rat) : Prop := ∀ t x0 τ z, f (t, x0, τ) = (lazy uY τ z).E fun r => f (t, x0, r.2)
variable (S P)
theorem late_net (u : CrSt Pt In X Y HX HY) (l) (h : Inv u.1 l) (q : RA Pt In X Y) (f f' : RC Pt In X Y × CrSt Pt In X Y HX HY → Rat)
    (good : ∀ a, Stab uY fun t => f (a, t))
    (hf : ∀ a t l, Inv t.1 l → (pend S P t.1.k l).E (fun kk => f (a, fill kk t)) ≤ f' (a, t)) :
    (pend S P u.1.k l).E (fun kk => (stp S P Z uY true (fill kk u) q).E f) ≤ (stp S P Z uY false u q).E f' := by
  obtain ⟨t, x0, τ⟩ := u
  have same : ∀ a (t' : RSt Pt In X Y), t'.k = t.k → Inv t' l →
      (pend S P t.k l).E (fun kk => (Dist.pure (a, fill kk (t', x0, τ))).E f) ≤ (Dist.pure (a, (t', x0, τ))).E f' := fun a t' e i => by
    simp only [E_pure]; rw [← e]; exact hf a (t', x0, τ) l i
  have keep := fun a => same a t rfl h
  cases hx : t.x with
  | none =>
    cases q <;> simp only [stp, fill, hx]
    case name a => exact same _ { t with x := some x0, a := a } rfl ⟨h.nd, h.st, h.k, h.op⟩
    all_goals (have := keep; simp only [fill, hx] at this; exact this _)
  | some x =>
    have keep' := keep; simp only [fill, hx] at keep'
    cases q <;> simp only [stp, fill, hx]
    case give i => have := same (.bit true) { t with given := i :: t.given } rfl ⟨h.nd, h.st, h.k, h.op⟩; simp only [fill, hx] at this; exact this
    case begin i s =>
      by_cases c : P.cor i = false ∧ i ∈ t.given ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved t.appr i s.2.1 s.2.2 ∧ t.st s i = .idle
      · simp only [if_pos c]
        rw [if_neg (by simp), E_pure]
        by_cases m : s ∈ l
        · refine Rat.le_trans (le_of_eq' (E_congr_supp fun kk hk => ?_)) (hf _ (t.to s i .com, x0, τ) l (h.to m i _ (by simp)))
          rw [if_neg fun z => pend_is hk m z.2, E_pure]; simp only [fill, RSt.to, hx]
        · have hk0 : t.k s = none := Classical.byContradiction fun z => m (h.k s z)
          have i2 : Inv t (s :: l) := ⟨List.nodup_cons.2 ⟨m, h.nd⟩, fun a b c => List.mem_cons_of_mem _ (h.st a b c),
            fun a c => List.mem_cons_of_mem _ (h.k a c), h.op⟩
          refine Rat.le_trans (le_of_eq' ?_) (hf _ (t.to s i .com, x0, τ) (s :: l) (i2.to (List.mem_cons_self ..) i _ (by simp)))
          refine (E_congr_supp fun kk hk => ?_ : _ = (pend S P t.k l).E fun kk => (coins S (hon P s.2.1)).E fun v =>
            f (.bit true, fill (setAt kk s (some v)) (t.to s i .com, x0, τ))).trans ?_
          · rw [if_pos ⟨trivial, prodF_off hk m⟩, E_map]; simp only [fill, RSt.to, hx, put_eq]
          · rw [E_comm]; simp only [pend, prodF, RSt.to, lawK, hk0, E_bind, E_map]
      · simp only [if_neg c]; exact keep' _
    case list i s d =>
      by_cases c : t.st s i = .com
      · simp only [if_pos c]
        have := same (.bit true) (t.to s i (.listed d)) rfl (h.to (h.st s i (by simp [c])) i _ (by simp))
        simp only [fill, RSt.to, hx] at this ⊢; exact this
      · simp only [if_neg c]; exact keep' _
    case reveal i s =>
      cases hs : t.st s i
      case listed d =>
        have m : s ∈ l := h.st s i (by simp [hs])
        cases hk : t.k s with
        | some v =>
          refine Rat.le_trans (le_of_eq' (E_congr_supp fun kk h' => by rw [pend_some h' m hk])) ?_
          simp only []
          by_cases c : ∀ j ∈ hon P s.2.1, (t.st s j).list = some d
          · simp only [if_pos c]
            have := same (.img (S.φ (v i))) (t.to s i (.shown d)) rfl (h.to m i _ (by simp [hk]))
            simp only [fill, RSt.to, hx] at this ⊢; exact this
          · simp only [if_neg c]; exact keep' _
        | none =>
          simp only []
          by_cases c : ∀ j ∈ hon P s.2.1, (t.st s j).list = some d
          · rw [if_pos ⟨trivial, c⟩, pend_draw h.nd m hk, E_bind]
            refine E_mono _ fun v => ?_
            have i2 : Inv { t with k := put t.k s (some v) } l := ⟨h.nd, h.st, fun a z => by
              by_cases e : a = s
              · exact e ▸ m
              · exact h.k a (by simpa only [put_ne _ _ e] using z), fun a j d z => by
              by_cases e : a = s
              · subst e; simp [put_self]
              · simpa only [put_ne _ _ e] using h.op a j d z⟩
            refine Rat.le_trans (le_of_eq' (E_congr_supp fun kk h' => ?_ : _ = (pend S P (put t.k s (some v)) l).E fun kk =>
              (lazy uY τ (S.enc (S.φ x) (total S P s.2.1 v d) s.2.2)).E fun r => f (.img (S.φ (v i)),
                fill kk (({ t with k := put t.k s (some v) } : RSt Pt In X Y).to s i (.shown d), x0, r.2)))) ?_
            · rw [pend_some h' m (put_self _ _ _)]
              simp only [if_pos c, E_pure]
              refine (good _ _ _ _ (S.enc (S.φ x) (total S P s.2.1 v d) s.2.2)).trans ?_
              simp only [fill, RSt.to, hx]
            · rw [E_comm, E_map]
              refine E_mono _ fun r => ?_
              have := hf (.img (S.φ (v i))) (({ t with k := put t.k s (some v) } : RSt Pt In X Y).to s i (.shown d), x0, r.2) l
                (i2.to m i _ (by simp [put_self]))
              simp only [RSt.to, hx] at this ⊢; exact this
          · rw [if_neg fun z => c z.2]
            refine Rat.le_trans (le_of_eq' (E_congr_supp fun kk h' => ?_)) (keep' (.bit false))
            cases e : kk s with
            | none => exact absurd e (pend_is h' m)
            | some v => simp only [if_neg c]
      all_goals (simp only []; exact keep' _)
    case resp i s =>
      cases hs : t.st s i
      case shown d =>
        have m : s ∈ l := h.st s i (by simp [hs])
        cases hk : t.k s with
        | none => exact absurd hk (h.op s i d hs)
        | some v =>
          refine Rat.le_trans (le_of_eq' (E_congr_supp fun kk h' => by rw [pend_some h' m hk])) ?_
          simp only []
          by_cases c : ∀ j ∈ hon P s.2.1, (t.st s j).open = true
          · simp only [if_pos c, E_map]
            rw [E_comm]
            refine E_mono _ fun r => ?_
            have := hf (.val (v i + smul (S.chal r.1 * Z.lam s.2.1 i) (t.a i + smul (Z.μ i) x))) (t.to s i (.done d), x0, r.2) l
              (h.to m i _ (by simp))
            simp only [fill, RSt.to, hx] at this ⊢; exact this
          · simp only [if_neg c]; exact keep' _
      all_goals (simp only []; exact keep' _)
    all_goals exact keep' _

end Frm.Con
