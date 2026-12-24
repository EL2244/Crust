import Model.Stmt
namespace E2E.PA
open Skel Skel.Dist Classical

variable {α β τ Q A : Type}

def Safe (E : Env) (cap : Caps) : Prog VQ VA α → VH → (α → VH → Prop) → Prop
  | .ret x, h, Post => Post x h
  | .ask q k, h, Post => Legal E h cap q ∧ ∀ a, SaneStep h q a → Safe E cap (k a) ((q, a) :: h) Post
  | .coin d k, h, Post => ∀ b, d.Supp b → Safe E cap (k b) h Post

variable {E : Env} {cap : Caps}

theorem Safe.mono {T : Prog VQ VA α} {h : VH} {P P' : α → VH → Prop} (H : Safe E cap T h P)
    (hP : ∀ x h', P x h' → P' x h') : Safe E cap T h P' := by
  induction T generalizing h with
  | ret x => exact hP x h H
  | ask q k ih => exact ⟨H.1, fun a ha => ih a (H.2 a ha)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb)

theorem Safe.bind {T : Prog VQ VA α} {f : α → Prog VQ VA β} {h : VH} {P : α → VH → Prop} {P' : β → VH → Prop}
    (H : Safe E cap T h P) (hf : ∀ x h', P x h' → Safe E cap (f x) h' P') : Safe E cap (T.bind f) h P' := by
  induction T generalizing h with
  | ret x => exact hf x h H
  | ask q k ih => exact ⟨H.1, fun a ha => ih a (H.2 a ha)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb)

theorem Safe.map {T : Prog VQ VA α} {f : α → β} {h : VH} {P : β → VH → Prop}
    (H : Safe E cap T h fun x h' => P (f x) h') : Safe E cap (T.map f) h P := H.bind fun _ _ hx => hx

theorem safe_fail {h : VH} {P : α → VH → Prop} : Safe E cap (Prog.fail : Prog VQ VA α) h P := fun b _ => b.elim

theorem Safe.via {impl : τ → Q → Prog VQ VA (A × τ)} {I : τ → VH → Prop}
    (hs : ∀ t h q, I t h → Safe E cap (impl t q) h fun r h' => I r.2 h') (T : Prog Q A α) (t : τ) (h : VH) (hI : I t h) :
    Safe E cap (T.via impl t) h fun r h' => I r.2 h' := by
  induction T generalizing t h with
  | ret x => exact hI
  | ask q k ih => exact (hs t h q hI).bind fun r h' hr => ih r.1 r.2 h' hr
  | coin d k ih => exact fun b _ => ih b t h hI

theorem Safe.run {S : Sys VQ VA} {I : VH → S.σ → Prop}
    (hI : ∀ h s q r, I h s → Legal E h cap q → (S.step s q).Supp r → SaneStep h q r.1 ∧ I ((q, r.1) :: h) r.2)
    (st : Step (VH × S.σ) VQ VA) (hst : ∀ s q, st s q =
      if Legal E s.1 cap q then (S.step s.2 q).map fun r => (r.1, ((q, r.1) :: s.1, r.2)) else .zero)
    (T : Prog VQ VA α) (h : VH) (s : S.σ) (hs : I h s) {P : α → VH → Prop} (H : Safe E cap T h P)
    (g : α → Rat) (g' : α × (VH × S.σ) → Rat) (hg : ∀ x h' t, P x h' → g x ≤ g' (x, (h', t))) :
    (T.run S.step s).E (fun r => g r.1) ≤ (T.run st (h, s)).E g' := by
  induction T generalizing h s with
  | ret x => simp only [Prog.run, E_pure]; exact hg x h s H
  | ask q k ih =>
    simp only [Prog.run, E_bind, hst, if_pos H.1, E_map]
    exact E_mono_supp fun r hr => ih r.1 _ r.2 (hI h s q r hs H.1 hr).2 (H.2 r.1 (hI h s q r hs H.1 hr).1)
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_mono_supp fun b hb => ih b h s hs (H b hb)

theorem Safe.pr_le {S : Sys VQ VA} (hS : Sane E cap S) {T : Prog VQ VA Bool}
    (H : Safe E cap T [] fun x h => x = true → ∃ j, j < cap.kg ∧ Won j h) :
    (T.out S).Pr id ≤ lsum (List.range cap.kg) fun j => wonAt E cap S j T := by
  obtain ⟨I, h0, hI⟩ := hS
  have e : lsum (List.range cap.kg) (fun j => wonAt E cap S j T) = S.init.E fun s =>
      (T.run (guard E cap S).step ([], s)).E fun r => lsum (List.range cap.kg) fun j => ind (decide (Won j r.2.1)) := by
    simp only [wonAt, Pr, guard, E_map, E_lsum]
  rw [e]
  simp only [Prog.out, Pr, E_map, E_bind]
  refine E_mono_supp fun s hs => Safe.run hI (guard E cap S).step (fun _ _ => rfl) T [] s (h0 s hs) H (fun x => ind (id x)) _ fun x h' t hx => ?_
  cases x with
  | false => exact lsum_nonneg fun _ _ => ind_nonneg _
  | true =>
    obtain ⟨j, hj, hw⟩ := hx rfl
    have := le_lsum_of_mem (u := List.range cap.kg) (f := fun j => ind (decide (Won j h'))) (fun _ _ => ind_nonneg _)
      (List.mem_range.2 hj)
    simp only [decide_eq_true hw] at this
    exact this

end E2E.PA
