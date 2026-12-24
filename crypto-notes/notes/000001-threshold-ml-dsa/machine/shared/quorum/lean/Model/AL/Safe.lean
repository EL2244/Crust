import Model.AL.Sane
import Model.AL.Flat
/-! Programs that make legal calls only. -/
namespace E2E.AL
open MM Fields Skel Skel.Dist Classical E2E.PA
variable {α β τ Q A : Type}

def SafeA (G : End) (E : Env) (nC : Nat) (cap : Caps) : Prog VQA VAA α → VHA → (α → VHA → Prop) → Prop
  | .ret x, h, P => P x h
  | .ask q k, h, P => LegalA G E nC cap h q ∧ ∀ a, SaneStepA h q a → SafeA G E nC cap (k a) ((q, a) :: h) P
  | .coin d k, h, P => ∀ b, d.Supp b → SafeA G E nC cap (k b) h P
variable {G : End} {E : Env} {nC : Nat} {cap : Caps}
theorem SafeA.bind {T : Prog VQA VAA α} {f : α → Prog VQA VAA β} {h : VHA} {P : α → VHA → Prop} {P' : β → VHA → Prop}
    (H : SafeA G E nC cap T h P) (hf : ∀ x h', P x h' → SafeA G E nC cap (f x) h' P') : SafeA G E nC cap (T.bind f) h P' := by
  induction T generalizing h with
  | ret x => exact hf x h H
  | ask q k ih => exact ⟨H.1, fun a ha => ih a (H.2 a ha)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb)
theorem SafeA.mono {T : Prog VQA VAA α} {h : VHA} {P P' : α → VHA → Prop} (H : SafeA G E nC cap T h P)
    (hP : ∀ x h', P x h' → P' x h') : SafeA G E nC cap T h P' := by
  induction T generalizing h with
  | ret x => exact hP x h H
  | ask q k ih => exact ⟨H.1, fun a ha => ih a (H.2 a ha)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb)
theorem SafeA.via {impl : τ → Q → Prog VQA VAA (A × τ)} {I : τ → VHA → Prop}
    (hs : ∀ t h q, I t h → SafeA G E nC cap (impl t q) h fun r h' => I r.2 h') (T : Prog Q A α) (t : τ) (h : VHA) (hI : I t h) :
    SafeA G E nC cap (T.via impl t) h fun r h' => I r.2 h' := by
  induction T generalizing t h with
  | ret x => exact hI
  | ask q k ih => exact (hs t h q hI).bind fun r h' hr => ih r.1 r.2 h' hr
  | coin d k ih => exact fun b _ => ih b t h hI
theorem SafeA.run {S : Sys VQA VAA} {I : VHA → S.σ → Prop}
    (hI : ∀ h s q r, I h s → LegalA G E nC cap h q → (S.step s q).Supp r → SaneStepA h q r.1 ∧ I ((q, r.1) :: h) r.2)
    (st : Step (VHA × S.σ) VQA VAA) (hst : ∀ s q, st s q =
      if LegalA G E nC cap s.1 q then (S.step s.2 q).map fun r => (r.1, ((q, r.1) :: s.1, r.2)) else .zero)
    (T : Prog VQA VAA α) (h : VHA) (s : S.σ) (hs : I h s) {P : α → VHA → Prop} (H : SafeA G E nC cap T h P)
    (g : α × S.σ → Rat) (g' : α × (VHA × S.σ) → Rat) (hg : ∀ x h' t, P x h' → I h' t → g (x, t) ≤ g' (x, (h', t))) :
    (T.run S.step s).E g ≤ (T.run st (h, s)).E g' := by
  induction T generalizing h s with
  | ret x => simp only [Prog.run, E_pure]; exact hg x h s H hs
  | ask q k ih =>
    simp only [Prog.run, E_bind, hst, if_pos H.1, E_map]
    exact E_mono_supp fun r hr => ih r.1 _ r.2 (hI h s q r hs H.1 hr).2 (H.2 r.1 (hI h s q r hs H.1 hr).1)
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_mono_supp fun b hb => ih b h s hs (H b hb)
theorem SafeA.pr_le {S : Sys VQA VAA} (hS : SaneA G E nC cap S) {T : Prog VQA VAA Bool} {W : VHA → Prop}
    (H : SafeA G E nC cap T [] fun x h => x = true → W h) : (T.out S).Pr id ≤ valA G E nC cap S W T := by
  obtain ⟨I, h0, hI⟩ := hS
  have e : valA G E nC cap S W T = S.init.E fun s =>
      (T.run (guardA G E nC cap S).step ([], s)).E fun r => ind (decide (W r.2.1)) := by simp only [valA, Pr, guardA, E_map]
  rw [e]
  simp only [Prog.out, Pr, E_map, E_bind]
  refine E_mono_supp fun s hs => SafeA.run hI (guardA G E nC cap S).step (fun _ _ => rfl) T [] s (h0 s hs) H
    (fun r => ind (id r.1)) _ fun x h' t hx _ => ?_
  cases x with
  | false => exact ind_nonneg _
  | true => simp only [decide_eq_true (hx rfl)]; exact Rat.le_refl

/-- No call is the last, and each one meets Extra. -/
def XS (nC : Nat) (cap : Caps) (N : Nat × Nat) (P : α → Prop) : Prog VQ VA α → VH → Prop
  | .ret x, _ => P x
  | .ask q k, h => (¬ q.final ∧ Extra nC cap h N q) ∧ ∀ a, XS nC cap N P (k a) ((q, a) :: h)
  | .coin d k, h => ∀ b, d.Supp b → XS nC cap N P (k b) h
variable {N : Nat × Nat} {P' : α → Prop}
theorem safe_lift {T : Prog VQ VA α} {g : VHA} {P : α → VH → Prop} (a : Safe E cap T (flat g) P) (b : XS nC cap N P' T (flat g)) :
    SafeA G E nC cap (liftA N T) g fun x g' => P x (flat g') ∧ P' x ∧ ∃ k, sizesOf g' = sizesOf g ++ List.replicate k N := by
  induction T generalizing g with
  | ret x => exact ⟨a, b, 0, (List.append_nil _).symm⟩
  | coin d k ih => exact fun x hx => ih x (a x hx) (b x hx)
  | ask q k ih =>
    unfold liftA
    refine And.intro ⟨?_, b.1.2⟩ fun y hy => ?_
    · cases q <;> first | exact a.1 | exact absurd trivial b.1.1
    cases y with
    | opened => exact hy.elim
    | a y =>
      refine (ih y (g := (.q q N, .a y) :: g) (a.2 y hy) (b.2 y)).mono fun x g' ⟨c, d, m, e⟩ => ⟨c, d, ?_⟩
      by_cases z : ∃ R, q = .new R
      · obtain ⟨R, rfl⟩ := z
        exact ⟨m + 1, by rw [e, sizes_new, List.append_assoc]; rfl⟩
      · exact ⟨m, by rw [e, sizes_other fun R x => z ⟨R, x⟩]⟩
/-- The calls that meet Extra on all histories after h cost nothing. -/
noncomputable def off (h : VH) : VQ → Nat
  | .form n i _ => if Here h n i then 0 else 1
  | .encResp n i .. => if Here h n i then 0 else 1
  | .store n i .. => if Here h n i then 0 else 1
  | .new _ => 1 | .forge .. => 1 | .guess .. => 1
  | _ => 0
theorem xs_off {T : Prog VQ VA α} {h h' : VH} (m : ∀ n i, Here h n i → Here h' n i) (b : PG.BI (off h) P' T 0) : XS nC cap N P' T h' := by
  induction T generalizing h' with
  | ret x => exact b
  | coin d k ih => exact fun x hx => ih x m (b x hx)
  | ask q k ih =>
    have c := b.1
    have z : ∀ {n i}, (if Here h n i then 0 else 1) ≤ 0 → Here h' n i := fun x => m _ _ (byContradiction fun y => by simp [y] at x)
    refine ⟨?_, fun a => ih a (fun n i x => (m n i x).cons) (Nat.zero_sub _ ▸ b.2 a)⟩
    cases q <;> first | exact ⟨id, trivial⟩ | exact ⟨id, z c⟩ | cases c

end E2E.AL
