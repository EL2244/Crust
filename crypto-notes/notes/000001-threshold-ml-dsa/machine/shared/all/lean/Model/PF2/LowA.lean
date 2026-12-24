import Model.PF2.Defs
/-! Programs: what they return, and which calls they make. -/
namespace E2E.PF2.Lw
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
variable {Q A α β σ : Type}

/-- All values that T returns have p. -/
def Ends (p : α → Prop) : Prog Q A α → Prop
  | .ret x => p x
  | .ask _ k => ∀ a, Ends p (k a)
  | .coin _ k => ∀ b, Ends p (k b)
theorem ends_fail (p : α → Prop) : Ends p (Prog.fail : Prog Q A α) := fun b => b.elim
theorem Ends.bind {p : β → Prop} (T : Prog Q A α) {f : α → Prog Q A β} (h : ∀ a, Ends p (f a)) : Ends p (T.bind f) := by
  induction T with
  | ret x => exact h x
  | ask q k ih => exact fun a => ih a
  | coin d k ih => exact fun b => ih b
theorem Ends.map {p : β → Prop} (T : Prog Q A α) {f : α → β} (h : ∀ a, p (f a)) : Ends p (T.map f) := Ends.bind T h
theorem Ends.le {p : α → Prop} {T : Prog Q A α} (h : Ends p T) (st : Step σ Q A) (s : σ) {g g' : α × σ → Rat}
    (hg : ∀ r, p r.1 → g r ≤ g' r) : (T.run st s).E g ≤ (T.run st s).E g' := by
  induction T generalizing s with
  | ret x => simp only [run, E_pure]; exact hg _ h
  | ask q k ih => simp only [run, E_bind]; exact E_mono _ fun r => ih r.1 (h r.1) r.2
  | coin d k ih => simp only [run, E_bind]; exact E_mono _ fun b => ih b (h b) s
/-- Calls of cost 0 get the same answers. -/
theorem same_run {c : Q → Nat} {st st' : Step σ Q A} (h : ∀ s q, c q = 0 → ∀ g, (st s q).E g = (st' s q).E g) {T : Prog Q A α}
    (hT : Budget c T 0) (s : σ) (g : α × σ → Rat) : (T.run st s).E g = (T.run st' s).E g := by
  induction T generalizing s with
  | ret x => rfl
  | ask q k ih =>
    have e : c q = 0 := Nat.le_zero.1 hT.1
    simp only [run, E_bind]
    rw [h s q e]
    exact E_congr _ fun r => ih r.1 (by have := hT.2 r.1; rwa [Nat.zero_sub] at this) r.2
  | coin d k ih => simp only [run, E_bind]; exact E_congr_supp fun b hb => ih b (hT b hb) s
theorem bud_map {c : Q → Nat} {T : Prog Q A α} (f : α → β) (h : Budget c T 0) : Budget c (T.map f) 0 := h.bind (m := 0) fun _ => trivial

theorem E_liftB {α : Type} (g : List Fq → List Fq) (T : Prog Bytes Y α) (o : Option (List Fq)) (τ : Table Bytes Y)
    (G : α × Option (List Fq) × Table Bytes Y → Rat) :
    ((liftB T).run (wrap (feed g) (lazy (univ Y))) (o, τ)).E G = (T.run (lazy (univ Y)) τ).E fun r => G (r.1, o, r.2) := by
  induction T generalizing τ with
  | ret x => simp only [liftB, run, E_pure]
  | ask x k ih => simp only [liftB, run, E_bind, wrap, feed, E_map, E_pure, ih]
  | coin d k ih => simp only [liftB, run, E_bind, ih]

section
variable (H : AnaL) (E : Env) (M : Mat) (sd : Nat → Nat) (m : Nat → Int) (y : Y)
abbrev S1 := Lighter.Flat Lighter.Rec × Table Bytes Y
abbrev S2 := Lighter.PS Lighter.Got Lighter.Ph × S1
noncomputable def stR (t : List Fq) : Step S1 Lighter.Call Lighter.Ans :=
  wrap (KL.serve E.sib (cutA M) sd (fun _ => 0) (KL.simLaws E.sib (cutA M) H.ana.toSims (vq (t.getD · 0)))) (lazy (univ Y))
noncomputable def stS (t : List Fq) : Step S2 Lighter.CallS Lighter.AnsS := wrap (KL.serveS E.sib (cutA M) (.key sd (fun _ => 0) m) y) (stR H E M sd t)
theorem E_served {α : Type} (t : List Fq) (s : SL) (T : FS α) (τ : Table Bytes Y) (G : (α × SL) × Table Bytes Y → Rat) :
    ((served H E M sd m y t s T).run (lazy (univ Y)) τ).E G =
      (T.run (stS H E M sd m y t) (s.1, s.2, τ)).E fun r => G ((r.1, r.2.1, r.2.2.1), r.2.2.2) := by
  unfold served
  rw [E_run_map]
  exact (E_run_via (KL.serve E.sib (cutA M) sd (fun _ => 0) (KL.simLaws E.sib (cutA M) H.ana.toSims (vq (t.getD · 0)))) (lazy (univ Y))
    (T.via (KL.serveS E.sib (cutA M) (.key sd (fun _ => 0) m) y) s.1) s.2 τ fun r => G ((r.1.1, r.1.2, r.2.1), r.2.2)).trans
    (E_run_via (KL.serveS E.sib (cutA M) (.key sd (fun _ => 0) m) y) (stR H E M sd t) T s.1 (s.2, τ) fun r => G ((r.1, r.2.1, r.2.2.1), r.2.2.2))
/-- The calls that are answered without t. -/
def early : Lighter.Call → Nat | .hash _ => 0 | .convert _ => 0 | _ => 1
def earlyS : Lighter.CallS → Nat | .base (.hash _) => 0 | .base .key => 0 | .base (.convert _) => 0 | _ => 1
theorem stR_early (t t' : List Fq) (s : S1) (q : Lighter.Call) (h : early q = 0) (g) : (stR H E M sd t s q).E g = (stR H E M sd t' s q).E g := by
  cases q with
  | hash x => simp only [stR, wrap, Lighter.Layer.serve]
  | convert V => simp only [stR, wrap, Lighter.Layer.serve, Lighter.Layer.stepR, Lighter.Layer.simLaws]
  | _ => cases h
theorem stS_early (t t' : List Fq) (s : S2) (q : Lighter.CallS) (h : earlyS q = 0) (g) :
    (stS H E M sd m y t s q).E g = (stS H E M sd m y t' s q).E g := by
  unfold stS wrap
  rw [E_map, E_map]
  refine same_run (c := early) (stR_early H E M sd t t') ?_ _ _
  cases q with
  | base c =>
    cases c with
    | hash x =>
      simp only [Lighter.Layer.serveS]
      split
      · trivial
      · exact bud_map _ ⟨Nat.le_refl _, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
    | key => trivial
    | convert V =>
      simp only [Lighter.Layer.serveS]
      split
      · exact ⟨Nat.le_refl _, fun _ => trivial⟩
      · trivial
    | _ => cases h
  | _ => cases h
end
end E2E.PF2.Lw
