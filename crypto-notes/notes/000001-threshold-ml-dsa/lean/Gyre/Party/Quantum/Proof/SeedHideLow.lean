import Gyre.Party.Quantum.Proof.SeedGames
import Gyre.Party.Proof.SeedGuessState
/-! # Hidden: seeds of link keys, and batch seeds and hedge seeds -/
noncomputable section
namespace Gyre.Party.Seeds.Lifted
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} {κ : Fixed} {g : Table} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {wide : Bool} {ids links : Fin p.N → Seed} {a : ℕ} {α σ τ : Type}

theorem both_coupled {f : (x : Label × Input) → σ → x.1.Out × σ} {f' : (x : Label × Input) → τ → x.1.Out × τ} {β : Type} {l : PMF β}
    {h : Move → σ → β → Except Abort Bytes × σ} {h' : Move → τ → β → Except Abort Bytes × τ} {u : σ} {v : τ} {R : σ → τ → Prop} {B : σ → Prop}
    (e : ∀ x, B (f x u).2 ∨ (f x u).1 = (f' x v).1 ∧ R (f x u).2 (f' x v).2) (e' : ∀ x w, B (h x u w).2 ∨ (h x u w).1 = (h' x v w).1 ∧ R (h x u w).2 (h' x v w).2)
    (x : Move) : Coupled (fun r r' => B r.2 ∨ r.1 = r'.1 ∧ R r.2 r'.2) 1 0 (both (fun x u => .pure (f x u)) (fun x u => l.map (h x u)) x u)
      (both (fun x v => .pure (f' x v)) (fun x v => l.map (h' x v)) x v) := by
  cases x <;> first | exact Coupled.pure (e _) | exact coupled_maps (e' _)
theorem host_coupled {ids' links' : Fin p.N → Seed} {rd rd'} {eff eff' : Eff p} {u v : St p} {R : St p → St p → Prop} (e : ∀ x, rd u x = rd' v x) (r : R u v)
    (e' : ∀ x w, (step κ g H E Ends wide ids links a x u (eff x u w)).1 = (step κ g H E Ends wide ids' links' a x v (eff' x v w)).1 ∧
      R (step κ g H E Ends wide ids links a x u (eff x u w)).2 (step κ g H E Ends wide ids' links' a x v (eff' x v w)).2) (x : Move) :
    Coupled (fun r r' => False ∨ r.1 = r'.1 ∧ R r.2 r'.2) 1 0 (host κ g H E Ends wide ids links a rd eff x u) (host κ g H E Ends wide ids' links' a rd' eff' x v) :=
  both_coupled (B := fun _ => False) (f := fun x u => (rd u x, u)) (f' := fun x u => (rd' u x, u))
    (h := fun x u w => step κ g H E Ends wide ids links a x u (eff x u w)) (h' := fun x u w => step κ g H E Ends wide ids' links' a x u (eff' x u w))
    (fun x => .inr ⟨e x, r⟩) (fun x w => .inr (e' x w)) x
theorem until_bad {Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : σ → Prop}
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (hh : ∀ x s t, Inv s t → ¬ Bad s → Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (c : Prog Q R α) {s : σ} {t : τ} (hs : Bad s ∨ Inv s t) {F : α × σ → ℝ≥0∞} {F' : α × τ → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1) (h0 : ∀ r, Bad r.2 → F r = 0)
    (hF : ∀ a s t, Inv s t → F (a, s) ≤ F' (a, t)) : mean (lawWith h c s) F ≤ mean (lawWith h' c t) F' := by
  induction c generalizing s t with
  | ret a => simp only [lawWith, mean_pure]; exact hs.elim (fun b => (h0 (a, s) b).trans_le zero_le) (hF a s t)
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    by_cases b : Bad s
    · exact (mean_le _ fun r hr => (h0 r (lawWith_inv stays _ b r hr)).le).trans zero_le
    simp only [lawWith, mean_bind]
    refine mean_le_of_coupled (hh x s t (hs.resolve_left b) b) (fun _ => mean_le_one _ h1) ?_
    rintro ⟨y, s'⟩ ⟨y', t'⟩ (c | ⟨rfl, c⟩)
    · exact (mean_le _ fun r hr => (h0 r (lawWith_inv stays _ c r hr)).le).trans zero_le
    · exact ih y (.inr c)
theorem host_keeps {I : St p → Prop} {rd eff} (h : ∀ x u w, I u → I (step κ g H E Ends wide ids links a x u (eff x u w)).2) (x : Move) (u) (hu : I u) :
    ∀ r ∈ (host κ g H E Ends wide ids links a rd eff x u).support, I r.2 := by
  intro r hr
  cases x <;> first | (rw [(PMF.mem_support_pure_iff ..).1 hr]; exact hu) | (obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h _ _ _ hu)
theorem step_dead (x : Move) (u : St p) (w) (h : u.dead) : (step κ g H E Ends wide ids links a x u w).2.dead := by
  unfold step; split; exacts [h, .inl h]
def Touch (P : Set Pt) (x : Label × Input) : Prop := ∃ t u, tagOf x.1 = some t ∧ (t, x.2, u) ∈ P
theorem touch_of {P : Set Pt} {s t : Tbl} {x} (h : merge g (P.piecewise t s) x ≠ merge g s x) : Touch P x := by
  by_contra c
  have off {tg} (e : tagOf x.1 = some tg) : whole (P.piecewise t s) tg x.2 = whole s tg x.2 := by
    simp only [whole, Set.piecewise_eq_of_notMem _ _ _ fun m => c ⟨tg, _, e, m⟩]
  obtain ⟨l, b⟩ := x
  cases l <;> first | exact h rfl | exact h (off rfl)
theorem differ_low {L P s t} {u : St p} {x} (hL : L < 3) (h : Differ g L P s t u x) : ¬ u.dead ∧ Touch P x := by
  by_cases d : u.dead
  · simp [Differ, seenW, d] at h
  · exact ⟨d, touch_of (g := g) (s := s) (t := t) (by simpa [Differ, seenW, seen, d, hL] using h)⟩
theorem apply_congr (x : Move) (s : Drawn.State p) {d d' : Draw p} (h : ∀ j, j matches .batch _ | .hedgeSeed _ | .hedge _ ∨ d j = d' j) :
    apply κ g H E Ends wide ids x s d = apply κ g H E Ends wide ids x s d' := by
  have e (j) (c : ¬ (j matches .batch _ | .hedgeSeed _ | .hedge _)) : d j = d' j := (h j).resolve_left c
  simp only [apply, e (.sign _) (by simp), e (.link ..) (by simp), e (.spare _) (by simp), e (.nonce _) (by simp), e (.key _) (by simp),
    e (.coin _) (by simp), e .session (by simp)]
theorem bound_one (x : Label × Input) : mean (unif (Fin p.N → Seed)) (fun links => ind (Touch (P₁ links) x)) ≤ p.N / 2 ^ 512 :=
  (mean_ind_mono (E' := fun links : Fin p.N → Seed => ∃ i, x.2.1.take 64 = List.ofFn (links i)) _ fun _ _ ⟨_, _, _, h⟩ => h.2).trans
    ((some_le _ _ fun i => coord_le (i := i) fun f => by
      simp only [update_self]; exact one64 _ fun _ _ h h' => List.ofFn_injective (h.symm.trans h')).trans_eq (div_eq_mul_inv ..).symm)
theorem named_le {γ : Type} (l : PMF γ) (P : γ → Label × Input → Prop) {μ} (h : ∀ x, mean l (fun c => ind (P c x)) ≤ μ) (o : Option (Label × Input)) :
    mean l (fun c => ind (∃ x ∈ o, P c x)) ≤ μ := by
  cases o with
  | none => simp
  | some x => simpa using h x
theorem links_free (𝒩 : Run α) (s : Tbl) (kem) (φ : α → Prop) :
    mean (lawWith (D κ g H E Ends wide ids links a 1 same s) 𝒩 (start links kem)) (fun r => ind (φ r.1)) ≤
      mean (lawWith (D κ g H E Ends wide ids 0 a 1 same s) 𝒩 (start 0 kem)) fun r => ind (φ r.1) := by
  refine until_bad (Bad := fun _ => False) (Inv := fun u v => u.st = v.st ∧ u.gh = v.gh ∧ u.m = v.m) (fun _ _ => False.elim)
    (fun x u v h _ => ?_) 𝒩 (.inr ⟨rfl, rfl, rfl⟩) (fun _ => ind_le_one _)
    (fun _ => False.elim) fun _ _ _ _ => le_rfl
  unfold D
  refine host_coupled (R := fun u v => u.st = v.st ∧ u.gh = v.gh ∧ u.m = v.m) (fun _ => by simp only [seen, show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, if_true]) h (fun x w => ?_) x
  have pl (L) (hL : 1 < L) (w) : pull κ g wide ids links L s x u w = pull κ g wide ids 0 L s x v w := by
    refine Prod.ext rfl (funext fun j => congrArg (Option.elim · _ _) ?_)
    simp only [only, at', h.1, h.2.1]
    split
    · rename_i e; subst e; cases j <;> first | (simp [level] at hL; done) | (cases x <;> simp only [place])
    · rfl
  simp only [step, above, same, lt_irrefl, if_false, Nat.one_lt_ofNat, if_true, pl 2 (by decide), pl 3 (by decide), h.1, h.2.1, h.2.2]
  split
  exacts [⟨rfl, h⟩, ⟨rfl, rfl, rfl, rfl⟩]
theorem hidden_one (hD : Draws) (hN : p.N ≤ 128) (ha : a < 2 ^ 64) (𝒩 : Run (Option (Label × Input))) (s : Tbl) :
    (mean (unif (Fin p.N → Seed)) fun links => mean (unif Tbl) fun t =>
      mean (lawWith (W κ g H E Ends wide ids links a 1 same (P₁ links) s t false) 𝒩 (start links (kemOf links t)))
        fun r => ind (∃ x ∈ r.1, Differ g 1 (P₁ links) s t r.2 x)) ≤ p.N / 2 ^ 512 := by
  let run (links kem : Fin p.N → Seed) := lawWith (D κ g H E Ends wide ids links a 1 same s) 𝒩 (start links kem)
  calc _ ≤ mean (unif (Fin p.N → Seed)) fun links => mean (unif _) fun kem => mean (run 0 kem) fun r => ind (∃ x ∈ r.1, Touch (P₁ links) x) := by
        refine mean_mono _ fun links _ => ?_
        by_cases i : Injective links
        swap
        · exact (mean_le _ fun t _ => mean_le _ fun r hr => (ind_neg fun ⟨x, _, h⟩ => (differ_low (by decide) h).1
            (lawWith_inv (host_keeps (I := (·.dead)) fun _ _ _ => step_dead _ _ _) 𝒩 i r hr)).le).trans zero_le
        refine (mean_mono _ fun t _ => mean_ind_mono _ fun r _ ⟨x, hx, h⟩ => ⟨x, hx, (differ_low (by decide) h).2⟩).trans
          ((((hD p κ g H E Ends wide ids links a hN ha 1 same (P₁ links) s _ 𝒩 (fun r => ind (∃ x ∈ r.1, Touch (P₁ links) x))
            (fun _ _ _ _ e h => ⟨e, h⟩) fun _ _ _ _ _ => rfl).2 i).trans_le (mean_mono _ fun kem _ => ?_)))
        exact links_free 𝒩 s kem fun o => ∃ x ∈ o, Touch (P₁ links) x
    _ ≤ _ := by
        rw [mean_comm]; refine mean_le _ fun kem _ => ?_
        rw [mean_comm]; exact mean_le _ fun r _ => named_le _ _ bound_one r.1
theorem two_slots {j j' : Slot p.N} (ne : j ≠ j') (b : Bytes) :
    mean (unif (Seed × Draw p)) (fun w => ind (b = List.ofFn (glue (w.2 j) (w.2 j')))) ≤ μ₂ := by
  rw [mean_unif_prod]; refine mean_le _ fun _ _ => ?_
  rw [mean_update j, mean_comm]
  refine le_trans (le_of_eq ?_) (one64 (b = List.ofFn ·) fun _ _ h h' => List.ofFn_injective (h.symm.trans h'))
  rw [mean_halves]
  refine mean_congr _ fun c _ => ?_
  simp only [update_self, update_of_ne ne.symm]
  exact mean_unif_eval j' fun v => ind (b = List.ofFn (glue c v))
theorem bound_two (x : Label × Input) : mean (unif (Early p a)) (fun k => ind (Touch (P₂ k) x)) ≤ 2 * a / 2 ^ 512 := by
  have one {j j' : Slot p.N} (ne : j ≠ j') : mean (unif (Early p a)) (fun k => ind (∃ m, x.2.1.take 64 = List.ofFn (glue ((k m).2 j) ((k m).2 j')))) ≤ a * μ₂ :=
    some_le _ _ fun m => coord_le (i := m) fun f => by simp only [update_self]; exact two_slots ne _
  refine ((mean_ind_mono _ fun k _ ⟨_, _, _, h⟩ => h.imp (·.2) (·.2)).trans (mean_ind_or_le ..)).trans
    ((add_le_add (one (j := .hedgeSeed false) (j' := .hedgeSeed true) (by simp)) (one (j := .batch false) (j' := .batch true) (by simp))).trans_eq ?_)
  rw [← two_mul, div_eq_mul_inv, mul_assoc]
theorem early_free (𝒩 : Run α) (s : Tbl) (kem) (k : Early p a) (φ : α → Prop) :
    mean (lawWith (D κ g H E Ends wide ids links a 2 (early k) s) 𝒩 (start links kem)) (fun r => ind (φ r.1)) ≤
      mean (lawWith (D κ g H E Ends wide ids links a 2 same s) 𝒩 (start links kem)) fun r => ind (φ r.1) := by
  refine until_bad (Bad := fun _ => False) (Inv := fun u v => u.st = v.st ∧ u.m = v.m) (fun _ _ => False.elim)
    (fun x u v h _ => ?_) 𝒩 (.inr ⟨rfl, rfl⟩) (fun _ => ind_le_one _)
    (fun _ => False.elim) fun _ _ _ _ => le_rfl
  unfold D
  refine host_coupled (R := fun u v => u.st = v.st ∧ u.m = v.m) (fun _ => by simp only [seen, show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, if_true]) h (fun x w => ?_) x
  have e : apply κ g H E Ends wide ids x v.st (pull κ g wide ids links 3 s x u (early k x u w)).2 =
      apply κ g H E Ends wide ids x v.st (pull κ g wide ids links 3 s x v w).2 := apply_congr _ _ fun j => by
    simp only [pull, only, at', h.1]
    cases j
    case batch | hedgeSeed | hedge => exact .inl rfl
    case key | coin | sign => exact .inr (by cases x <;> simp only [place, early, hdg])
    all_goals exact .inr rfl
  simp only [step, above, same, lt_irrefl, if_false, show ¬ 2 < 1 by decide, show 2 < 3 by decide, if_true, e, h.1, h.2]
  split
  exacts [⟨rfl, h⟩, ⟨rfl, rfl, rfl⟩]
theorem hidden_two (hD : Draws) (hN : p.N ≤ 128) (ha : a < 2 ^ 64) (𝒩 : Run (Option (Label × Input))) (kem) (s : Tbl) :
    (mean (unif (Early p a)) fun k => mean (unif Tbl) fun t =>
      mean (lawWith (W κ g H E Ends wide ids links a 2 (early k) (P₂ k) s t false) 𝒩 (start links kem))
        fun r => ind (∃ x ∈ r.1, Differ g 2 (P₂ k) s t r.2 x)) ≤ 2 * a / 2 ^ 512 := by
  calc _ ≤ mean (unif (Early p a)) fun k => mean (lawWith (D κ g H E Ends wide ids links a 2 same s) 𝒩 (start links kem))
        fun r => ind (∃ x ∈ r.1, Touch (P₂ k) x) := by
        refine mean_mono _ fun k _ => (mean_mono _ fun t _ => mean_ind_mono _ fun r _ ⟨x, hx, h⟩ => ⟨x, hx, (differ_low (by decide) h).2⟩).trans
          (((hD p κ g H E Ends wide ids links a hN ha 2 (early k) (P₂ k) s _ 𝒩 (fun r => ind (∃ x ∈ r.1, Touch (P₂ k) x))
            (fun _ u w w' e h => ⟨e, fun j hj => ?_⟩) fun _ _ _ j hj => ?_).1 _).trans_le ?_)
        · cases j
          case batch | hedgeSeed => simp only [early, timed]; split; exacts [rfl, h _ hj]
          all_goals exact h _ hj
        · cases j <;> first | (cases hj; done) | rfl
        exact early_free 𝒩 s kem k fun o => ∃ x ∈ o, Touch (P₂ k) x
    _ ≤ _ := by rw [mean_comm]; exact mean_le _ fun r _ => named_le _ _ bound_two r.1
end Gyre.Party.Seeds.Lifted
