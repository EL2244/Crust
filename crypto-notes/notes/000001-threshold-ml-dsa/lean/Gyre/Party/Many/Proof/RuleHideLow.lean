import Gyre.Party.Many.Proof.RuleGames
/-! # Hidden: seeds of link keys, and batch seeds and hedge seeds -/
noncomputable section
namespace Gyre.Party.Many.Seeds.Lifted
open Common Classical Finset Function
open Gyre.Party.Seeds hiding Fresh All Dealt
open Gyre.Party.Seeds.Lifted (until_bad Touch touch_of named_le bound_two level Tbl Fresh New only P₂ Hedged)
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open Gyre.Party.Many.Drawn (reply Clash guessed)
open scoped ENNReal
variable {p : Setup} {K : ℕ} {κ : Fixed} {g : Table} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {dec : Decoder} {wide : Bool}
  {ids : Fin p.N → Seed} {links : Fin K → Seed} {a : ℕ} {α σ τ : Type}

theorem both_coupled {f : (x : Label × Input) → σ → x.1.Out × σ} {f' : (x : Label × Input) → τ → x.1.Out × τ} {β : Type} {l : PMF β}
    {h : Move p → σ → β → Except Abort Bytes × σ} {h' : Move p → τ → β → Except Abort Bytes × τ} {u : σ} {v : τ} {R : σ → τ → Prop} {B : σ → Prop}
    (e : ∀ x, B (f x u).2 ∨ (f x u).1 = (f' x v).1 ∧ R (f x u).2 (f' x v).2) (e' : ∀ x w, B (h x u w).2 ∨ (h x u w).1 = (h' x v w).1 ∧ R (h x u w).2 (h' x v w).2)
    (x : Move p) : Coupled (fun r r' => B r.2 ∨ r.1 = r'.1 ∧ R r.2 r'.2) 1 0 (both (fun x u => .pure (f x u)) (fun x u => l.map (h x u)) x u)
      (both (fun x v => .pure (f' x v)) (fun x v => l.map (h' x v)) x v) := by
  cases x <;> first | exact Coupled.pure (e _) | exact coupled_maps (e' _)
theorem host_coupled {ids' : Fin p.N → Seed} {links' : Fin K → Seed} {rd rd'} {eff eff' : Eff p K} {u v : St p K} {R : St p K → St p K → Prop} (e : ∀ x, rd u x = rd' v x) (r : R u v)
    (e' : ∀ x w, (step κ g H E Ends dec wide ids links a x u (eff x u w)).1 = (step κ g H E Ends dec wide ids' links' a x v (eff' x v w)).1 ∧
      R (step κ g H E Ends dec wide ids links a x u (eff x u w)).2 (step κ g H E Ends dec wide ids' links' a x v (eff' x v w)).2) (x : Move p) :
    Coupled (fun r r' => False ∨ r.1 = r'.1 ∧ R r.2 r'.2) 1 0 (host κ g H E Ends dec wide ids links a rd eff x u) (host κ g H E Ends dec wide ids' links' a rd' eff' x v) :=
  both_coupled (B := fun _ => False) (f := fun x u => (rd u x, u)) (f' := fun x u => (rd' u x, u))
    (h := fun x u w => step κ g H E Ends dec wide ids links a x u (eff x u w)) (h' := fun x u w => step κ g H E Ends dec wide ids' links' a x u (eff' x u w))
    (fun x => .inr ⟨e x, r⟩) (fun x w => .inr (e' x w)) x
theorem host_keeps {I : St p K → Prop} {rd eff} (h : ∀ x u w, I u → I (step κ g H E Ends dec wide ids links a x u (eff x u w)).2) (x : Move p) (u) (hu : I u) :
    ∀ r ∈ (host κ g H E Ends dec wide ids links a rd eff x u).support, I r.2 := by
  intro r hr
  cases x <;> first | (rw [(PMF.mem_support_pure_iff ..).1 hr]; exact hu) | (obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h _ _ _ hu)
theorem step_dead (x : Move p) (u : St p K) (w) (h : u.dead) : (step κ g H E Ends dec wide ids links a x u w).2.dead := by
  unfold step; split; exacts [h, .inl h]
theorem differ_low {L P s t} {u : St p K} {x} (hL : L < 3) (h : Differ κ g ids L P s t u x) : ¬ u.dead ∧ Touch P x := by
  by_cases d : u.dead
  · simp [Differ, seenW, d] at h
  · exact ⟨d, touch_of (g := g) (s := s) (t := t) (by simpa [Differ, seenW, seen, d, hL] using h)⟩
theorem apply_congr {v : Vault K} (x : Move p) (s : Drawn.State p) {d d' : Draw p} (h : ∀ j, j matches .batch _ | .hedgeSeed _ | .hedge _ ∨ d j = d' j) :
    apply κ K g H E Ends dec wide ids v x s d = apply κ K g H E Ends dec wide ids v x s d' := by
  have e (j) (c : ¬ (j matches .batch _ | .hedgeSeed _ | .hedge _)) : d j = d' j := (h j).resolve_left c
  simp only [apply, e (.sign _) (by simp), e (.spare _) (by simp), e (.nonce _) (by simp), e (.key _) (by simp),
    e (.coin _) (by simp), e .session (by simp)]
theorem bound_one (x : Label × Input) : mean (unif (Fin K → Seed)) (fun links => ind (Touch (P₁ links) x)) ≤ K / 2 ^ 512 :=
  (mean_ind_mono (E' := fun links : Fin K → Seed => ∃ i, x.2.1.take 64 = List.ofFn (links i)) _ fun _ _ ⟨_, _, _, h⟩ => h.2).trans
    ((some_le _ _ fun i => coord_le (i := i) fun f => by
      simp only [update_self]; exact one64 _ fun _ _ h h' => List.ofFn_injective (h.symm.trans h')).trans_eq (div_eq_mul_inv ..).symm)
theorem links_free (𝒩 : Run p α) (s : Tbl) (kem) (φ : α → Prop) :
    mean (lawWith (D κ g H E Ends dec wide ids links a 1 same s) 𝒩 (start links kem)) (fun r => ind (φ r.1)) ≤
      mean (lawWith (D κ g H E Ends dec wide ids 0 a 1 same s) 𝒩 (start 0 kem)) fun r => ind (φ r.1) := by
  refine until_bad (Bad := fun _ => False) (Inv := fun u v => u.st = v.st ∧ u.gh = v.gh ∧ u.m = v.m ∧ u.v = v.v) (fun _ _ => False.elim)
    (fun x u v h _ => ?_) 𝒩 (.inr ⟨rfl, rfl, rfl, rfl⟩) (fun _ => ind_le_one _)
    (fun _ => False.elim) fun _ _ _ _ => le_rfl
  unfold D
  refine host_coupled (R := fun u v => u.st = v.st ∧ u.gh = v.gh ∧ u.m = v.m ∧ u.v = v.v) (fun _ => by simp only [seen, show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, if_true]) h (fun x w => ?_) x
  have pl (L) (hL : 1 < L) (w) : pull κ g wide ids links L s x u w = pull κ g wide ids 0 L s x v w := by
    refine Prod.ext rfl (funext fun j => congrArg (Option.elim · _ _) ?_)
    simp only [only, at', h.1, h.2.1]
    split
    · rename_i e; subst e; cases j <;> first | (simp [level] at hL; done) | (cases x <;> simp only [place])
    · rfl
  simp only [step, above, same, lt_irrefl, if_false, Nat.one_lt_ofNat, if_true, pl 2 (by decide), pl 3 (by decide), h.1, h.2.1, h.2.2.1, h.2.2.2]
  split
  exacts [⟨rfl, h⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩]
theorem hidden_one (hD : Draws) (hN : p.T ≤ #p.C) (𝒩 : Run p (Option (Label × Input))) (s : Tbl) :
    (mean (unif (Fin K → Seed)) fun links => mean (unif Tbl) fun t =>
      mean (lawWith (W κ g H E Ends dec wide ids links a 1 same (P₁ links) s t false) 𝒩 (start links (vaultOf links t)))
        fun r => ind (∃ x ∈ r.1, Differ κ g ids 1 (P₁ links) s t r.2 x)) ≤ K / 2 ^ 512 := by
  let run (links : Fin K → Seed) (kem : Vault K) := lawWith (D κ g H E Ends dec wide ids links a 1 same s) 𝒩 (start links kem)
  calc _ ≤ mean (unif (Fin K → Seed)) fun links => mean (unif _) fun kem => mean (run 0 kem) fun r => ind (∃ x ∈ r.1, Touch (P₁ links) x) := by
        refine mean_mono _ fun links _ => ?_
        by_cases i : Injective links
        swap
        · exact (mean_le _ fun t _ => mean_le _ fun r hr => (ind_neg fun ⟨x, _, h⟩ => (differ_low (by decide) h).1
            (lawWith_inv (host_keeps (I := (·.dead)) fun _ _ _ => step_dead _ _ _) 𝒩 i r hr)).le).trans zero_le
        refine (mean_mono _ fun t _ => mean_ind_mono _ fun r _ ⟨x, hx, h⟩ => ⟨x, hx, (differ_low (by decide) h).2⟩).trans
          ((((hD p K κ g H E Ends dec wide ids links a hN 1 same (P₁ links) s _ 𝒩 (fun r => ind (∃ x ∈ r.1, Touch (P₁ links) x))
            (fun _ _ _ _ e h => ⟨e, h⟩) fun _ _ _ _ _ => rfl).2 i).trans_le (mean_mono _ fun kem _ => ?_)))
        exact links_free 𝒩 s kem fun o => ∃ x ∈ o, Touch (P₁ links) x
    _ ≤ _ := by
        rw [mean_comm]; refine mean_le _ fun kem _ => ?_
        rw [mean_comm]; exact mean_le _ fun r _ => named_le _ _ bound_one r.1
theorem early_free (𝒩 : Run p α) (s : Tbl) (kem) (k : Early p a) (φ : α → Prop) :
    mean (lawWith (D κ g H E Ends dec wide ids links a 2 (early k) s) 𝒩 (start links kem)) (fun r => ind (φ r.1)) ≤
      mean (lawWith (D κ g H E Ends dec wide ids links a 2 same s) 𝒩 (start links kem)) fun r => ind (φ r.1) := by
  refine until_bad (Bad := fun _ => False) (Inv := fun u v => u.st = v.st ∧ u.m = v.m ∧ u.v = v.v) (fun _ _ => False.elim)
    (fun x u v h _ => ?_) 𝒩 (.inr ⟨rfl, rfl, rfl⟩) (fun _ => ind_le_one _)
    (fun _ => False.elim) fun _ _ _ _ => le_rfl
  unfold D
  refine host_coupled (R := fun u v => u.st = v.st ∧ u.m = v.m ∧ u.v = v.v) (fun _ => by simp only [seen, show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, if_true]) h (fun x w => ?_) x
  have e : apply κ K g H E Ends dec wide ids v.v x v.st (pull κ g wide ids links 3 s x u (early k x u w)).2 =
      apply κ K g H E Ends dec wide ids v.v x v.st (pull κ g wide ids links 3 s x v w).2 := apply_congr _ _ fun j => by
    simp only [pull, only, at', h.1]
    cases j
    case batch | hedgeSeed | hedge => exact .inl rfl
    case key | coin | sign => exact .inr (by cases x <;> simp only [place, early, hdg])
    all_goals exact .inr rfl
  simp only [step, above, same, lt_irrefl, if_false, show ¬ 2 < 1 by decide, show 2 < 3 by decide, if_true, e, h.1, h.2.1, h.2.2]
  split
  exacts [⟨rfl, h⟩, ⟨rfl, rfl, rfl, rfl⟩]
theorem hidden_two (hD : Draws) (hN : p.T ≤ #p.C) (𝒩 : Run p (Option (Label × Input))) (kem) (s : Tbl) :
    (mean (unif (Early p a)) fun k => mean (unif Tbl) fun t =>
      mean (lawWith (W κ g H E Ends dec wide ids links a 2 (early k) (P₂ k) s t false) 𝒩 (start links kem))
        fun r => ind (∃ x ∈ r.1, Differ κ g ids 2 (P₂ k) s t r.2 x)) ≤ 2 * a / 2 ^ 512 := by
  calc _ ≤ mean (unif (Early p a)) fun k => mean (lawWith (D κ g H E Ends dec wide ids links a 2 same s) 𝒩 (start links kem))
        fun r => ind (∃ x ∈ r.1, Touch (P₂ k) x) := by
        refine mean_mono _ fun k _ => (mean_mono _ fun t _ => mean_ind_mono _ fun r _ ⟨x, hx, h⟩ => ⟨x, hx, (differ_low (by decide) h).2⟩).trans
          (((hD p K κ g H E Ends dec wide ids links a hN 2 (early k) (P₂ k) s _ 𝒩 (fun r => ind (∃ x ∈ r.1, Touch (P₂ k) x))
            (fun _ u w w' e h => ⟨e, fun j hj => ?_⟩) fun _ _ _ j hj => ?_).1 _).trans_le ?_)
        · cases j
          case batch | hedgeSeed => simp only [early, timed]; split; exacts [rfl, h _ hj]
          all_goals exact h _ hj
        · cases j <;> first | (cases hj; done) | rfl
        exact early_free 𝒩 s kem k fun o => ∃ x ∈ o, Touch (P₂ k) x
    _ ≤ _ := by rw [mean_comm]; exact mean_le _ fun r _ => named_le _ _ bound_two r.1
end Gyre.Party.Many.Seeds.Lifted
