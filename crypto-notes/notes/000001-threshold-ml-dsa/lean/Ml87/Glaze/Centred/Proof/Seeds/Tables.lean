import Ml87.Glaze.Centred.Proof.Seeds.Moves
-- A copy of `Glaze.Centred.Proof.Seeds.Tables` at the constants of ML-DSA-87.
/-! # Private tables, and tables that hold the coins of the keys -/
noncomputable section
namespace Glaze.Game.Generated.Secret
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Serves
open Finset hiding image
open Gyre.Links (closed Nil dist)
open scoped ENNReal
open Common.Subgaussian (pi_map pi_eq_each)
variable {Γ : Setting} {π : Coined} {α β : Type} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)}

/-! ## The private table of the reduction -/
abbrev Own (Γ : Setting) := (z : Ora₀ Γ.ρ) → Option z.Ans
def join (T : Tab (Hashes₅ Γ π.toPrimitives)) (T' : Own Γ) : Tab (Hashes₀ π Γ) | .inl z => T z | .inr z => T' z
theorem val_up (q : Prog (Hash₅ Γ π.toPrimitives) (Hashes₅ Γ π.toPrimitives) α) (k : α → Prog (Hash₀ π Γ) (Hashes₀ π Γ) Prop) (T) (T' : Own Γ) :
    val laws₀ (onOracles q >>= k) (join T T') = mean (lawWith (ro laws₅) q T) fun r => val laws₀ (k r.1) (join r.2 T') := by
  induction q using Prog.induction_do generalizing T with
  | hp v => rw [mean_lawWith_pure]; rfl
  | hs γ l f ih => simp only [onOracles, via_bind, via_sample, bind_assoc, val_sample, mean_lawWith_sample_seq] at ih ⊢; simp only [ih]
  | hc z f ih =>
    simp only [onOracles, via_bind, via_call, bind_assoc, mean_lawWith_call_seq] at ih ⊢
    rcases e : T z with _ | v
    · rw [val_new (T := join T T') (z := Sum.inl z) e, ro_none _ e, mean_map]
      refine congrArg _ (funext fun v => .trans (congrArg _ (funext fun y => ?_)) (ih v _))
      by_cases u : y = .inl z
      · subst u; exact (put_self ..).trans (put_self T z v).symm
      · rw [put_ne u]; cases y
        exacts [(put_ne (T := T) fun g => u (congrArg _ g)).symm, rfl]
    · rw [val_old (T := join T T') (z := Sum.inl z) e, ro_some _ e, mean_pure, ih]
def privately : (x : Move (scheme₀ π D test)) → Own Γ → Prog (Move (scheme₅ π.toPrimitives D test)) Move.Reply (x.Reply × Own Γ)
  | .oracle (.inl z), T => (·, T) <$> call (Q := Move (scheme₅ π.toPrimitives D test)) (.oracle z)
  | .oracle (.inr z), T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample z.law) fun v => pure (v, T)
  | .step i run x, T => (·, T) <$> call (Q := Move (scheme₅ π.toPrimitives D test)) (.step i run x)
  | .ideal c x, T => (·, T) <$> call (Q := Move (scheme₅ π.toPrimitives D test)) (.ideal c x)
  | .corrupt _, T => pure (none, T)
theorem val_private (R₀ Qa Qs Qr) (goal : Goal (scheme₅ π.toPrimitives D test) α) (p : Prog (Move (scheme₀ π D test)) Move.Reply α) (T') (g) (T) :
    val laws₅ ((p.serve privately T').serve (modelOn D test True True _ _ _ R₀ Qa Qs Qr).answer g >>= fun r => goal r.1.1 r.2) T =
      val laws₀ (p.serve (answer₅ R₀ Qa Qs Qr) g >>= fun r => onOracles (goal r.1 r.2)) (join T T') := by
  induction p using Prog.induction_do generalizing T' g T with
  | hp v =>
    have := val_up (goal v g) pure T T'
    rw [bind_pure] at this
    exact .symm (this.trans (congrArg _ (funext fun r => mean_lawWith_pure ..)))
  | hs γ l f ih => simp only [serve_seq, serve_sample, serve_map, bind_map_left, bind_assoc, val_sample, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, bind_assoc]
    rcases x with (z | z) | _ | _ | _
    · simp only [privately, answer₅, serve_map, serve_call, Model.answer, bind_map_left]
      rw [val_bind]; simp only [ih]
      exact .symm (by simpa only [onOracles, via_call] using val_up (call z) _ T T')
    · rcases e : T' z with _ | v
      · simp only [privately, answer₅, e, Option.elim, serve_map, serve_sample, bind_map_left, val_sample, ih]
        rw [val_new (T := join T T') (z := Sum.inr z) e]
        refine congrArg _ (funext fun v => congrArg _ (funext fun y => ?_))
        by_cases u : y = .inr z
        · subst u; rw [put_self]; exact update_self z (some v) T'
        · rw [put_ne u]; cases y
          exacts [rfl, update_of_ne (fun g => u (congrArg _ g)) ..]
      · simp only [privately, answer₅, e, Option.elim, serve_pure, pure_bind, bind_map_left, ih]
        rw [val_old (T := join T T') (z := Sum.inr z) e]
    · simp only [privately, answer₅, serve_map, serve_call, bind_map_left]; rw [val_bind, val_up]; simp only [ih]
    · simp only [privately, answer₅, serve_pure, pure_bind, ih]
    · simp only [privately, answer₅, serve_map, serve_call, bind_map_left]; rw [val_bind, val_up]; simp only [ih]

/-! ## The coins of the keys, drawn first -/
abbrev Coins (Γ : Setting) := Party Γ.ρ → B32 × Dig
variable (P : Finset (Party Γ.ρ)) (s : Party Γ.ρ → Dig) (c : Coins Γ)
/-- The table that holds the coins of the parties of `P` at their seeds. -/
def filled : Tab (Hashes₀ π Γ)
  | .inr (.identity x) => (anyOf fun l => l ∈ P ∧ s l = x).map (c · |>.1) | .inr (.kem x) => (anyOf fun l => l ∈ P ∧ s l = x).map (c · |>.2) | _ => none
variable {P s c}
theorem any_at (inj : Set.InjOn s P) {l} (m : l ∈ P) : (anyOf fun j => j ∈ P ∧ s j = s l) = some l := by
  have h : ∃ j, j ∈ P ∧ s j = s l := ⟨l, m, rfl⟩
  rw [anyOf, dif_pos h, inj h.choose_spec.1 m h.choose_spec.2]
theorem any_none {x} (h : ∀ l ∈ P, s l ≠ x) : (anyOf fun j => j ∈ P ∧ s j = x) = none := dif_neg fun ⟨l, m, e⟩ => h l m e
/-- Two such tables agree at a name that both lack, or that both hold for one party with the same coins. -/
theorem filled_eq {P' : Finset (Party Γ.ρ)} {s' c'} (inj : Set.InjOn s P) (inj' : Set.InjOn s' P') (z : Hash₀ π Γ) (h : ∀ x ∈ nameOf z,
    ((∀ l ∈ P, s l ≠ x) ∧ ∀ l ∈ P', s' l ≠ x) ∨ ∃ l ∈ P, l ∈ P' ∧ s l = x ∧ s' l = x ∧ c l = c' l) : filled P s c z = filled P' s' c' z := by
  rcases z with _ | (x | x | _ | _ | _ | _ | _ | _ | _ | _) <;> try rfl
  all_goals
    obtain ⟨p, q⟩ | ⟨l, m, m', rfl, e, u⟩ := h x rfl
    · simp only [filled, any_none p, any_none q, Option.map_none]
    · simp only [filled, any_at inj m]; rw [← e, any_at inj' m', Option.map_some, Option.map_some, u]
theorem early (inj : Set.InjOn s P) (p : Prog (Hash₀ π Γ) (Hashes₀ π Γ) Prop) :
    val laws₀ p (fun _ => none) = mean (Common.unif (Coins Γ)) fun c => val laws₀ p (filled P s c) := by
  induction P using Finset.induction with
  | empty =>
    have (c : Coins Γ) : filled (π := π) ∅ s c = fun _ => none := funext fun z => by
      rcases z with _ | (x | x | _ | _ | _ | _ | _ | _ | _ | _) <;> first | rfl | simp [filled, anyOf]
    simp only [this, mean_const]
  | insert l P out ih =>
    have inj' : Set.InjOn s P := inj.mono (by simp)
    have new : ∀ j ∈ P, s j ≠ s l := fun j m e => out (inj (mem_insert_of_mem m) (mem_insert_self ..) e ▸ m)
    have one (z T) (e : T z = none) : val laws₀ p T = mean (laws₀ z) fun v => val laws₀ p (put T z v) := ro_early laws₀ z p T e fun _ _ _ => rfl
    rw [ih inj', mean_entry l fun c => val laws₀ p (filled (insert l P) s c), mean_comm]
    refine congrArg _ (funext fun c => ?_)
    rw [one (.inr (.identity (s l))) (filled P s c) (by simp only [filled, any_none new, Option.map_none])]
    simp only [mean_unif_prod]
    refine congrArg _ (funext fun u => ?_)
    rw [one (.inr (.kem (s l))) _ ((put_ne (by simp)).trans (by simp only [filled, any_none new, Option.map_none]))]
    refine congrArg _ (funext fun v => congrArg _ (funext fun z => ?_))
    by_cases e₂ : z = .inr (.kem (s l))
    · subst e₂; simp only [put_self, filled, any_at inj (mem_insert_self l P), Option.map_some, update_self]
    rw [put_ne e₂]
    by_cases e₁ : z = .inr (.identity (s l))
    · subst e₁; simp only [put_self, filled, any_at inj (mem_insert_self l P), Option.map_some, update_self]
    rw [put_ne e₁]
    rcases z with _ | (x | x | _ | _ | _ | _ | _ | _ | _ | _) <;> try rfl
    all_goals
      have ne : s l ≠ x := by rintro rfl; first | exact e₁ rfl | exact e₂ rfl
      refine filled_eq inj' inj _ fun y hy => ?_
      cases hy
      by_cases q : ∃ j ∈ P, s j = x
      · obtain ⟨j, m, e⟩ := q
        exact .inr ⟨j, m, mem_insert_of_mem m, e, e, (update_of_ne (fun g : j = l => out (g ▸ m)) ..).symm⟩
      · exact .inl ⟨by simpa using q, by simpa [ne] using q⟩
theorem val_each {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {T} {N : ℕ} {f : Fin N → Prog Z V α} {v : Fin N → α}
    (h : ∀ j k, val ν (f j >>= k) T = val ν (k (v j)) T) (k) : val ν (each N f >>= k) T = val ν (k v) T := by
  induction N with
  | zero => exact congrArg (val ν <| k ·) (Subsingleton.elim ..) ▸ rfl
  | succ N ih => simp only [each_succ, bind_assoc, h, ih fun j => h j.succ, pure_bind, Fin.cons_self_tail]; rw [← Fin.cons_self_tail v]; rfl
theorem keys_same {Q γ : Type} {R : Q → Type} [Fintype β] [Nonempty β] {p : Prog Empty Nil α} {f : β → α} (e : Env.closed.law p = (Common.unif β).map f) {N : ℕ}
    (k : (Fin N → α) → Prog Q R γ) : ((each N fun _ => closed p) >>= k).Same (sample (Common.unif (Fin N → β)) >>= fun v => k fun j => f (v j)) := by
  have : (each N fun _ => closed p : Prog Q R _) = closed (each N fun _ => p) := by simp only [closed, via_each]
  refine this ▸ closed_map ((Env.law_fixed ..).trans ?_) k
  show dist _ = _
  rw [Gyre.Links.dist_each, show dist p = _ from (Env.law_fixed _ p).symm.trans e, unif_pi, ← pi_eq_each, ← pi_eq_each, pi_map]
theorem mean_mix {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (S : Finset ι) (g : (ι → α) → ℝ≥0∞) :
    mean (Common.unif (ι → α)) g = mean (Common.unif (ι → α)) fun u => mean (Common.unif (ι → α)) fun v => g (S.piecewise u v) := by
  have inv : Involutive fun p : (ι → α) × (ι → α) => (S.piecewise p.1 p.2, S.piecewise p.2 p.1) := fun p => by
    ext i <;> by_cases h : i ∈ S <;> simp [h]
  have := mean_unif_equiv inv.toPerm fun p => g p.1
  rw [mean_unif_prod, mean_unif_prod] at this
  exact (congrArg _ (funext fun a => (mean_const _ (g a)).symm)).trans this.symm
theorem guess (l : Party Γ.ρ) (f : (Party Γ.ρ → Dig) → Dig) (hf : ∀ v u, f (update v l u) = f v) :
    mean (Common.unif (Party Γ.ρ → Dig)) (fun s => ind (s l = f s)) = eps := by
  rw [mean_entry l, mean_comm]
  simp only [update_self, hf, mean_ind_eq, unif_eps, mean_const]

end Glaze.Game.Generated.Secret
