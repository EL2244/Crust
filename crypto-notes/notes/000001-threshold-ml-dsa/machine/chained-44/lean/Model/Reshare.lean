import Model.Moves
import Model.Fields
set_option linter.unusedSectionVars false
namespace MM.Reshare
open Lean.Grind

/-- Comb on γ for a blind b and values v 0, ..., v (n-1) (Comb weighs its first value by γ^1, specs/moulin-majority-bytes.md,
section 9). -/
def cmb {F E : Type} [Field F] [Field E] (X : Ext F E) (n : Nat) (γ b : E) (v : Nat → F) : E :=
  b + lsum (List.range n) fun t => γ ^ (t + 1) * X.emb (v t)

section Cmb
variable {F E ι : Type} [Field F] [Field E] (X : Ext F E)

theorem cmb_congr (n : Nat) (γ b : E) {v w : Nat → F} (h : ∀ t, t < n → v t = w t) : cmb X n γ b v = cmb X n γ b w := by
  unfold cmb
  rw [lsum_congr fun t ht => by rw [h t (List.mem_range.1 ht)]]

theorem cmb_fit {pt : ι → F} {d n : Nat} {S : List ι} (γ : E) {b : ι → E} {β : E} {v : Nat → ι → F} {a : Nat → F}
    (hb : Fit (fun i => X.emb (pt i)) d S b β) (hv : ∀ t, t < n → Fit pt d S (v t) (a t)) :
    Fit (fun i => X.emb (pt i)) d S (fun i => cmb X n γ (b i) fun t => v t i) (cmb X n γ β a) :=
  hb.add (Fit.lsum (sh := fun t i => γ ^ (t + 1) * X.emb (v t i)) fun t ht =>
    (X.hom.fit (hv t (List.mem_range.1 ht))).smul _)

theorem interp_cmb [DecidableEq ι] (pt : ι → F) (H : List ι) (n : Nat) (γ : E) (b : ι → E) (v : Nat → ι → F) (x : F) :
    interp (fun i => X.emb (pt i)) H (fun i => cmb X n γ (b i) fun t => v t i) (X.emb x)
      = cmb X n γ (interp (fun i => X.emb (pt i)) H b (X.emb x)) fun t => interp pt H (v t) x := by
  unfold cmb
  rw [interp_add, interp_lsum (v := fun t i => γ ^ (t + 1) * X.emb (v t i))]
  congr 1
  exact lsum_congr fun t _ => by rw [interp_smul, X.hom.interp]

theorem cmb_sub (n : Nat) (γ b b' : E) (v w : Nat → F) :
    cmb X n γ b v - cmb X n γ b' w = cmb X n γ (b - b') fun t => v t - w t := by
  unfold cmb
  have : lsum (List.range n) (fun t => γ ^ (t + 1) * X.emb (v t - w t))
      = lsum (List.range n) (fun t => γ ^ (t + 1) * X.emb (v t)) - lsum (List.range n) fun t => γ ^ (t + 1) * X.emb (w t) := by
    rw [← lsum_sub]; exact lsum_congr fun t _ => by rw [X.hom.sub]; grind
  rw [this]; grind

theorem cnt_cmb_le [FinT E] (n : Nat) (g b : E) (v : Nat → F) (hv : ∃ t, t < n ∧ v t ≠ 0) :
    cnt (fun δ : E => cmb X n (g + δ) b v = 0) ≤ n := by
  rw [cnt_shift (fun γ => cmb X n γ b v = 0) g]
  obtain ⟨t, ht, hne⟩ := hv
  exact cnt_comb_le n b (fun t => X.emb (v t)) ⟨t, ht, X.hom.ne_zero hne⟩

/-- The coefficients of − ∑ γ^(t+1) v_t. -/
def negc (n : Nat) (γ : E) (v : Nat → F) (c : Nat) : F :=
  - lsum (List.range n) fun t => v t * X.coord (γ ^ (t + 1)) c

theorem ofCoords_negc (n : Nat) (γ : E) (v : Nat → F) :
    X.ofCoords (negc X n γ v) = - lsum (List.range n) fun t => γ ^ (t + 1) * X.emb (v t) := by
  have h : X.ofCoords (negc X n γ v) = X.ofCoords fun c => (-1) * lsum (List.range n) fun t => v t * X.coord (γ ^ (t + 1)) c :=
    X.ofCoords_congr fun c _ => by unfold negc; grind
  rw [h, X.ofCoords_smul, X.ofCoords_lsum (c := fun t c => v t * X.coord (γ ^ (t + 1)) c), X.hom.neg, X.hom.one,
    lsum_congr (g := fun t => γ ^ (t + 1) * X.emb (v t)) fun t _ => by rw [X.ofCoords_smul, X.ofCoords_coord]; grind]
  grind

end Cmb

theorem union_530 {Ω : Type} [FinT Ω] {a b : Ω → Prop} (h1 : PrLe a 2176 (card EP')) (h2 : PrLe b 1024 (card EQ')) :
    PrLe (fun ω => a ω ∨ b ω) 1 (2 ^ 530) := by
  rw [spec_fields.2.2.1.2.2] at h1
  rw [spec_fields.2.2.2.1.2.2] at h2
  exact ((h1.weaken (a' := 2 ^ 30 - 1) (b' := 2 ^ 560) (by decide +kernel) (by decide +kernel)).or
    (h2.weaken (a' := 1) (b' := 2 ^ 560) (by decide +kernel) (by decide +kernel))).weaken (by decide +kernel) (by decide +kernel)

open Classical in
/-- A type that injects into a finite type is finite. -/
@[reducible] noncomputable def finOfInj {α β : Type} [FinT β] (f : α → β) (hf : ∀ a b, f a = f b → a = b) : FinT α where
  elems := (univ β).filterMap fun b => if h : ∃ a, f a = b then some (Classical.choose h) else none
  nodup := List.Pairwise.filterMap _ (fun b b' hne a ha a' ha' e => by
    split at ha
    next h =>
      split at ha'
      next h' =>
        cases ha; cases ha'
        exact hne (by rw [← Classical.choose_spec h, e, Classical.choose_spec h'])
      next => cases ha'
    next => cases ha) nodup_univ
  complete := fun a => List.mem_filterMap.2 ⟨f a, mem_univ _, by
    have h : ∃ a', f a' = f a := ⟨a, rfl⟩
    rw [dif_pos h, hf _ _ (Classical.choose_spec h)]⟩

instance {Run : Type} {X : Run → Type} [FinT Run] [∀ r, FinT (X r)] : FinT (Σ r, X r) where
  elems := (univ Run).flatMap fun r => (univ (X r)).map (Sigma.mk r)
  nodup := List.pairwise_flatMap.2 ⟨fun r _ => nodup_map_of_injOn _ nodup_univ fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj e).2,
    List.Pairwise.imp (fun hne x hx y hy e => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      exact hne (Sigma.mk.inj e).1) nodup_univ⟩
  complete := fun x => List.mem_flatMap.2 ⟨x.1, mem_univ _, List.mem_map.2 ⟨x.2, mem_univ _, rfl⟩⟩

/-- One space of randomness for each run, of its own size. -/
noncomputable instance (priority := low) {Run : Type} {X : Run → Type} [FinT Run] [∀ r, FinT (X r)] : FinT ((r : Run) → X r) :=
  haveI : Nonempty (Unit ⊕ Σ r, X r) := ⟨.inl ()⟩
  finOfInj (β := Run → Unit ⊕ Σ r, X r) (fun x r => .inr ⟨r, x r⟩) fun _ _ e =>
    funext fun r => eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrFun e r))).2

end MM.Reshare
