import DepthBound.LateDraw
/-! Runs and records that pin the budgets, the point of attachment and the tags, and the honest proof of any format. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

section widths
variable {M X Y : Type} {n : ℕ} [Fintype M] [Fintype X] [Fintype Y] [AddCommGroup Y]
theorem batch_basis (A : Attacker M X Y n) (H : X → Y) (s : ℕ) (m : M) (x : Fin n → X) (η : Fin n → Y) :
    A.batch H s (pt (m, x, η)) = pt (m, x, fun i : Fin n => if (i : ℕ) < A.wid s m then η i + H (x i) else η i) := by
  ext ⟨m', x', η'⟩
  simp only [Attacker.batch, pt, Prod.mk.injEq]
  congr 1
  refine propext (and_congr_right fun a => and_congr_right fun b => ?_)
  subst a b
  simp only [funext_iff]
  refine forall_congr' fun i => ?_
  split_ifs
  exacts [sub_eq_iff_eq_add, Iff.rfl]
/-- S batches, of which only the one that the memory names is nonempty. -/
def once (S : ℕ) (i : St (Fin S) X Y n → ℂ) (hi : ∑ w, ‖i w‖ ^ 2 ≤ 1) : Attacker (Fin S) X Y n where
  S := S
  init := i
  stage _ := perm (Equiv.refl _)
  wid s m := if s = m then n else 0
  init_le := hi
  con _ := perm_con _
  keep _ w' w ne _ _ := by
    obtain rfl : w' = _ := by_contra fun e => ne (if_neg e)
    rfl
theorem once_state (S : ℕ) (i : St (Fin S) X Y n → ℂ) (hi) (H : X → Y) : ∀ t w, (once S i hi).state H t w =
    if (w.1 : ℕ) < t then i (w.1, w.2.1, fun j => w.2.2 j - H (w.2.1 j)) else i w
  | 0, w => (perm_ap (Equiv.refl _) i w).trans (if_neg (Nat.not_lt_zero _)).symm
  | t + 1, w => by
    refine (perm_ap (Equiv.refl _) _ w).trans ((once_state S i hi H t _).trans ?_)
    rcases lt_trichotomy (w.1 : ℕ) t with c | c | c
    · simp [once, c, c.ne', Nat.lt_succ_of_lt c]
    · simp [once, c]
    · simp [once, c.ne, c.not_gt, show ¬ (w.1 : ℕ) < t + 1 by omega]
theorem once_budget (S : ℕ) (i : St (Fin S) X Y n → ℂ) (hi) : (once S i hi).Queries n ∧ (once S i hi).Depth 1 :=
  ⟨fun m => by simp [once], fun m => card_le_one.2 fun a ha b hb => by
    have k : ∀ c : ℕ, (if c = m then n else 0) ≠ 0 → c = m := fun c e => by_contra fun z => e (if_neg z)
    exact (k a (mem_filter.1 ha).2).trans (k b (mem_filter.1 hb).2).symm⟩

/-- An input on which the state does not depend is no entry of the database. -/
theorem amp_unasked {W : Type} {ψ : (X → Y) → W → ℂ} {x : X} (k : ∀ H y, ψ (Function.update H x y) = ψ H) {w : W}
    {Γ : DB X Y} (h : amp ψ w Γ ≠ 0) : Γ x = none := by
  by_contra c
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 c
  apply h
  have pos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have z : ∑ y', swap (Γ x) (some y') = (0 : ℂ) := by
    simp only [e, swap, alpha, Option.elim, Finset.sum_sub_distrib, Option.some.injEq, Finset.sum_ite_eq, mem_univ, if_true,
      Finset.sum_const, card_univ, nsmul_eq_mul]
    rw [div_mul_div_comm, Real.mul_self_sqrt pos.le]
    push_cast; field_simp; simp
  let g : (X → Y) → ℂ := fun H => (∏ x' ∈ univ.erase x, swap (Γ x') (some (H x'))) * ψ H w
  have gk : ∀ H y, g (Function.update H x y) = g H := fun H y => by
    simp only [g, k]
    congr 1
    exact Finset.prod_congr rfl fun x' hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
  let σ : (X → Y) × Y → (X → Y) × Y := fun a => (Function.update a.1 x a.2, a.1 x)
  have inv : Function.Involutive σ := fun a => by simp [σ]
  have s := Equiv.sum_comp inv.toPerm fun a : (X → Y) × Y => swap (Γ x) (some a.2) * g a.1
  simp only [Function.Involutive.coe_toPerm, σ, gk] at s
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type] at s
  simp only [← Finset.sum_mul, z, zero_mul, sum_const, card_univ, nsmul_eq_mul, smul_zero] at s
  have s' := (mul_eq_zero.1 s).resolve_left (by exact_mod_cast pos.ne')
  rw [amp, Finset.sum_congr rfl fun H _ => by rw [← Finset.mul_prod_erase _ _ (mem_univ x), mul_assoc]]
  exact div_eq_zero_iff.2 (Or.inl s')
end widths

/-! ### The honest proof -/
section honest
variable {Pos X Sym Dg Y Last Wit : Type} {h R : ℕ} (F : Format Pos X Sym Dg Y h R)
/-- The honest input at position a for the symbols f: each slot holds the digest of the child's value. -/
def Format.build (H : F.Input → Y) (f : Pos → Sym) (a : Pos) : F.Input :=
  ⟨a, fun b => F.dig (H (Format.build H f b.1)), f a⟩
termination_by (F.cls a : ℕ)
decreasing_by have := F.cls_lt b.1 b.2.1; rwa [b.2.2] at this
theorem build_verifies (d0 : Dg) (P : Iop (F.tagged d0) Last Wit) (H : F.Input → Y) (f : Pos → Sym) (I : Finset Pos) (l : Last)
    (chain : F.chain ⊆ I) (stmt : F.stmt ⊆ I) (up : ∀ b ∈ I, b ≠ F.root → F.par b ∈ I)
    (acc : ∀ g, (∀ a ∈ I, g a = f a) → P.acc g (fun r => H (F.build H f (F.e r))) l) :
    P.Verifies H ⟨I, F.build H f, fun a => H (F.build H f a), l⟩ ∧
      (F.tagged d0).claim (⟨I, F.build H f, fun a => H (F.build H f a), l⟩ : Record _ _ _ _) = fun b => f b.1 := by
  have d : ∀ a, (F.tagged d0).dat (F.build H f a) = f a := fun a => by rw [Format.build]; rfl
  refine ⟨⟨⟨chain, stmt, fun a _ => ?_, up, fun b _ ne => ?_, fun g e => acc g fun a k => (e a k).trans (d a)⟩,
    fun _ _ => rfl⟩, funext fun b => d b⟩
  · show (F.tagged d0).pos (F.build H f a) = a
    rw [Format.build]; rfl
  · show F.dig (H (F.build H f b)) = (F.tagged d0).slot (F.build H f (F.par b)) b
    rw [Format.build.eq_1 F H f (F.par b)]
    simp [Format.tagged, show b ≠ F.root from ne]
end honest

/-! ### Tags -/
/-- All checks but that of the tags. -/
def NoTags {Pos X Sym Dg Y Last Wit : Type} {h R : ℕ} {F : Format Pos X Sym Dg Y h R} (P : Iop F Last Wit)
    (H : X → Y) (π : Record Pos X Y Last) : Prop :=
  F.chain ⊆ π.I ∧ F.stmt ⊆ π.I ∧ (∀ b ∈ π.I, b ≠ F.root → F.par b ∈ π.I) ∧
  (∀ b ∈ π.I, b ≠ F.root → F.dig (π.y b) = F.slot (π.x (F.par b)) b) ∧
  (∀ f, (∀ a ∈ π.I, f a = F.dat (π.x a)) → P.acc f (fun r => π.y (F.e r)) π.last) ∧ ∀ a ∈ π.I, H (π.x a) = π.y a

section tags
variable {Y Dg C : Type} [Fintype Y] [AddCommGroup Y] [Fintype Dg] (dig : Y → Dg) (rel : Y → Y → Prop) (t : Y → C) (s u : Y)
/-- A prover that hashes its second symbol under the tag b and the two digests under the tag a. -/
def retag (a : Option Bool) (b : Bool) :=
  twoStep ![leafIn dig false s, leafIn dig b u] fun y _ => { rootIn dig (y 0) (y 1) with pos := a }
def retagProof (a : Option Bool) (b : Bool) (m : (Fin 2 → Y) × (Fin 2 → Y)) :=
  twoRec (leafIn dig false s) (leafIn dig b u) { rootIn dig (m.1 0) (m.1 1) with pos := a } (m.1 0) (m.1 1) (m.2 0)
theorem retag_wins (a b) (ct : Option Bool → Y → Y) (k : rel s u ∨ ∀ y, t (ct a y) = t u) :
    real (fun H => (retag dig s u a b).final ((two dig).short ct H))
      (fun H w => NoTags (twoIop dig rel t) ((two dig).short ct H) (retagProof dig s u a b w.1)) = 1 := by
  rw [show (fun H => (retag dig s u a b).final ((two dig).short ct H)) = _ from funext fun H => twoStep_final _ _ _,
    real_pt, filter_true_of_mem, card_univ]
  · convert div_self (card_fun_pos (X := TwoIn Dg Y) (Y := Y)).ne'
  · refine fun H _ => ⟨subset_univ _, subset_univ _, fun _ _ _ => mem_univ _, ?_, fun f e => ?_, ?_⟩
    · rintro (_ | _ | _) - c
      exacts [absurd rfl c, rfl, rfl]
    · have e0 : f (some false) = s := e _ (mem_univ _)
      have e1 : f (some true) = u := e _ (mem_univ _)
      refine k.imp (fun k => ?_) fun k => ⟨0, (k _).trans (congrArg t e1.symm)⟩
      show rel (f (some false)) (f (some true))
      rwa [e0, e1]
    · rintro (_ | _ | _) - <;> rfl
theorem retag_blank : compressed (retag dig s u none false).final (fun w Γ =>
    (twoIop dig rel t).extract (two dig).Names (retagProof dig s u none false w.1) Γ ≠ 0) = 0 := by
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun Γ _ => ?_
  split_ifs with c
  · rw [show amp _ w Γ = 0 from by_contra fun ne => c ?_]
    · simp
    · show ((two dig).asg _ Γ _ (some true)).elim 0 _ = 0
      rw [Format.asg, dif_neg]
      · rfl
      · rintro ⟨x, r, e⟩
        cases r with
        | top => exact nomatch e
        | down _ v _ =>
          have n : ∀ x' : TwoIn Dg Y, x'.pos ≠ some true → x' ≠ x := fun x' a b => a (b ▸ e)
          rw [amp_unasked (x := x) (fun H y => ?_) ne] at v
          · exact nomatch v
          · have q : (fun i => Function.update H x y (![leafIn dig false s, leafIn dig false u] i)) =
                fun i => H (![leafIn dig false s, leafIn dig false u] i) :=
              funext fun i => Function.update_of_ne (n _ (by fin_cases i <;> simp [leafIn])) _ _
            rw [retag, twoStep_final, twoStep_final, q, Function.update_of_ne (n _ (by simp))]
  · rfl
end tags

/-! ### A record that attaches at any salt position -/
section attach
variable {Y Dg C : Type} [Fintype Y] [AddCommGroup Y] (u : ℕ) (dig : Y → Dg) (rel : Y → Y → Prop) (t : Y → C) (s v : Y)
  (j : Fin (u + 1)) (ρ a : ℕ → Y) (y : Option Bool → Y)
/-- It opens the salt positions up to j, with fields ρ and values a. -/
def proofAt : Record (SPos u) (SIn u Dg Y) Y Unit where
  I := univ.filter fun b => ∀ i, b = .inr i → i ≤ j
  x b := b.elim (fun o => o.elim ⟨.inl none, fun o => dig (o.elim (a j) fun c => y (some c)), 0, j⟩
    fun c => ⟨.inl (some c), fun _ => dig 0, if c then v else s, 0⟩) fun i => ⟨.inr i, fun _ => dig (a (i - 1)), ρ i, 0⟩
  y b := b.elim y fun i : Fin (u + 1) => a i
  last := ()
theorem proofAt_acc (k : rel s v ∨ t (y none) = t v) :
    (twoSalting u dig).Accepting (twoSIop u dig rel t) (proofAt u dig s v j ρ a y) := by
  have top : (twoSalting u dig).c ((twoSalting u dig).u + 1) = .inl none := dif_neg (by simp [twoSalting])
  have lst : (twoSalting u dig).c (twoSalting u dig).u = .inr (Fin.last u) := dif_pos (by simp [twoSalting])
  refine ⟨?_, by simp [twoS, proofAt], ?_, ?_, fun f e => ?_⟩
  · rintro (o | i) - b
    · simp [proofAt]
    · have := i.2
      simp only [proofAt, mem_filter, mem_univ, true_and, Sum.inr.injEq, forall_eq']
      by_contra c
      refine b (i + 1) (by rw [top]; show (j : ℕ) + 1 < _; omega) (by show _ ≤ u + 1; omega) (saltPos_succ u i).symm
  · rintro ((_ | _) | _) - <;> rfl
  · rintro ((_ | c) | i) hb ne
    · exact absurd rfl ne
    · exact ⟨.inl none, by simp [proofAt], Or.inl ⟨⟨ne, rfl, rfl⟩, by simp [lst]⟩⟩
    · have le : i ≤ j := (mem_filter.1 hb).2 i rfl
      rcases le.eq_or_lt with rfl | lt
      · exact ⟨.inl none, by simp [proofAt],
          Or.inr ⟨top.symm, (saltPos_succ u i).symm, by rw [lst]; exact if_neg (by simp)⟩⟩
      · have := j.2
        have lt' : (i : ℕ) < j := lt
        refine ⟨.inr ⟨i + 1, by omega⟩, mem_filter.2 ⟨mem_univ _, fun _ e => Sum.inr.inj e ▸ lt'⟩, Or.inl ⟨⟨ne, dif_pos (by omega), ?_⟩, ?_⟩⟩
        · simp [twoS, proofAt]
        · rw [lst]
          exact fun e => (lt.trans_le (Fin.le_last j)).ne (Sum.inr.inj e)
  · have e0 : f (.inl (some false)) = s := e _ (by simp [proofAt])
    have e1 : f (.inl (some true)) = v := e _ (by simp [proofAt])
    simpa [twoSIop, guess, proofAt, twoS, e0, e1] using k
theorem proofAt_under (κ : Y) : (twoSalting u dig).Under (proofAt u dig s v j ρ a y) κ ↔ ∃ i ≤ (j : ℕ), ρ i = κ := by
  constructor
  · rintro ⟨i, i1, i2, o, f⟩
    have e : (twoSalting u dig).c i = .inr _ := dif_pos ⟨i1, i2⟩
    rw [e] at o f
    exact ⟨_, (mem_filter.1 o).2 _ rfl, f⟩
  · rintro ⟨i, le, rfl⟩
    have := j.2
    have e : (twoSalting u dig).c (i + 1) = .inr ⟨i, by omega⟩ := saltPos_succ u ⟨i, by omega⟩
    exact ⟨i + 1, by omega, by show _ ≤ u + 1; omega, by rw [e]; exact mem_filter.2 ⟨mem_univ _, fun _ e => Sum.inr.inj e ▸ le⟩, by rw [e]; rfl⟩
end attach

/-! ### A salt drawn in the middle of a run, and used -/
section use
variable {M X Y K : Type} {n : ℕ} [Fintype M] [Fintype X] [Fintype Y] [AddCommGroup Y] [Fintype K]
/-- Attackers B k, one for each salt k, that agree before stage t0 and keep the same weight there. -/
structure Family (B : K → Attacker M X Y n) (k0 : K) (t0 : ℕ) : Prop where
  init : ∀ k, (B k).init = (B k0).init
  wid : ∀ k, (B k).wid = (B k0).wid
  early : ∀ k, ∀ t < t0, (B k).stage t = (B k0).stage t
  weight : ∀ k v, ∑ w, ‖((B k).stage t0 *ᵥ v) w‖ ^ 2 = ∑ w, ‖((B k0).stage t0 *ᵥ v) w‖ ^ 2
variable {B : K → Attacker M X Y n} {k0 : K} {t0 : ℕ} (f : Family B k0 t0)
include f
omit [AddCommGroup Y] in
theorem use_weight (v) (E : K → Prop) {i : DecidablePred fun w : St (K × M) X Y n => E w.1.1} :
    ∑ w with E w.1.1, ‖(drawStage (B w.1.1) k0 t0 t0 *ᵥ v) w‖ ^ 2 = (univ.filter E).card / Fintype.card K *
      ∑ r, ‖((B k0).stage t0 *ᵥ fun r => v ((k0, r.1), r.2)) r‖ ^ 2 := by
  rw [sum_filter, sum_salt, card_filter, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← f.weight k]
  by_cases c : E k <;> simp [c, drawStage_ap, rest, mul_pow, Finset.mul_sum]
/-- Stage t0 draws a uniform salt k, and from then on the attacker is B k. -/
def drawUse : Attacker (K × M) X Y n :=
  { drawAt (B k0) k0 t0 with
    stage := fun t => Matrix.of fun w' => drawStage (B w'.1.1) k0 t0 t w'
    con := fun t v => by
      show ∑ w, ‖(drawStage (B w.1.1) k0 t0 t *ᵥ v) w‖ ^ 2 ≤ _
      by_cases c : t = t0
      · subst c
        have a := use_weight f v (fun _ => True) (i := inferInstance)
        have b := draw_weight (B k0) k0 t v (fun _ => True) (i := inferInstance)
        simp only [filter_true] at a b
        exact (a.trans b.symm).trans_le ((drawAt (B k0) k0 t).con t v)
      · rw [sum_salt, sum_salt fun w => ‖v w‖ ^ 2]
        simp only [drawStage_ap, if_neg c]
        exact Finset.sum_le_sum fun k _ => (B k).con t fun r => v ((k, r.1), r.2)
    keep := fun t w' w ne s l => by
      have := (B w'.1.1).keep t (rest w') (rest w) (mul_ne_zero_iff.1 ne).2 s l
      rwa [f.wid] at this }
def useLedger {Rec : Type} (recs : ℕ → M → Finset Rec)
    (keep : ∀ k t w' w, (B k).stage t w' w ≠ 0 → ∀ s < t, recs s w'.1 = recs s w.1) :
    Ledger Prod.fst (drawUse f).stage K Rec 1 (1 / Fintype.card K) where
  salt _ m := some (t0, m.1)
  recs s m := recs s m.2
  keep_salt t w' w ne := (drawLedger (B w'.1.1) k0 t0 recs (keep _)).keep_salt t w' w ne
  keep_recs t w' w ne := keep _ t (rest w') (rest w) (mul_ne_zero_iff.1 ne).2
  fresh t _ ρ v := by
    by_cases c : t0 = t
    · subst c
      have z : (Fintype.card K : ℝ) ≠ 0 := by have : Nonempty K := ⟨k0⟩; exact_mod_cast Fintype.card_ne_zero
      refine (use_weight f v fun k => some (t0, k) = some (t0, ρ)).trans_le (le_of_eq ?_)
      refine Eq.trans ?_ (congrArg _ (use_weight f v fun k => ∃ ρ', some (t0, k) = some (t0, ρ')).symm)
      rw [card_eq_one.2 ⟨ρ, by ext; simp⟩]
      simp [z]
    · simp [c]
theorem drawUse_state (H : X → Y) : ∀ t w, (drawUse f).state H t w =
    (if t < t0 then if w.1.1 = k0 then 1 else 0 else ((1 / √(Fintype.card K) : ℝ) : ℂ)) * (B w.1.1).state H t (rest w) := by
  have bt : ∀ k t v, (B k).batch H t v = (B k0).batch H t v := fun k t v => by unfold Attacker.batch; rw [f.wid]
  have early : ∀ k, ∀ t < t0, (B k).state H t = (B k0).state H t := fun k t => by
    induction t with
    | zero => intro l; rw [Attacker.state, Attacker.state, f.early k 0 l, f.init]
    | succ t ih => intro l; rw [Attacker.state, Attacker.state, f.early k _ l, ih (by omega), bt]
  intro t
  induction t with
  | zero =>
    intro w
    refine (drawStage_ap (B w.1.1) k0 t0 0 _ w).trans ?_
    by_cases c : 0 = t0
    · subst c; simp [drawUse, drawAt, rest, Attacker.state, f.init w.1.1]
    · by_cases e : w.1.1 = k0 <;>
        simp [c, e, drawUse, drawAt, rest, Attacker.state, Nat.pos_of_ne_zero (Ne.symm c), mulVec, dotProduct]
  | succ t ih =>
    intro w
    refine (drawStage_ap (B w.1.1) k0 t0 _ _ w).trans ?_
    have e : ∀ k, (fun r : St M X Y n => (drawUse f).batch H t ((drawUse f).state H t) ((k, r.1), r.2)) =
        (if t < t0 then if k = k0 then 1 else 0 else ((1 / √(Fintype.card K) : ℝ) : ℂ)) •
          (B k).batch H t ((B k).state H t) := fun k => funext fun r => by rw [bt]; exact ih _
    simp only [e, mulVec_smul, Pi.smul_apply, smul_eq_mul, Attacker.state]
    by_cases c : t + 1 = t0
    · subst c; simp [bt w.1.1, early w.1.1 t (Nat.lt_succ_self t)]
    · rw [if_neg c]; congr 1
      exact if_congr (by omega) rfl rfl
end use

end DepthBound
