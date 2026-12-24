import Indifferentiability.Construction
/-! The simulator is unitary; the ideal world with F purified. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff
open QueryEngine.IdealPermModel (Rc)

variable {R C : Type} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {ℓ : ℕ} [NeZero ℓ]
variable {W : Type} [Fintype W] (F : Str R ℓ → R) (ad : W → Addr R C)
section case
variable {K K' : KTab R C ℓ} {O O' : OTab R C} {q : Addr R C} {w : Str R ℓ} {κ : C} {m : R} {x y : R × C} {s e : Mem R C ℓ}
def Two (O : OTab R C) (y : R × C) : Prop := ∃ x x', x ≠ x' ∧ O x = some y ∧ O x' = some y
theorem case_K (h : case K O q = .node w κ m) (k : ∀ e, K' e = some κ ↔ K e = some κ) : case K' O q = case K O q := by
  have a : ∃ b x, q = some (b, x) ∧ x.2 = κ := by
    unfold case at h
    split at h
    · cases h
    · cases h; exact ⟨_, _, rfl, rfl⟩
    · split_ifs at h with c; cases h; exact ⟨_, _, rfl, c⟩
    · rename_i y v _ _; cases e : v.up <;> rw [e] at h <;> cases h; exact ⟨_, _, rfl, rfl⟩
    · split_ifs at h
  obtain ⟨b, x, rfl, rfl⟩ := a
  have : hit K' (some (b, x)) = hit K (some (b, x)) := by cases b <;> simp only [hit, k]
  unfold case; rw [this]
theorem case_fwd (h : case K O q = .fwd x) : case K O' q = .fwd x := by
  unfold case at h ⊢
  split at h
  · cases h
  · cases h
  · exact h
  · exact h
  · split_ifs at h
theorem case_bwd (h : case K O q = .bwd y) : ¬ Two O y ∧ (¬ Two O' y → case K O' q = .bwd y) := by
  unfold case at h ⊢
  split at h
  · cases h
  · cases h
  · split_ifs at h
  · rename_i y v _ _; cases e : v.up <;> rw [e] at h <;> cases h
  · split_ifs at h with c; cases h; exact ⟨c, fun n => if_neg n⟩
def parM (q : Addr R C) (s : Mem R C ℓ) : Option (Mem R C ℓ) := (case s.1 s.2.1 q).par s
/-- The entries of the two tables. -/
def entries (s : Mem R C ℓ) : ℕ := (univ.filter fun e => s.1 e ≠ none).card + (univ.filter fun x => s.2.1 x ≠ none).card
theorem erase_card {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (g : α → Option β) (a : α) :
    (univ.filter fun e => Function.update g a none e ≠ none).card ≤ (univ.filter fun e => g e ≠ none).card ∧
    (univ.filter fun e => g e ≠ none).card ≤ (univ.filter fun e => Function.update g a none e ≠ none).card + 1 :=
  ⟨card_le_card fun e => by by_cases c : e = a <;> simp [c], (card_le_card fun e => by
    by_cases c : e = a <;> simp [c]).trans (card_insert_le a _)⟩
theorem case_par (h : parM q s = some e) : case e.1 e.2.1 q = case s.1 s.2.1 q ∧ e.2.2 = s.2.2 ∧ parM q e = none ∧
    entries e ≤ entries s ∧ entries s ≤ entries e + 1 := by
  unfold parM at h ⊢
  cases c : case s.1 s.2.1 q with
  | node w κ m =>
    rw [c] at h
    obtain ⟨κ', a, b⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at b with n
    cases b
    have := (case_K c (K' := Function.update s.1 (w, s.2.2) none) fun e => by
      by_cases z : e = (w, s.2.2) <;> simp [z, a, n]).trans c
    have k := erase_card s.1 (w, s.2.2)
    exact ⟨this, rfl, by rw [this]; simp [Case.par], by unfold entries; constructor <;> dsimp only <;> omega⟩
  | const y => rw [c] at h; cases h
  | fwd x =>
    rw [c] at h
    obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 h
    have k := erase_card s.2.1 x
    exact ⟨case_fwd c, rfl, by rw [case_fwd c]; simp [Case.par], by unfold entries; constructor <;> dsimp only <;> omega⟩
  | bwd y =>
    rw [c] at h
    obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 h
    have z : ∀ x', Function.update s.2.1 x none x' ≠ some y := fun x' n => by
      by_cases d : x' = x
      exacts [by simp [d] at n, (case_bwd (O' := s.2.1) c).1 ⟨x', x, d, by simpa [d] using n, least_some (p := fun x => s.2.1 x = some y) a⟩]
    have := (case_bwd c).2 fun ⟨x', _, _, n, _⟩ => z x' n
    have k := erase_card s.2.1 x
    exact ⟨this, rfl, by rw [this, Case.par, least_none.2 z]; rfl, by unfold entries; constructor <;> dsimp only <;> omega⟩
theorem parM_wf (q : Addr R C) : WF (parM q : Mem R C ℓ → _) := fun _ _ h => (case_par h).2.2.1
end case
theorem cmp_uni : UniM (cmp ad : Matrix (Regs W R C ℓ × Mem R C ℓ) _ ℂ) := gram_uni (bk_gram fun a => swp_gram (parM_wf (ad a.1)))
theorem read_uni : UniM (read ad : Matrix (Regs W R C ℓ × Mem R C ℓ) _ ℂ) := QueryEngine.pm_uni fun ⟨⟨a, z, u⟩, s⟩ ⟨⟨a', z', u'⟩, s'⟩ h => by
  simp only [addZ, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, b, rfl⟩, rfl⟩ := h
  rw [add_right_cancel b]
theorem ask_uni : UniM (ask F ad : Matrix (Regs W R C ℓ × Mem R C ℓ) _ ℂ) := QueryEngine.pm_uni fun x y h => by
  simp only [Prod.mk.injEq] at h
  obtain ⟨a, b, c, d⟩ := h
  rw [a, b, c] at d
  exact Prod.ext a (Prod.ext b (Prod.ext c (add_right_cancel d)))
theorem sim_uni : UniM (sim F ad : Matrix (Regs W R C ℓ × Mem R C ℓ) _ ℂ) := 
  have m := @QueryEngine.IdealPermModel.RegisterAdd.mul (Regs W R C ℓ × Mem R C ℓ) _
  m (m (ask_uni F ad) (m (m (cmp_uni ad) (read_uni ad)) (cmp_uni ad))) (ask_uni F ad)
/-- Between the two queries ρ holds F(name). -/
def Held (q : Addr R C) (s : Mem R C ℓ) : Prop := s.2.2 = ((case s.1 s.2.1 q).name.map F).getD 0
theorem held_cl (q : Addr R C) : Cl (parM q) (Held F q : Mem R C ℓ → _) := fun _ _ h => by
  rw [Held, Held, (case_par h).1, (case_par h).2.1]
theorem mid_keeps {S : Addr R C → Mem R C ℓ → Prop} (c : ∀ q, Cl (parM q) (S q)) :
    Keeps (fun x => S (ad x.1.1) x.2) (fun x => S (ad x.1.1) x.2) (cmp ad : Matrix (Regs W R C ℓ × Mem R C ℓ) _ ℂ) ∧
    Keeps (fun x => S (ad x.1.1) x.2) (fun x => S (ad x.1.1) x.2) (read ad : Matrix (Regs W R C ℓ × Mem R C ℓ) _ ℂ) :=
  ⟨bk_keeps fun a => swp_keeps (parM_wf (ad a.1)) (c _), pm_keeps fun _ h => h⟩
theorem ask_held : Keeps (·.2.2.2 = 0) (fun x => Held F (ad x.1.1) x.2) (ask F ad : Matrix (Regs W R C ℓ × Mem R C ℓ) _ ℂ) :=
  pm_keeps fun x h => by rw [Held]; dsimp only; rw [h, zero_add]
/-- The register for ρ returns to 0. -/
theorem sim_zero : Keeps (·.2.2.2 = 0) (·.2.2.2 = 0) (sim F ad : Matrix (Regs W R C ℓ × Mem R C ℓ) _ ℂ) := by
  have k := mid_keeps (W := W) ad (held_cl (C := C) F)
  have a : Keeps (fun x => Held F (ad x.1.1) x.2) (·.2.2.2 = 0) (ask F ad : Matrix (Regs W R C ℓ × Mem R C ℓ) _ ℂ) :=
    pm_keeps fun x h => (congrArg (x.2.2.2 + ·) h.symm).trans (ZModModule.add_self _)
  exact (a.mul ((k.1.mul k.2).mul k.1)).mul (ask_held F ad)
theorem sim_entries (n : ℕ) : Keeps (entries ·.2 ≤ n) (entries ·.2 ≤ n + 1) (sim F ad : Matrix (Regs W R C ℓ × Mem R C ℓ) _ ℂ) := by
  have k := mid_keeps (W := W) (S := fun q (s : Mem R C ℓ) => entries (rt (parM q) s) ≤ n) ad fun q b e h => by
    simp only [rt, h, parM_wf q _ _ h, Option.getD_some, Option.getD_none]
  have r : ∀ q (s : Mem R C ℓ), entries (rt (parM q) s) ≤ entries s ∧ entries s ≤ entries (rt (parM q) s) + 1 := fun q s => by
    unfold rt
    cases h : parM q s
    exacts [⟨le_rfl, Nat.le_succ _⟩, (case_par h).2.2.2]
  have a : ∀ n, Keeps (entries ·.2 ≤ n) (entries ·.2 ≤ n) (ask F ad : Matrix (Regs W R C ℓ × Mem R C ℓ) _ ℂ) := fun n => pm_keeps fun x h => h
  exact ((a _).mul fun v o => (((k.1.mul k.2).mul k.1) v (o.mono fun x h => (r _ _).1.trans h)).mono
    fun x h => (r _ _).2.trans (Nat.succ_le_succ h)).mul (a n)
/-- A primitive query as a general query on the extended registers. -/
def primCall : Call (Ext W R C ℓ) (R × C) := ⟨fun a => ad a.1.1, fun a y => (addZ a.1 y, a.2), fun a a' y _ h => by
  simp only [addZ, Prod.ext_iff, add_left_inj] at h ⊢; exact h, fun _ _ => rfl⟩
def jm (s : Mem R C ℓ) : Ideal R C ℓ := (s.2.1, fun w => some (F w, fun ρ => s.1 (w, ρ)))
def jn (x : Regs W R C ℓ × Mem R C ℓ) : Ext W R C ℓ × Ideal R C ℓ := ((x.1, 0), jm F x.2)
/-- The family φ beside a uniform F, as one vector. -/
def emb (φ : (Str R ℓ → R) → Regs W R C ℓ × Mem R C ℓ → ℂ) : Ext W R C ℓ × Ideal R C ℓ → ℂ :=
  (((√(Fintype.card (Str R ℓ → R)))⁻¹ : ℝ) : ℂ) • ∑ F, pk (fun x => some (jn F x)) *ᵥ φ F
variable {φ : (Str R ℓ → R) → Regs W R C ℓ × Mem R C ℓ → ℂ} (o : ∀ F, On (·.2.2.2 = 0) (φ F))
theorem emb_ap (a : Regs W R C ℓ) (p : (Fin ℓ → R × C) × Ideal R C ℓ) : emb φ ((a, p.1), p.2)
    = (((√(Fintype.card (Str R ℓ → R)))⁻¹ : ℝ) : ℂ) * (pk (fun x => some (0, jm x.1 x.2)) *ᵥ fun x : _ × Mem R C ℓ => φ x.1 (a, x.2)) p := by
  simp only [emb, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, pk_mv, jn]
  rw [Fintype.sum_prod_type (α₂ := Mem R C ℓ)]
  congr 1
  refine sum_congr rfl fun F _ => ?_
  rw [Fintype.sum_prod_type, sum_eq_single a (fun b _ n => sum_eq_zero fun s _ => if_neg (by simp [n])) (by simp)]
  exact sum_congr rfl fun s _ => by simp [Prod.ext_iff (y := p)]
theorem jm_inj {F F' : Str R ℓ → R} {s s' : Mem R C ℓ} (h : jm F s = jm F' s') : F = F' ∧ s.1 = s'.1 ∧ s.2.1 = s'.2.1 := by
  simp only [jm, Prod.mk.injEq, funext_iff, Option.some.injEq] at h
  exact ⟨funext fun w => (h.2 w).1, funext fun e => (h.2 e.1).2 e.2, funext h.1⟩
theorem emb_init (i : Regs W R C ℓ → ℂ) : emb (fun _ x => if x.2 = mem0 then i x.1 else 0)
    = TA *ᵥ fun x : Ext W R C ℓ × Rc (R × C) => if x.2 = ∅ then (if x.1.2 = 0 then i x.1.1 else 0) else 0 := by
  funext ⟨⟨a, z⟩, y⟩
  rw [emb_ap a (z, y), TA, bk_mv, pk_mv]
  simp only [mulVec, dotProduct, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, T_empty]
  rw [Fintype.sum_prod_type, sum_congr rfl fun F _ => sum_eq_single mem0 (fun s _ n => by simp [n]) (by simp)]
  by_cases c : z = 0 ∧ y.1 = (fun _ => none) ∧ ∀ w, ∃ ρ, y.2 w = some (ρ, fun _ => none)
  · obtain ⟨rfl, c, d⟩ := c
    rw [if_pos rfl, if_pos ⟨c, d⟩]
    choose G d using d
    have e : jm G mem0 = y := Prod.ext c.symm (funext fun w => (d w).symm)
    rw [sum_eq_single G (fun F _ n => if_neg fun k => n (jm_inj ((congrArg Prod.snd (Option.some.inj k)).trans e.symm)).1) (by simp)]
    simp [e]
  · rw [sum_eq_zero fun F _ => if_neg fun k => c (by cases k; exact ⟨rfl, rfl, fun w => ⟨_, rfl⟩⟩)]
    by_cases d : z = 0
    exacts [by rw [if_pos d, if_neg fun k => c ⟨d, k⟩]; simp, by simp [d]]
theorem emb_unit (v : Matrix (Regs W R C ℓ) (Regs W R C ℓ) ℂ) : lft (lft v) *ᵥ emb φ = emb fun F => lft v *ᵥ φ F := by
  funext ⟨⟨a, z⟩, y⟩
  rw [emb_ap a (z, y), lft_mv, Fintype.sum_prod_type]
  simp only [lft.eq_def v, of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, fun a => emb_ap (φ := φ) a (z, y), pk_mv]
  simp only [← lft.eq_def v, lft_mv, mul_sum, ite_sum_zero, mul_ite, mul_zero, mul_left_comm (v _ _)]
  exact sum_comm
theorem emb_cons (str : W → Str R ℓ) (sel : W → Fin ℓ → Bool) :
    XF str sel *ᵥ emb φ = emb fun F => pm (fun x => (addF F str sel x.1, x.2)) *ᵥ φ F := by
  simp only [emb, mulVec_smul, mulVec_sum, mulVec_mulVec, pm_pk, XF, look, pk_mul]
  simp [jn, jm]
theorem par_jm {q : Addr R C} {s : Mem R C ℓ} (h : Held F q s) : parS q (jm F s) = (parM q s).map (jm F) := by
  unfold parS parM
  rw [Held] at h
  rw [show case (Kof (jm F s).2) (jm F s).1 q = case s.1 s.2.1 q from rfl]
  cases c : case s.1 s.2.1 q with
  | node w κ m =>
    rw [c] at h
    simp only [parK, parC, jm, Case.par, show s.2.2 = F w from h, Option.bind_some, Option.map_map, Option.map_bind, Option.some.injEq]
    congr 1; funext κ'
    simp only [Function.comp]; split_ifs; · rfl
    simp only [Option.map_some, Option.some.injEq, jm, Prod.mk.injEq, true_and]
    funext u
    by_cases d : u = w
    · subst d; simp [funext_iff, Function.update_apply]
    · simp [d]
  | const y => rfl
  | fwd x => simp only [parF, Case.par, Option.map_map]; rfl
  | bwd y => 
    rw [Case.par, Option.map_map]
    exact (congrArg _ (if_neg (case_bwd (O' := s.2.1) c).1)).trans (Option.map_map _ _ _)
theorem val_jm {q : Addr R C} {s : Mem R C ℓ} (h : Held F q s) : valS q (jm F s) = some ((case s.1 s.2.1 q).val s) := by
  unfold valS
  rw [Held] at h
  rw [show case (Kof (jm F s).2) (jm F s).1 q = case s.1 s.2.1 q from rfl]
  cases c : case s.1 s.2.1 q with
  | node w κ m => rw [c] at h; simp only [jm, Case.val, show s.2.2 = F w from h, Option.map_some]
  | _ => rfl
theorem par_onto {q : Addr R C} {e : Mem R C ℓ} {i : Ideal R C ℓ} (h : parS q i = some (jm F e)) : ∃ s, Held F q s ∧ jm F s = i := by
  have : ∀ w, ∃ k, i.2 w = some (F w, k) := fun u => by
    unfold parS at h
    split at h
    · rename_i w _ _ _
      simp only [parK, parC, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
      obtain ⟨_, ⟨_, ⟨c, a, κ, -, b⟩, rfl⟩, d⟩ := h
      split_ifs at b; cases b
      have := congrFun (congrArg Prod.snd d) u
      by_cases n : u = w
      · subst n
        simp only [Function.update_self, jm, Option.some.injEq, Prod.mk.injEq] at this
        exact ⟨c.2, by rw [a, ← this.1]⟩
      · exact ⟨_, (Function.update_of_ne n _ _).symm.trans this⟩
    · cases h
    all_goals
      obtain ⟨_, -, d⟩ := Option.map_eq_some_iff.1 h
      exact ⟨_, congrFun (congrArg Prod.snd d) u⟩
  choose k d using this
  exact ⟨(Kof i.2, i.1, ((case (Kof i.2) i.1 q).name.map F).getD 0), rfl, Prod.ext rfl (funext fun w => by simp [jm, Kof, d])⟩
include o
theorem emb_prim : SX (primCall ad) *ᵥ emb φ = emb fun F => sim F ad *ᵥ φ F := by
  simp only [emb, mulVec_smul, mulVec_sum]
  refine congrArg _ (sum_congr rfl fun F _ => ?_)
  have k := mid_keeps (W := W) ad (held_cl (C := C) F)
  have a : ∀ v : Regs W R C ℓ × Mem R C ℓ → ℂ, pk (fun x => some (jn F x)) *ᵥ (ask F ad *ᵥ v) = pk (fun x => some (jn F x)) *ᵥ v := fun v => by
    rw [mulVec_mulVec, ask, pm_pk, pk_mul]; rfl
  have c : ∀ v : Regs W R C ℓ × Mem R C ℓ → ℂ, On (fun x => Held F (ad x.1.1) x.2) v →
      bk (fun a => swp (parS ((primCall ad).ad a))) *ᵥ (pk (fun x => some (jn F x)) *ᵥ v) = pk (fun x => some (jn F x)) *ᵥ (cmp ad *ᵥ v) := fun v h => by
    rw [← swp_bk, show cmp ad = _ from (swp_bk fun a : Regs W R C ℓ => parM (ad a.1)).symm]
    refine swp_exact (jn F) (WF.ctl fun a : Regs W R C ℓ => parM_wf (ad a.1)) (WF.ctl fun a : Ext W R C ℓ => parS_wf (ad a.1.1)) (fun x e p => ?_) (fun x y p q e => ?_)
      (fun x p => ?_) (fun y e p q => ?_) h
    · obtain ⟨s, p', rfl⟩ := Option.map_eq_some_iff.1 p
      exact held_cl F _ _ _ p'
    · have e1 : x.1 = y.1 := congrArg (·.1.1) e
      have e2 := jm_inj (congrArg Prod.snd e)
      rw [Held, e1, e2.2.1, e2.2.2, ← q] at p
      exact Prod.ext e1 (Prod.ext e2.2.1 (Prod.ext e2.2.2 p))
    · simp only [jn, primCall, par_jm F p, Option.map_map]; rfl
    · obtain ⟨i, q, e⟩ := Option.map_eq_some_iff.1 q
      obtain ⟨s, p, d⟩ := par_onto F (q.trans (congrArg some (congrArg Prod.snd e)))
      exact ⟨(y.1.1, s), p, Prod.ext (Prod.ext rfl (congrArg (·.1.2) e).symm) d⟩
  have r : ∀ v : Regs W R C ℓ × Mem R C ℓ → ℂ, On (fun x => Held F (ad x.1.1) x.2) v →
      look (fun a i => (valS ((primCall ad).ad a) i).map ((primCall ad).act a)) *ᵥ (pk (fun x => some (jn F x)) *ᵥ v)
        = pk (fun x => some (jn F x)) *ᵥ (read ad *ᵥ v) := fun v h => by
    rw [mulVec_mulVec, mulVec_mulVec, read, pm_pk, look, pk_mul, pk_mul]
    exact mv_congr h fun x y p => by simp only [pk, of_apply, Option.bind_some, jn, primCall, val_jm F p, Option.map_some]; congr
  have h := ask_held F ad _ (o F)
  simp only [SX, sim, ← mulVec_mulVec]
  rw [a, ← a (φ F), c _ h, r _ (k.1 _ h), c _ (k.2 _ (k.1 _ h))]
theorem emb_dens (a a' : Regs W R C ℓ) :
    ∑ p : (Fin ℓ → R × C) × Ideal R C ℓ, emb φ ((a, p.1), p.2) * star (emb φ ((a', p.1), p.2)) = dens φ a a' := by
  simp only [emb_ap, star_mul', mul_mul_mul_comm, ← mul_sum]
  rw [(pk_gram (S := fun x : _ × Mem R C ℓ => x.2.2.2 = 0) (f := fun x => ((0 : Fin ℓ → R × C), jm x.1 x.2)) fun x y a b h => by
    have := jm_inj (congrArg Prod.snd h)
    exact Prod.ext this.1 (Prod.ext this.2.1 (Prod.ext this.2.2 (a.trans b.symm)))).inner (v := fun x => φ x.1 (a, x.2))
      (u := fun x => φ x.1 (a', x.2)) (fun x z => o _ _ z) fun x z => o _ _ z,
    dens, of_apply, Fintype.sum_prod_type, div_eq_inv_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  simp
end SpongeIndiff
