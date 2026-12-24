import Chains.Construction
import Indifferentiability.IdealWorld
/-! The simulator is unitary; the ideal world with F purified. -/
open Finset Matrix Classical SpongeIndiff
open QueryEngine (pm UniM)
noncomputable section
namespace ChainIndiff

variable {M X R C : Type} [Fintype X] [DecidableEq X] [AddCommGroup R] [Module (ZMod 2) R] [Fintype R] [DecidableEq R]
  [AddCommGroup C] [Module (ZMod 2) C] [Fintype C] [DecidableEq C] {c : Chain M X C}
variable {W : Type} [Fintype W] {J : ℕ} (F : c.Inp → R × C) (ad : W → Option X)
section case
variable {K : c.Inn → Option (R × C)} {q : Option X} {x : X} {s e : Mem c R}
theorem fits_same {v v' : c.Inn} {w w' : c.Str} {κ κ' : C} (h : Fits x v w κ) (k : Fits x v' w' κ') : κ = κ' := by
  obtain ⟨_ | ⟨m, u⟩, a⟩ := w
  · exact absurd a c.ne
  obtain ⟨_ | ⟨m', u'⟩, a'⟩ := w'
  · exact absurd a' c.ne
  exact c.slot m u κ m' u' κ' a (fun e => c.ne (by have := v.1.2; rwa [← h.1, List.tail_cons, e] at this)) h.2.1 a'
    (fun e => c.ne (by have := v'.1.2; rwa [← k.1, List.tail_cons, e] at this)) k.2.1 (h.2.2.trans k.2.2.symm)
theorem case_erase {w : c.Inn} {κ : Option C} {y : R × C} (h : case K q = .node w κ) (a : K w = some y) (n : some y.2 ≠ κ) :
    case (Function.update K w none) q = case K q := by
  obtain _ | x := q
  · rfl
  simp only [case] at h ⊢
  rcases d : least (Starts (c := c) x) with _ | u
  swap; · rfl
  rw [d] at h
  rcases g : hit K x with _ | v <;> rw [g] at h
  · cases h
  have : hit (Function.update K w none) x = hit K x := least_congr fun v' => by
    by_cases b : v' = w
    swap; · rw [Function.update_of_ne b]
    subst b
    refine iff_of_false (by simp) fun ⟨u, y', k, f⟩ => n ?_
    rcases l : least fun e : c.Str × C => Fits x v e.1 e.2 with _ | e <;> simp only [l, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, reduceCtorEq] at h
    rw [reading] at h
    split_ifs at h
    cases h
    rw [Option.some.inj (a.symm.trans k), fits_same f (least_some (p := fun e : c.Str × C => Fits x v e.1 e.2) l)]
  rw [this, g]
def parM (q : Option X) (s : Mem c R) : Option (Mem c R) := (case s.1 q).par s
/-- The entries of the two tables. -/
def entries (s : Mem c R) : ℕ := (univ.filter fun e => s.1 e ≠ none).card + (univ.filter fun x => s.2 x ≠ none).card
theorem case_par (h : parM q s = some e) : case e.1 q = case s.1 q ∧ parM q e = none ∧ entries e ≤ entries s ∧ entries s ≤ entries e + 1 := by
  unfold parM at h ⊢
  cases d : case s.1 q with
  | node w κ =>
    rw [d] at h
    obtain ⟨y, a, b⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at b with n
    cases b
    have := (case_erase d a n).trans d
    have k := erase_card s.1 w
    exact ⟨this, by rw [this]; simp [Case.par], by unfold entries; constructor <;> dsimp only <;> omega⟩
  | free x =>
    rw [d] at h
    obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 h
    have k := erase_card s.2 x
    exact ⟨d, by rw [show case _ q = _ from d]; simp [Case.par], by unfold entries; constructor <;> dsimp only <;> omega⟩
  | off => rw [d] at h; cases h
  | ask w => rw [d] at h; cases h
theorem parM_wf (q : Option X) : WF (parM q : Mem c R → _) := fun _ _ h => (case_par h).2.1
end case
theorem addZ_inj {N : Type} (g : W × N → R × C) : Function.Injective fun x : Regs W R C J × N => (addZ x.1 (g (x.1.1, x.2)), x.2) :=
  fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h => by
    simp only [addZ, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨rfl, h, k⟩, rfl⟩ := h; exact ⟨⟨rfl, add_right_cancel h, k⟩, rfl⟩
theorem cmp_uni : UniM (cmp ad : Matrix (Regs W R C J × Mem c R) _ ℂ) := gram_uni (bk_gram fun a => swp_gram (parM_wf (ad a.1)))
theorem read_uni : UniM (read ad : Matrix (Regs W R C J × Mem c R) _ ℂ) :=
  QueryEngine.pm_uni (addZ_inj fun x : W × Mem c R => (case x.2.1 (ad x.1)).val x.2)
theorem ask_inj : Function.Injective fun x : Regs W R C J × Mem c R => (addZ x.1 (((case x.2.1 (ad x.1.1)).name.map F).getD 0), x.2) :=
  addZ_inj fun x : W × Mem c R => ((case x.2.1 (ad x.1)).name.map F).getD 0
theorem sim_uni : UniM (sim F ad : Matrix (Regs W R C J × Mem c R) _ ℂ) :=
  have m := @QueryEngine.IdealPermModel.RegisterAdd.mul (Regs W R C J × Mem c R) _
  m (QueryEngine.pm_uni (ask_inj F ad)) (m (m (cmp_uni ad) (read_uni ad)) (cmp_uni ad))
theorem sim_entries (n : ℕ) : Keeps (entries ·.2 ≤ n) (entries ·.2 ≤ n + 1) (sim F ad : Matrix (Regs W R C J × Mem c R) _ ℂ) := by
  have k : Keeps (fun x => entries (rt (parM (ad x.1.1)) x.2) ≤ n) (fun x => entries (rt (parM (ad x.1.1)) x.2) ≤ n)
      (cmp ad : Matrix (Regs W R C J × Mem c R) _ ℂ) := bk_keeps fun a => swp_keeps (par := parM (ad a.1)) (parM_wf (ad a.1)) fun b e h => by
    simp only [rt, h, parM_wf _ _ _ h, Option.getD_some, Option.getD_none]
  have k' : Keeps (fun x => entries (rt (parM (ad x.1.1)) x.2) ≤ n) (fun x => entries (rt (parM (ad x.1.1)) x.2) ≤ n)
      (read ad : Matrix (Regs W R C J × Mem c R) _ ℂ) := pm_keeps fun _ h => h
  have r : ∀ q (s : Mem c R), entries (rt (parM q) s) ≤ entries s ∧ entries s ≤ entries (rt (parM q) s) + 1 := fun q s => by
    unfold rt
    cases h : parM q s
    exacts [⟨le_rfl, Nat.le_succ _⟩, (case_par h).2.2]
  have a : Keeps (entries ·.2 ≤ n + 1) (entries ·.2 ≤ n + 1) (ask F ad : Matrix (Regs W R C J × Mem c R) _ ℂ) := pm_keeps fun x h => h
  exact a.mul fun v o => (((k.mul k').mul k) v (o.mono fun x h => (r _ _).1.trans h)).mono fun x h => (r _ _).2.trans (Nat.succ_le_succ h)
def primCall : Call (Ext c W R J) X (R × C) := ⟨fun a => ad a.1.1, fun a y => (addZ a.1 y, a.2), fun a a' y _ h => by
  simp only [addZ, Prod.ext_iff, add_left_inj] at h ⊢; exact h, fun _ _ => rfl⟩
def jm (s : Mem c R) : Ideal c R := (s.2, fun w => if h : c.input w.1 then some (some (F ⟨w, h⟩)) else some (s.1 ⟨w, h⟩))
def jn (x : Regs W R C J × Mem c R) : Ext c W R J × Ideal c R := ((x.1, 0), jm F x.2)
theorem jm_inp (s : Mem c R) (w : c.Inp) : (jm F s).2 w.1 = some (some (F w)) := dif_pos w.2
theorem jm_inn (s : Mem c R) (w : c.Inn) : (jm F s).2 w.1 = some (s.1 w) := dif_neg w.2
theorem jm_K (s : Mem c R) : Kof (jm F s).2 = s.1 := funext fun w => by rw [Kof, jm_inn]; rfl
/-- The family φ beside a uniform F, as one vector. -/
def emb (φ : (c.Inp → R × C) → Regs W R C J × Mem c R → ℂ) : Ext c W R J × Ideal c R → ℂ :=
  (((√(Fintype.card (c.Inp → R × C)))⁻¹ : ℝ) : ℂ) • ∑ F, pk (fun x => some (jn F x)) *ᵥ φ F
variable {φ : (c.Inp → R × C) → Regs W R C J × Mem c R → ℂ}
theorem emb_ap (a : Regs W R C J) (p : (Fin c.cap → R × C) × Ideal c R) : emb φ ((a, p.1), p.2)
    = (((√(Fintype.card (c.Inp → R × C)))⁻¹ : ℝ) : ℂ) * (pk (fun x => some (0, jm x.1 x.2)) *ᵥ fun x : _ × Mem c R => φ x.1 (a, x.2)) p := by
  simp only [emb, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, pk_mv, jn]
  rw [Fintype.sum_prod_type (α₂ := Mem c R)]
  congr 1
  refine sum_congr rfl fun F _ => ?_
  rw [Fintype.sum_prod_type, sum_eq_single a (fun b _ n => sum_eq_zero fun s _ => if_neg (by simp [n])) (by simp)]
  exact sum_congr rfl fun s _ => by simp [Prod.ext_iff (y := p)]
theorem jm_inj {F F' : c.Inp → R × C} {s s' : Mem c R} (h : jm F s = jm F' s') : F = F' ∧ s = s' :=
  ⟨funext fun w => by have := jm_inp F s w; rw [h, jm_inp] at this; exact (Option.some.inj (Option.some.inj this)).symm,
    Prod.ext (by rw [← jm_K F s, h, jm_K]) (congrArg Prod.fst h)⟩
theorem emb_init (i : Regs W R C J → ℂ) : emb (fun _ x => if x.2 = (fun _ => none, fun _ => none) then i x.1 else 0)
    = TA *ᵥ fun x : Ext c W R J × DB X R C => if x.2 = (fun _ => none) then (if x.1.2 = 0 then i x.1.1 else 0) else 0 := by
  funext ⟨⟨a, z⟩, y⟩
  rw [emb_ap a (z, y), TA, bk_mv, pk_mv]
  simp only [mulVec, dotProduct, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, T_empty]
  rw [Fintype.sum_prod_type, sum_congr rfl fun F _ => sum_eq_single (fun _ => none, fun _ => none) (fun s _ n => by simp [n]) (by simp)]
  by_cases b : z = 0 ∧ y.1 = (fun _ => none) ∧ ∀ w, if c.input w.1 then ∃ v, y.2 w = some (some v) else y.2 w = some none
  · obtain ⟨rfl, b, d⟩ := b
    rw [if_pos rfl, if_pos ⟨b, d⟩]
    have d' : ∀ w : c.Inp, ∃ v, y.2 w.1 = some (some v) := fun w => by have := d w.1; rwa [if_pos w.2] at this
    choose G g using d'
    have e : jm G (fun _ => none, fun _ => none) = y := Prod.ext b.symm (funext fun w => by
      by_cases h : c.input w.1
      · exact (jm_inp G _ ⟨w, h⟩).trans (g ⟨w, h⟩).symm
      · have := d w; rw [if_neg h] at this; exact (jm_inn G _ ⟨w, h⟩).trans this.symm)
    rw [sum_eq_single G (fun F _ n => if_neg fun k => n (jm_inj ((congrArg Prod.snd (Option.some.inj k)).trans e.symm)).1) (by simp)]
    simp [e]
  · rw [sum_eq_zero fun F _ => if_neg fun k => b (by
      cases k
      refine ⟨rfl, rfl, fun w => ?_⟩
      split_ifs with h
      exacts [⟨_, jm_inp F _ ⟨w, h⟩⟩, jm_inn F _ ⟨w, h⟩])]
    by_cases d : z = 0
    exacts [by rw [if_pos d, if_neg fun k => b ⟨d, k⟩]; simp, by simp [d]]
theorem emb_unit (v : Matrix (Regs W R C J) (Regs W R C J) ℂ) : lft (lft v) *ᵥ emb φ = emb fun F => lft v *ᵥ φ F := by
  funext ⟨⟨a, z⟩, y⟩
  rw [emb_ap a (z, y), lft_mv, Fintype.sum_prod_type]
  simp only [lft.eq_def v, of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, fun a => emb_ap (φ := φ) a (z, y), pk_mv]
  simp only [← lft.eq_def v, lft_mv, mul_sum, ite_sum_zero, mul_ite, mul_zero, mul_left_comm (v _ _)]
  exact sum_comm
theorem jm_ne (s : Mem c R) (w : c.Str) : (jm F s).2 w ≠ none := by simp only [jm]; split_ifs <;> simp
theorem emb_cons {j : ℕ} (on : W → Bool) (str : W → Fin (j + 1) → c.Inp) :
    XF on str *ᵥ emb φ = emb fun F => pm (fun x => (addF F on str x.1, x.2)) *ᵥ φ F := by
  simp only [emb, mulVec_smul, mulVec_sum, mulVec_mulVec, pm_pk, XF, XP, look, pk_mul]
  congr 2; funext F; congr 2; funext x
  simp only [Option.bind_some, jn]
  rw [if_pos fun _ => ⟨fun _ _ => jm_ne F _ _, fun _ _ => jm_ne F _ _⟩]
  simp only [jm_inp, Option.map_some, ← addM_top]; rfl
theorem par_jm (q : Option X) (s : Mem c R) : parS q (jm F s) = (parM q s).map (jm F) := by
  unfold parS parM
  rw [jm_K]
  cases d : case s.1 q with
  | node w κ =>
    simp only [parK, parC, jm_inn, Case.par, Option.bind_some, Option.map_map, Option.map_bind]
    congr 1; funext y
    simp only [Function.comp]; split_ifs; · rfl
    simp only [Option.map_some, Option.some.injEq]
    refine Prod.ext rfl (funext fun u => ?_)
    by_cases b : u = w.1
    · subst b; rw [jm_inn]; simp
    · simp only [Function.update_of_ne b, jm]
      split_ifs with h
      exacts [rfl, congrArg some (Function.update_of_ne (α := c.Inn) (fun e => b (congrArg Subtype.val e)) _ _).symm]
  | free x => simp only [parF, Case.par, Option.map_map]; rfl
  | off => rfl
  | ask w => rfl
theorem val_jm (q : Option X) (s : Mem c R) : valS q (jm F s) = some ((case s.1 q).val s + ((case s.1 q).name.map F).getD 0) := by
  unfold valS
  rw [jm_K]
  cases d : case s.1 q <;> simp [jm_inp, jm_inn, Case.val, Case.name]
  rfl
theorem par_onto {q : Option X} {e : Mem c R} {i : Ideal c R} (h : parS q i = some (jm F e)) : ∃ s, jm F s = i := by
  have : ∀ u : c.Str, (∀ b : c.input u.1, i.2 u = some (some (F ⟨u, b⟩))) ∧ i.2 u ≠ none := fun u => by
    have k : i.2 u = (jm F e).2 u → (∀ b : c.input u.1, i.2 u = some (some (F ⟨u, b⟩))) ∧ i.2 u ≠ none := fun k =>
      ⟨fun b => k.trans (jm_inp F e ⟨u, b⟩), k ▸ jm_ne F e u⟩
    unfold parS at h
    split at h
    · rename_i w _ _
      simp only [parK, parC, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
      obtain ⟨_, ⟨_, ⟨g, a, -⟩, rfl⟩, d⟩ := h
      by_cases n : u = w.1
      · subst n; exact ⟨fun b => absurd b w.2, by rw [a]; simp⟩
      · exact k ((Function.update_of_ne n _ _).symm.trans (congrFun (congrArg Prod.snd d) u))
    · obtain ⟨_, -, d⟩ := Option.map_eq_some_iff.1 h
      exact k (congrFun (congrArg Prod.snd d) u)
    · cases h
  refine ⟨(Kof i.2, i.1), Prod.ext rfl (funext fun w => ?_)⟩
  by_cases b : c.input w.1
  · exact (jm_inp F _ ⟨w, b⟩).trans ((this w).1 b).symm
  · refine (jm_inn F _ ⟨w, b⟩).trans ?_
    obtain ⟨g, e⟩ := Option.ne_none_iff_exists'.1 (this w).2
    simp [Kof, e]
theorem emb_prim : SX (primCall ad) *ᵥ emb φ = emb fun F => sim F ad *ᵥ φ F := by
  simp only [emb, mulVec_smul, mulVec_sum]
  refine congrArg _ (sum_congr rfl fun F _ => ?_)
  have w := WF.ctl fun a : Regs W R C J => parM_wf (c := c) (R := R) (ad a.1)
  have e : (cmp ad : Matrix (Regs W R C J × Mem c R) _ ℂ) = _ := (swp_bk fun a : Regs W R C J => parM (ad a.1)).symm
  have b : ∀ v : Regs W R C J × Mem c R → ℂ,
      bk (fun a => swp (parS ((primCall ad).ad a))) *ᵥ (pk (fun x => some (jn F x)) *ᵥ v) = pk (fun x => some (jn F x)) *ᵥ (cmp ad *ᵥ v) := fun v => by
    rw [← swp_bk, e]
    refine swp_exact (S := fun _ => True) (jn F) w (WF.ctl fun a : Ext c W R J => parS_wf (ad a.1.1)) (fun _ _ _ => Iff.rfl) (fun x y _ _ e =>
      Prod.ext (congrArg (·.1.1) e) (jm_inj (congrArg Prod.snd e)).2) (fun x _ => ?_) (fun y e _ q => ?_) fun _ _ => trivial
    · simp only [jn, primCall, par_jm, Option.map_map]; rfl
    · obtain ⟨i, q, e⟩ := Option.map_eq_some_iff.1 q
      obtain ⟨s, d⟩ := par_onto F (q.trans (congrArg some (congrArg Prod.snd e)))
      exact ⟨(y.1.1, s), trivial, Prod.ext (Prod.ext rfl (congrArg (·.1.2) e).symm) d⟩
  have a : ∀ v : Regs W R C J × Mem c R → ℂ, cmp ad *ᵥ (ask F ad *ᵥ v) = ask F ad *ᵥ (cmp ad *ᵥ v) := fun v => by
    rw [e, ask, pm_pk]
    refine swp_exact (S := fun _ => True) _ w w (fun _ _ _ => Iff.rfl) (fun _ _ _ _ e => ask_inj F ad e) (fun x _ => ?_)
      (fun y _ _ _ => (Finite.surjective_of_injective (ask_inj F ad) y).imp fun _ h => ⟨trivial, h⟩) fun _ _ => trivial
    show (parM (ad x.1.1) x.2).map _ = _
    rcases h : parM (ad x.1.1) x.2 with _ | s
    · rfl
    · simp only [Option.map_some, (case_par h).1]
  have r : ∀ v : Regs W R C J × Mem c R → ℂ,
      look (fun a i => (valS ((primCall ad).ad a) i).map ((primCall ad).act a)) *ᵥ (pk (fun x => some (jn F x)) *ᵥ v)
        = pk (fun x => some (jn F x)) *ᵥ (ask F ad *ᵥ (read ad *ᵥ v)) := fun v => by
    simp only [mulVec_mulVec, read, ask, pm_pk, look, pk_mul, Option.bind_some, jn, primCall, val_jm, Option.map_some, addZ, add_assoc]
  simp only [SX, sim, ← mulVec_mulVec]
  rw [b, r, b, a]
theorem emb_dens (a a' : Regs W R C J) :
    ∑ p : (Fin c.cap → R × C) × Ideal c R, emb φ ((a, p.1), p.2) * star (emb φ ((a', p.1), p.2)) = dens φ a a' := by
  simp only [emb_ap, star_mul', mul_mul_mul_comm, ← mul_sum]
  rw [(pk_gram (S := fun _ : _ × Mem c R => True) (f := fun x => ((0 : Fin c.cap → R × C), jm x.1 x.2)) fun x y _ _ h =>
    Prod.ext (jm_inj (congrArg Prod.snd h)).1 (jm_inj (congrArg Prod.snd h)).2).inner (v := fun x => φ x.1 (a, x.2))
      (u := fun x => φ x.1 (a', x.2)) (fun _ _ => trivial) fun _ _ => trivial,
    SpongeIndiff.dens, of_apply, Fintype.sum_prod_type, div_eq_inv_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

end ChainIndiff
