import LatticeFold.EarlySteps
import LatticeFold.ViewerValue
/-! Step (v): the value of the view game for the extractor's adversary. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ}
namespace Run.Late
open LatticeFold.Late
variable {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)

/-- What the extractor measures before the forks. -/
def lead (a : 𝕊.Prf) : 𝕊.St × 𝕊.Dg × 𝕊.Msg := (a.1.1, a.1.2 0, a.2.1 0)
theorem diag_congr {p q : 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop} (h : ∀ s b, p s b ↔ q s b) : 𝔯.diag p = 𝔯.diag q := by
  rw [show p = q from funext₂ fun s b => propext (h s b)]
theorem seen_same {L L' : Type} [Fintype L] [Fintype L'] (f : 𝔯.Bs → L) (f' : 𝔯.Bs → L') (T : 𝔯.X →ₗ[ℂ] 𝔯.X)
    (h : ∀ b b', f b = f b' ↔ f' b = f' b') : (𝔯.seen f fun _ => T) = 𝔯.seen f' fun _ => T :=
  𝔯.seen_congr (fun b b' _ _ => h b b') fun _ => rfl
theorem fork_eq (j y) {p q : 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop} (h : ∀ s b, p s b ↔ q s b) : 𝔯.fork j y p = 𝔯.fork j y q := by
  rw [show p = q from funext₂ fun s b => propext (h s b)]
theorem diag_comm (p q) : 𝔯.diag p * 𝔯.diag q = 𝔯.diag q * 𝔯.diag p := by
  rw [diag_mul, diag_mul]; exact diag_congr 𝔯 fun _ _ => and_comm
theorem diag_orth {ι : Type} {p : ι → 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop} (h : ∀ i j s b, p i s b → p j s b → i = j) :
    Orth fun i => 𝔯.diag (p i) := ⟨fun _ => 𝔯.diag_proj _, fun i j ne => by
  rw [diag_mul, ← diag_false]; exact diag_congr 𝔯 fun s b => ⟨fun k => ne (h i j s b k.1 k.2), False.elim⟩⟩
theorem fork_false (j y) : 𝔯.fork j y (fun _ _ => False) = 0 := by rw [fork, diag_false, mul_zero, mul_zero, zero_mul]
theorem fork_orth (j y) {ι : Type} {p : ι → 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop} (h : ∀ i j s b, p i s b → p j s b → i = j) :
    Orth fun i => 𝔯.fork j y (p i) := ⟨fun _ => 𝔯.fork_proj _ _ _, fun i i' ne => by
  rw [fork_mul, ← fork_false 𝔯 j y]; exact fork_eq 𝔯 _ _ fun s b => ⟨fun k => ne (h i i' s b k.1 k.2), False.elim⟩⟩
theorem holds_orth : Orth 𝔯.holds := diag_orth 𝔯 fun _ _ _ _ a b => a.2.symm.trans b.2
theorem conj_fork (j y p q) : (𝔯.Amp j y)† * 𝔯.diag p * 𝔯.Amp j y * 𝔯.fork j y q = 𝔯.fork j y fun s b => q s b ∧ p s b := by
  have u := (𝔯.Amp_uni j y).right
  rw [fork, fork, ← diag_mul, diag_comm 𝔯 q p, ← mul_assoc (𝔯.second j y), 𝔯.second_diag j y p]
  simp only [mul_assoc]
  rw [← mul_assoc (𝔯.Amp j y), u, one_mul]
/-- On accepted outputs, a predicate of the outputs and the table is one of the table. -/
theorem holds_tab (a : 𝕊.Prf) (p : 𝕊.Prf → (𝕊.Pt → 𝕊.Val) → Prop) :
    (𝔯.diag fun _ b => p (𝔯.out b.1) b.2) * 𝔯.holds a = (𝔯.diag fun _ b => p a b.2) * 𝔯.holds a := by
  rw [holds, diag_mul, diag_mul]
  exact diag_congr 𝔯 fun s b => and_congr_left fun k => by rw [k.2]

theorem pt_ne (i : Fin 𝕊.r) (y y' : 𝕊.Head) : pt i.castSucc y ≠ pt (Fin.last _) y' := fun e =>
  (Fin.castSucc_lt_last i).ne (congrArg Prod.fst e)
/-- Two accepted responses give an opening, whose view meets both equations. -/
theorem pair_opens {a : 𝕊.Prf} {j s} {b : 𝔯.Bs} (f : 𝔯.Forked j a.1 s b) (h : 𝔯.P.Acc a (chal a.1 b.2)) (e : 𝔯.Same a b) :
    𝔯.P.opens (𝔯.P.U (a.2.1 0) j) (𝔯.pair a j s b) ∧ 𝔯.P.Com (viewOf (𝔯.pair a j s b)) = 𝔯.P.U (a.2.1 0) j ∧
      𝔯.P.Ev a.1.1 (a.2.1 0) (Fin.init (chal a.1 b.2)) (viewOf (𝔯.pair a j s b)) = 𝔯.P.Y (a.2.1 (Fin.last _)) j := by
  obtain ⟨cl, hy, g, -⟩ := f
  obtain ⟨-, -, ok, -, vl, com, ev⟩ := h
  obtain ⟨-, -, ok', -, vl', com', ev'⟩ := g
  have e0 : (𝔯.out b.1).2.1 0 = a.2.1 0 := congrArg Prod.fst e
  have e1 : (𝔯.out b.1).2.1 (Fin.last _) = a.2.1 (Fin.last _) := congrArg Prod.snd e
  set v := b.2 (pt (Fin.last _) a.1) with hv
  have l : chal a.1 (Function.update b.2 (pt (Fin.last _) a.1) (put j v s)) (Fin.last _) = put j v s :=
    Function.update_self ..
  have i : Fin.init (chal a.1 (Function.update b.2 (pt (Fin.last _) a.1) (put j v s))) = Fin.init (chal a.1 b.2) :=
    funext fun i => Function.update_of_ne (pt_ne i _ _) ..
  simp only [hy, l, i, Proto.star, e0, e1] at ok' vl' com' ev'
  replace ok : 𝔯.P.ok (v.2.2 j) := ok j
  replace ok' : 𝔯.P.ok s.2 := by simpa [put] using ok' j
  have op : 𝔯.P.Op (𝔯.pair a j s b) := 𝔯.P.forks _ _ v.2.2 j s.2 ok ok' cl vl vl'
  have d : ∀ {M : Type} [AddCommGroup M] [Module 𝕊.Rg M] (u : Fin 𝕊.k → M),
      ∑ i, 𝔯.P.c v i • u i - ∑ i, 𝔯.P.c (put j v s) i • u i = (𝔯.pair a j s b).2 • u j := fun u => by
    rw [← sum_sub_distrib, sum_eq_single j (fun i _ ne => by simp [Proto.c, put, ne]) (by simp), ← sub_smul]
    simp [Proto.c, put, pair, hv]
  have c1 : 𝔯.P.Com (𝔯.pair a j s b).1 = (𝔯.pair a j s b).2 • 𝔯.P.U (a.2.1 0) j := by
    rw [← d, pair, map_sub, com, com', Proto.star]; exact add_sub_add_left_eq_sub _ _ _
  have c2 : 𝔯.P.Ev a.1.1 (a.2.1 0) (Fin.init (chal a.1 b.2)) (𝔯.pair a j s b).1
      = (𝔯.pair a j s b).2 • 𝔯.P.Y (a.2.1 (Fin.last _)) j := by
    rw [← d, pair, map_sub, ev, ev']; exact add_sub_add_left_eq_sub _ _ _
  have u := Ring.inverse_mul_cancel _ (𝔯.P.unit _ op)
  exact ⟨⟨op, c1⟩, by rw [viewOf, map_smul, c1, smul_smul, u, one_smul], by rw [viewOf, map_smul, c2, smul_smul, u, one_smul]⟩

variable {V : Type} [Fintype V] (g : 𝕊.Zm × 𝕊.Rg → V)
/-- Fork column j and see the value o of g. -/
def forkAt (a : 𝕊.Prf) (j : Fin 𝕊.k) (o : V) : 𝔯.X →ₗ[ℂ] 𝔯.X := 𝔯.fork j a.1 fun s b => 𝔯.Same a b ∧ g (𝔯.pair a j s b) = o
/-- The extractor when g is measured. -/
def ext (a : 𝕊.Prf) (W : Fin 𝕊.k → V) : 𝔯.X →ₗ[ℂ] 𝔯.X :=
  𝔯.holds a * (seq (𝔯.forkEq a))† * (seq fun j => forkAt 𝔯 g a j (W j)) * 𝔯.holds a
theorem forkAt_orth (a j) : Orth (forkAt 𝔯 g a j) := fork_orth 𝔯 _ _ fun _ _ _ _ a b => a.2.symm.trans b.2
theorem forkAt_sum (a j) : ∑ o, forkAt 𝔯 g a j o = 𝔯.forkEq a j :=
  (𝔯.fork_sum _ _ _ fun _ _ _ _ _ _ a b => a.2.symm.trans b.2).trans (fork_eq 𝔯 _ _ fun _ _ => by simp)

theorem view_val {T₀ T₁ : Reg 𝕊.Prf 𝔯.X →ₗ[ℂ] Reg 𝕊.Prf 𝔯.X} {t : ℝ} (hT : ∀ x, ev T₀ x = t * ‖x‖ ^ 2) :
    𝔯.viewGame T₀ T₁ g = ∑ l, let ξ := col (fun a => if lead a = l then 𝔯.holds a else 0) (𝔯.start 1)
      (t * (‖ξ‖ ^ 2 - ∑ W : Fin 𝕊.k → V, ‖blk (fun a => seq fun j => forkAt 𝔯 g a j (W j)) ξ‖ ^ 2)
        + ∑ W : Fin 𝕊.k → V, ev T₁ (blk (fun a => seq fun j => forkAt 𝔯 g a j (W j)) ξ)) := by
  refine sum_congr rfl fun l _ => ?_
  simp only [← seq_blk]
  refine viewer_val hT _ g (fun ξ => ∀ a, 𝔯.diag (fun _ b => 𝔯.P.Acc a (chal a.1 b.2) ∧ lead a = l) (ξ a) = ξ a) _ _ _
    (fun j o => blk fun a => forkAt 𝔯 g a j o) (fun j o x hx => ?_) (fun j o x hx a => ?_) (fun j x => ?_) _ fun a => ?_
  · rw [proj, blk_sum, ← Module.End.mul_apply, blk_mul]
    ext1 a
    rw [blk_ap, blk_ap, ← sum_mul, ← mul_sum, diag_sum _ _ fun _ _ _ _ _ _ a b => a.symm.trans b, forkEq, conj_fork, ← hx a,
      ← Module.End.mul_apply, ← Module.End.mul_apply, forkAt,
      𝔯.fork_congr j a.1 (fun g => 𝔯.P.Acc a (chal a.1 g) ∧ lead a = l) fun s b f k => and_congr_right fun e => ?_]
    have := (pair_opens 𝔯 f k.1 e).1
    rw [← k.2]; simp only [exists_eq_right', lead]
    exact (@mem_filter _ _ (_) _ _).trans ⟨fun k => k.2.2, fun k => ⟨mem_univ _, this, k⟩⟩
  · rw [blk_ap, ← Module.End.mul_apply, forkAt, 𝔯.fork_tab j a.1 _ fun g => 𝔯.P.Acc a (chal a.1 g) ∧ lead a = l,
      Module.End.mul_apply, hx a]
  · have := (blk_proj fun a => (show Proj (𝔯.forkEq a j) from 𝔯.fork_proj _ _ _)).pyth x
    rw [eq_sub_iff_add_eq, ← this, add_comm, reg_norm]
    simp only [reg_norm (blk _ x), blk_ap]
    rw [sum_comm]
    exact congrArg (· + _) (sum_congr rfl fun a _ => by rw [← forkAt_sum 𝔯 g, (forkAt_orth 𝔯 g a j).norm_sum])
  · rw [col_ap]; split_ifs with e
    · rw [← Module.End.mul_apply, holds, diag_mul]
      refine LinearMap.congr_fun (diag_congr 𝔯 fun s b => and_iff_right_of_imp fun k => ?_) _
      exact ⟨by have := k.1.1; rwa [k.2] at this, e⟩
    · simp
theorem back_val (l) (W : Fin 𝕊.k → V) : 𝔯.back (blk (fun a => seq fun j => forkAt 𝔯 g a j (W j))
    (col (fun a => if lead a = l then 𝔯.holds a else 0) (𝔯.start 1)))
    = ∑ a, if lead a = l then ext 𝔯 g a W (𝔯.start 1) else 0 := by
  rw [back, row_ap]
  refine sum_congr rfl fun a _ => ?_
  rw [blk_ap, col_ap]; split_ifs
  · rfl
  · simp
theorem holds_ext (a W) : 𝔯.holds a * ext 𝔯 g a W = ext 𝔯 g a W := by
  simp only [ext, ← mul_assoc, ((holds_orth 𝔯).proj a).idem]
theorem ext_norm (c : 𝕊.Prf → Prop) [DecidablePred c] (W x) :
    ‖∑ a, if c a then ext 𝔯 g a W x else 0‖ ^ 2 = ∑ a, if c a then ‖ext 𝔯 g a W x‖ ^ 2 else 0 := by
  have e : ∀ a, (if c a then ext 𝔯 g a W x else 0) = 𝔯.holds a (if c a then ext 𝔯 g a W x else 0) := fun a => by
    split_ifs
    · rw [← Module.End.mul_apply, holds_ext]
    · simp
  rw [sum_congr rfl fun a _ => e a, orth_mix (holds_orth 𝔯)]
  exact sum_congr rfl fun a _ => by rw [← e]; split_ifs <;> simp
theorem start_wt : ∑ l, ‖col (fun a => if lead a = l then 𝔯.holds a else 0) (𝔯.start 1)‖ ^ 2 = 𝔯.w0 := by
  simp only [col_norm]
  rw [w0_eq, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (lead a) (fun l _ ne => by simp [ne.symm]) (by simp), if_pos rfl]
theorem stop_val : 𝔯.viewStop g = 𝔯.w0 - ∑ a, ∑ W, ‖ext 𝔯 g a W (𝔯.start 1)‖ ^ 2 := by
  rw [viewStop, view_val 𝔯 g (t := 1) fun x => by rw [ev_one, one_mul]]
  simp only [ev_sub, ev_one, ev_gram', back_val, ext_norm, one_mul, sum_sub_distrib, sub_add_sub_cancel, start_wt]
  congr 1
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun a W => ‖ext 𝔯 g a W (𝔯.start 1)‖ ^ 2)]
  refine sum_congr rfl fun W _ => ?_
  rw [sum_comm]; simp
theorem stale_val : 𝔯.viewStale g = ∑ l, ∑ W, ev 𝔯.staleAny (∑ a, if lead a = l then ext 𝔯 g a W (𝔯.start 1) else 0) := by
  rw [viewStale, view_val 𝔯 g (t := 0) fun x => by rw [ev_zero, zero_mul]]
  simp only [ev_conj, back_val, zero_mul, zero_add]
theorem ext_unit (a W) : ext 𝔯 (fun _ => ()) a W = 𝔯.holds a * (seq (𝔯.forkEq a))† * seq (𝔯.forkEq a) * 𝔯.holds a := by
  rw [ext]; congr 3; funext j; exact fork_eq 𝔯 _ _ fun _ _ => by simp
theorem holds_lead {L : Type} [DecidableEq L] (f : 𝕊.Prf → L) (l : L) (a) :
    𝔯.holds a * (𝔯.diag fun _ b => 𝔯.good b ∧ f (𝔯.out b.1) = l) = if f a = l then 𝔯.holds a else 0 := by
  rw [holds, diag_mul]; split_ifs with e
  · exact diag_congr 𝔯 fun s b => and_iff_left_of_imp fun k => ⟨k.1, by rw [k.2, e]⟩
  · rw [← diag_false]; exact diag_congr 𝔯 fun s b => ⟨fun k => e (k.1.2 ▸ k.2.2), False.elim⟩
theorem ext_lead {L : Type} [DecidableEq L] (f : 𝕊.Prf → L) (l : L) (a W x) :
    ext 𝔯 g a W ((𝔯.diag fun _ b => 𝔯.good b ∧ f (𝔯.out b.1) = l) x) = if f a = l then ext 𝔯 g a W x else 0 := by
  rw [← Module.End.mul_apply, ext, mul_assoc, holds_lead]; split_ifs
  · rfl
  · simp
theorem back_le (ξ) : ‖𝔯.back ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  rw [back, row_ap, reg_norm ξ]
  simp only [Module.End.mul_apply]
  rw [orth_mix (holds_orth 𝔯)]
  refine sum_le_sum fun a _ => (((holds_orth 𝔯).proj a).le _).trans ?_
  simpa using adj_bound (T := seq (𝔯.forkEq a)) zero_le_one
    (fun x => by simpa using seq_sq_le (f := 𝔯.forkEq a) (fun j => 𝔯.fork_proj _ _ _) x) (ξ a)
theorem ext_le (a x) : ∑ W, ‖ext 𝔯 g a W x‖ ^ 2 ≤ ‖𝔯.holds a x‖ ^ 2 := by
  refine (sum_le_sum fun W _ => (((holds_orth 𝔯).proj a).le _).trans ?_).trans (seq_fam (forkAt_orth 𝔯 g a) _)
  simpa using adj_bound (T := seq (𝔯.forkEq a)) zero_le_one
    (fun x => by simpa using seq_sq_le (f := 𝔯.forkEq a) (fun j => 𝔯.fork_proj _ _ _) x) _
/-- The extractor commutes with predicates of the outputs and the table. -/
theorem ext_comm (p : 𝕊.Prf → (𝕊.Pt → 𝕊.Val) → Prop) (a W) :
    (𝔯.diag fun _ b => p (𝔯.out b.1) b.2) * ext 𝔯 g a W = ext 𝔯 g a W * 𝔯.diag fun _ b => p (𝔯.out b.1) b.2 := by
  have c1 := seq_commute (f := 𝔯.forkEq a) fun j => 𝔯.fork_tab j a.1 _ (p a)
  have c2 := comm_adj (𝔯.diag_proj _).sym c1
  have c3 := seq_commute (f := fun j => forkAt 𝔯 g a j (W j)) fun j => 𝔯.fork_tab j a.1 _ (p a)
  have c4 : 𝔯.holds a * (𝔯.diag fun _ b => p (𝔯.out b.1) b.2) = (𝔯.diag fun _ b => p a b.2) * 𝔯.holds a :=
    (diag_comm 𝔯 _ _).trans (holds_tab 𝔯 a p)
  have c5 : (𝔯.diag fun _ b => p a b.2) * 𝔯.holds a = 𝔯.holds a * 𝔯.diag fun _ b => p a b.2 := diag_comm 𝔯 _ _
  rw [ext, mul_assoc _ (𝔯.holds a), c4, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, holds_tab, c5, mul_assoc (𝔯.holds a),
    c2, ← mul_assoc, mul_assoc _ _ (seq _), c3, ← mul_assoc]
end Run.Late
end LatticeFold
