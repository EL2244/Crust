import WordProgramProof.SimulatorTape
/-! HIDING: on uniform masks, against any strategy, the released view has the law of the simulator's, and one more column is uniform beside it. -/
open Finset Classical Polynomial
namespace TowerProofs.SlotPrograms
open PT
variable {K Msg Cell Qq S : Type} [Field K]
theorem sum_one {s : Finset ℕ} {f g : ℕ → K} (e : ∑ i ∈ s, f i = ∑ i ∈ s, g i) {j} (m : j ∈ s) (o : ∀ i ∈ s, i ≠ j → f i = g i) : f j = g j := by
  rw [← add_sum_erase _ _ m, ← add_sum_erase _ g m, sum_congr rfl fun i x => o i (mem_erase.1 x).2 (mem_erase.1 x).1] at e; exact add_right_cancel e
theorem UG.via {A U V : Type} [Fintype A] [Fintype U] [Fintype V] {β : A → V} {G'} (h : UG β G') {θ : A → U} {G : U → Prop} (Ψ : U → V) (n : Fintype.card U = Fintype.card V)
    (i : ∀ x y, G x → Ψ x = Ψ y → x = y) (f : ∀ x, G x → G' (Ψ x)) (b : ∀ a, G' (β a) → G (θ a)) (e : ∀ a, G (θ a) → β a = Ψ (θ a)) : UG θ G := fun x g => by
  rw [← h _ (f x g), n, filter_congr fun a _ => show θ a = x ↔ β a = Ψ x from ⟨fun y => y ▸ e a (y ▸ g), fun y => (i _ _ g (y.symm.trans (e a (b a (y ▸ f x g))))).symm⟩]
namespace Fr
variable (F : Fr K Msg Cell) {C : PC K Qq Msg Cell S} (W : ℕ → K) (c : Co K)
instance : Nonempty (F.Om C) := ⟨(((((((0, 0), 0), 0), 0), 0), 0), 0)⟩
def ze (D : ℕ → K) : K := ∑ x ∈ range F.m, (c.be * F.a c x + F.e c x) * F.ws D c x
def Gd (b : Fin 54 → K) : Prop := F.T1 (cw c b) ∧ F.T2 (cw c b)
/-- the tape in the order of the masks -/
noncomputable def ord (x : F.Tp C × (Fin (F.w + 1) → K)) := let e := cw c x.1.1; let v := F.sv (F.sim x.1) e; let y := F.yS x.1 e v
  ((((((((), x.1.1), (x.1.2.1 + ∑ i ∈ range F.m, F.e e i * y (F.H + i) + c.be ^ 2 * v) / c.be), x.1.2.2.1), x.1.2.2.2.1), (x.1.2.2.2.2.1, x.2)), fun i : Fin C.k => y i), x.1.2.2.2.2.2.2)
variable {F W c} (h : F.HO C)
include h
theorem ord_inj {x y : F.Tp C × (Fin (F.w + 1) → K)} (g : F.Gd c x.1.1) (e : F.ord c x = F.ord c y) : x = y := by
  obtain ⟨⟨a, n, b, m, l, z, o⟩, u⟩ := x; obtain ⟨⟨a', n', b', m', l', z', o'⟩, u'⟩ := y
  replace g : F.Gd c a := g
  simp only [ord, Prod.mk.injEq, true_and] at e
  obtain ⟨⟨⟨⟨⟨⟨rfl, e1⟩, rfl⟩, rfl⟩, rfl, rfl⟩, e2⟩, rfl⟩ := e
  rw [show F.sv (F.sim (a, n', b, m, l, z', o)) (cw c a) = F.sv (F.sim (a, n, b, m, l, z, o)) (cw c a) from rfl] at e1 e2
  generalize F.sv (F.sim (a, n, b, m, l, z, o)) (cw c a) = v at e1 e2
  have k := xs_lt h; have f := h.fit.2.1
  rw [div_left_inj' (show c.be ≠ 0 from g.2.1), sum_congr rfl fun i x => congrArg _ (show _ = F.yS (a, n', b, m, l, z', o) (cw c a) v (F.H + i) from congrFun e2 ⟨F.H + i, by have := mem_range.1 x; omega⟩)] at e1
  obtain rfl : n = n' := add_right_cancel (add_right_cancel e1)
  have y0 : ∀ i < C.k, i ≠ F.H + F.xs → ex z i = ex z' i := fun i l x => by simpa only [yS, if_neg x] using congrFun e2 ⟨i, l⟩
  have := congrFun e2 ⟨F.H + F.xs, by omega⟩
  simp only [yS, if_true, out, Nat.le_add_right, Nat.add_sub_cancel_left, nS, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at this
  rw [div_left_inj' g.2.2, sum_congr rfl fun i m => congrArg _ (y0 i (mem_range.1 (mem_erase.1 m).2) (mem_erase.1 m).1), sub_left_inj, add_left_inj, add_left_inj, add_right_inj, mul_right_inj' g.2.1] at this
  obtain rfl : z = z' := funext fun i => by rw [← ex_fin z, ← ex_fin z']; by_cases x : i.1 = F.H + F.xs; exacts [x ▸ this, y0 i i.2 x]
  rfl
theorem lo_inj (D r) {pt : Fin F.H → Fin C.n} (p : Function.Injective pt) {a b} (e : ∀ j, F.cU C D r (F.lov a) (pt j) = F.cU C D r (F.lov b) (pt j)) : a = b := funext₂ fun i x => by
  have z : cmb C.B F.H (fun x => ex (a i) x - ex (b i) x) = 0 := eq_zero_of_degree_lt_of_eval_index_eq_zero univ (h.pt.comp p).injOn (by simpa using cmb_deg h.mon _ _) fun j _ => by
    have := congrFun (e j) i
    simp only [cU, h.fit.2.1, cmb, sum_range_add, eval_add, tU, Nat.not_lt.2 (Nat.le_add_right _ _), if_false, add_left_inj, eval_finsetSum, eval_mul, eval_C, lov, ex_fin] at this
    rw [sum_congr rfl fun x m => by rw [if_pos (mem_range.1 m)], eq_comm, sum_congr rfl fun x m => by rw [if_pos (mem_range.1 m)]] at this
    simp only [cmb, eval_finsetSum, eval_mul, eval_C, sub_mul, sum_sub_distrib, Function.comp, this, sub_self]
  simpa only [ex_fin, sub_eq_zero] using cmb_inj h.mon _ _ z x x.2
variable [Fintype K] [CharP K 2] (r : F.P.Holds (wds fun j => bitT F.τ (W j)) F.u)
include r
theorem uni (ln : F.Len c) (s q) {x0} (hx : ∀ j, C.ps q j ≠ x0) : UG (fun ω : F.Om C => (F.tape W c s q ω, let d := F.mask W ω; F.cU C d.D d.r d.lo x0)) fun x => F.Gd c x.1.1 := by
  have k := xs_lt h; obtain ⟨-, -, n2, n3, n4⟩ := h.num; have m0 : 0 < F.m := by omega
  let e := fun p => cw c (F.w1 W c p)
  have u1 := ((UG.unit (A := Fin F.NS → K)).step (fun _ => F.w1 W c) rfl fun _ _ _ _ e => funext fun i => add_left_cancel (congrFun e i)).mono (G' := fun v => F.Gd c v.2) fun _ _ => trivial
  have u2 := u1.step (fun a b => F.ze (e a.2) (F.dat W (a, b))) rfl fun a g b b' z => by
    have o : ∀ i, ∀ x < F.m, i ≠ F.P.NW / 2 / F.m ∨ x ≠ F.xs → F.dat W (a, b) (i * F.m + x) = F.dat W (a, b') (i * F.m + x) := fun i x l n => by
      have : i * F.m + x ≠ F.P.NW / 2 := fun y => by rw [xs, ← y, mul_comm, Nat.mul_add_div m0, Nat.mul_add_mod, Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l] at n; simp at n
      simp only [dat, if_neg this]
    simp only [ze, ws] at z
    have z := mul_left_cancel₀ g.2.2 (sum_one z (mem_range.2 k) fun x m n => congrArg _ (sum_congr rfl fun i _ => congrArg _ (o i x (mem_range.1 m) (.inr n))) :)
    have := mul_left_cancel₀ g.1.2 (sum_one z (mem_range.2 (Nat.div_lt_of_lt_mul (mul_comm F.w _ ▸ n3))) fun i _ n => congrArg _ (o i _ k (.inl n)) :)
    simpa only [xs, Nat.div_add_mod', dat, lt_irrefl, if_false, if_true] using this
  have u3 := u2.step (fun a => F.b2 (e a.1.2) (F.dat W a)) rfl fun _ _ _ _ e => funext fun i => add_left_cancel (congrFun e i)
  have u4 := u3.step (fun a b => ∑ x ∈ range F.m, F.a (e a.1.1.2) x * F.rowP (F.dat W a.1) (F.rv a.2 b) x) rfl fun a g b b' z => by
    simpa [rowP, rv, L] using mul_left_cancel₀ g.1.1 (sum_one z (j := F.m - 1) (mem_range.2 (by omega)) fun x m n => by have := mem_range.1 m; simp only [rowP, rv, show F.m - 1 - x ≠ 0 by omega, if_false] :)
  have u5 := u4.step (fun a b => let f := F.cU C (F.dat W a.1.1) (F.rv a.1.2 a.2) (F.lov b); (fun j => f (C.ps q j), f x0)) (by simp [h.fit.2.2]; ring) fun a _ b b' z =>
    lo_inj h _ _ (pt := fun j => if l : j.1 < C.t then C.ps q ⟨j, l⟩ else x0) (fun i j y => by
      have := h.fit.2.2; dsimp only at y; split_ifs at y
      exacts [Fin.ext (congrArg Fin.val (h.ps q y) :), absurd y (hx _), absurd y.symm (hx _), Fin.ext (by omega)]) fun j => by split; exacts [congrFun (congrArg Prod.fst z) _, congrArg Prod.snd z]
  have u6 := u5.step (fun a b (x : Fin C.k) => (F.hon C (F.mask W ((a, b), 0))).Y (e a.1.1.1.1.2) 0 x) rfl fun a _ b b' z => funext fun x => by
    have z := congrFun z x; simp only [hon] at z
    simpa [co, tb, mask, ex_fin] using sum_one z (j := F.w + 1) (mem_range.2 (by rw [h.fit.1]; omega)) fun i m n => by have := mem_range.1 m; rw [h.fit.1] at this; rw [tb_U _ (by omega), tb_U _ (by omega)]; rfl
  have u7 := u6.step (fun a b (x : Fin (C.k + C.r)) => (F.hon C (F.mask W (a, b))).g s x) rfl fun a _ b b' z => funext fun x => by rw [← ex_fin b, ← ex_fin b']; exact add_right_cancel (congrFun z x)
  refine u7.via (F.ord c) (by simp only [Fintype.card_prod, Fintype.card_unit]; ring) (fun _ _ => ord_inj h) (fun _ => id) (fun _ => id) fun ω t => ?_
  obtain ⟨-, v, y⟩ := same h r ln s q ω t.2
  have z := sv_hon h (val h r ω) (c := cw c (F.tape W c s q ω).1) ln ((put_hon h ω).trans rfl)
  simp only [ord, ← v, Prod.mk.injEq]
  refine ⟨⟨⟨⟨⟨⟨⟨trivial, rfl⟩, ?_⟩, rfl⟩, rfl⟩, rfl, rfl⟩, funext fun i => y i i.2⟩, rfl⟩
  rw [eq_div_iff (show c.be ≠ 0 from t.2.1), sum_congr rfl fun i m => congrArg _ ((y _ (by have := mem_range.1 m; rw [h.fit.2.1]; omega)).symm.trans (y_hon h ..)), z]
  show F.ze (cw c (F.tape W c s q ω).1) (F.mask W ω).D * (cw c (F.tape W c s q ω).1).be = ∑ x ∈ range F.m, F.e (cw c (F.tape W c s q ω).1) x * (F.mask W ω).G (F.H + x) + _ + (cw c (F.tape W c s q ω).1).be ^ 2 * _
  generalize cw c _ = o, F.mask W ω = d
  simp only [ze, sum_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by linear_combination (-(F.e o i * d.G (F.H + i)) - o.be ^ 2 * F.e o i * F.rowP d.D d.r i) * CharTwo.two_eq_zero (R := K)
/-- W = the symbols of ANY words that meet the rows; St = any strategy (all hashing, nonces, caps); (v, q) = a released view and its last coin; x0 = a point that q does not open. -/
theorem hide (St) (v q) {x0} (hx : ∀ j, C.ps q j ≠ x0) (Z : (Fin (F.w + 1) → K) → Prop) :
    pr (fun ω : F.Om C => play St (F.gp (F.hon C (F.mask W ω))) [] = some (v, q) ∧ Z fun i => (cmb C.B C.k (F.tb (F.mask W ω) i)).eval (C.pt x0)) =
      pr (fun τ : F.Tp C => play St (F.gp (F.sim τ)) [] = some (v, q)) * pr Z := by
  simp only [play_fx St _ (v, q), ← pr_and]
  generalize (fun n => St (v.take n)) = cs
  rcases F.runs (C := C) cs with n | ⟨c, q', ln, e⟩
  · simp only [n, reduceCtorEq, false_and, pr_false fun _ => id]
  simp only [e, put_hon h, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  by_cases o : q' = q; swap
  · simp only [o, and_false, false_and, pr_false fun _ => id]
  subst o
  rw [← (uni h r ln (C.seed (cs 0)) q' hx).pr fun x y => y.1.1]
  refine congrArg pr (funext fun ω => propext (and_congr (and_congr_right fun t => ?_) ?_))
  · exact (congrArg (· = v ∧ _) (same h r ln _ q' ω t.2).1).to_iff
  · exact (congrArg Z (funext fun i => by rw [tb_U _ (Nat.le_of_lt_succ i.2)]; rfl)).to_iff
omit r [CharP K 2] in
/-- before the run every column is uniform on the rows U_0 .. U_w -/
theorem col_unif (x : K) : Unif fun ω : F.Om C => fun i : Fin (F.w + 1) => (cmb C.B C.k (F.tb (F.mask W ω) i)).eval x := fun z => by
  have H : 0 < F.H := h.fit.2.2 ▸ C.t.succ_pos
  have b : C.B 0 = 1 := (h.mon 0).1.natDegree_eq_zero.1 (h.mon 0).2
  have := Unif.unit.add (Ω := F.Om C) (fun ω (i : Fin (F.w + 1)) => (cmb C.B C.k (F.tb (F.mask W ω) i)).eval x) (fun d => ⟨(((0, fun i j => if j.1 = 0 then d i else 0), 0), 0), fun ω => ⟨rfl, funext fun i => ?_⟩⟩) ((), z)
  · simpa only [Prod.mk.injEq, true_and, Fintype.card_prod (α := Unit), Fintype.card_unit, one_mul] using this
  obtain ⟨k, e⟩ : ∃ k, C.k = k + 1 := ⟨C.k - 1, by have := h.fit.2.1; omega⟩
  simp only [tb_U _ (Nat.le_of_lt_succ i.2), mask, Prod.fst_add, Prod.snd_add, add_zero, Pi.add_apply, cmb, eval_finsetSum, eval_mul, eval_C]
  rw [congrArg range e, sum_range_succ', sum_range_succ', b, add_assoc]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) (by simp [tU, H, lov, ex_fin, ex_lt _ H])
  simp only [tU, lov, ex_fin]; split; swap; rfl
  simp [ex_lt _ ‹_›]
omit h r [CharP K 2] [Fintype K]
variable (F C) in
/-- the column at the point x -/
noncomputable def colH (d : Hd K) (x : K) : List K := vec (C.w + 1) fun i => (if i < C.w then cmb C.B C.k (F.tb d i) else cmb C.B (C.k + C.r) d.V).eval x
/-- a released view ends with the opened columns -/
theorem last {St} {M : Ms C} {v q} (e : play St (F.gp M) [] = some (v, q)) : ∃ v' s c a, v = v' ++ [(List.ofFn fun j => vec (C.w + 1) (M.col s c a (C.pt (C.ps q j)) j)).flatten] := by
  rw [play_fx] at e
  rcases F.runs (C := C) _ with n | ⟨c, q', -, n⟩ <;> rw [n] at e
  · cases e
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨-, e, rfl⟩ := e; exact ⟨_, _, _, _, e.symm⟩
theorem last_hon {St d v q} (e : play St (F.gp (F.hon C d)) [] = some (v, q)) : ∃ v', v = v' ++ [(List.ofFn fun j => F.colH C d (C.pt (C.ps q j))).flatten] := let ⟨v', _, _, _, e⟩ := last e; ⟨v', e⟩
#print axioms col_unif
#print axioms hide
end Fr
end TowerProofs.SlotPrograms
