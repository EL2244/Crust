import WordProgramProof.HonestRunningValue
/-! COMPLETENESS: the three equations of the verifier hold on honest messages. -/
open Finset Classical Polynomial
namespace TowerProofs.SlotPrograms
open PT
variable {K Msg Cell Qq S α β γ δ X : Type} [Field K]
theorem bind_then (p : IP Msg Cell α) (q : α → IP Msg Cell β) (k : β → IOP Msg Cell S γ) : (p.bind q).andThen k = p.andThen fun a => (q a).andThen k := by
  induction p <;> simp only [IP.bind, IP.andThen, *]
theorem cmb_eq (B : ℕ → K[X]) {n} {f g : ℕ → K} (e : ∀ i < n, f i = g i) : cmb B n f = cmb B n g := sum_congr rfl fun i m => by rw [e i (mem_range.mp m)]
theorem cmb_sum (B : ℕ → K[X]) (n w) (a : ℕ → K) (f : ℕ → ℕ → K) (x) : (cmb B n fun c => ∑ i ∈ range w, a i * f i c).eval x = ∑ i ∈ range w, a i * (cmb B n (f i)).eval x := by
  simp only [cmb, eval_finsetSum, eval_mul, eval_C, mul_sum, sum_mul, mul_assoc]; exact sum_comm
namespace Acc
variable {enc : List K → Msg} {u : Tab S}
theorem chal {π : Cell → Option X} {k : X → PT K Cell β} {k' : X → IP Msg Cell α} {g : α → IOP Msg Cell S γ} (h : ∀ c, Acc enc u (k c) ((k' c).andThen g)) : Acc enc u (PT.chal π k) ((IP.chal π k').andThen g) :=
  .send (.coin fun y => by dsimp only; cases π y; exacts [.abort, h _])
theorem test {c} {p : PT K Cell β} {V : IOP Msg Cell S γ} (h : Acc enc u p V) : Acc enc u (check c p) V := by unfold check; split; exacts [h, .abort]
theorem rounds {π len st st' M} {k : _ → PT K Cell β} {q : _ → IP Msg Cell α} {g : α → IOP Msg Cell S γ} (e : ∀ rs s m r, st' rs s (enc m) r = st rs s m r) :
    ∀ n rs s, (∀ l, l.length = n → Acc enc u (k (rs ++ l, fv st M rs s l)) ((q (rs ++ l, fv st M rs s l)).andThen g)) → Acc enc u ((rP π st M n rs s).bind k) (((IP.rounds π len st' n rs s).bind q).andThen g)
  | 0, _, _, h => by have := h [] rfl; rwa [List.append_nil] at this
  | n + 1, rs, s, h => by
    rw [bind_then]; refine .send ?_; rw [chal_bind]
    exact chal fun r => by rw [← bind_then, e]; exact rounds e n _ _ fun l x => by simpa [fv] using h (r :: l) (by simp [x])
theorem reads {p : PT K Cell β} : ∀ t x (k : (Fin t → S) → IOP Msg Cell S γ) (c : Fin t → S), (∀ j, u (x j) = some (c j)) → Acc enc u p (k c) → Acc enc u p (readF 0 t x k)
  | 0, _, _, c, _, h => by rwa [Subsingleton.elim c Fin.elim0] at h
  | t + 1, _, _, c, e, h => .read (e 0) (reads t _ _ (Fin.tail c) (fun j => e j.succ) (by rwa [Fin.cons_self_tail]))
end Acc
namespace Fr
variable {F : Fr K Msg Cell} {C : PC K Qq Msg Cell S} {c : Co K} {d : Hd K}
theorem dot_out (v n y) : dot (F.H + F.m) (F.out c v n).2.1 y = ∑ x ∈ range F.m, (c.be * F.a c x + F.e c x) * y (F.H + x) := by
  simp only [out, dot, sum_range_add, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
  rw [sum_eq_zero fun i l => by rw [if_neg (mem_range.mp l).not_ge, zero_mul], zero_add]
variable (h : F.HO C)
include h
theorem gam_ok (s f x) : (cmb C.B (C.k + C.r) (gam C s f)).eval x = ∑ i ∈ range C.w, zv C.B id s i x * (cmb C.B C.k (f i)).eval x := by
  obtain ⟨g, y⟩ := cmb_ex h.mon (C.k + C.r) (∑ i ∈ range C.w, (∑ j, Polynomial.C ((s j).1 * (s j).2 ^ i) * C.B j) * cmb C.B C.k (f i))
    ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ => SeededPinCounts.deg_mul_lt (d := C.r) (natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans ((h.mon j).2.le.trans (Nat.lt_succ_iff.mp j.2))) (cmb_deg h.mon _ _) le_rfl))
  refine epsilon_spec (p := fun g => ∀ x, (cmb C.B (C.k + C.r) g).eval x = ∑ i ∈ range C.w, zv C.B id s i x * (cmb C.B C.k (f i)).eval x) ⟨g, fun x => ?_⟩ x
  rw [← y]; simp only [eval_finsetSum, eval_mul, eval_C, zv, id]; rfl
theorem y_hon (v x) : (F.hon C d).Y c v (F.H + x) = d.G (F.H + x) + c.be * F.ws d.D c x + c.be ^ 2 * F.rowP d.D d.r x := by
  show ∑ i ∈ range C.w, _ = _
  rw [h.fit.1, ← Fin.sum_univ_eq_sum_range (fun i => F.co c i * F.tb d i (F.H + x)), co_sum c (F.tb d · (F.H + x)), ws, sum_congr rfl fun i m => show _ = eqT c.u i * d.D (i * F.m + x) by simp [tb, tU, mem_range.1 m, (mem_range.1 m).le]]
  simp [tb, tU]
/-- rows V and G -/
theorem rowV (s v x j) : (cmb C.B (C.k + C.r) ((F.hon C d).g s)).eval x = (F.hon C d).col s c v x j C.w + ∑ i ∈ range C.w, zv C.B id s i x * (F.hon C d).col s c v x j i := by
  rw [sum_congr rfl fun i m => show _ = zv C.B id s i x * (cmb C.B C.k (F.tb d i)).eval x by simp only [hon, mem_range.1 m, if_true], ← gam_ok h]
  simp [hon, cmb, eval_finsetSum, add_mul, sum_add_distrib]
omit h in
theorem rowG (s v x j) : (cmb C.B C.k ((F.hon C d).Y c v)).eval x = ∑ i ∈ range C.w, F.co c i * (F.hon C d).col s c v x j i :=
  (cmb_sum ..).trans (sum_congr rfl fun i m => by simp only [hon, mem_range.1 m, if_true])
variable [CharP K 2] (v : F.Val d)
include v
theorem lastStep (ln : F.Len c) (e : put (F.hon C d) c = c) (z) : let a := F.out c (F.sv (F.hon C d) c) ((F.hon C d).m 7 (c.cut 6 c.u)); a.2.2 = dot C.k a.2.1 ((F.hon C d).Y c z) := by
  intro a; rw [h.fit.2.1, dot_out]
  show ∑ x ∈ range F.m, F.e c x * d.G (F.H + x) + c.be * ∑ x ∈ range F.m, (F.a c x * d.G (F.H + x) + F.e c x * F.ws d.D c x) + c.be ^ 2 * F.sv (F.hon C d) c + c.be ^ 3 * ∑ x ∈ range F.m, F.a c x * F.rowP d.D d.r x = _
  simp only [sv_hon h v ln e, y_hon h, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
/-- COMPLETENESS: the verifier of Fr.sound accepts every run that the prover releases; u = its committed columns -/
theorem complete {enc : List K → Msg} (e : ∀ m, F.dK (enc m) = gd m ∧ C.dK (enc m) = gd m) {u : Tab S}
    (hu : ∀ x : Fin C.n, ∃ s, u x = some s ∧ C.key s ∧ ∀ i ≤ C.w, C.dU s i = (if i < C.w then cmb C.B C.k (F.tb d i) else cmb C.B (C.k + C.r) d.V).eval (C.pt x)) :
    Acc enc u (F.gp (F.hon C d)) (.coin 0 fun y => C.V F.front (C.seed y)) := by
  choose col hu using hu
  have p : ∀ rs s m r, stP F.dK rs s (enc m) r = stP gd rs s m r := fun _ _ m _ => by simp only [stP, e m]
  refine .coin fun y => .send ?_; rw [bind_then]
  refine .chal fun t => .rounds (fun _ _ m _ => by simp only [stE, e m]) _ _ _ fun a la => .rounds p _ _ _ fun b lb => .send (.chal fun th => ?_)
  simp only [e, gd_vec _ two_pos, gd_vec _ one_lt_two, List.nil_append]
  refine .rounds p _ _ _ fun r lr => .rounds (fun _ _ m _ => by simp only [stS, e m]) _ _ _ fun sg ls => .rounds p _ _ _ fun o lo => .test (.send (.chal fun be => .test (.send (.chal fun q => .reads _ _ _ (fun j => col (C.ps q j)) (fun j => (hu _).1) ?_))))
  obtain ⟨c, hc⟩ : ∃ c, c = put (F.hon C d) ⟨F.ta t, a, b, r, sg, o, 0, 0, th, be⟩ := ⟨_, rfl⟩
  have k : C.ck (C.seed y, cmb C.B (C.k + C.r) (gd (vec (C.k + C.r) ((F.hon C d).g (C.seed y))))) (F.out c (F.sv (F.hon C d) c) (F.dK (enc (vec 3 ((F.hon C d).m 7 (c.cut 6 c.u))))))
      (C.dK (enc (vec C.k ((F.hon C d).Y c (F.sv (F.hon C d) c))))) q fun j => col (C.ps q j) := by
    have z := lastStep h v (c := c) (hc ▸ ⟨by simp [put, ta], la, lb, lr, ls, lo⟩) (hc ▸ rfl) (F.sv (F.hon C d) c)
    have w : ∀ (f : ℕ → K) j, ∑ i : Fin C.w, f i * C.dU (col (C.ps q j)) i = ∑ i ∈ range C.w, f i * (F.hon C d).col (C.seed y) c (F.sv (F.hon C d) c) (C.pt (C.ps q j)) j i := fun f j =>
      (Fin.sum_univ_eq_sum_range (fun i => f i * C.dU _ i) _).trans (sum_congr rfl fun i m => congrArg _ ((hu _).2.2 i (mem_range.1 m).le))
    rw [(e _).1, (e _).2]
    refine ⟨z.trans (sum_congr rfl fun i m => congrArg _ (gd_vec _ (mem_range.1 m)).symm), fun j => ⟨⟨(hu _).2.1, ?_⟩, ?_⟩⟩
    · rw [cmb_eq _ fun _ => gd_vec _, w fun i => zv C.B id (C.seed y) i _, (hu _).2.2 _ le_rfl]; exact rowV h ..
    · rw [PC.Yg, cmb_eq _ fun _ => gd_vec _, w]; exact rowG ..
  subst hc; exact (if_pos k).symm ▸ .ret
#print axioms complete
end Fr
end TowerProofs.SlotPrograms
