import Hiding.LevelRare
/-! The cost of one level. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
namespace Lv
variable {M : Type} [Fintype M] {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) (r : X × Θ)
  {j n : ℕ} {u : Zk.St C Cu Y M}
def late (t s : ℕ) (g : S.Rec) (f : Φ →ₗ[K] Y) : Prop :=
  S.told r g.2.1 g.2.2.2.1 g.2.2.2.2 (fun i => t < i.1) f ∧ S.has (S.dat r g) g.2.2.2.1 g.1 (¬ S.lv s g.2.2.2.1 ·) f
def w0 (t s : ℕ) (g : S.Rec) (u : Zk.St C Cu Y M) := S.calls (pre S r s (Pr S t) (Tm S s) g) u
abbrev pg (s : ℕ) (g : S.Rec) (u : Zk.St C Cu Y M) := S.prog (S.dat r g) g.2.2.2.1 g.1 (S.lv s g.2.2.2.1) u
abbrev cs (g : S.Rec) (P : Fin m → Prop) := S.cells (S.dat r g) g.2.2.2.1 g.1 P
def mid (t : ℕ) (g : S.Rec) (u : Zk.St C Cu Y M) := S.calls (late S r t (t + 1) g) (pg S r (t + 1) g (w0 S r t t g u))
lemma lev_eq {t s} (l : s ≤ t + 1) (g) (u : Zk.St C Cu Y M) : S.levOp s r g u = S.calls (late S r s s g) (pg S r s g (w0 S r t s g u)) := by
  rw [w0, ccongr S (Q := pre S r s (Pr S t) (Tm S s) g) (Q' := fun f => S.has (S.dat r g) g.2.2.2.1 g.1 (fun k => Pr S t k ∧ ¬ S.lv s g.2.2.2.1 k) f ∧
    S.told r g.2.1 g.2.2.2.1 g.2.2.2.2 (Tm S s) f) fun f => and_comm, ← cc, pg, ← has_prog S _ _ _ fun k x => x.2, cc]
  exact ccongr S (fun f => ⟨fun x => ⟨x, fun k y => x.2 k y.2⟩, fun x => x.1⟩) _
lemma late_uq {t s s' : ℕ} {Pre} (f g g') (a : late S r t s g f) (b : late S r t s g' f)
    (e : canon S s' Pre (Tm S t) g = canon S s' Pre (Tm S t) g') (hs : s = s') : g = g' := by
  subst hs
  obtain ⟨n, a', b', v, h⟩ := g
  obtain ⟨n', a'', b'', v', h'⟩ := g'
  obtain ⟨rfl, rfl, rfl, l, ev, eh⟩ := canon_eq S e
  refine uq S r (fun k => ?_) (fun i x => eh i (not_lt.1 x)) a.1 b.1 a.2 b.2
  by_cases x : S.lv s v k
  exacts [.inr (ev k (.inl x)), .inl ⟨x, l ▸ x⟩]
lemma w0_eq {t s} (l : t ≤ s) (g) (u : Zk.St C Cu Y M) : w0 S r t s (canon S s (Pr S t) (Tm S s) g) u = w0 S r t s g u := by
  obtain ⟨n, a, b, v, h⟩ := g
  rw [w0, w0, canon, pre_eq S r (n' := n) (b' := b) (v' := v) (h' := h) l (fun _ => rfl) (fun j c x => rho_eq S (if_pos (.inl (.inl ⟨c, x⟩))))
    (fun k x => if_pos (.inr x)) fun i x => if_pos x]
lemma finish {Kk I : Type} [Fintype I] {w : S.Rec → ℝ} {κ : S.Rec → Kk} {Xs} (h : Hid w κ Xs η) (w0 : ∀ g, 0 ≤ w g) (η0 : 0 ≤ η) (β : Kk → I → ℂ)
    (T : Kk → I → Finset (Option Cu)) (hT : ∀ g x, β (κ g) x ≠ 0 → #(T (κ g) x) ≤ n) :
    ∑ g, w g * nn (cut (fun x => ∃ i ∈ Xs g, i ∈ T (κ g) x) (β (κ g))) ≤ n * η * ∑ g, w g * nn (β (κ g)) := by
  refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) (fhits h w0 η0 β (fun k x => if #(T k x) ≤ n then T k x else ∅) fun k x _ => by
    split_ifs with c <;> simp [c])
  congr 2
  exact cut_congr fun x z => by rw [if_pos (hT g x z)]
lemma part1 (hu : Sm S.π none j u) (hn : j + S.w ≤ n) (room : n ≤ S.π.n0) (η0 : 0 ≤ η) (t) :
    ∑ g, nn (S.levOp t r g u - mid S r t g u) ≤ 4 * (n * η * (Fintype.card (Non × Ω1 × Ω2) * nn u)) := by
  let cn := canon S t (Pr S t) (Tm S t)
  let y := fun g (s : Sp Cu Y → ℂ) => ten (w0 S r t t g u) (fun _ => s) - act (fun _ _ => exch (cs S r g (Nw S t g))) (ten (w0 S r t t g u) fun _ => s)
  have df : ∀ g, S.levOp t r g u - mid S r t g u = S.calls (late S r t t g) (act (fun _ _ => exch (cs S r g (S.lv t g.2.2.2.1)))
      (y g (S.spare (S.dat r g) g.2.2.2.1 g.1 (S.lv t g.2.2.2.1)))) := fun g => by
    rw [lev_eq S r (t := t) (Nat.le_succ t), mid, pg, pg, prog_more S _ _ _ (P := S.lv t g.2.2.2.1) (P' := S.lv (t + 1) g.2.2.2.1) fun k => lv_mono S, cc,
      act_sub, csub]
    congr 1
    exact ccongr S (fun f => ⟨fun x => ⟨x.1.1, fun k c => by
      by_cases z : S.lv (t + 1) g.2.2.2.1 k
      exacts [x.2 k ⟨z, c⟩, x.1.2 k z]⟩, fun x => ⟨⟨x.1, fun k c => x.2 k fun z => c (lv_mono S z)⟩, fun k c => x.2 k c.2⟩⟩) _
  have ce := fun g => canon_eq S (canon_idem S t (Pr S t) (Tm S t) g)
  have lc := lv_canon S t (Pr S t) (Tm S t)
  have pe : ∀ g k, _ → pn S r (cn g) k = pn S r g k := fun g k x => (pn_eq S r (t := t) (g := g) (g' := cn g) rfl rfl rfl
    (fun k x => (if_pos x).symm) (fun i x => (if_pos x).symm) k x).symm
  have l1 : ∀ g, S.lv (t + 1) (cn g).2.2.2.1 = S.lv (t + 1) g.2.2.2.1 := fun g => by
    by_cases l : t < S.l
    · funext k; simp only [Zk.lv, show ¬ S.l + S.ht k < t + 1 by omega, and_false]
    · exact lv_eq S fun k c _ => rho_eq S (if_pos (.inl (.inl ⟨c, by have := S.st_cell k c; omega⟩)))
  have nw : ∀ g, Nw S t (cn g) = Nw S t g := fun g => funext fun k => by simp only [Nw, l1, cn, lc]
  have ye : ∀ g s, y (cn g) s = y g s := fun g s => by
    simp only [y, cn, w0_eq S r le_rfl]
    rw [nw, cs, cells_eq S r fun k x => pe g k (by by_cases l : t < S.l; exacts [.inl ⟨l, x.1⟩, .inr ⟨not_lt.1 l, x⟩])]
  have yb : ∀ g (E : Sp Cu Y → Prop), (∀ D z, E (exch (cs S r g (Nw S t g)) (D, z)).2 ↔ E z) → nn (y g (cut E unif)) ≤
      4 * (nn (cut (fun x => ∃ i ∈ cs S r g (Nw S t g), i ∈ dom none x.2.1) (cp S.π none (w0 S r t t g u))) * nn (cut E unif)) := fun g E h => by
    rw [nn_sub_comm]; exact fresh_one (sm_pre S r hu (hn.trans room) ..) _ (none_cells S) E h
  obtain ⟨e, e1, e2⟩ : ∃ e : S.Rec → Zk.St C Cu Y (M × Sp Cu Y), (∀ g, nn (S.levOp t r g u - mid S r t g u) = nn (S.calls (late S r t t g) (e (cn g)))) ∧
      ∀ g, nn (e g) ≤ 4 * (wt S t g * nn (cut (fun x => ∃ i ∈ cs S r g (Nw S t g), i ∈ dom none x.2.1) (cp S.π none (w0 S r t t g u)))) := by
    by_cases l : t < S.l
    · refine ⟨fun g => act (fun _ _ => exch (cs S r g (S.lv t g.2.2.2.1))) (y g (S.spare (S.dat r g) g.2.2.2.1 g.1 (S.lv t g.2.2.2.1))), fun g => ?_, fun g => ?_⟩
      · simp only [df, ye, cn, lc]
        rw [cs, cs, cells_eq S r fun k x => pe g k (.inl ⟨l, lv_mono S x⟩), spare_eq S r (fun k x => pe g k (.inl ⟨l, lv_mono S x⟩)) fun k x => if_pos (.inl x)]
      · rw [nn_act, mul_comm (wt ..), wt, ← nn_spare S (S.dat r g) g.2.2.2.1 g.1]
        exact yb g _ fun D z => forall₂_congr fun k x => by rw [(tab_exch _ _ _ _).2, if_neg fun c => ((mem_cells S).1 c).2 x]
    · refine ⟨fun g => ((√(wt S t g) : ℝ) : ℂ) • y g unif, fun g => ?_, fun g => ?_⟩
      · have lt : ∀ g, S.calls (M := M × Sp Cu Y) (late S r t t g) = S.calls (S.has (S.dat r g) g.2.2.2.1 g.1 (¬ S.lv t g.2.2.2.1 ·)) := fun g =>
          funext fun v => ccongr S (fun f => ⟨fun x => x.2, fun x => ⟨fun i c => by have := i.2; omega, x⟩⟩) v
        simp only [df, ye, lt]
        rw [has_act S _ _ _ fun k x => x, nn_act, Zk.calls, Zk.calls, mulVec_smul, nn_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (wt0 ..), wt, lc, ← Zk.calls, ← Zk.calls, chas, chas, nn_sl, nn_sl,
          ← flat_cuts _ (pt_inj S (S.dat r g) g.2.2.2.1 g.1) (S.raw (S.dat r g) g.2.2.2.1 g.1) _ fun k hk x z => ?_]
        · refine sum_congr rfl fun x _ => congrArg nn (funext fun z => ?_)
          have : (∀ k, S.lv t g.2.2.2.1 k → tab (exch (cs S r g (Nw S t g)) (x.2.1, z)).2 (S.pt (S.dat r g) g.2.2.2.1 g.1 k) = S.raw (S.dat r g) g.2.2.2.1 g.1 k) ↔
              ∀ k, S.lv t g.2.2.2.1 k → tab z (S.pt (S.dat r g) g.2.2.2.1 g.1 k) = S.raw (S.dat r g) g.2.2.2.1 g.1 k :=
            forall₂_congr fun k x => by rw [(tab_exch _ _ _ _).2, if_neg fun c => ((mem_cells S).1 c).2 x]
          simp only [cut, y, act, ten, Zk.spare, Pi.sub_apply, this, mem_filter, mem_univ, true_and]
          split_ifs <;> simp
        · have nm : some (S.pt (S.dat r g) g.2.2.2.1 g.1 k) ∉ cs S r g (Nw S t g) := fun c => ((mem_cells S).1 c).2 (mem_filter.1 hk).2
          have ex : ∀ o, exch (cs S r g (Nw S t g)) (x.2.1, Function.update z (some (S.pt (S.dat r g) g.2.2.2.1 g.1 k)) o) =
              ((exch (cs S r g (Nw S t g)) (x.2.1, z)).1, Function.update (exch (cs S r g (Nw S t g)) (x.2.1, z)).2 _ o) := fun o => by
            ext i <;> simp only [exch, Function.Involutive.toPerm, Equiv.coe_fn_mk] <;>
              by_cases q : i = some (S.pt (S.dat r g) g.2.2.2.1 g.1 k) <;> first | (subst q; simp [nm]) | simp [q]
          simp only [cut, y, act, ten, Pi.sub_apply, ex, unif_update]
          constructor
          · simp
          · intro o o'; rfl
      · rw [nn_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (wt0 ..), mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (wt0 ..)
        simpa only [cut_true, nn_unif, mul_one] using yb g (fun _ => True) fun _ _ => Iff.rfl
  simp only [e1]
  refine (tail_sum _ cn (canon_idem S _ _ _) (fun f g g' a b c => late_uq S r f g g' a b c rfl) e).trans ?_
  have k := finish S (n := n) (hid_new S r η0 t fun Q => cp S.π none (S.calls Q u)) (cw0 S _ _ _) η0 id (fun _ x => dom none x.2.1)
    fun g x z => ((sm_pre S r hu (hn.trans room) ..).sup x z).2.trans (by unfold Zk.w at hn; omega)
  simp only [id, S.π.nn_comp] at k
  refine le_trans (sum_le_sum fun g _ => ?_) ((mul_sum ..).ge.trans (mul_le_mul_of_nonneg_left (k.trans
    (mul_le_mul_of_nonneg_left (norm S r _ _ _ u) (by positivity))) (by norm_num)))
  rw [cw]; split_ifs
  · exact e2 g
  · simp
end Lv
end QueryPcd
