import QuantumEngine.DeciderBound
import QuantumEngine.TagsBadCoin
import QuantumEngine.ClockModelReads
import QuantumEngine.CutFunctionCollisions
/-! The engine of the tag theorem, and the pair that Find outputs. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig}
/-- The output of Find: a differing link if there is one, else Brk on the decoded witness. -/
def Inst.pair (I : Inst σ) (o : I.M.U × Bx I.M.Pl I.M.Vv × σ.Bs) : I.M.Msg × I.M.Msg :=
  if c : I.M.CoT o.1 o.2.1 o.2.2 then (I.CoT_ex c).choose else
    I.M.Brk o.1 o.2.2 (I.M.dec o.1.2.2 (fun p => I.M.col (o.2.1 p)) (I.M.msg o.1.1 o.2.2) (I.M.coin o.1.1 o.2.2))
theorem Inst.pair_iff (I : Inst σ) {cut : I.M.Dg → I.M.Dg} (e : ∀ m, I.M.hw m = cut (I.M.h m)) (o) :
    (I.M.CoT o.1 o.2.1 o.2.2 ∨ I.M.CoB o.1 o.2.1 o.2.2) ↔ I.M.Coll I.M.hw (I.pair o) := by
  unfold Inst.pair
  split_ifs with c
  · have := (I.CoT_ex c).choose_spec.1
    exact iff_of_true (Or.inl c) ⟨this.1, by rw [e, e, this.2]⟩
  · exact or_iff_right c
/-- X₀; the states added to D_i, with the share e of ε_i that pays for them; the states that miss the only key. -/
structure Tagd (M : Data σ) where
  X0 : σ.Hs →ₗ[ℂ] σ.Hs
  e : M.Lab → ℕ → ℝ
  Tag : M.U → (M.Pl → M.Col) → ℕ → σ.Bs → Prop
  Miss : M.U → (M.Pl → M.Col) → σ.Bs → Prop
namespace Tagd
variable {M : Data σ} (T : Tagd M) (S : Std M)
structure Hyp (δ : ℝ) : Prop where
  proj : Proj T.X0
  no : ¬ S.o
  δ0 : 0 ≤ δ
  e1 : ∀ Z i, T.e Z i ≤ M.eps Z i
  dens : ∀ Z i f m ρ, ((M.ok Z i ∩ M.B Z i f m ρ).card : ℝ) ≤ (M.eps Z i - T.e Z i) * (M.ok Z i).card
  tag : ∀ u f z t x, ‖pj (fun b => T.Tag u f (M.lvl z) b ∧ M.pt u.1 (M.lvl z) b.1 = z)
    ((S.f z).A t (cell z (avg (M.ok u.2.2 (M.lvl z))) x))‖ ^ 2 ≤ T.e u.2.2 (M.lvl z) * ‖x‖ ^ 2
  miss : ∀ u f x, ‖pj (T.Miss u f) ((1 - T.X0) x)‖ ^ 2 ≤ δ ^ 2 * ‖x‖ ^ 2
  outcome_split : ∀ u f b, M.has u b → (∀ p ∈ M.opens u.1 b, f p = M.col (some (M.val u.1 b p))) →
    M.good u.2.2 f (M.msg u.1 b) (M.coin u.1 b) → (∀ i < M.rd u.2.2, ¬ T.Tag u f i b) →
    M.Coll M.hw (M.Brk u b (M.dec u.2.2 f (M.msg u.1 b) (M.coin u.1 b))) ∨ T.Miss u f b
/-- H gains Π_u X₀ Π_u. -/
def ops : Ops M := { S.ops with E := fun u => pj (M.has u) * T.X0 * pj (M.has u), x := 1 }
variable {T S} {δ e : ℝ} {cm : ℕ → ℝ} (g : T.Hyp S δ) (s : S.Hyp e cm) {r n t lb : ℕ} (h : M.Hyp r n t lb)
include g s h
theorem Hyp.bad (u : M.U) {i : ℕ} (hi : i < M.rd u.2.2) (f : M.Pl → M.Col) (y : σ.Hs) :
    ‖pj (fun b => M.has u b ∧ (M.coin u.1 b i ∈ M.B u.2.2 i f (M.msg u.1 b) (M.coin u.1 b) ∨ T.Tag u f i b)) y‖ ^ 2
      ≤ S.ops.c u.2.2 i * ev (S.ops.F u i) y := by
  set D : σ.Pt × (Fin (i + 1) → M.Msg) → (σ.Pt → σ.Val) → Finset σ.Val := fun x g =>
    M.B u.2.2 i f (fun j => if c : j < i + 1 then x.2 ⟨j, c⟩ else x.2 0) fun j => g (M.low x.1 g j) with hD
  refine (pj_le_sumS univ (fun x b => ((b.2 x.1 ∈ D x b.2 ∨ T.Tag u f i b ∧ M.pt u.1 i b.1 = x.1) ∧ M.site x.1 u.2.2 b) ∧ M.blk u i x b) y fun b k =>
    ⟨(M.pt u.1 i b.1, pf (M.msg u.1) (i + 1) b), mem_univ _, ⟨?_, h.site_pt k.1.1 hi⟩, k.1, rfl, rfl⟩).trans ?_
  · rw [hD]
    simp only
    rw [h.B_loc _ _ _ _ (M.msg u.1 b) _ (M.coin u.1 b) (fun j hj => by rw [dif_pos (by omega)]; rfl)
      fun j hj => by rw [h.low_pt k.1.1 hi j hj]; rfl]
    exact k.2.imp_right fun a => ⟨a, by trivial⟩
  rw [Ops.ev_F, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← pj_mul, Module.End.mul_apply]
  by_cases c : M.lvl x.1 = i
  · obtain ⟨z, w⟩ := x
    obtain rfl : M.lvl z = i := c
    have pb := avg_proj (A := σ.A) z (h.ok_ne u.2.2 (M.lvl z))
    have e0 := sub_nonneg.2 (g.e1 u.2.2 (M.lvl z))
    have k := bad_two (S.f z) (pj_proj (M.site z u.2.2)) pb (pj_proj fun b => b.2 z ∈ D (z, w) b.2 ∧ M.site z u.2.2 b)
      (pj_proj fun b => (T.Tag u f (M.lvl z) b ∧ M.pt u.1 (M.lvl z) b.1 = z) ∧ b.2 z ∉ D (z, w) b.2 ∧ M.site z u.2.2 b)
      (by rw [pj_mul]; exact pj_false fun b k => k.2.2.1 k.1.1)
      (by rw [add_mul, pj_mul_of fun b k => k.2, pj_mul_of fun b k => k.2.2]) (s.τ0 u.2.2 (M.lvl z))
      (ε := M.eps u.2.2 (M.lvl z) - T.e u.2.2 (M.lvl z)) (by rw [sub_add_cancel]; exact s.ε0 _ _)
      (fun j x => ((pj_proj _).le_of (pj_proj fun b : σ.Bs => b.2 z ∈ D (z, w) b.2) (pj_mul_of' fun b k => k.1) _).trans (by
        rw [← Module.End.mul_apply, (s.diag z).pjc (fun g => g z ∈ D (z, w) g) j, Module.End.mul_apply, ((S.f z).uni j).norm]
        exact swap_bound pb (pj_proj _) e0 (dens_ctrl z (h.ok_ne _ _) (D (z, w)) (fun g v => h.B_loc _ _ _ _ _ _ _
          (fun _ _ => rfl) fun j hj => h.low_upd _ _ _ j hj) e0 fun _ => g.dens _ _ _ _ _) x))
      (fun j x => ((pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b k => k.1) _).trans (g.tag u f z j x))
      (pj (M.blk u (M.lvl z) (z, w)) y)
    rw [ev_add, (pj_proj _).ev_eq, (pj_proj _).ev_eq, ev_smul, sub_add_cancel] at k
    refine (pj_le_or (fun b a => by tauto) _).trans (k.trans (mul_le_mul (by simp [Std.ops, g.no]) (s.bounds h z u.2.2 _).1
      (by rw [Frames.ev_filt _ (pj_proj _) pb (s.τ0 _ _)]; exact (ridge_pos (Pos.gram _) (s.τ0 _ _)).nonneg _)
      ((s.ok h).c0 _ _)))
  · rw [pj_false (p := M.blk u i x) fun b k => c (k.2.1 ▸ (h.shown _ _ _ k.1.1 i hi).2.2)]; simp
variable {Φ : FPar} (φ : σ.Hs)
theorem Hyp.cover (u : M.U) : ((T.ops S).eng Φ φ).Cover (δ + δ ^ 2) u := fun tb ent y hy => by
  change pj (M.has u) y = y at hy
  change _ ≤ ev ((T.ops S).H u + ∑ ω ∈ (M.supply u).s, (M.supply u).Vc ω
    - ∑ ω ∈ (M.supply u).s.filter ((M.supply u).full tb), (M.supply u).Vc ω) y + _ + _
  rw [← Finset.sum_filter]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (pj_le_sumS (p := fun b => M.CoT u tb b ∨ M.CoB u tb b) _
    (fun ω b => b = ω) y fun b k => ⟨b, mem_filter.2 ⟨mem_univ _, k⟩, rfl⟩)) le_rfl)
  set f : M.Pl → M.Col := fun p => M.col (tb p) with hf
  have e1 : ev (∑ ω ∈ (M.supply u).s, (M.supply u).Vc ω) y = ‖y‖ ^ 2 := by
    rw [Data.Vc_sum, (pj_proj _).ev_eq, pj_congr (q := M.has u) fun b => by simp [Data.supply], hy]
  rw [ev_sub, ev_add, e1, Data.Vc_sum, (pj_proj _).ev_eq]
  have k1 := pj_le_or (p := fun b => b ∈ (M.supply u).s.filter ((M.supply u).full tb))
    (q := fun b => M.CoT u tb b ∨ M.CoB u tb b) (r := fun b => (∃ i ∈ range (M.rd u.2.2), M.has u b ∧
      (M.coin u.1 b i ∈ M.B u.2.2 i f (M.msg u.1 b) (M.coin u.1 b) ∨ T.Tag u f i b)) ∨ T.Miss u f b)
    (fun b k => by
      obtain ⟨mem, full⟩ := mem_filter.1 k
      have hb : M.has u b := (mem_filter.1 mem).2
      by_contra c
      simp only [not_or, not_exists, not_and] at c
      obtain ⟨⟨c1, c2⟩, c3, c4⟩ := c
      have a : ∀ p ∈ M.opens u.1 b, f p = M.col (some (M.val u.1 b p)) := fun p op => by
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (full p op)
        obtain ⟨ω, a, op', rfl⟩ := ent p v hv
        by_contra ne
        obtain ⟨l, hl, d⟩ := (h.chains u).collide a mem op' op fun e => ne (congrArg M.col (hv.trans (congrArg some e)))
        exact c1 ⟨p, op, _, hv, l, hl, d⟩
      exact (g.outcome_split u f b hb a ⟨h.check _ _ _ _ hb.1 a, fun i hi => (c3 i (mem_range.2 hi) hb).1⟩
        fun i hi => (c3 i (mem_range.2 hi) hb).2).elim c2 c4) y
  have k2 := (pj_le_or (r := T.Miss u f) (fun b k => k) y).trans (add_le_add ((pj_le_sumS (range (M.rd u.2.2)) _ y
    fun b k => k).trans (sum_le_sum fun i hi => g.bad s h u (mem_range.1 hi) f y)) le_rfl)
  have k4 := (LayerBudget.span (pj_proj (T.Miss u f)) g.proj.compl (sq_nonneg δ) (g.miss u f) y).1
  have k5 := (pj_proj (T.Miss u f)).le (T.X0 y)
  rw [sub_sub_cancel, Real.sqrt_sq g.δ0] at k4
  rw [Ops.H, ev_add, show ev ((T.ops S).E u) y = ‖T.X0 y‖ ^ 2 from (ev_sandwich (pj_proj _).sym _ _).trans
    (by rw [hy, g.proj.ev_eq]), show ev ((T.ops S).Fs u) y = ∑ i ∈ range (M.rd u.2.2), S.ops.c u.2.2 i * ev (S.ops.F u i) y from
      (ev_sum _ _ _).trans (sum_congr rfl fun _ _ => ev_smul _ _ _)]
  linarith
theorem Hyp.eng (f : (T.ops S).Fit Φ cm r t) : ((T.ops S).eng Φ φ).Ok (fun _ => M.h) lb Φ.J Φ.ν Φ.ζ := by
  have o := s.ok h
  have x0 : S.ops.x = 0 := if_neg g.no
  have ν1 : 1 + ∑ i ∈ range r, cm i ≤ Φ.ν := f.ν
  have a := o.eng (Φ := Φ) φ h ⟨f.par, by linarith, f.N, f.N'⟩
  refine ⟨fun u => { a.fill u with pos := (g.proj.pos.sandwich (pj_proj _).sym).add (o.Fs_pos u), le := fun y => ?_ }, a.J, a.ζ,
    a.ν, a.mem, fun u v hv => (LinearMap.congr_fun (Commute.add_right (a := pj (M.has u)) ?_ (Commute.sum_right _ _ _
      fun i _ => (Ops.F_comm (P := S.ops) u i).smul_right _)) v).trans (congrArg ((T.ops S).H u) hv), a.invV, a.orth⟩
  · have b := o.H_le h u y
    have c := (g.proj.le (pj (M.has u) y)).trans ((pj_proj _).le y)
    rw [Ops.H, ev_add, o.Ezero u y (s.none g.no u), x0] at b
    refine (ev_add _ _ _).le.trans ((add_le_add ((ev_sandwich (pj_proj _).sym _ _).trans (g.proj.ev_eq _)).le le_rfl).trans ?_)
    change _ + ev (S.ops.Fs u) y ≤ Φ.ν * _
    linarith [mul_le_mul_of_nonneg_right ν1 (sq_nonneg ‖y‖)]
  · show pj _ * (pj _ * _ * pj _) = pj _ * _ * pj _ * pj _
    rw [← mul_assoc, ← mul_assoc, (pj_proj _).idem, mul_assoc _ (pj _) (pj _), (pj_proj _).idem]
end Tagd

/-- One selected form, no read, Cut or Amp.  x bounds the mean of Σ⟨Π_u X₀ Π_u⟩. -/
theorem tagged_form_bound {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {M : Key → Data σ}
    (S : ∀ κ, Std (M κ)) (T : ∀ κ, Tagd (M κ)) (φ : Key → σ.Hs) (u1 : ∀ κ, ‖φ κ‖ ^ 2 = 1) {e δ B x Cd Ch Cf X : ℝ} {cm : ℕ → ℝ}
    {Φ : FPar} {r t lb : ℕ} (h : ∀ κ, (M κ).Hyp r 1 t lb) (s : ∀ κ, (S κ).Hyp e cm) (g : ∀ κ, (T κ).Hyp (S κ) δ)
    (f : ∀ κ, ((T κ).ops (S κ)).Fit Φ cm r t) (f1 : ∀ κ, (S κ).ops.F1 (φ κ) ≤ B)
    (hx : ∑ κ, π κ * ∑ u, ‖(T κ).X0 (pj ((M κ).occ u) (φ κ))‖ ^ 2 ≤ x)
    (a : AdvIn π (fun κ => ⟨M κ, (S κ).ops, φ κ⟩) cm r 1 Cd Ch)
    (c : AdvRun π (fun κ => ⟨M κ, (T κ).ops (S κ), φ κ⟩) Φ lb (fun κ => Inst.plain ⟨M κ, (T κ).ops (S κ), φ κ⟩ Φ 1) Cf X) :
    (∀ κ, (grid Φ.J lb ((((T κ).ops (S κ)).eng Φ (φ κ)).game (Inst.plain ⟨M κ, (T κ).ops (S κ), φ κ⟩ Φ 1))).Valid (M κ).h) ∧
    ∑ κ, π κ * ‖pj (fun b => ∃ u, (M κ).occ u b) (φ κ)‖ ^ 2
      ≤ B + ∑ i ∈ range r, cm i * (Cd + i * Ch) + x + Φ.ζ + (Φ.J / 2 * (lb * Cf) + X) + (δ + δ ^ 2) := by
  have o : ∀ κ, Inst.Ok ⟨M κ, (S κ).ops, φ κ⟩ cm Φ r 1 t lb 0 := fun κ => ⟨h κ, (s κ).ok (h κ),
    ⟨(f κ).par, le_trans (add_le_add ((if_neg (g κ).no).trans_le one_pos.le) le_rfl) (f κ).ν, (f κ).N, (f κ).N'⟩, u1 κ,
    (if_neg (g κ).no).le, (s κ).sy⟩
  refine ⟨fun κ => grid_valid (Eng.game_valid ((g κ).eng (s κ) (h κ) _ (f κ)) (by
    have := (o κ).plain_wt one_pos; rw [Nat.cast_one] at this; exact this)), ?_⟩
  have k : ∀ κ, ‖pj (fun b => ∃ u, (M κ).occ u b) (φ κ)‖ ^ 2 ≤ (S κ).ops.Gam (φ κ)
      + ∑ u, ‖(T κ).X0 (pj ((M κ).occ u) (φ κ))‖ ^ 2 + (((T κ).ops (S κ)).eng Φ (φ κ)).hash
        (Inst.plain ⟨M κ, (T κ).ops (S κ), φ κ⟩ Φ 1) lb Φ.J 1 + (Φ.ζ + (δ + δ ^ 2)) := fun κ => by
    have d0 := (g κ).δ0
    have w : ∑ u, ‖(((T κ).ops (S κ)).eng Φ (φ κ)).ψ u‖ ^ 2 ≤ 1 := (o κ).wt.trans_eq Nat.cast_one
    have p := Eng.plain ((g κ).eng (s κ) (h κ) _ (f κ)) (by positivity) (f κ).par.ζ0.le (Θ := fun _ => True)
      (fun u _ => (g κ).cover (s κ) (h κ) _ u) one_pos w
    have q := Ops.p_le (P := (T κ).ops (S κ)) (Φ := Φ) (φ κ) fun _ => True
    have e : (((T κ).ops (S κ)).eng Φ (φ κ)).en (fun _ => True)
        = (S κ).ops.Gam (φ κ) + ∑ u, ‖(T κ).X0 (pj ((M κ).occ u) (φ κ))‖ ^ 2 := by
      rw [add_comm, Ops.Gam, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => (if_pos trivial).trans ((ev_add _ _ _).trans (congrArg (· + _) ?_))
      refine (ev_sandwich (pj_proj _).sym _ _).trans (((g κ).proj.ev_eq _).trans ?_)
      exact congrArg (‖(T κ).X0 ·‖ ^ 2) (LinearMap.congr_fun (pj_mul_of' (p := (M κ).occ u) fun b k => k.1) (φ κ))
    simp only [true_and, Eng.b, if_true] at p q
    have := mul_le_mul_of_nonneg_left w (show 0 ≤ δ + δ ^ 2 by positivity)
    rw [e] at p; simp only [Inst.plain]; linarith
  have l := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (k κ) (π0 κ)
  have m := gam_mean o π0 π1 one_pos f1 a
  have n := c.hash
  simp only [mul_add (π _), sum_add_distrib, ← sum_mul, π1, one_mul, Nat.cast_one] at l m n
  linarith
/-- The mean of Σ⟨Π_u X₀ Π_u⟩.  X₀ keeps the blocks β and kills φ; off the blocks in two, the label is constant on C. -/
theorem x0_mean {B U J : Type} [Fintype B] [Fintype U] [Fintype J] {X0 : Reg B ℂ →ₗ[ℂ] Reg B ℂ} (p : Proj X0) (β : B → J)
    (c : ∀ j, Commute (pj fun b => β b = j) X0) {φ : Reg B ℂ} (z : X0 φ = 0) (occ : U → B → Prop)
    (d : ∀ u u' b, occ u b → occ u' b → u = u') (two : J → Prop) (C : B → Prop)
    (k : ∀ u b b', β b = β b' → C b → C b' → occ u b → occ u b') :
    ∑ u, ‖X0 (pj (occ u) φ)‖ ^ 2 ≤ ‖pj (fun b => two (β b)) φ‖ ^ 2 + 2 * ‖pj (fun b => ¬ two (β b) ∧ ¬ C b) φ‖ ^ 2 := by
  rw [sum_congr rfl fun u _ => (pj_parts β _).symm, ← pj_parts β (pj _ φ), ← pj_parts β (pj (fun b => ¬ _ ∧ _) φ), sum_comm,
    mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have c1 : ∀ x, pj (fun b => β b = j) (X0 x) = X0 (pj (fun b => β b = j) x) := LinearMap.congr_fun (c j).eq
  have c2 : ∀ q x, pj (fun b => β b = j) (pj q x) = pj q (pj (fun b => β b = j) x) := fun q => LinearMap.congr_fun (pj_comm _ q)
  have z' : X0 (pj (fun b => β b = j) φ) = 0 := by rw [← c1, z, map_zero]
  have s : ∀ b, pj (fun b => β b = j) φ b ≠ 0 → β b = j := pj_fix_iff.1 ((pj_proj _).ap _)
  simp only [c1, c2]
  generalize pj (fun b => β b = j) φ = ψ at z' s
  by_cases t : two j
  · rw [pj_fix_iff.2 fun b hb => (s b hb).symm ▸ t]
    exact ((sum_le_sum fun u _ => p.le _).trans ((pj_orth d).sum_le _ _)).trans (le_add_of_nonneg_right (by positivity))
  rw [pj_supp (p := fun b => ¬ two (β b) ∧ ¬ C b) (q := fun b => ¬ C b) fun b hb => and_iff_right (by rwa [s b hb])]
  refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
  have a : ∀ u, (¬ ∃ b, β b = j ∧ C b ∧ occ u b) → ‖X0 (pj (occ u) ψ)‖ ^ 2 ≤ ‖pj (occ u) (pj (fun b => ¬ C b) ψ)‖ ^ 2 :=
    fun u n => (p.le _).trans_eq (by
      rw [← Module.End.mul_apply, pj_mul, pj_supp (p := occ u) fun b hb => (and_iff_left_of_imp fun o e => n ⟨b, s b hb, e, o⟩).symm])
  have o := fun S => (pj_orth d).sum_le S (pj (fun b => ¬ C b) ψ)
  by_cases e : ∃ u b, β b = j ∧ C b ∧ occ u b
  · obtain ⟨u, b, b1, b2, b3⟩ := e
    rw [← add_sum_erase _ _ (mem_univ u), two_mul]
    refine add_le_add ?_ ((sum_le_sum fun u' h => a u' fun ⟨b', e1, e2, e3⟩ =>
      (mem_erase.1 h).1 (d _ _ b (k _ _ _ (e1.trans b1.symm) e2 b2 e3) b3)).trans (o _))
    rw [← norm_neg, ← zero_sub, ← z', ← map_sub, show ψ - pj (occ u) ψ = pj (fun b => ¬ occ u b) ψ by rw [pj_not]; rfl,
      pj_supp (q := fun b => ¬ occ u b ∧ ¬ C b) fun b' hb => (and_iff_left_of_imp fun n e =>
        n (k _ _ _ (b1.trans (s b' hb).symm) b2 e b3)).symm]
    exact (p.le _).trans ((pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b h => h.2) _)
  · exact ((sum_le_sum fun u _ => a u fun n => e ⟨u, n⟩).trans (o _)).trans (by linarith [sq_nonneg ‖pj (fun b => ¬ C b) ψ‖])

end QueryEngine
