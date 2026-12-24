import Hiding.LevelStep
import Hiding.Start
/-! Steps (1) and (2) of the proof of Theorem 16. -/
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
def upd (s : Fin (S.l + 1)) (g : S.Rec) (x : Pt → Option Y) : S.Rec := (g.1, g.2.1, g.2.2.1, g.2.2.2.1, Function.update g.2.2.2.2 s x)
lemma sum_upd (s) (ψ : S.Rec → ℝ) : ∑ g, ψ g = ∑ g ∈ univ.filter (fun g : S.Rec => g.2.2.2.2 s = fun _ => none), ∑ x, ψ (upd S s g x) := by
  rw [← sum_product']
  refine sum_nbij' (fun g => (upd S s g fun _ => none, g.2.2.2.2 s)) (fun x => upd S s x.1 x.2) (by simp [upd]) (by simp) (by simp [upd]) ?_ (by simp [upd])
  rintro ⟨g, x⟩ h
  have := (mem_filter.1 (mem_product.1 h).1).2
  simp only [upd, Function.update_idem, Function.update_self, Prod.mk.injEq, and_true]
  rw [← this, Function.update_eq_self]
lemma part2 (hu : Sm S.π none j u) (hn : j + S.w ≤ n) (room : n ≤ S.π.n0) (η0 : 0 ≤ η) (t) :
    ∑ g, nn (mid S r t g u - S.levOp (t + 1) r g u) ≤ 4 * (n * η * (Fintype.card (Non × Ω1 × Ω2) * nn u)) := by
  have pp : ∀ g (T : Fin (S.l + 1) → Prop) f, pre S r (t + 1) (Pr S t) T g f ↔ pre S r t (Pr S t) T g f := fun g T f =>
    and_congr_right fun _ => forall_congr' fun k => imp_congr_left (and_congr_right fun p => by simp [pr_not S p le_rfl, pr_not S p (Nat.le_succ t)])
  by_cases l : t < S.l
  swap
  · rw [sum_eq_zero fun g _ => ?_]
    · have := nn0 u; positivity
    have tm : Tm S (t + 1) = Tm S t := funext fun i => propext (by have := i.2; unfold Tm; omega)
    rw [lev_eq S r (t := t) le_rfl, mid, w0, w0, tm, ccongr S (pp g _), ccongr S (Q := late S r t (t + 1) g) (Q' := late S r (t + 1) (t + 1) g)
      fun f => and_congr_left fun _ => forall_congr' fun i => imp_congr_left (by have := i.2; omega), sub_self]
    simp [nn]
  let s : Fin (S.l + 1) := ⟨t + 1, by omega⟩
  let cn := canon S (t + 1) (Pr S t) (Tm S (t + 1))
  let Jg := fun g : S.Rec => S.J r s (S.L.rho g.2.2.2.1) g.2.1
  let Xg := fun g : S.Rec => cs S r g (S.lv (t + 1) g.2.2.2.1)
  let y := fun g : S.Rec => ten (w0 S r t t g u) fun _ => S.spare (S.dat r g) g.2.2.2.1 g.1 (S.lv (t + 1) g.2.2.2.1)
  let E := fun (g : S.Rec) (x : Pt → Option Y) => act (fun _ _ => exch (Xg g)) (S.calls (fun f => S.tb (Jg g) f = x) (y g)) -
    S.calls (fun f => S.tb (Jg g) f = x) (act (fun _ _ => exch (Xg g)) (y g))
  have stab : ∀ g g' : S.Rec, g.1 = g'.1 → g.2.1 = g'.2.1 → g.2.2.1 = g'.2.2.1 →
      (∀ k, S.lv (t + 1) g.2.2.2.1 k ∨ Pr S t k → g.2.2.2.1 k = g'.2.2.2.1 k) → (∀ i, Tm S t i → g.2.2.2.2 i = g'.2.2.2.2 i) →
      Jg g = Jg g' ∧ Xg g = Xg g' ∧ y g = y g' := fun g g' e1 e2 e3 ev eh => by
    have er : ∀ j, S.L.cell j → (S.st j).1 < t + 1 → S.L.rho g.2.2.2.1 j = S.L.rho g'.2.2.2.1 j := fun j c x => rho_eq S (ev j (.inl (.inl ⟨c, x⟩)))
    have pe := fun k x => pn_eq S r (t := t) e1 e2 e3 (fun k x => ev k (x.imp_left (lv_mono S))) eh k (.inl ⟨l, x⟩)
    refine ⟨by simp only [Jg, e2]; exact S.J_early r s _ _ _ er, ?_, ?_⟩
    · simp only [Xg, ← lv_eq S er]; exact cells_eq S r pe
    · simp only [y, ← lv_eq S er, spare_eq S r pe fun k x => ev k (.inl x)]
      obtain ⟨n, a, b, v, h⟩ := g
      obtain ⟨n', a', b', v', h'⟩ := g'
      obtain rfl : a = a' := e2
      rw [w0, w0, pre_eq S r le_rfl (fun _ => e3) (fun j c x => er j c (by omega)) (fun k x => ev k (.inr x)) eh]
  have ow : ∀ g, S.calls (fun f => S.tb (Jg g) f = g.2.2.2.2 s) (w0 S r t t g u) = w0 S r t (t + 1) g u := fun g => by
    rw [w0, cc, w0, ccongr S (pp g _)]
    refine ccongr S (fun f => ⟨fun x => ⟨fun i c => ?_, x.2.2⟩, fun x => ⟨x.1 s le_rfl, fun i c => x.1 i (c.trans (Nat.le_succ t)), x.2⟩⟩) _
    rcases Nat.eq_or_lt_of_le c with e | e
    · obtain rfl : i = s := Fin.ext e
      exact x.1
    · exact x.2.1 i (Nat.lt_succ_iff.1 e)
  have df : ∀ g, nn (mid S r t g u - S.levOp (t + 1) r g u) = nn (S.calls (late S r (t + 1) (t + 1) g) (E (cn g) ((cn g).2.2.2.2 s))) := fun g => by
    obtain ⟨a, b, c⟩ := stab g (cn g) rfl rfl rfl (fun k x => (if_pos x).symm) fun i x => (if_pos (x.trans (Nat.le_succ t))).symm
    rw [nn_sub_comm, show (cn g).2.2.2.2 s = g.2.2.2.2 s from if_pos le_rfl]
    simp only [E, ← a, ← b, ← c]
    rw [lev_eq S r (t := t) le_rfl, csub, cc, cten, ow, mid]
    congr 2
    refine ccongr S (fun f => ⟨fun x => ⟨⟨fun i c => x.1 i (by omega), x.2⟩, x.1 s (Nat.lt_succ_self t)⟩, fun x => ⟨fun i c => ?_, x.1.2⟩⟩) _
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt c) with e | e
    · obtain rfl : i = s := Fin.ext e.symm
      exact x.2
    · exact x.1.1 i e
  simp only [df]
  refine (tail_sum _ cn (canon_idem S _ _ _) (fun f g g' a b c => late_uq S r f g g' a b c rfl) fun g => E g (g.2.2.2.2 s)).trans ?_
  have tinv : ∀ J f g, g ∈ S.π.van J → S.tb J (f + g) = S.tb J f := fun J f g a => funext fun z => by
    simp only [Zk.tb]; split_ifs with c
    · rw [LinearMap.add_apply, (S.van_iff _ _).1 a z c, add_zero]
    · rfl
  have k := finish S (n := n) (hid_cells S r η0 l (Nat.le_succ t) (fun g => S.lv (t + 1) g.2.2.2.1) (fun k => S.L.cell k ∧ (S.st k).1 < t + 1)
    (fun g k => by simp [Zk.lv, show ¬ S.l + S.ht k < t + 1 by omega]) (fun k x => ⟨x.1, x.2.le⟩) fun ρ a Q => (S.J r s ρ a, S.calls Q u))
    (cw0 S _ _ _) η0 Prod.snd (fun k x => met S.π some none k.1 x.1) fun g x z => by
      have := met_card (Q := fun f => S.tb (Jg g) f = g.2.2.2.2 s) (J := Jg g) (k := S.π.iota * S.q) (fun f f' a b => (tinv _ f f' a).trans b)
        (sm_pre S r hu (hn.trans room) t (Pr S t) (Tm S t) g) (Nat.mul_le_mul_left _ (S.J_card ..)) (by unfold Zk.w at hn; omega) x
        (fun e => z ((congrFun (ow g) x).symm.trans e))
      exact this.trans (by unfold Zk.w at hn; omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left (norm S r _ _ _ u) (by positivity))) (by norm_num))
  rw [sum_upd S s, sum_upd S s fun g => cw S _ _ _ g * _, mul_sum]
  refine sum_le_sum fun g _ => ?_
  have su := fun x => stab g (upd S s g x) rfl rfl rfl (fun _ _ => rfl) fun i c => (Function.update_of_ne (fun e : i = s => by
    subst e; exact absurd c (Nat.not_succ_le_self t)) _ _).symm
  have cu : ∀ x, cn (upd S s g x) = upd S s g x ↔ cn g = g := fun x => by
    simp only [cn, canon_fix, upd]
    exact and_congr_right fun _ => forall₂_congr fun i c => by rw [Function.update_of_ne fun e : i = s => c (e ▸ le_rfl)]
  have us : ∀ x, (upd S s g x).2.2.2.2 s = x := fun x => Function.update_self ..
  simp only [cw, ← w0.eq_1, ← ow, us, show ∀ x, canon S (t + 1) (Pr S t) (Tm S (t + 1)) (upd S s g x) = upd S s g x ↔ cn g = g from cu, cu]
  split_ifs
  swap; · simp
  have := calls_one (π := S.π) (a := none) (S.tb (Jg g)) (fun _ => Jg g) (fun f f' a => tinv _ f f' a) (acts_exch (Xg g)) (none_cells S) (y g)
  simp only [inter_univ] at this
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (this.trans (le_of_eq (congrArg _ (sum_congr rfl fun x _ => ?_))))
  · simp only [E, ← (su x).1, ← (su x).2.1, ← (su x).2.2]; rfl
  · rw [(su x).1, (su x).2.1, (su x).2.2, ← Zk.calls, cten, cut_ten fun c _ => ∃ i ∈ Xg (upd S s g x), i ∈ met S.π some none (Jg (upd S s g x)) c,
      nn_ten', nn_spare, mul_comm]
    rfl
lemma chain (hu : Sm S.π none j u) (hn : j + S.w ≤ n) (room : n ≤ S.π.n0) (η0 : 0 ≤ η) (t) :
    nf (fun g => S.levOp 0 r g u - S.levOp t r g u) ≤ t * (4 * √(n * η)) * √(Fintype.card (Non × Ω1 × Ω2) * nn u) := by
  induction t with
  | zero => simp [nf, nn]
  | succ t ih =>
    have p := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Non × Ω1 × Ω2))) (nn0 u)
    have a := nf_le_two (by positivity) p (part1 S r hu hn room η0 t)
    have b := nf_le_two (by positivity) p (part2 S r hu hn room η0 t)
    refine le_trans (le_of_eq ?_) ((nf_add _ _).trans ((add_le_add ih ((nf_add _ _).trans (add_le_add a b))).trans_eq (by push_cast; ring)))
    congr 1; funext g; abel
end Lv
end QueryPcd
