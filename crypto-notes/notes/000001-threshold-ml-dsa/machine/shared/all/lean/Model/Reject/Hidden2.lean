import Model.Reject.Hidden1
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

noncomputable def cs : Nat → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => 87
  | _ => -152
noncomputable def Xc (ν : Nat → Int) (j : Nat) (c : ℝ) (x : Nat → Int) : ℝ :=
  exp (-(c * ipb j (xh x) (dh ν)) - r2 * (c * c) * ipb j (dh ν) (dh ν) / 2)
noncomputable def Mc (ν : Nat → Int) (j : Nat) (c : ℝ) (y : Nat → ℝ) : ℝ :=
  exp (-(c * ipb j y (dh ν)) - c * c * ipb j (dh ν) (dh ν) / 2)
noncomputable def cX (ν : Nat → Int) (α : Nat → Nat → ℝ) (j : Nat) (x : Nat → Int) : ℝ := sumTo 5 (fun t => α j t * Xc ν j (cs t) x)
noncomputable def cM (ν : Nat → Int) (α : Nat → Nat → ℝ) (j : Nat) (y : Nat → ℝ) : ℝ := sumTo 5 (fun t => α j t * Mc ν j (cs t) y)
noncomputable def LH (h : ℝ) (K : Nat) (ν : Nat → Int) (b : Nat → Bool) (s : Nat → ℝ) (α : Nat → Nat → ℝ) (y : Nat → ℝ) : ℝ :=
  blockR (fun x => prodTo 4 (fun j => if b j then s j * Kb h K j y (xh x) else cX ν α j x))
noncomputable def Om (ν : Nat → Int) (b : Nat → Bool) (s : Nat → ℝ) (α : Nat → Nat → ℝ) (y : Nat → ℝ) : ℝ :=
  prodTo 4 (fun j => if b j then s j else cM ν α j y)
noncomputable def om1 (b : Nat → Bool) (s : Nat → ℝ) (α : Nat → Nat → ℝ) : ℝ :=
  prodTo 4 (fun j => if b j then s j else sumTo 5 (α j))
noncomputable def om2 (ν : Nat → Int) (b : Nat → Bool) (s : Nat → ℝ) (α : Nat → Nat → ℝ) : ℝ :=
  prodTo 4 (fun j => if b j then s j * s j else
    sumTo 5 (fun t => sumTo 5 (fun t' => α j t * α j t' * exp (cs t * cs t' * ipb j (dh ν) (dh ν)))))
def Small (s : Nat → ℝ) (α : Nat → Nat → ℝ) : Prop := ∀ j, j < 4 → ab (s j) ≤ 10 ∧ ∀ t, t < 5 → ab (α j t) ≤ 10

theorem exp_tht (ν : Nat → Int) (j : Nat) (c : ℝ) (x : Nat → Int) :
    exp (c * tht ν j x) = exp (r2 * (c * (c - 1)) * ipb j (dh ν) (dh ν) / 2) * Xc ν j c x := by
  rw [Xc, ← exp_add, tht]; congr 1; grind
theorem Xc_zero (ν : Nat → Int) (j : Nat) (x : Nat → Int) : Xc ν j 0 x = 1 := by
  rw [Xc, ← exp_zero]; congr 1; grind
theorem LL_eq_Kb (h : ℝ) (K : Nat) (y : Nat → ℝ) :
    LL h K y = blockR (fun x => prodTo 4 (fun j => Kb h K j y (xh x))) := by
  unfold LL; congr 1; funext x
  exact prodTo_mul_index 4 2816 _

namespace HidAux
open ModelAux

theorem cs_bound (t : Nat) : -152 ≤ cs t ∧ cs t ≤ 152 := by
  unfold cs; split <;> constructor <;> grind

noncomputable def X1 (c x d : ℝ) : ℝ := exp (-(c * d) * x + -(r2 * (c * c) * (d * d) / 2))
noncomputable def M1 (c d y : ℝ) : ℝ := exp (-(c * d) * y + -(c * c * (d * d) / 2))

theorem Xc_prod (ν : Nat → Int) (j : Nat) (c : ℝ) (x : Nat → Int) :
    Xc ν j c x = prodTo 2816 (fun t => X1 c (x1 (x (2816 * j + t))) (d1 (ν (2816 * j + t)))) := by
  unfold X1
  rw [prodTo_exp, Xc, sumTo_add, ipb, ipb, ← sumTo_mul_left, ← sumTo_neg, ← sumTo_mul_left, Field.div_eq_mul_inv,
    ← sumTo_mul_right, ← sumTo_sub, ← sumTo_add]
  congr 1; apply sumTo_congr; intro t _
  show -(c * (x1 _ * d1 _)) - r2 * (c * c) * (d1 _ * d1 _) * 2⁻¹ = _
  grind

theorem Mc_prod (ν : Nat → Int) (j : Nat) (c : ℝ) (y : Nat → ℝ) :
    Mc ν j c y = prodTo 2816 (fun t => M1 c (d1 (ν (2816 * j + t))) (y (2816 * j + t))) := by
  unfold M1
  rw [prodTo_exp, Mc, sumTo_add, ipb, ipb, ← sumTo_mul_left, ← sumTo_neg, ← sumTo_mul_left, Field.div_eq_mul_inv,
    ← sumTo_mul_right, ← sumTo_sub, ← sumTo_add]
  congr 1; apply sumTo_congr; intro t _
  show -(c * (y _ * d1 _)) - c * c * (d1 _ * d1 _) * 2⁻¹ = _
  grind

theorem exp_ipb (ν : Nat → Int) (j : Nat) (c : ℝ) : exp (c * ipb j (dh ν) (dh ν))
    = prodTo 2816 (fun t => exp (c * (d1 (ν (2816 * j + t)) * d1 (ν (2816 * j + t))))) := by
  rw [prodTo_exp, sumTo_mul_left]; rfl

theorem X1_le {c x d : ℝ} (hc : -152 ≤ c ∧ c ≤ 152) (hx : -552 ≤ x ∧ x ≤ 552) (hd : -1 ≤ d ∧ d ≤ 1) :
    0 ≤ X1 c x d ∧ X1 c x d ≤ exp 90000 := by
  refine ⟨Std.le_of_lt (exp_pos _), exp_le_exp ?_⟩
  have a := Exp.mul_le_of_abs (x := c) (y := d) hc.1 hc.2 hd.1 hd.2
  have a' := Exp.mul_le_of_abs (x := -c) (y := d) (a := 152) (by grind) (by grind) hd.1 hd.2
  have b := Exp.mul_le_of_abs (x := -(c * d)) (y := x) (a := 152) (by grind) (by grind) hx.1 hx.2
  have e := mul_nonneg' (sq_nn c) (sq_nn d)
  unfold r2; grind

structure Good (h : ℝ) (K : Nat) (e C : ℝ) : Prop where
  pos : 0 < h
  ck : cK h K ≤ C
  kx : ∀ x : Int, x.natAbs ≤ 381207552 → ∀ ν : Int, ν.natAbs ≤ 40000 → ∀ t, t < 5 →
    ab (E1 h K (fun a => ker h K (h * (a : ℝ)) (x1 x) * M1 (cs t) (d1 ν) (h * (a : ℝ))) - X1 (cs t) (x1 x) (d1 ν))
      ≤ e * X1 (cs t) (x1 x) (d1 ν)
  mm : ∀ ν : Int, ν.natAbs ≤ 40000 → ∀ t, t < 5 → ∀ t', t' < 5 →
    ab (E1 h K (fun a => M1 (cs t) (d1 ν) (h * (a : ℝ)) * M1 (cs t') (d1 ν) (h * (a : ℝ))) - exp (cs t * cs t' * (d1 ν * d1 ν)))
      ≤ e * exp (cs t * cs t' * (d1 ν * d1 ν))

theorem ev_good (g : GSeq) : ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, 0 < e → Ev (fun N => Good (g.h N) (g.K N) e C) := by
  obtain ⟨C, hC, h⟩ := ev_cK g
  refine ⟨C, hC, fun e he => ?_⟩
  have a := ev_forall_int 381207552 (fun x _ => ev_forall_int 40000 (fun ν _ => ev_forall_lt 5 (fun t _ =>
    ev_rel (L := X1 (cs t) (x1 x) (d1 ν)) (lim_fun (lim_ker_exp g (x1 x) (-(cs t * d1 ν)) (-(cs t * cs t * (d1 ν * d1 ν) / 2)))
      (fun _ => rfl) (by unfold X1; congr 1; unfold r2 bb; grind)) (exp_pos _) he)))
  have b := ev_forall_int 40000 (fun ν _ => ev_forall_lt 5 (fun t _ => ev_forall_lt 5 (fun t' _ =>
    ev_rel (L := exp (cs t * cs t' * (d1 ν * d1 ν)))
      (x := fun N => E1 (g.h N) (g.K N) (fun a => M1 (cs t) (d1 ν) (g.h N * (a : ℝ)) * M1 (cs t') (d1 ν) (g.h N * (a : ℝ))))
      (lim_fun (lim_plain_exp g (-((cs t + cs t') * d1 ν)) (-((cs t * cs t + cs t' * cs t') * (d1 ν * d1 ν) / 2)))
      (fun _ => by congr 1; funext a; unfold M1; rw [← exp_add]; congr 1; grind) (by congr 1; grind)) (exp_pos _) he)))
  exact ((h.and a).and b).mono (fun N hN => ⟨g.pos N, hN.1.1, hN.1.2, hN.2⟩)

theorem EA_four (h : ℝ) (K : Nat) (H : Nat → (Nat → Int) → ℝ) (hH : ∀ j z z', (∀ t, t < 2816 → z t = z' t) → H j z = H j z') :
    EA h K 𝐧 (fun k => prodTo 4 (fun j => H j (fun t => k (2816 * j + t)))) = prodTo 4 (fun j => EA h K 2816 (H j)) :=
  vecE_blocks (mean_E1 h K).toLinExp 0 4 2816 H hH

theorem EA_prod (h : ℝ) (K n : Nat) (f : Nat → Int → ℝ) :
    EA h K n (fun k => prodTo n (fun i => f i (k i))) = prodTo n (fun i => E1 h K (f i)) :=
  vecE_prod (mean_E1 h K).toLinExp 0 n f

noncomputable def Hk (h : ℝ) (K : Nat) (ν x : Nat → Int) (α : Nat → Nat → ℝ) (j : Nat) (z : Nat → Int) : ℝ :=
  sumTo 5 (fun t => α j t * prodTo 2816 (fun u =>
    ker h K (h * (z u : ℝ)) (x1 (x (2816 * j + u))) * M1 (cs t) (d1 (ν (2816 * j + u))) (h * (z u : ℝ))))
noncomputable def Hm (h : ℝ) (ν : Nat → Int) (α β : Nat → Nat → ℝ) (j : Nat) (z : Nat → Int) : ℝ :=
  sumTo 5 (fun t => α j t * sumTo 5 (fun t' => β j t' * prodTo 2816 (fun u =>
    M1 (cs t) (d1 (ν (2816 * j + u))) (h * (z u : ℝ)) * M1 (cs t') (d1 (ν (2816 * j + u))) (h * (z u : ℝ)))))

theorem Hk_eq (h : ℝ) (K : Nat) (ν x : Nat → Int) (α : Nat → Nat → ℝ) (j : Nat) (k : Nat → Int) :
    Kb h K j (pt h k) (xh x) * cM ν α j (pt h k) = Hk h K ν x α j (fun t => k (2816 * j + t)) := by
  rw [cM, ← sumTo_mul_left, Hk]
  apply sumTo_congr; intro t _
  rw [Mc_prod, prodTo_mul, Kb]
  show prodTo 2816 _ * (_ * prodTo 2816 _) = _ * (prodTo 2816 _ * prodTo 2816 _)
  unfold pt xh x1
  grind

theorem Hm_eq (h : ℝ) (ν : Nat → Int) (α β : Nat → Nat → ℝ) (j : Nat) (k : Nat → Int) :
    cM ν α j (pt h k) * cM ν β j (pt h k) = Hm h ν α β j (fun t => k (2816 * j + t)) := by
  rw [cM, ← sumTo_mul_right, Hm]
  apply sumTo_congr; intro t _
  rw [cM, Semiring.mul_assoc, ← sumTo_mul_left]
  congr 1
  apply sumTo_congr; intro t' _
  rw [Mc_prod, Mc_prod, prodTo_mul]
  unfold pt
  grind

structure Pw (e e' : ℝ) : Prop where
  le : (1 + e) ^ 2816 - 1 ≤ e'
@[irreducible] noncomputable def pw (a : ℝ) : ℝ := a ^ 2816
theorem pw_nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ pw a := by unfold pw; exact pow_nonneg' h _
theorem prod_le_pw (f : Nat → ℝ) {C : ℝ} (h : ∀ i, i < 2816 → 0 ≤ f i ∧ f i ≤ C) : prodTo 2816 f ≤ pw C := by
  unfold pw; exact prod_le_pow 2816 f h

variable {h e e' C : ℝ} {K : Nat} {ν x : Nat → Int} {α β : Nat → Nat → ℝ}

theorem EA_Hk (hg : Good h K e C) (he : 0 ≤ e) (he' : Pw e e') (hν : Adm ν) (hx : Bdd 𝐧 381207552 x)
    (α : Nat → Nat → ℝ) (j : Nat) :
    ab (EA h K 2816 (Hk h K ν x α j) - cX ν α j x) ≤ e' * sumTo 5 (fun t => ab (α j t) * Xc ν j (cs t) x) ∧
    ab (cX ν α j x) ≤ sumTo 5 (fun t => ab (α j t) * Xc ν j (cs t) x) := by
  have lin := (mean_EA h K 2816).toLinExp
  unfold Hk
  rw [lin_sumTo lin, sumTo_congr (fun t _ => lin.smul (α j t) _), cX]
  apply sum_rel 5 (α j) _ (fun t => Xc ν j (cs t) x) (fun _ _ => Std.le_of_lt (exp_pos _))
  intro t ht
  rw [EA_prod h K 2816 (fun u a => ker h K (h * (a : ℝ)) (x1 (x (2816 * j + u))) * M1 (cs t) (d1 (ν (2816 * j + u))) (h * (a : ℝ))),
    Xc_prod]
  exact prod_rel 2816 _ _ he he'.le (fun _ _ => Std.le_of_lt (exp_pos _)) (fun u _ => hg.kx _ (hx.2 _) _ (hν.1.2 _) t ht)

theorem EA_Hm (hg : Good h K e C) (he : 0 ≤ e) (he' : Pw e e') (hν : Adm ν) (α β : Nat → Nat → ℝ) (j : Nat) :
    let Y := fun t t' => exp (cs t * cs t' * ipb j (dh ν) (dh ν))
    ab (EA h K 2816 (Hm h ν α β j) - sumTo 5 (fun t => α j t * sumTo 5 (fun t' => β j t' * Y t t')))
      ≤ e' * sumTo 5 (fun t => ab (α j t) * sumTo 5 (fun t' => ab (β j t') * Y t t')) ∧
    ab (sumTo 5 (fun t => α j t * sumTo 5 (fun t' => β j t' * Y t t')))
      ≤ sumTo 5 (fun t => ab (α j t) * sumTo 5 (fun t' => ab (β j t') * Y t t')) := by
  intro Y
  have lin := (mean_EA h K 2816).toLinExp
  have inner : ∀ t, t < 5 → ab (EA h K 2816 (fun z => sumTo 5 (fun t' => β j t' * prodTo 2816 (fun u =>
      M1 (cs t) (d1 (ν (2816 * j + u))) (h * (z u : ℝ)) * M1 (cs t') (d1 (ν (2816 * j + u))) (h * (z u : ℝ)))))
      - sumTo 5 (fun t' => β j t' * Y t t')) ≤ e' * sumTo 5 (fun t' => ab (β j t') * Y t t') ∧
      ab (sumTo 5 (fun t' => β j t' * Y t t')) ≤ sumTo 5 (fun t' => ab (β j t') * Y t t') := fun t ht => by
    rw [lin_sumTo lin, sumTo_congr (fun t _ => lin.smul (β j t) _)]
    apply sum_rel 5 (β j) _ (Y t) (fun _ _ => Std.le_of_lt (exp_pos _))
    intro t' ht'
    rw [EA_prod h K 2816 (fun u a => M1 (cs t) (d1 (ν (2816 * j + u))) (h * (a : ℝ)) * M1 (cs t') (d1 (ν (2816 * j + u))) (h * (a : ℝ)))]
    show ab (_ - exp _) ≤ _ * exp _
    rw [exp_ipb]
    exact prod_rel 2816 _ _ he he'.le (fun _ _ => Std.le_of_lt (exp_pos _)) (fun u _ => hg.mm _ (hν.1.2 _) t ht t' ht')
  unfold Hm
  rw [lin_sumTo lin, sumTo_congr (fun t _ => lin.smul (α j t) _)]
  constructor
  · rw [← sumTo_sub, ← sumTo_mul_left]
    refine Std.le_trans (ab_sumTo _ _) (sumTo_le (fun t ht => ?_))
    have := mul_le_left (ab_nonneg (α j t)) (inner t ht).1
    rw [← ab_mul] at this
    have e1 : ∀ a b c : ℝ, a * b - a * c = a * (b - c) := fun a b c => by grind
    have e2 : ∀ a b c : ℝ, a * (b * c) = b * (a * c) := fun a b c => by grind
    rw [e1, e2 e']; exact this
  · refine Std.le_trans (ab_sumTo _ _) (sumTo_le (fun t ht => ?_))
    rw [ab_mul]; exact mul_le_left (ab_nonneg _) (inner t ht).2

theorem ab_blockR {F G : (Nat → Int) → ℝ} {c : ℝ} (h : ∀ x, Bdd 𝐧 381207552 x → ab (F x - G x) ≤ c) :
    ab (blockR F - blockR G) ≤ c := by
  rw [← mean_block.sub]
  have a := blockR_mono (F := fun x => F x - G x) (G := fun _ => c) (fun x hx => Std.le_trans (le_ab _).1 (h x hx))
  have b := blockR_mono (G := fun x => F x - G x) (F := fun _ => -c) (fun x hx => by
    have := Std.le_trans (le_ab _).2 (h x hx); grind)
  rw [mean_block.const] at a b
  exact ab_le a (by grind)

theorem Kb_merge (h : ℝ) (K j : Nat) (b : Nat → Bool) (y y' x : Nat → ℝ) :
    Kb h K j (merge (vis b) y y') x = if b j then Kb h K j y x else Kb h K j y' x := by
  have e : ∀ t, t < 2816 → vis b (2816 * j + t) = b j := fun t ht => by rw [vis, show (2816 * j + t) / 2816 = j by omega]
  split
  · next hb => exact prodTo_congr (fun t ht => by rw [merge, e t ht, if_pos hb])
  · next hb => exact prodTo_congr (fun t ht => by rw [merge, e t ht, if_neg hb])

theorem Hk_congr (h : ℝ) (K : Nat) (ν x : Nat → Int) (α : Nat → Nat → ℝ) (j : Nat) {z z' : Nat → Int}
    (hz : ∀ t, t < 2816 → z t = z' t) : Hk h K ν x α j z = Hk h K ν x α j z' :=
  sumTo_congr (fun _ _ => by rw [prodTo_congr (fun u hu => by rw [hz u hu])])
theorem Hm_congr (h : ℝ) (ν : Nat → Int) (α β : Nat → Nat → ℝ) (j : Nat) {z z' : Nat → Int}
    (hz : ∀ t, t < 2816 → z t = z' t) : Hm h ν α β j z = Hm h ν α β j z' :=
  sumTo_congr (fun _ _ => by rw [sumTo_congr (fun _ _ => by rw [prodTo_congr (fun u hu => by rw [hz u hu])])])

theorem ab_zero_le {a c : ℝ} (h : 0 ≤ c) : ab (a - a) ≤ c := ab_le (by grind) (by grind)
theorem ab_ab (a : ℝ) : ab a ≤ ab a := Std.le_refl _

noncomputable def B1 (C : ℝ) : ℝ := 10 * pw (C * exp 160000) + 50 * pw (exp 90000)
noncomputable def B2 : ℝ := 100 + 2500 * exp 100

theorem part_one (hg : Good h K e C) (hC : 0 ≤ C) (he : 0 ≤ e) (he0 : 0 ≤ e') (he' : Pw e e') (hν : Adm ν)
    (b : Nat → Bool) {s : Nat → ℝ} (hs : Small s α) (y : Nat → ℝ) :
    ab (LH h K ν b s α y - EA h K 𝐧 (fun k => LL h K (merge (vis b) y (pt h k)) * Om ν b s α (pt h k)))
      ≤ ((1 + e') ^ 4 - 1) * B1 C ^ 4 := by
  have e1 : EA h K 𝐧 (fun k => LL h K (merge (vis b) y (pt h k)) * Om ν b s α (pt h k))
      = blockR (fun x => prodTo 4 (fun j => if b j then s j * Kb h K j y (xh x) else EA h K 2816 (Hk h K ν x α j))) := by
    have e0 : ∀ k, LL h K (merge (vis b) y (pt h k)) * Om ν b s α (pt h k) = blockR (fun x =>
        prodTo 4 (fun j => Kb h K j (merge (vis b) y (pt h k)) (xh x)) * Om ν b s α (pt h k)) := fun k => by
      rw [LL_eq_Kb, ← lin_mul_right mean_block.toLinExp]
    rw [funext e0, ← comm_block _ _ (mean_EA h K 𝐧).toLinExp]
    congr 1; funext x
    have := EA_four h K (fun j z => if b j then s j * Kb h K j y (xh x) else Hk h K ν x α j z) (fun j z z' hz => by
      split
      · rfl
      · exact Hk_congr h K ν x α j hz)
    refine Eq.trans ?_ (this.trans (prodTo_congr (fun j _ => ?_)))
    · congr 1; funext k
      rw [Om, ← prodTo_mul]
      apply prodTo_congr; intro j _
      rw [Kb_merge]
      split
      · exact CommSemiring.mul_comm _ _
      · exact Hk_eq ..
    · split
      · exact (mean_EA h K 2816).const _
      · rfl
  have p4 : 0 ≤ (1 + e') ^ 4 - 1 := by have := Noise.one_le_pow' (a := 1 + e') (by grind) 4; grind
  have c1 : 0 ≤ pw (C * exp 160000) := pw_nonneg (mul_nonneg' hC (Std.le_of_lt (exp_pos _)))
  have c2 : 0 ≤ pw (exp 90000) := pw_nonneg (Std.le_of_lt (exp_pos _))
  rw [e1, LH]
  apply ab_blockR; intro x hx
  have nr := prod_near 4 (fun j => if b j then s j * Kb h K j y (xh x) else EA h K 2816 (Hk h K ν x α j))
    (fun j => if b j then s j * Kb h K j y (xh x) else cX ν α j x)
    (fun j => if b j then ab (s j * Kb h K j y (xh x)) else sumTo 5 (fun t => ab (α j t) * Xc ν j (cs t) x)) he0
    (fun j _ => by
      split
      · exact ⟨ab_zero_le (mul_nonneg' he0 (ab_nonneg _)), ab_ab _⟩
      · exact EA_Hk hg he he' hν hx α j)
  have sw : ∀ a b : ℝ, ab (a - b) = ab (b - a) := fun a b => by
    have := ab_mul (-1) (b - a)
    rw [show -1 * (b - a) = a - b by grind, show ab (-1) = 1 by unfold ab; rw [if_neg (by grind)]; grind] at this
    grind
  rw [sw]
  refine Std.le_trans nr (mul_le_left p4 (prod_le_pow 4 _ (fun j hj => ?_)))
  unfold B1
  split
  · refine ⟨ab_nonneg _, ?_⟩
    have k0 := Std.le_of_lt (Kb_pos hg.pos K j y (xh x))
    have k1 : Kb h K j y (xh x) ≤ pw (C * exp 160000) := prod_le_pw _ (fun t _ =>
      ⟨Std.le_of_lt (ker_pos hg.pos K _ _), ker_le hg.pos K _ (x1_bound (hx.2 _)).1 (x1_bound (hx.2 _)).2 hg.ck⟩)
    have := Noise.mul_le_mul4 (ab_nonneg _) (hs j hj).1 k0 k1
    rw [ab_mul, ab_of_nonneg k0]
    grind
  · refine ⟨sumTo_nonneg (fun t _ => mul_nonneg' (ab_nonneg _) (Std.le_of_lt (exp_pos _))), ?_⟩
    have := sum_le_mul 5 (fun t => ab (α j t) * Xc ν j (cs t) x) (C := 10 * pw (exp 90000)) (fun t ht =>
      Noise.mul_le_mul4 (ab_nonneg _) ((hs j hj).2 t ht) (Std.le_of_lt (exp_pos _)) (by
        rw [Xc_prod]
        exact prod_le_pw _ (fun u _ => X1_le (cs_bound t) (x1_bound (hx.2 _)) (d1_bound (hν.1.2 _)))))
    rw [Noise.cast_lit] at this
    grind

theorem ipb_nonneg (j : Nat) (a : Nat → ℝ) : 0 ≤ ipb j a a := sumTo_nonneg (fun _ _ => sq_nn _)

theorem part_two (hg : Good h K e C) (he : 0 ≤ e) (he0 : 0 ≤ e') (he' : Pw e e') (hν : Adm ν)
    (b : Nat → Bool) {s s' : Nat → ℝ} (hs : Small s α) (hs' : Small s' β) :
    ab (EA h K 𝐧 (fun k => Om ν b s α (pt h k) * Om ν b s' β (pt h k)) - prodTo 4 (fun j => if b j then s j * s' j else
      sumTo 5 (fun t => α j t * sumTo 5 (fun t' => β j t' * exp (cs t * cs t' * ipb j (dh ν) (dh ν))))))
      ≤ ((1 + e') ^ 4 - 1) * B2 ^ 4 := by
  have e1 : EA h K 𝐧 (fun k => Om ν b s α (pt h k) * Om ν b s' β (pt h k))
      = prodTo 4 (fun j => if b j then s j * s' j else EA h K 2816 (Hm h ν α β j)) := by
    have := EA_four h K (fun j z => if b j then s j * s' j else Hm h ν α β j z) (fun j z z' hz => by
      split
      · rfl
      · exact Hm_congr h ν α β j hz)
    refine Eq.trans ?_ (this.trans (prodTo_congr (fun j _ => ?_)))
    · congr 1; funext k
      rw [Om, Om, ← prodTo_mul]
      apply prodTo_congr; intro j _
      split
      · rfl
      · exact Hm_eq ..
    · split
      · exact (mean_EA h K 2816).const _
      · rfl
  have p4 : 0 ≤ (1 + e') ^ 4 - 1 := by have := Noise.one_le_pow' (a := 1 + e') (by grind) 4; grind
  have c0 := exp_pos 100
  rw [e1]
  refine Std.le_trans (prod_near 4 _ _ (fun j => if b j then ab (s j * s' j) else
    sumTo 5 (fun t => ab (α j t) * sumTo 5 (fun t' => ab (β j t') * exp (cs t * cs t' * ipb j (dh ν) (dh ν))))) he0
    (fun j _ => by
      split
      · exact ⟨ab_zero_le (mul_nonneg' he0 (ab_nonneg _)), ab_ab _⟩
      · exact EA_Hm hg he he' hν α β j)) (mul_le_left p4 (prod_le_pow 4 _ (fun j hj => ?_)))
  unfold B2
  split
  · refine ⟨ab_nonneg _, ?_⟩
    have := Noise.mul_le_mul4 (ab_nonneg _) (hs j hj).1 (ab_nonneg _) (hs' j hj).1
    rw [ab_mul]; grind
  · have nn : ∀ t, 0 ≤ sumTo 5 (fun t' => ab (β j t') * exp (cs t * cs t' * ipb j (dh ν) (dh ν))) := fun t =>
      sumTo_nonneg (fun _ _ => mul_nonneg' (ab_nonneg _) (Std.le_of_lt (exp_pos _)))
    refine ⟨sumTo_nonneg (fun t _ => mul_nonneg' (ab_nonneg _) (nn t)), ?_⟩
    have := sum_le_mul 5 _ (C := 10 * (((5 : Nat) : ℝ) * (10 * exp 100))) (fun t ht =>
      Noise.mul_le_mul4 (ab_nonneg _) ((hs j hj).2 t ht) (nn t) (sum_le_mul 5 _ (fun t' ht' =>
        Noise.mul_le_mul4 (ab_nonneg _) ((hs' j hj).2 t' ht') (Std.le_of_lt (exp_pos _)) (exp_le_exp (by
          have a := Exp.mul_le_of_abs (cs_bound t).1 (cs_bound t).2 (cs_bound t').1 (cs_bound t').2
          have b := mul_le_right (ipb_nonneg j (dh ν)) a
          have c := hν.2 j hj
          unfold Bh2 at c
          show _ ≤ (100 : ℝ)
          grind)))))
    rw [Noise.cast_lit] at this
    grind

theorem five (f : Nat → ℝ) : sumTo 5 f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [sumTo_succ, sumTo_zero]; grind

end HidAux
open HidAux ModelAux

theorem hidden {ε : ℝ} (hε : 0 < ε) : Ev (fun N => ∀ ν b s α, Adm ν → Small s α →
    (∀ y, ab (LH (gr.h N) (gr.K N) ν b s α y
      - gr.E 𝐧 N (fun y' => LL (gr.h N) (gr.K N) (merge (vis b) y y') * Om ν b s α y')) ≤ ε) ∧
    ab (gr.E 𝐧 N (Om ν b s α) - om1 b s α) ≤ ε ∧
    ab (gr.E 𝐧 N (fun y => Om ν b s α y * Om ν b s α y) - om2 ν b s α) ≤ ε) := by
  obtain ⟨C, hC, hev⟩ := ev_good gr
  have b1 : 0 ≤ B1 C ^ 4 := even_pow_nonneg _ 2
  have b2 : 0 ≤ B2 ^ 4 := even_pow_nonneg _ 2
  have bp : 0 < B1 C ^ 4 + B2 ^ 4 + 1 := by grind
  obtain ⟨e', he', h4⟩ := small_pow 4 (dpos hε bp)
  obtain ⟨e, he, h2816⟩ : ∃ e, 0 < e ∧ Pw e e' := (small_pow 2816 he').elim (fun e h => ⟨e, h.1, ⟨h.2⟩⟩)
  have q : ε / (B1 C ^ 4 + B2 ^ 4 + 1) * (B1 C ^ 4 + B2 ^ 4 + 1) = ε := Field.div_mul_cancel (by grind)
  have q0 := dpos hε bp
  have k1 := mul_le_right b1 h4
  have k2 := mul_le_right b2 h4
  have k3 := mul_nonneg' (Std.le_of_lt q0) b1
  have k4 := mul_nonneg' (Std.le_of_lt q0) b2
  generalize ε / (B1 C ^ 4 + B2 ^ 4 + 1) = u at *
  have f1 : ((1 + e') ^ 4 - 1) * B1 C ^ 4 ≤ ε := by grind
  have f2 : ((1 + e') ^ 4 - 1) * B2 ^ 4 ≤ ε := by grind
  refine (hev e he).mono (fun N hg ν b s α hν hs => ⟨fun y => ?_, ?_, ?_⟩)
  · exact Std.le_trans (part_one hg hC (Std.le_of_lt he) (Std.le_of_lt he') h2816 hν b hs y) f1
  · have sm : Small (fun _ => 1) (fun _ t => if t = 0 then 1 else 0) := fun j _ =>
      ⟨ab_le (by grind) (by grind), fun t _ => ab_le (by dsimp only; split <;> grind) (by dsimp only; split <;> grind)⟩
    have := part_two hg (Std.le_of_lt he) (Std.le_of_lt he') h2816 hν b hs sm
    have o1 : ∀ y, Om ν b (fun _ => 1) (fun _ t => if t = 0 then 1 else 0) y = 1 := fun y => by
      rw [Om, prodTo_congr (g := fun _ => 1) (fun j _ => ?_), prodTo_one]
      split
      · rfl
      · rw [cM, five, show cs 0 = 0 from rfl, Mc, show -(0 * ipb j y (dh ν)) - 0 * 0 * ipb j (dh ν) (dh ν) / 2 = 0 by grind, exp_zero]
        simp only [if_true, Nat.succ_ne_zero, if_false]; grind
    simp only [o1, Semiring.mul_one] at this
    refine Std.le_trans (Std.le_of_eq ?_) (Std.le_trans this f2)
    congr 2
    apply prodTo_congr; intro j _
    split
    · rfl
    · apply sumTo_congr; intro t _
      rw [five, show cs 0 = 0 from rfl, show cs t * 0 * ipb j (dh ν) (dh ν) = 0 by grind, exp_zero]
      simp only [if_true, Nat.succ_ne_zero, if_false]; grind
  · refine Std.le_trans (Std.le_of_eq ?_) (Std.le_trans (part_two hg (Std.le_of_lt he) (Std.le_of_lt he') h2816 hν b hs hs) f2)
    congr 2
    apply prodTo_congr; intro j _
    split
    · rfl
    · apply sumTo_congr; intro t _
      rw [← sumTo_mul_left]; exact sumTo_congr (fun _ _ => Semiring.mul_assoc _ _ _)

end Rej
