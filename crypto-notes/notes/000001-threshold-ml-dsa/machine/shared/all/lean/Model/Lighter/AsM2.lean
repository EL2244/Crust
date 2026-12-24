import Model.Lighter.AsHid1
/-! Masses of the kernels of accepted attempts. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500
namespace M
section
variable {p : Part} {L : Rat}
noncomputable def KV (p : Part) (L : Rat) (N : Nat) (b : Pat) (y c : Nat → ℝ) : ℝ :=
  prodTo p.n fun i => if vis p.d b i then p.ker ((p.gr L).h N) ((p.gr L).K N) (y i) (c i) else 1
theorem d_pos (h : p.Ok L) : 0 < p.d := by have := h.size.2.2.1; unfold Part.d; omega
theorem div_at (h : p.Ok L) (a : Nat) {t : Nat} (ht : t < p.d) : (p.d * a + t) / p.d = a := by
  rw [Nat.mul_add_div (d_pos h), Nat.div_eq_of_lt ht, Nat.add_zero]
theorem prod_vis (h : p.Ok L) (N : Nat) (b : Pat) (y c : Nat → ℝ) :
    prodTo 32 (fun a => if (b a).isSome then p.Kb L N a y c else 1) = KV p L N b y c := by
  unfold KV
  rw [show p.n = 32 * p.d from rfl, prodTo_mul_index]
  apply prodTo_congr; intro a _
  have e : ∀ t, t < p.d → vis p.d b (p.d * a + t) = (b a).isSome := fun t ht => by rw [vis, div_at h a ht]
  split
  · next hb => exact prodTo_congr (fun t ht => by rw [e t ht, if_pos hb])
  · next hb => rw [prodTo_congr (g := fun _ => 1) (fun t ht => by rw [e t ht, if_neg hb]), prodTo_one]
theorem Kb_sel (h : p.Ok L) (N : Nat) (ν : Bool → Nat → Int) {b : Pat} {a : Nat} {j : Bool} (hb : b a = some j) (y : Nat → ℝ) (x : Nat → Int) :
    p.Kb L N a y (p.ctr L (ν j) x) = p.Kb L N a y (p.ctr L (selI p.d ν b) x) := by
  unfold Part.Kb
  apply prodTo_congr; intro t ht
  have e : selI p.d ν b (p.d * a + t) = ν j (p.d * a + t) := by unfold selI; rw [div_at h a ht, hb]
  unfold Part.ctr Part.dh
  rw [e]
theorem blur (h : p.Ok L) (N : Nat) (b : Pat) {c : Nat → ℝ} (hc : ∀ i, ∃ z : Int, c i = (p.gr L).h N * (z : ℝ)) :
    0 ≤ EAp p L N (fun k => KV p L N b (ptp p L N k) c) ∧ EAp p L N (fun k => KV p L N b (ptp p L N k) c) ≤ 1 := by
  have e := HidAux.EA_prod ((p.gr L).h N) ((p.gr L).K N) p.n
    (fun i a => if vis p.d b i then p.ker ((p.gr L).h N) ((p.gr L).K N) ((p.gr L).h N * (a : ℝ)) (c i) else 1)
  have e' : EAp p L N (fun k => KV p L N b (ptp p L N k) c) = _ := e
  rw [e']
  have n0 : ∀ i, i < p.n → 0 ≤ E1 ((p.gr L).h N) ((p.gr L).K N)
      (fun a => if vis p.d b i then p.ker ((p.gr L).h N) ((p.gr L).K N) ((p.gr L).h N * (a : ℝ)) (c i) else 1) := fun i _ => by
    apply (Pos.of_mean (mean_E1 _ _)).nonneg; intro a
    split
    · exact Std.le_of_lt (Part.ker_pos h ((p.gr L).pos N) _ _ _)
    · grind
  refine ⟨prodTo_nonneg n0, Std.le_trans (prodTo_le (g := fun _ => 1) n0 (fun i _ => ?_)) (Std.le_of_eq (prodTo_one _))⟩
  split
  · obtain ⟨z, hz⟩ := hc i
    rw [hz]; exact Part.E1_ker_le h ((p.gr L).pos N) _ _
  · rw [(mean_E1 _ _).const]; exact Std.le_refl _

theorem icast_le {a b : Int} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Real.ofRat_le.2 (Rat.intCast_le_intCast.2 h)
theorem out_pt {s κ d : ℝ} {K : Nat} {a z : Int} (hs : 0 < s) (hκ : 0 ≤ κ) (hd : d = s * (z : ℝ)) :
    κ * exp (0 * (s * (a : ℝ)) + 0) + -exp (-(s * (K : ℝ))) * (κ * exp (1 * (s * (a : ℝ)) + -d) + κ * exp (-1 * (s * (a : ℝ)) + d))
      ≤ iv ((a - z).natAbs ≤ K) * κ := by
  have z0 : exp (0 * (s * (a : ℝ)) + 0) = 1 := by rw [show (0 : ℝ) * (s * (a : ℝ)) + 0 = 0 by grind, exp_zero]
  have p0 := Std.le_of_lt (exp_pos (-(s * (K : ℝ))))
  have p1 := mul_nonneg' p0 (Std.le_of_lt (exp_pos (1 * (s * (a : ℝ)) + -d)))
  have p2 := mul_nonneg' p0 (Std.le_of_lt (exp_pos (-1 * (s * (a : ℝ)) + d)))
  have key : (a - z).natAbs ≤ K ∨ 1 ≤ exp (-(s * (K : ℝ))) * exp (1 * (s * (a : ℝ)) + -d)
      ∨ 1 ≤ exp (-(s * (K : ℝ))) * exp (-1 * (s * (a : ℝ)) + d) := by
    by_cases c : (a - z).natAbs ≤ K
    · exact Or.inl c
    · right
      have hK : ((K : Int) : ℝ) = (K : ℝ) := Ring.intCast_natCast K
      by_cases c2 : z ≤ a
      · left
        have := mul_le_left (Std.le_of_lt hs) (icast_le (show (K : Int) ≤ a - z by omega))
        rw [Ring.intCast_sub, hK] at this
        rw [← exp_add]; apply GridAux.one_le_exp; rw [hd]; grind
      · right
        have := mul_le_left (Std.le_of_lt hs) (icast_le (show (K : Int) ≤ z - a by omega))
        rw [Ring.intCast_sub, hK] at this
        rw [← exp_add]; apply GridAux.one_le_exp; rw [hd]; grind
  have i01 := iv_01 ((a - z).natAbs ≤ K)
  rw [z0]
  generalize exp (-(s * (K : ℝ))) = w at *
  generalize exp (1 * (s * (a : ℝ)) + -d) = u1 at *
  generalize exp (-1 * (s * (a : ℝ)) + d) = u2 at *
  have q1 := mul_nonneg' hκ p1
  have q2 := mul_nonneg' hκ p2
  rcases key with c | c | c
  · rw [iv_true c]; grind
  · have := mul_le_left hκ c; have := mul_nonneg' i01.1 hκ; grind
  · have := mul_le_left hκ c; have := mul_nonneg' i01.1 hκ; grind

theorem lim_in (h : p.Ok L) (z : Int) (c : ℝ) : IsLim (fun N => E1 ((p.gr L).h N) ((p.gr L).K N) fun a =>
    iv ((a - p.dI N z).natAbs ≤ (p.gr L).K N) * p.ker ((p.gr L).h N) ((p.gr L).K N) ((p.gr L).h N * (a : ℝ)) c) 1 := by
  apply lim_of_ev; intro ε hε
  have l0 := Part.lim_ker_exp h (p.gr L) c 0 0
  rw [show (0 : ℝ) * c + 0 * 0 * p.bb / 2 + 0 = 0 by grind, exp_zero] at l0
  have l1 := Part.lim_ker_exp h (p.gr L) c 1 (-p.dh L (fun _ => z) 0)
  have l2 := Part.lim_ker_exp h (p.gr L) c (-1) (p.dh L (fun _ => z) 0)
  generalize exp (1 * c + 1 * 1 * p.bb / 2 + -p.dh L (fun _ => z) 0) = C1 at l1
  generalize exp (-1 * c + -1 * -1 * p.bb / 2 + p.dh L (fun _ => z) 0) = C2 at l2
  have h2 : 0 < ε / 2 := by grind
  refine ((((lim_ev_le l0 (c := 1 + ε) (by grind)).and (lim_ev_ge l0 (c := 1 - ε / 2) (by grind))).and
    ((lim_ev_le l1 (c := C1 + 1) (by grind)).and (lim_ev_le l2 (c := C2 + 1) (by grind)))).and
    (GridAux.ev_decay (p.gr L) (C1 + 1 + (C2 + 1)) h2)).mono (fun N hN => ?_)
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5, a6⟩ := hN
  have M := mean_E1 ((p.gr L).h N) ((p.gr L).K N)
  have kp := fun a : Int => Std.le_of_lt (Part.ker_pos h ((p.gr L).pos N) ((p.gr L).K N) ((p.gr L).h N * (a : ℝ)) c)
  have up := M.mono (fun a => iv ((a - p.dI N z).natAbs ≤ (p.gr L).K N) * p.ker ((p.gr L).h N) ((p.gr L).K N) ((p.gr L).h N * (a : ℝ)) c)
    (fun a => p.ker ((p.gr L).h N) ((p.gr L).K N) ((p.gr L).h N * (a : ℝ)) c * exp (0 * ((p.gr L).h N * (a : ℝ)) + 0)) (fun a => by
      rw [show (0 : ℝ) * ((p.gr L).h N * (a : ℝ)) + 0 = 0 by grind, exp_zero]
      have := mul_le_right (kp a) (iv_01 ((a - p.dI N z).natAbs ≤ (p.gr L).K N)).2
      grind)
  have lo := M.mono _ _ (fun a => out_pt (K := (p.gr L).K N) (a := a) ((p.gr L).pos N) (kp a) (Part.dh_grid h N (fun _ => z) 0))
  rw [M.add, M.smul, M.add] at lo
  have d := GridAux.exp_neg_mul_le h2 a5 a6
  have d2 := mul_le_left (Std.le_of_lt (exp_pos (-((p.gr L).h N * ((p.gr L).K N : ℝ))))) (OrderedAdd.add_le_add a3 a4)
  generalize exp (-((p.gr L).h N * ((p.gr L).K N : ℝ))) = w at *
  constructor <;> grind

theorem lim_inKV (h : p.Ok L) (ν : Bool → Nat → Int) (b : Pat) (c : Nat → ℝ) :
    IsLim (fun N => EAp p L N fun k => inI p L ν b N k * KV p L N b (ptp p L N k) c) 1 := by
  have l := lim_prodTo p.n (x := fun N i => E1 ((p.gr L).h N) ((p.gr L).K N) fun a =>
      iv ((a - p.dI N (selI p.d ν b i)).natAbs ≤ (p.gr L).K N) *
        (if vis p.d b i then p.ker ((p.gr L).h N) ((p.gr L).K N) ((p.gr L).h N * (a : ℝ)) (c i) else 1)) (y := fun _ => 1) (fun i _ => by
    by_cases e : vis p.d b i = true
    · simp only [if_pos e]; exact lim_in h _ _
    · simp only [if_neg e]
      have s0 : selI p.d ν b i = 0 := by
        unfold vis at e; unfold selI
        cases hb : b (i / p.d) with
        | none => rfl
        | some j => rw [hb] at e; exact absurd rfl e
      refine HidAux.lim_fun (IsLim.const 1) (fun N => ?_) rfl
      have M := mean_E1 ((p.gr L).h N) ((p.gr L).K N)
      have d0 : p.dI N (selI p.d ν b i) = 0 := by rw [s0]; unfold Part.dI; simp only [Int.zero_mul]
      have a := E1_mono_supp ((p.gr L).h N) ((p.gr L).K N) (fun _ => 1)
        (fun a => iv ((a - p.dI N (selI p.d ν b i)).natAbs ≤ (p.gr L).K N) * 1) (fun a ha => by rw [d0, iv_true (by omega)]; grind)
      have a' := M.mono (fun a => iv ((a - p.dI N (selI p.d ν b i)).natAbs ≤ (p.gr L).K N) * 1) (fun _ => 1)
        (fun a => by have := (iv_01 ((a - p.dI N (selI p.d ν b i)).natAbs ≤ (p.gr L).K N)).2; grind)
      rw [M.const] at a a'
      exact Std.le_antisymm a a')
  rw [prodTo_one] at l
  refine HidAux.lim_fun l (fun N => ?_) rfl
  refine (HidAux.EA_prod ((p.gr L).h N) ((p.gr L).K N) p.n _).symm.trans (congrArg _ (funext fun k => ?_))
  rw [inI, HidAux.iv_forall, KV, ← prodTo_mul]; rfl
end

variable {R : Row}
/-- The kernels of the accepted attempts at the centre c. -/
noncomputable def KK (R : Row) (N : Nat) (b : Pat) (y c : XR) : ℝ := prodTo 32 fun a => if (b a).isSome then R.Kb N a y c else 1
def sel2 (R : Row) (ν : Sh) (b : Pat) : XI := (selI R.p1.d (n1 ν) b, selI R.p2.d (n2 ν) b)
variable (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L)
include h1 h2
theorem KK_eq (N : Nat) (b : Pat) (y c : XR) : KK R N b y c = KV R.p1 R.L N b y.1 c.1 * KV R.p2 R.L N b y.2 c.2 := by
  rw [← prod_vis h1, ← prod_vis h2, ← prodTo_mul]
  apply prodTo_congr; intro a _
  split
  · rfl
  · exact (Semiring.mul_one _).symm
theorem Kb_sel2 (N : Nat) (ν : Sh) {b : Pat} {a : Nat} {j : Bool} (hb : b a = some j) (y : XR) (x : XI) :
    R.Kb N a y (R.ctr (ν j) x) = R.Kb N a y (R.ctr (sel2 R ν b) x) := by
  have a1 := Kb_sel h1 N (n1 ν) hb y.1 x.1
  have a2 := Kb_sel h2 N (n2 ν) hb y.2 x.2
  show R.p1.Kb R.L N a y.1 (R.p1.ctr R.L (n1 ν j) x.1) * R.p2.Kb R.L N a y.2 (R.p2.ctr R.L (n2 ν j) x.2) = _
  rw [a1, a2]; rfl
theorem Kb_pos2 (N a : Nat) (y c : XR) : 0 < R.Kb N a y c := mul_pos' (Part.Kb_pos h1 _ _ _ _) (Part.Kb_pos h2 _ _ _ _)
theorem blur2 (N : Nat) (b : Pat) (s x : XI) : R.EA N (fun k => 1 * KK R N b (R.pt N k) (R.ctr s x)) ≤ 1 := by
  have a1 := blur h1 N b (c := R.p1.ctr R.L s.1 x.1) (fun i => ⟨_, Part.ctr_grid h1 N _ _ i⟩)
  have a2 := blur h2 N b (c := R.p2.ctr R.L s.2 x.2) (fun i => ⟨_, Part.ctr_grid h2 N _ _ i⟩)
  have e := EA_two R N (fun k => KV R.p1 R.L N b (ptp R.p1 R.L N k) (R.p1.ctr R.L s.1 x.1))
    (fun k => KV R.p2 R.L N b (ptp R.p2 R.L N k) (R.p2.ctr R.L s.2 x.2))
  have e' : (fun k => 1 * KK R N b (R.pt N k) (R.ctr s x)) = fun k : XI => KV R.p1 R.L N b (ptp R.p1 R.L N k.1) (R.p1.ctr R.L s.1 x.1)
      * KV R.p2 R.L N b (ptp R.p2 R.L N k.2) (R.p2.ctr R.L s.2 x.2) := by
    funext k; rw [Semiring.one_mul, KK_eq h1 h2]; rfl
  rw [e', e]
  have := Noise.mul_le_mul4 a1.1 a1.2 a2.1 a2.2
  rwa [Semiring.mul_one] at this
theorem ev_in2 (ν : Sh) (b : Pat) (c : XR) {ε : ℝ} (hε : 0 < ε) :
    Ev fun N => 1 - ε ≤ R.EA N fun k => in2 R N ν b k * KK R N b (R.pt N k) c := by
  have l := (lim_inKV h1 (n1 ν) b c.1).mul (lim_inKV h2 (n2 ν) b c.2)
  refine (lim_ev_ge l (c := 1 - ε) (by grind)).mono (fun N hN => ?_)
  have e := EA_two R N (fun k => inI R.p1 R.L (n1 ν) b N k * KV R.p1 R.L N b (ptp R.p1 R.L N k) c.1)
    (fun k => inI R.p2 R.L (n2 ν) b N k * KV R.p2 R.L N b (ptp R.p2 R.L N k) c.2)
  refine Std.le_trans hN (Std.le_of_eq (e.symm.trans (congrArg _ (funext fun k => ?_))))
  rw [KK_eq h1 h2, in2]
  show _ = _ * (KV R.p1 R.L N b (ptp R.p1 R.L N k.1) c.1 * KV R.p2 R.L N b (ptp R.p2 R.L N k.2) c.2)
  grind
theorem Ex_monoB {F G : XI → ℝ} (h : ∀ x y, Bdd R.p1.n (R.p1.n * R.p1.zb) x → Bdd R.p2.n (R.p2.n * R.p2.zb) y → F (x, y) ≤ G (x, y)) :
    R.Ex F ≤ R.Ex G := Part.Ex_mono h1 (fun x hx => Part.Ex_mono h2 (fun y hy => h x y hx hy))
omit h1 h2 in
theorem ev_box {P : XI → Nat → Prop} (h : ∀ x, Ev (P x)) :
    Ev fun N => ∀ x y, Bdd R.p1.n (R.p1.n * R.p1.zb) x → Bdd R.p2.n (R.p2.n * R.p2.zb) y → P (x, y) N :=
  (ev_forall_vec R.p1.n (R.p1.n * R.p1.zb) (P := fun x N => ∀ y, Bdd R.p2.n (R.p2.n * R.p2.zb) y → P (x, y) N)
    (fun x _ => ev_forall_vec R.p2.n (R.p2.n * R.p2.zb) (P := fun y N => P (x, y) N) (fun y _ => h (x, y)))).mono
    (fun _ hN x y hx hy => hN x hx y hy)
end M
end Lighter.As
