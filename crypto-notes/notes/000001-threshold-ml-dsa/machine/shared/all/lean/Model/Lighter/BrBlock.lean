import Model.Lighter.BrKer
import Model.Lighter.BrLaw
import Model.Lighter.BrWide
/-! The laws of a block against mixtures of discrete Gaussians. -/
set_option exponentiation.threshold 600
namespace Lighter.Br
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo Sm.prodTo expPow vecE sumVec sumSub
open Skel (Dist prodF)
open Rej.Br (k2 one_le_k2 DG_int Swap swap_EA EA_pos sumLe_mean)
attribute [local instance low] Classical.propDecidable
variable {R : Row} {f : Nat} {F : Rat}

theorem mean_REx : Mean R.Ex := (Part.mean_Ex R.p1).bind (Part.mean_Ex R.p2) Prod.mk
theorem comm_REx : Comm R.Ex := BasicAux.comm_bind (Part.comm_Ex R.p1) (Part.comm_Ex R.p2) Prod.mk
def XB (R : Row) (x : XI) : Prop := Bdd R.p1.n (R.p1.n * R.p1.zb) x.1 ∧ Bdd R.p2.n (R.p2.n * R.p2.zb) x.2
theorem REx_mono (h : R.Ok) {G H : XI → ℝ} (k : ∀ x, XB R x → G x ≤ H x) : R.Ex G ≤ R.Ex H :=
  Part.Ex_mono h.p1 (fun x hx => Part.Ex_mono h.p2 (fun y hy => k (x, y) ⟨hx, hy⟩))
theorem mean_REA (N : Nat) : Mean (R.EA N) := (mean_EA _ _ _).bind (mean_EA _ _ _) Prod.mk
theorem comm_REA (N : Nat) : Comm (R.EA N) := BasicAux.comm_bind (comm_EA _ _ _) (comm_EA _ _ _) Prod.mk
theorem swap_REA (N : Nat) : Swap (R.EA N) := fun γ S _ _ hF =>
  swap_EA _ _ _ γ S _ _ (fun _ => swap_EA _ _ _ γ S _ _ (fun _ => hF _))
theorem REA_pos (N : Nat) {G : XI → ℝ} (h : ∀ k, 0 < G k) : 0 < R.EA N G := EA_pos _ _ _ (fun _ => EA_pos _ _ _ (fun _ => h _))
theorem REA_mul (N : Nat) (G H : (Nat → Int) → ℝ) : R.EA N (fun k => G k.1 * H k.2)
    = EA ((R.p1.gr R.L).h N) ((R.p1.gr R.L).K N) R.p1.n G * EA ((R.p2.gr R.L).h N) ((R.p2.gr R.L).K N) R.p2.n H := by
  unfold Row.EA
  simp only [(mean_EA _ _ _).smul]
  exact lin_mul_right (mean_EA _ _ _).toLinExp _ _

theorem e1 (h : R.Ok) : R.p1.d = R.d1 := by unfold Part.d Level.d1; rw [h.dims.1]
theorem e2 (h : R.Ok) : R.p2.d = R.d2 := by unfold Part.d Level.d2; rw [h.dims.2.1]
theorem d1_pos (h : R.Ok) : 0 < R.d1 := e1 h ▸ d_pos h.p1
theorem part_lo {n : Nat} (hn : n < R.d1) : R.part n = R.p1 := if_pos hn
theorem part_hi {n : Nat} (hn : ¬ n < R.d1) : R.part n = R.p2 := if_neg hn
theorem tEq_lo {n : Nat} (hn : n < R.d1) : R.tEq f n = R.tEq f 0 := by rw [← tEq_rep]; unfold rep; rw [if_pos hn]
theorem tEq_hi {n : Nat} (hn : ¬ n < R.d1) : R.tEq f n = R.tEq f R.d1 := by rw [← tEq_rep]; unfold rep; rw [if_neg hn]
/-- What the bridge needs of a degree f. -/
structure Deg (R : Row) (F : Rat) (f : Nat) : Prop where
  ok : R.Ok
  w1 : WideT R.p1 R.L (R.tEq f 0)
  w2 : WideT R.p2 R.L (R.tEq f R.d1)
  le : ∀ e, pm (R.eLaw f) e ≤ ofRat F * prodTo R.d fun n => DG (ofRat (R.tEq f n)) 0 (e n)
  supp : ∀ e, (R.eLaw f).Supp e → ∀ n, (e n).natAbs ≤ 2 ^ 62
  one : 1 ≤ ofRat F
theorem deg_of (h : R.Ok) (hw : R.Wide F) (hF : 1 ≤ F) (h1 : 1 ≤ f) (h2 : f ≤ 63) : Deg R F f :=
  ⟨h, by have := (hw.width f 0 h1 h2).1; rwa [part_lo (d1_pos h)] at this,
    by have := (hw.width f R.d1 h1 h2).1; rwa [part_hi (Nat.lt_irrefl _)] at this,
    hw.le f h1 h2, fun e he => (hw.supp f h1 h2 e he).2, Real.ofRat_le (r := 1).2 hF⟩
theorem Deg.t_ge (H : Deg R F f) (n : Nat) : 2 ^ 90 ≤ ofRat (R.tEq f n) := by
  by_cases hn : n < R.d1
  · rw [tEq_lo hn]; exact Br.t_ge H.ok.p1 H.w1
  · rw [tEq_hi hn]; exact Br.t_ge H.ok.p2 H.w2
theorem Deg.t_pos (H : Deg R F f) (n : Nat) : 0 < ofRat (R.tEq f n) := by have := H.t_ge n; grind

noncomputable def cen (R : Row) (c : XR) (a n : Nat) : ℝ :=
  if n < R.d1 then sc R.p1 R.L * c.1 (R.d1 * a + n) else sc R.p2 R.L * c.2 (R.d2 * a + (n - R.d1))
noncomputable def tz (R : Row) (f n : Nat) : ℝ := if n < R.d1 then t0 R.p1 R.L (R.tEq f 0) else t0 R.p2 R.L (R.tEq f R.d1)
noncomputable def DC (R : Row) (f : Nat) (c : Bool → XR) : Den := fun a j n Z => DG (ofRat (R.tEq f n)) (cen R (c j) a n) Z
noncomputable def TK (R : Row) (f N : Nat) (k : XI) : Den := fun a _ n Z => DG (tz R f n) (cen R (R.pt N k) a n) Z
noncomputable def TT (R : Row) (f N : Nat) (z : Nat → Row.Out) (k : XI) : ℝ := prodTo 32 fun a => Dz R.d (TK R f N k) a (z a).2
noncomputable def KK (R : Row) (N : Nat) (b : Pat) (c : Bool → XR) (k : XI) : ℝ := prodTo 32 fun a => match b a with
  | some j => R.Kb N a (R.pt N k) (c j)
  | none => 1
theorem Deg.tz_pos (H : Deg R F f) (n : Nat) : 0 < tz R f n := by
  unfold tz; split
  · exact t0_pos H.ok.p1 H.w1
  · exact t0_pos H.ok.p2 H.w2
theorem Deg.TT_pos (H : Deg R F f) (N : Nat) (z : Nat → Row.Out) (k : XI) : 0 < TT R f N z k :=
  prodTo_pos (fun _ _ => Dz_pos (fun _ _ _ _ => DG_pos (H.tz_pos _) _ _) _ _)
theorem Deg.DC_pos (H : Deg R F f) (c : Bool → XR) (a : Nat) (o : Ans) : 0 < Dz R.d (DC R f c) a o :=
  Dz_pos (fun _ _ _ _ => DG_pos (H.t_pos _) _ _) _ _
theorem RKb_pos (h : R.Ok) (N a : Nat) (y x : XR) : 0 < R.Kb N a y x := mul_pos' (Part.Kb_pos h.p1 _ _ _ _) (Part.Kb_pos h.p2 _ _ _ _)
theorem KK_pos (h : R.Ok) (N : Nat) (b : Pat) (c : Bool → XR) (k : XI) : 0 < KK R N b c k :=
  prodTo_pos (fun a _ => by
    split
    · exact RKb_pos h _ _ _ _
    · grind)
theorem split_d (g : Nat → ℝ) : prodTo R.d g = prodTo R.d1 g * prodTo R.d2 fun u => g (R.d1 + u) := prodTo_split _ _ _
theorem hi_not (u : Nat) : ¬ R.d1 + u < R.d1 := by omega

def OnGr (R : Row) (N : Nat) (c : Bool → XR) : Prop := ∀ j i, (∃ ci : Int, (c j).1 i = (R.p1.gr R.L).h N * (ci : ℝ)) ∧
  ∃ ci : Int, (c j).2 i = (R.p2.gr R.L).h N * (ci : ℝ)
def Fine (R : Row) (N : Nat) : Prop := sc R.p1 R.L * (R.p1.gr R.L).h N ≤ 1 ∧ sc R.p2 R.L * (R.p2.gr R.L).h N ≤ 1
def jOf (o : Ans) : Bool := (o.map Prod.fst).getD false
def zOf (o : Ans) : Nat → Int := (o.map Prod.snd).getD fun _ => 0
theorem DC_split (c : Bool → XR) (a : Nat) (o : Ans) : Dz R.d (DC R f c) a o =
    (if o.isSome then prodTo R.d1 (fun u => DG (ofRat (R.tEq f 0)) (sc R.p1 R.L * (c (jOf o)).1 (R.d1 * a + u)) (zOf o u)) else 1) *
    (if o.isSome then prodTo R.d2 (fun u => DG (ofRat (R.tEq f R.d1)) (sc R.p2 R.L * (c (jOf o)).2 (R.d2 * a + u)) (zOf o (R.d1 + u))) else 1) := by
  match o with
  | none => exact (Semiring.mul_one _).symm
  | some (j, Z) =>
    refine (split_d _).trans ?_
    congr 1
    · exact prodTo_congr (fun u hu => by unfold DC cen; rw [if_pos hu, tEq_lo hu]; rfl)
    · exact prodTo_congr (fun u _ => by unfold DC cen; rw [if_neg (hi_not u), tEq_hi (hi_not u), Nat.add_sub_cancel_left]; rfl)
theorem KT_split (N : Nat) (c : Bool → XR) (a : Nat) (o : Ans) (k : XI) :
    (match o.map Prod.fst with | some j => R.Kb N a (R.pt N k) (c j) | none => 1) * Dz R.d (TK R f N k) a o =
    (if o.isSome then R.p1.Kb R.L N a (pt ((R.p1.gr R.L).h N) k.1) (c (jOf o)).1 * prodTo R.d1 (fun u => DG (t0 R.p1 R.L (R.tEq f 0))
      (sc R.p1 R.L * ((R.p1.gr R.L).h N * (k.1 (R.d1 * a + u) : ℝ))) (zOf o u)) else 1) *
    (if o.isSome then R.p2.Kb R.L N a (pt ((R.p2.gr R.L).h N) k.2) (c (jOf o)).2 * prodTo R.d2 (fun u => DG (t0 R.p2 R.L (R.tEq f R.d1))
      (sc R.p2 R.L * ((R.p2.gr R.L).h N * (k.2 (R.d2 * a + u) : ℝ))) (zOf o (R.d1 + u))) else 1) := by
  match o with
  | none => rfl
  | some (j, Z) =>
    have a1 : prodTo R.d1 (fun u => TK R f N k a j u (Z u)) = prodTo R.d1 (fun u => DG (t0 R.p1 R.L (R.tEq f 0))
        (sc R.p1 R.L * ((R.p1.gr R.L).h N * (k.1 (R.d1 * a + u) : ℝ))) (Z u)) :=
      prodTo_congr (fun u hu => by unfold TK cen tz; rw [if_pos hu, if_pos hu]; rfl)
    have a2 : prodTo R.d2 (fun u => TK R f N k a j (R.d1 + u) (Z (R.d1 + u))) = prodTo R.d2 (fun u => DG (t0 R.p2 R.L (R.tEq f R.d1))
        (sc R.p2 R.L * ((R.p2.gr R.L).h N * (k.2 (R.d2 * a + u) : ℝ))) (Z (R.d1 + u))) :=
      prodTo_congr (fun u _ => by unfold TK cen tz; rw [if_neg (hi_not u), if_neg (hi_not u), Nat.add_sub_cancel_left]; rfl)
    show (R.p1.Kb R.L N a _ (c j).1 * R.p2.Kb R.L N a _ (c j).2) * prodTo R.d (fun u => TK R f N k a j u (Z u))
      = (R.p1.Kb R.L N a _ (c j).1 * prodTo R.d1 _) * (R.p2.Kb R.L N a _ (c j).2 * prodTo R.d2 _)
    rw [split_d, a1, a2]
    exact (fun x y u w : ℝ => (by grind : x * y * (u * w) = x * u * (y * w))) _ _ _ _

noncomputable def F2 (R : Row) : ℝ := k2 ^ R.p1.n * k2 ^ R.p2.n
theorem block_kernel (H : Deg R F f) {N : Nat} (hN : Fine R N) {c : Bool → XR} (hc : OnGr R N c) (z : Nat → Row.Out) :
    R.EA N (fun k => KK R N (bOf z) c k * TT R f N z k) ≤ F2 R * prodTo 32 fun a => Dz R.d (DC R f c) a (z a).2 := by
  have a1 := part_kernel H.ok.p1 H.w1 hN.1 (fun a => (z a).2.isSome) (fun a => (c (jOf (z a).2)).1) (fun a i => (hc _ i).1)
    (fun a u => zOf (z a).2 u)
  have a2 := part_kernel H.ok.p2 H.w2 hN.2 (fun a => (z a).2.isSome) (fun a => (c (jOf (z a).2)).2) (fun a i => (hc _ i).2)
    (fun a u => zOf (z a).2 (R.d1 + u))
  rw [e1 H.ok] at a1
  rw [e2 H.ok] at a2
  have nn : ∀ {p : Part} {t : Rat} (_ : p.Ok R.L) (_ : WideT p R.L t) (B : Nat) (on : Nat → Bool) (y : Nat → ℝ) (c w : Nat → Nat → ℝ)
      (Z : Nat → Nat → Int), 0 ≤ prodTo 32 fun a => if on a then p.Kb R.L N a y (c a) * prodTo B (fun u => DG (t0 p R.L t) (w a u) (Z a u)) else 1 :=
    fun hp hw B on y c w Z => prodTo_nonneg (fun a _ => by
      split
      · exact Std.le_of_lt (mul_pos' (Part.Kb_pos hp _ _ _ _) (prodTo_pos (fun _ _ => DG_pos (t0_pos hp hw) _ _)))
      · grind)
  have m := Noise.mul_le_mul4 ((Pos.of_mean (mean_EA _ _ _)).nonneg (fun _ => nn H.ok.p1 H.w1 _ _ _ _ _ _)) a1
    ((Pos.of_mean (mean_EA _ _ _)).nonneg (fun _ => nn H.ok.p2 H.w2 _ _ _ _ _ _)) a2
  rw [← REA_mul] at m
  refine Std.le_trans (Std.le_of_eq ?_) (Std.le_trans m (Std.le_of_eq ?_))
  · congr 1; funext k
    unfold KK TT
    rw [← prodTo_mul, ← prodTo_mul]
    exact prodTo_congr (fun a _ => KT_split N c a (z a).2 k)
  · rw [prodTo_congr (fun a _ => DC_split c a (z a).2), prodTo_mul]
    unfold F2
    exact (fun x y u w : ℝ => (by grind : x * u * (y * w) = x * y * (u * w))) _ _ _ _

theorem lt_n {d a u : Nat} (ha : a < 32) (hu : u < d) : d * a + u < 32 * d := by
  have := Nat.mul_le_mul_left d (show a + 1 ≤ 32 by omega)
  rw [Nat.mul_add] at this; omega
theorem lam_lo {n : Nat} (hn : n < R.d1) : 𝐪 * R.lam n = ql R.p1 := by unfold Row.lam; rw [part_lo hn]; rfl
theorem lam_hi {n : Nat} (hn : ¬ n < R.d1) : 𝐪 * R.lam n = ql R.p2 := by unfold Row.lam; rw [part_hi hn]; rfl
theorem cen_xh (h : R.Ok) (x : XI) (a : Nat) {n : Nat} (hn : n < R.d) (j : Bool) :
    cen R (R.xh x) a n = ((offS R (R.nonce x a) j n : Int) : ℝ) := by
  unfold cen offS Row.nonce
  split
  · next c => rw [lam_lo c]; exact sc_xh h.p1 _ _
  · next c => rw [lam_hi c]; exact sc_xh h.p2 _ _
theorem cen_ctr (h : R.Ok) (s : Nat → Int) (c : Nat → NP Int × NP Int) (x : XI) {a n : Nat} (ha : a < 32) (hn : n < R.d) (j : Bool) :
    cen R (R.ctr (R.nu s c j) x) a n = ((offR R s (c a) (R.nonce x a) j n : Int) : ℝ) := by
  unfold cen offR Row.nonce
  split
  · next k =>
    rw [lam_lo k]
    refine sc_ctr h.p1 _ _ _ _ ?_
    show (if _ then _ else _) = _
    rw [if_pos (by unfold Part.n; rw [e1 h]; exact lt_n ha k), (idx k).1, (idx k).2]
  · next k =>
    have hu : n - R.d1 < R.d2 := by unfold Level.d at hn; omega
    rw [lam_hi k]
    refine sc_ctr h.p2 _ _ _ _ ?_
    show (if _ then _ else _) = _
    rw [if_pos (by unfold Part.n; rw [e2 h]; exact lt_n ha hu), (idx hu).1, (idx hu).2, show R.d1 + (n - R.d1) = n by omega]
theorem nonce_le (h : R.Ok) {x : XI} (hx : XB R x) (a n : Nat) : (R.nonce x a n).natAbs ≤ 1073741824 := by
  have b1 := Nat.mul_le_mul (Part.n_range h.p1).2 h.p1.num.2.2.2.2.2.2.2.2.2
  have b2 := Nat.mul_le_mul (Part.n_range h.p2).2 h.p2.num.2.2.2.2.2.2.2.2.2
  unfold Row.nonce
  split
  · exact Nat.le_trans (hx.1.2 _) b1
  · split
    · exact Nat.le_trans (hx.2.2 _) b2
    · decide
theorem offS_le (h : R.Ok) {x : Nat → Int} (hx : ∀ n, (x n).natAbs ≤ 1073741824) (j : Bool) (n : Nat) :
    (offS R x j n).natAbs ≤ 2 ^ 62 := by
  have q : (𝐪 * R.lam n).natAbs ≤ 4294967296 := by
    by_cases k : n < R.d1
    · rw [lam_lo k]; have := ql_facts h.p1; omega
    · rw [lam_hi k]; have := ql_facts h.p2; omega
  unfold offS
  rw [Int.natAbs_mul]
  have := Nat.mul_le_mul q (hx n)
  omega
end Lighter.Br
