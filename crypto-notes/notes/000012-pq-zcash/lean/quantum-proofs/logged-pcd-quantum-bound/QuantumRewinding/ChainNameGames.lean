import QuantumRewinding.ChainExtractor
/-! The chain extractor: items extended by the contents below them, and the d + 1 games for names. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding.WideBottomModel

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section key
open Classical
variable {B ι S D : Type} [Fintype B] [Fintype ι] [Fintype S]
/-- Game k: the index i and the first k keys are measured; B is key number k. -/
def keyG (c : ℝ) (p : ι → B → Prop) (key : ι → B → ℕ → S) (dig : ι → (k : ℕ) → (Fin k → S) → D)
    (T : ι → Reg B ℂ →ₗ[ℂ] Reg B ℂ) (k : ℕ) : Game (Reg B ℂ) (Reg B ℂ) S D :=
  diagG c (fun (x : ι × (Fin k → S)) b => p x.1 b ∧ ∀ i : Fin k, key x.1 b i = x.2 i) (fun x => dig x.1 k x.2)
    (fun x m b => key x.1 b k = m) fun x => T x.1
variable {c : ℝ} {p : ι → B → Prop} {key : ι → B → ℕ → S} {dig : ι → (k : ℕ) → (Fin k → S) → D}
  {T : ι → Reg B ℂ →ₗ[ℂ] Reg B ℂ} (hc : 0 ≤ c) (h : ∀ b, ((univ.filter fun i => p i b).card : ℝ) ≤ c)
include h
theorem key_cnt (k : ℕ) (b : B) : ((@Finset.filter _ (fun x : ι × (Fin k → S) => p x.1 b ∧ ∀ i : Fin k, key x.1 b i = x.2 i)
    (fun _ => propDecidable _) univ).card : ℝ) ≤ c := by
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn Prod.fst (fun x a => ?_) fun x a x' a' e => ?_)) (h b)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at a ⊢; exact a.1
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at a a'
    exact Prod.ext e (funext fun i => by rw [← a.2 i, ← a'.2 i, e])
include hc
theorem keyG_valid {hs : S → D} (k : ℕ) (pre : ∀ i b, p i b → hs (key i b k) = dig i k fun l => key i b l)
    (pos : ∀ i, Pos (T i)) (le : ∀ i, T i ≼ 1) : (keyG c p key dig T k).Valid hs :=
  diagG_valid hc (key_cnt h k) (fun _ _ _ _ a a' => a.symm.trans a')
    (fun x b a => ⟨_, (pre _ b a.1).trans (congrArg _ (funext a.2)), rfl⟩) (fun _ => pos _) fun _ => le _
theorem keyG_le (x : Reg B ℂ) {C : ℝ} (n : ℕ) (a : ∀ k < n, (keyG c p key dig T k).adv x ≤ C) :
    ∑ i, ∑ w : Fin n → S, ev (T i) (pj (fun b => p i b ∧ ∀ l : Fin n, key i b l = w l) x)
      ≤ ∑ i, ev (T i) (pj (p i) x) + n * (c * C) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have g := diagG_le hc (key_cnt h n) x (a n (Nat.lt_succ_self n))
    simp only [Fintype.sum_prod_type] at g
    have e : ∀ i, ∑ w : Fin (n + 1) → S, ev (T i) (pj (fun b => p i b ∧ ∀ l : Fin (n + 1), key i b l = w l) x)
        = ∑ w : Fin n → S, ∑ m, ev (T i) (pj (fun b => p i b ∧ ∀ l : Fin n, key i b l = w l) (pj (fun b => key i b n = m) x)) :=
      fun i => by
        rw [← (Fin.snocEquiv fun _ => S).sum_comp, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun m _ => ?_
        rw [← Module.End.mul_apply, pj_mul]
        simp [Fin.forall_fin_succ', Fin.snocEquiv, and_assoc]
    simp only [e]
    push_cast
    linarith [ih fun k hk => a k (by omega)]
end key

namespace Data
open Classical
variable (M : Data)
/-- The content of v_j is extended to the list R^j, R^(j−1), …, padded with R^0. -/
abbrev ext : Data := { M with
  Cont := Fin (M.d + 1) → M.Cont
  fCont := inferInstance
  hnm w := M.hnm (w ⟨0, M.d.succ_pos⟩)
  fits ρ c w := M.fits ρ c (w ⟨0, M.d.succ_pos⟩)
  B z c w := M.B z c (w ⟨0, M.d.succ_pos⟩)
  Rel w := M.Rel (w ⟨0, M.d.succ_pos⟩)
  Ext z c w := M.Ext z c (w ⟨0, M.d.succ_pos⟩)
  valid z c w := M.valid z c (w ⟨0, M.d.succ_pos⟩)
  has w := M.has (w ⟨0, M.d.succ_pos⟩)
  ent w := M.ent (w ⟨0, M.d.succ_pos⟩)
  Om z c w := M.Om z c (w ⟨0, M.d.succ_pos⟩)
  ct a j k := M.ct a (j - k) }
/-- (n_j, c_(j−1)) is a function of the item of v_j. -/
def Chain (nx : M.Item → M.Idx × M.Slot) : Prop :=
  ∀ b, M.acc b → ∀ j < M.dep b.1, nx (M.item b.1 (j + 1)) = (M.ix b.1 (j + 1), M.sl b.1 j)
/-- The way down from a first point and slot, given the contents met; it rests at a leaf. -/
def walk (nx : M.Item → M.Idx × M.Slot) (s : M.TS) : (k : ℕ) → (Fin k → M.Cont) → M.TS
  | 0, _ => s
  | k + 1, w => let s' := walk nx s k (Fin.init w); let n := nx (s'.1, s'.2, w (Fin.last k))
    if M.node s'.1 then (M.pt (M.ent (w (Fin.last k)) n.1) 0, n.2) else s'
/-- The k-th content below the proof with first point z. -/
def key (z : M.Pt) (b : M.Bs) (k : ℕ) : M.Cont :=
  M.ct b.1 ((if h : ∃ j ≤ M.dep b.1, M.pt (M.rc b.1 j) 0 = z then h.choose else 0) - k)
variable {M} (h : M.Hyp)
include h
theorem Hyp.ext : M.ext.Hyp := { h with
  fits_loc := fun ρ c _ => h.fits_loc ρ c _
  B_loc := fun ρ c _ => h.B_loc ρ c _
  Om_loc := fun ρ c _ => h.Om_loc ρ c _
  B_dens := fun ρ c _ => h.B_dens ρ c _
  L := fun ρ c _ => h.L ρ c _
  valid_check := fun ρ c _ => h.valid_check ρ c _
  N := fun ρ c _ => h.N ρ c _ }
theorem Hyp.key_eq {b : M.Bs} (ac : M.acc b) {j : ℕ} (hj : j ≤ M.dep b.1) (k : ℕ) :
    M.key (M.pt (M.rc b.1 j) 0) b k = M.ct b.1 (j - k) := by
  have ex : ∃ j' ≤ M.dep b.1, M.pt (M.rc b.1 j') 0 = M.pt (M.rc b.1 j) 0 := ⟨j, hj, rfl⟩
  rw [key, dif_pos ex, h.ADistinct b ac _ ex.choose_spec.1 j hj ex.choose_spec.2]
variable (lf : ¬ M.bot) {nx : M.Item → M.Idx × M.Slot} (ch : M.Chain nx)
include lf ch
theorem Hyp.walk_eq {b : M.Bs} (ac : M.acc b) {j : ℕ} (hj : j ≤ M.dep b.1) (k : ℕ) :
    M.walk nx (M.pt (M.rc b.1 j) 0, M.sl b.1 j) k (fun i => M.ct b.1 (j - i))
      = (M.pt (M.rc b.1 (j - k)) 0, M.sl b.1 (j - k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : Fin.init (fun i : Fin (k + 1) => M.ct b.1 (j - i)) = fun i : Fin k => M.ct b.1 (j - i) := rfl
    simp only [walk, e, ih, Fin.val_last]
    rcases c : j - k with _ | m
    · rw [if_neg fun n => lf ((h.ALeaf b ac).1 n), show j - (k + 1) = 0 by omega]
    · have n := ch b ac m (by omega)
      rw [item] at n
      rw [if_pos (h.ANode b ac m (by omega)), n, (h.AEnt b ac m (by omega)).2, show j - (k + 1) = m by omega]
theorem Hyp.key_name {b : M.Bs} (ac : M.acc b) {j : ℕ} (hj : j ≤ M.dep b.1) (k : ℕ) :
    M.hnm (M.key (M.pt (M.rc b.1 j) 0) b k) = Function.uncurry M.name
      (M.walk nx (M.pt (M.rc b.1 j) 0, M.sl b.1 j) k fun l => M.key (M.pt (M.rc b.1 j) 0) b l) := by
  simp only [h.key_eq ac hj, h.walk_eq lf ch ac hj]
  exact (h.AName b ac _ (by omega)).symm
theorem Hyp.lev : M.ext.Lev := by
  intro b b' ac ac' j hj j' hj' e
  change j ≤ M.dep b.1 at hj
  change j' ≤ M.dep b'.1 at hj'
  have d := h.dep_le b.1
  have d' := h.dep_le b'.1
  have e1 : (M.pt (M.rc b.1 j) 0, M.sl b.1 j) = (M.pt (M.rc b'.1 j') 0, M.sl b'.1 j') :=
    Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e)
  have e2 : ∀ i ≤ M.d, M.ct b.1 (j - i) = M.ct b'.1 (j' - i) := fun i hi =>
    congrFun (congrArg (·.2.2) e) ⟨i, Nat.lt_succ_of_le hi⟩
  have w : ∀ k ≤ M.d, (M.pt (M.rc b.1 (j - k)) 0, M.sl b.1 (j - k)) = (M.pt (M.rc b'.1 (j' - k)) 0, M.sl b'.1 (j' - k)) :=
    fun k hk => by
      rw [← h.walk_eq lf ch ac hj, ← h.walk_eq lf ch ac' hj', e1]
      exact congrArg _ (funext fun i => e2 i (i.2.le.trans hk))
  have nd : ∀ {c : M.Bs}, M.acc c → ∀ m ≤ M.dep c.1, (M.node (M.pt (M.rc c.1 m) 0) ↔ m ≠ 0) := fun {c} a m hm => by
    cases m with
    | zero => simpa using fun n => lf ((h.ALeaf c a).1 n)
    | succ m => simpa using h.ANode c a m hm
  have lz : ∀ k ≤ M.d, (j - k ≠ 0 ↔ j' - k ≠ 0) := fun k hk => by
    rw [← nd ac _ (by omega), ← nd ac' _ (by omega), show M.pt (M.rc b.1 (j - k)) 0 = _ from congrArg (·.1) (w k hk)]
  obtain rfl : j = j' := by have := lz j (by omega); have := lz j' (by omega); omega
  have it : ∀ m ≤ j, M.item b.1 m = M.item b'.1 m := fun m hm => by
    have a := w (j - m) (by omega)
    have c := e2 (j - m) (by omega)
    rw [show j - (j - m) = m by omega] at a c
    exact Prod.ext (congrArg (·.1) a) (Prod.ext (congrArg (·.2) a) c)
  refine ⟨rfl, fun k hk => ⟨Prod.ext (congrArg (·.1) (it k hk.le)) (Prod.ext (congrArg (·.2.1) (it k hk.le))
    (funext fun i => congrArg (·.2.2) (it (k - i) (by omega)))), ?_⟩⟩
  have n := ch b ac k (by omega)
  rw [it _ hk, ch b' ac' k (by omega)] at n
  show M.rc b.1 k = M.rc b'.1 k
  rw [← (h.AEnt b ac k (by omega)).2, ← (h.AEnt b' ac' k (by omega)).2, (Prod.mk.inj n).1]
  exact congrArg (M.ent · _) (congrArg (·.2.2) (it (k + 1) hk))
end Data

def Tree.ext {M : Data} (t : Tree M) : Tree M.ext := ⟨t.htr, t.lb, t.lk, t.len, t.sel⟩
theorem Tree.Hyp.ext {M : Data} {t : Tree M} (h : t.Hyp) : t.ext.Hyp := { h with }
def NExt.ext {M : Data} (e : NExt M) : NExt M.ext :=
  ⟨fun z c w => e.Ext z c (w ⟨0, M.d.succ_pos⟩), fun z c w => e.Pred z c (w ⟨0, M.d.succ_pos⟩)⟩
theorem NExt.Hyp.ext {M : Data} {e : NExt M} (h : e.Hyp) : e.ext.Hyp := fun ρ c _ => h ρ c _

namespace Par
open Classical
theorem nameR_eq {M : Data} {P : Par M} (h : M.Hyp) (lv : M.Lev) (φ : M.Hs) : P.nameR2 φ = P.nameR1 φ := by
  rw [nameR2, nameR1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun R _ => ?_
  have uq : ∀ {S S' b b'}, M.hasO (β, R, S) b → M.hasO (β, R, S') b' → S = S' := by
    rintro S S' b b' ⟨ac, j, hj, nd, e⟩ ⟨ac', j', hj', nd', e'⟩
    have o : M.item b.1 j = M.item b'.1 j' := by rw [← h.owner_rl nd, ← h.owner_rl nd', e, e']; rfl
    obtain ⟨rfl, q⟩ := lv b b' ac ac' j hj j' hj' o
    refine (congrArg (·.2.2) e).symm.trans (Eq.trans ?_ (congrArg (·.2.2) e'))
    cases j with
    | zero => exact congrArg (·.2.2) o
    | succ j => exact congrArg (·.2.2) (q j (Nat.lt_succ_self j)).1
  by_cases c : ∃ S b, M.hasO (β, R, S) b
  · obtain ⟨S, b, a⟩ := c
    rw [Finset.sum_eq_single S (fun S' _ ne => by rw [pj_false fun b' a' => ne (uq a' a)]; simp) (by simp),
      pj_congr (p := M.hasO (β, R, S)) (q := fun b => ∃ S', M.hasO (β, R, S') b) fun b' =>
        ⟨fun a' => ⟨S, a'⟩, fun ⟨S', a'⟩ => uq a' a ▸ a'⟩]
  · rw [Finset.sum_eq_zero fun S _ => by rw [pj_false fun b a => c ⟨S, b, a⟩]; simp,
      pj_false fun b ⟨S, a⟩ => c ⟨S, b, a⟩]; simp
variable {M : Data} (P : Par M.ext) (nx : M.Item → M.Idx × M.Slot)
/-- Game k for names at test sites and at read sites. -/
def keyT (k : ℕ) : Game M.Hs M.Hs M.Cont M.Dig :=
  keyG M.rb (fun (β : M.TS) b => M.acc b ∧ M.showT β b.1) (fun β => M.key (M.low β.1 0))
    (fun β k w => Function.uncurry M.name (M.walk nx (M.low β.1 0, β.2) k w)) P.FT k
def keyR (k : ℕ) : Game M.Hs M.Hs M.Cont M.Dig :=
  keyG M.dn (fun (β : M.RS) b => M.acc b ∧ M.showR β b.1) (fun β => M.key (M.low β.1 0))
    (fun β k w => Function.uncurry M.name (M.walk nx (M.low β.1 0, β.2.1) k w)) P.FR k
variable {P nx} (hP : P.Hyp) (h : M.Hyp) (lf : ¬ M.bot) (ch : M.Chain nx)
include hP h lf ch
theorem keyT_valid (k : ℕ) : (P.keyT nx k).Valid M.hnm :=
  keyG_valid rb_nonneg (cntT h) k (by
    rintro β b ⟨ac, j, hj, i, hi, rfl⟩
    simp only [h.low_pt _ _ 0 (Nat.zero_le _) hi]
    exact h.key_name lf ch ac hj k) (fun β => (P.f _).ft_pos _ _) (hP.FT_le h.ext)
theorem keyR_valid (k : ℕ) : (P.keyR nx k).Valid M.hnm :=
  keyG_valid (Nat.cast_nonneg _) (cnt1 h) k (by
    rintro β b ⟨ac, j, hj, nd, rfl⟩
    simp only [Data.rs, h.low_pt _ _ 0 (Nat.zero_le _) ((Nat.lt_succ_self _).trans (h.io_lt _ nd))]
    exact h.key_name lf ch ac hj k) (fun β => (P.f _).ft_pos _ _) (hP.FR_le h.ext)
omit hP lf ch
theorem keyT_le {φ : M.Hs} {C : ℝ} (a : ∀ k ≤ M.d, (P.keyT nx k).adv φ ≤ C) :
    P.nameT1 φ ≤ P.nameT2 φ + (M.d + 1 : ℕ) * (M.rb * C) := by
  have s : ∀ (β : M.TS) x, ev (P.FT β) (pj (fun b => M.acc b ∧ M.showT β b.1) x) = ev (P.FT β) x := fun β x =>
    (P.f _).ft_Pi (pj_proj _) _ _ x
  unfold keyT at a
  have g := keyG_le rb_nonneg (cntT h) φ (M.d + 1) fun k hk => a k (Nat.lt_succ_iff.1 hk)
  simp only [s] at g
  rw [nameT1, nameT2]
  refine le_trans (le_of_eq ?_) g
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun w _ => ?_
  rw [← s, ← Module.End.mul_apply, pj_mul]
  refine congrArg (fun X : M.Hs →ₗ[ℂ] M.Hs => ev (P.FT β) (X φ)) (pj_congr fun b => and_congr_right ?_)
  rintro ⟨ac, j, hj, i, hi, rfl⟩
  simp only [h.low_pt _ _ 0 (Nat.zero_le _) hi, h.key_eq ac hj]
  refine ⟨fun ⟨_, j', hj', e⟩ => ?_, fun e => ⟨ac, j, hj, Prod.ext rfl (Prod.ext rfl (funext e))⟩⟩
  obtain rfl := h.ADistinct b ac j' hj' j hj (congrArg (·.1) e)
  exact congrFun (congrArg (·.2.2) e)
theorem keyR_le {φ : M.Hs} {C : ℝ} (a : ∀ k ≤ M.d, (P.keyR nx k).adv φ ≤ C) :
    P.nameR1 φ ≤ P.nameR0 φ + (M.d + 1 : ℕ) * (M.dn * C) := by
  have s : ∀ (β : M.RS) x, ev (P.FR β) (pj (fun b => M.acc b ∧ M.showR β b.1) x) = ev (P.FR β) x := fun β x =>
    (P.f _).ft_Pi (pj_proj _) _ _ x
  unfold keyR at a
  have g := keyG_le (Nat.cast_nonneg _) (cnt1 h) φ (M.d + 1) fun k hk => a k (Nat.lt_succ_iff.1 hk)
  simp only [s] at g
  rw [nameR1, nameR0]
  refine le_trans (le_of_eq ?_) g
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun w _ => ?_
  refine congrArg (fun X : M.Hs →ₗ[ℂ] M.Hs => ev (P.FR β) (X φ)) (pj_congr fun b => ?_)
  have k : ∀ j ≤ M.dep b.1, M.acc b → M.node (M.pt (M.rc b.1 j) 0) → ∀ l,
      M.key (M.low (M.rs b.1 j).1 0) b l = M.ct b.1 (j - l) := fun j hj ac nd l => by
    simp only [Data.rs, h.low_pt _ _ 0 (Nat.zero_le _) ((Nat.lt_succ_self _).trans (h.io_lt _ nd)), h.key_eq ac hj]
  constructor
  · rintro ⟨_, ac, j, hj, nd, e⟩
    obtain rfl : M.rs b.1 j = β := congrArg (·.1) e
    exact ⟨⟨ac, j, hj, nd, rfl⟩, fun l => (k j hj ac nd l).trans (congrFun (congrArg (·.2.1) e) l)⟩
  · rintro ⟨⟨ac, j, hj, nd, rfl⟩, e⟩
    exact ⟨_, ac, j, hj, nd, Prod.ext rfl (Prod.ext (funext fun l => (k j hj ac nd l).symm.trans (e l)) rfl)⟩
include hP lf ch in
/-- Extraction of a whole chain. -/
theorem chain_extract [Fintype M.Msg] {Φ : FP M.ext} (hΦ : Φ.Hyp) (hν : 2 + (M.d + 1) * (M.r * P.α + 1) ≤ Φ.ν) (hζ : Φ.ζ = Φ.ζ')
    {t : Tree M} (ht : t.Hyp) {e : NExt M} (he : e.Hyp) {φ : M.Hs} (hφ : ‖φ‖ ^ 2 = 1) {B : ℝ} (k : P.Forks φ B)
    {Cdg Ctr Cnm Xdg Xtr : ℝ} (a : AdvLevels hP h.ext Φ e.ext t.ext φ Cdg Ctr Xdg Xtr)
    (n0 : ∀ k ≤ M.d, (P.keyT nx k).adv φ ≤ Cnm) (n1 : ∀ k ≤ M.d, (P.keyR nx k).adv φ ≤ Cnm) :
    ‖pj M.acc φ‖ ^ 2 - (chainX hP h.ext Φ e.ext).pr (okSuccess e.ext) φ ≤ 1.03 * B * (P.εh + 2 * P.τ0)
      + (M.d + 2) ^ 2 / 2 * (eta M.K P.C + Φ.ζ + HF Φ t.ext Cdg Ctr Xdg Xtr)
      + (M.d + 1) * ((2 + (M.d + 1) * (M.r * P.α + 1)) * Cnm) := by
  have s := whole_chain_core hP h.ext e.ext (h.lev lf ch) hΦ hν ht.ext hφ lf he.ext hζ a
  have a1 := mul_le_mul_of_nonneg_left ((keyT_le h n0).trans (add_le_add (k.nameT2 hP h.ext) le_rfl)) hP.α_pos
  have a2 := keyR_le h n1
  have e1 : P.α * P.τ0 = P.τ0 + P.εh := by have := hP.τ0.ne'; rw [α]; field_simp
  have e2 : P.α * (1.03 * (P.τ0 * B)) = 1.03 * B * (P.τ0 + P.εh) := by rw [← e1]; ring
  have c0 : 0 ≤ Cnm := (abs_nonneg _).trans (n0 0 (Nat.zero_le _))
  rw [nameR_eq h.ext (h.lev lf ch)] at s
  rw [Data.dn, if_neg lf] at a2
  rw [Data.rb] at a1
  push_cast at a1 a2
  refine s.trans ?_
  linarith [k.nameR0 hP h.ext, mul_nonneg (Nat.cast_nonneg (α := ℝ) M.d) c0]
end Par

end QuantumRewinding.WideBottomModel
