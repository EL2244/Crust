import Model.Reject.Pieces2
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace PiecesAux

def Rep (n T : Nat) (F : (Nat → ℝ) → ℝ) : Prop :=
  ∃ ψ : Nat → List Nat → ℝ, (∀ m, Sym (ψ m)) ∧ ∀ y, F y = sumTo T (fun m => poly 1 n m (ψ m) y)

theorem lin_poly (v : ℝ) (n m : Nat) (y : Nat → ℝ) {α : Type} {E : (α → ℝ) → ℝ} (h : LinExp E) (ψ : α → List Nat → ℝ) :
    E (fun a => poly v n m (ψ a) y) = poly v n m (fun w => E (fun a => ψ a w)) y := by
  unfold poly
  rw [lin_sumVec h]
  exact sumVec_congr (fun w _ _ => lin_mul_right h _ _)

theorem poly_smul (v : ℝ) (n m : Nat) (y : Nat → ℝ) (c : ℝ) (ψ : List Nat → ℝ) :
    poly v n m (fun w => c * ψ w) y = c * poly v n m ψ y := by
  unfold poly
  rw [← sumVec_mul_left]
  exact sumVec_congr (fun w _ _ => Semiring.mul_assoc _ _ _)

theorem Rep.smul {n T : Nat} {F : (Nat → ℝ) → ℝ} (h : Rep n T F) (c : ℝ) : Rep n T (fun y => c * F y) := by
  obtain ⟨ψ, h1, h2⟩ := h
  refine ⟨fun m w => c * ψ m w, fun m u u' p => by show c * _ = c * _; rw [h1 m u u' p], fun y => ?_⟩
  show c * F y = _
  rw [h2, ← sumTo_mul_left]
  exact sumTo_congr (fun m _ => (poly_smul 1 n m y c (ψ m)).symm)

theorem Rep.widen {n T T' : Nat} {F : (Nat → ℝ) → ℝ} (h : Rep n T F) (hT : T ≤ T') : Rep n T' F := by
  obtain ⟨ψ, h1, h2⟩ := h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hT
  refine ⟨fun m => if m < T then ψ m else fun _ => 0, fun m => ?_, fun y => ?_⟩
  · show Sym (if m < T then _ else _)
    split
    · exact h1 m
    · exact fun _ _ _ => rfl
  · rw [h2, sumTo_split, sumTo_eq_zero (n := j) (fun i _ => by
      show poly 1 n (T + i) (if T + i < T then _ else _) y = 0
      rw [if_neg (by omega), poly_zero]), Semiring.add_zero]
    exact sumTo_congr (fun m hm => by
      show _ = poly 1 n m (if m < T then _ else _) y
      rw [if_pos hm])

theorem rep_lin {n T : Nat} {α : Type} {E : (α → ℝ) → ℝ} (h : LinExp E) (ok : α → Prop)
    (hE : ∀ F G : α → ℝ, (∀ a, ok a → F a = G a) → E F = E G) {F : α → (Nat → ℝ) → ℝ} (hF : ∀ a, ok a → Rep n T (F a)) :
    Rep n T (fun y => E (fun a => F a y)) := by
  have ex : ∀ a, ∃ ψ : Nat → List Nat → ℝ, (∀ m, Sym (ψ m)) ∧
      (ok a → ∀ y, F a y = sumTo T (fun m => poly 1 n m (ψ m) y)) := fun a => by
    by_cases x : ok a
    · obtain ⟨ψ, h1, h2⟩ := hF a x
      exact ⟨ψ, h1, fun _ => h2⟩
    · exact ⟨fun _ _ => 0, fun _ _ _ _ => rfl, fun y => absurd y x⟩
  obtain ⟨ψ, hψ⟩ := Classical.axiomOfChoice ex
  refine ⟨fun m w => E (fun a => ψ a m w), fun m u u' p => ?_, fun y => ?_⟩
  · show E _ = E _
    congr 1; funext a; exact (hψ a).1 m u u' p
  · show E _ = _
    rw [hE _ _ (fun a ha => (hψ a).2 ha y), lin_sumTo h]
    exact sumTo_congr (fun m _ => lin_poly 1 n m y h (fun a => ψ a m))

theorem nsq_hat {n k : Nat} {A : Nat → Nat → ℝ} (hA : Orth n k A) (m : Nat) :
    ∀ φ : List Nat → ℝ, nsq n m (hat k A φ) = nsq k m φ := by
  induction m with
  | zero => intro φ; rfl
  | succ m ih =>
    intro φ
    rw [← nsq_contr_sum hA m φ]
    unfold nsq
    rw [sumVec_succ]
    exact sumTo_congr (fun i _ => ih (contr k (A i) φ))

theorem Rep.rot {n T : Nat} {F : (Nat → ℝ) → ℝ} (h : Rep n T F) (g : GSeq) {A : Nat → Nat → ℝ} (hA : Orth n n A) {L : ℝ}
    (hL : IsLim (fun N => g.E n N (fun y => F y * F y)) L) :
    IsLim (fun N => g.E n N (fun y => F (tmul n A y) * F (tmul n A y))) L := by
  obtain ⟨ψ, h1, h2⟩ := h
  have a := lim_sum_sq g n T ψ h1
  have b := lim_sum_sq g n T (fun m => hat n A (ψ m)) (fun m => (h1 m).hat n A)
  simp only [← h2] at a
  rw [sumTo_congr (fun m _ => by rw [nsq_hat hA]), ← IsLim.unique hL a] at b
  have e : ∀ y, F (tmul n A y) = sumTo T (fun m => poly 1 n m (hat n A (ψ m)) y) := fun y => by
    rw [h2]; exact sumTo_congr (fun m _ => poly_rot 1 hA m (h1 m) y)
  simp only [e]
  exact b

noncomputable def selM (J : List Nat) : Nat → Nat → ℝ := fun i t => iv (i = J.getD t 0)

theorem tmul_selM {n k t : Nat} {J : List Nat} (hJ : IsSub n k J) (ht : t < k) (y : Nat → ℝ) :
    tmul n (selM J) y t = y (J.getD t 0) := by
  unfold tmul selM
  rw [sumTo_single n _ _ (getD_lt hJ ht) (fun i _ hi => by rw [iv_false hi, Semiring.zero_mul]), iv_true rfl,
    Semiring.one_mul]

theorem orth_selM {n k : Nat} {J : List Nat} (hJ : IsSub n k J) : Orth n k (selM J) := fun t t' ht ht' => by
  have := tmul_selM hJ ht (fun i => selM J i t')
  unfold tmul at this
  rw [this]
  unfold selM
  by_cases e : t = t'
  · rw [iv_true e, iv_true ((getD_inj hJ ht ht').2 e)]
  · rw [iv_false e, iv_false (fun x => e ((getD_inj hJ ht ht').1 x))]

theorem rep_esym {c : Nat → ℝ} {M : Nat} (hc : Cut c M) (n k : Nat) :
    Rep n (k * M + 1) (fun y => esym n k (fun j => qf c M (y j))) :=
  rep_lin (lin_sumSub n k) (IsSub n k) (fun _ _ h => sumSub_congr h)
    (F := fun J y => prodTo k (fun t => qf c M (y (J.getD t 0)))) (fun J hJ =>
      ⟨fun m => hat k (selM J) (phi c k), fun _ => (sym_phi c k).hat k _, fun y => by
        refine (prod_qf hc k (fun t => y (J.getD t 0))).trans ?_
        exact sumTo_congr (fun m _ => by
          rw [← poly_rot 1 (orth_selM hJ) m (sym_phi c k) y]
          exact poly_congr 1 k m (fun _ _ _ => rfl) (fun t ht => (tmul_selM hJ ht y).symm))⟩)

noncomputable def TG (a : Nat → ℝ) : Nat → (Nat → ℝ) → ℝ
  | 0, G => G 0
  | n + 1, G => TG a n G + a n * TG a n (fun k => G (k + 1))

theorem esym_big (a : Nat → ℝ) (n : Nat) : ∀ k, n < k → esym n k a = 0 := by
  induction n with
  | zero => intro k hk; obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; rfl
  | succ n ih =>
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [esym_succ, ih _ (by omega), ih _ (by omega)]; grind

theorem TG_eq (a : Nat → ℝ) (n : Nat) : ∀ G, TG a n G = sumTo (n + 1) (fun k => G k * esym n k a) := by
  induction n with
  | zero => intro G; rw [sumTo_succ, sumTo_zero, esym_zero]; show G 0 = _; grind
  | succ n ih =>
    intro G
    show TG a n G + a n * TG a n _ = _
    rw [ih, ih, sumTo_succ' (n + 1), esym_zero,
      sumTo_congr (n := n + 1) (f := fun i => G (i + 1) * esym (n + 1) (i + 1) a)
        (g := fun i => G (i + 1) * esym n (i + 1) a + a n * (G (i + 1) * esym n i a))
        (fun i _ => by rw [esym_succ]; grind), sumTo_add, sumTo_mul_left,
      sumTo_succ n (fun i => G (i + 1) * esym n (i + 1) a), esym_big a n (n + 1) (by omega),
      sumTo_succ' n (fun k => G k * esym n k a), esym_zero]
    grind

theorem TG_congr {a a' : Nat → ℝ} (n : Nat) (h : ∀ j, j < n → a j = a' j) : ∀ G, TG a n G = TG a' n G := by
  induction n with
  | zero => intro G; rfl
  | succ n ih =>
    intro G
    show TG a n G + a n * TG a n _ = TG a' n G + a' n * TG a' n _
    rw [ih (fun j hj => h j (by omega)), ih (fun j hj => h j (by omega)), h n (by omega)]

theorem E_snoc (g : GSeq) (n N : Nat) (F : (Nat → ℝ) → ℝ) :
    g.E (n + 1) N F = g.E n N (fun y => E1 (g.h N) (g.K N) (fun a => F (upd y n (g.h N * (a : ℝ))))) := by
  unfold GSeq.E EA
  rw [vecE_snoc]
  congr 1; funext k
  congr 1; funext a
  congr 1; funext i
  unfold pt upd
  split <;> rfl

theorem lim_TG (g : GSeq) (q : ℝ → ℝ) {χ : ℝ}
    (h1 : IsLim (fun N => E1 (g.h N) (g.K N) (fun a => q (g.h N * (a : ℝ)))) 0)
    (h2 : IsLim (fun N => E1 (g.h N) (g.K N) (fun a => q (g.h N * (a : ℝ)) * q (g.h N * (a : ℝ)))) χ) (n : Nat) :
    ∀ G G' : Nat → ℝ, IsLim (fun N => g.E n N (fun y => TG (fun j => q (y j)) n G * TG (fun j => q (y j)) n G'))
      (TG (fun _ => χ) n (fun k => G k * G' k)) := by
  induction n with
  | zero =>
    intro G G'
    exact lim_congr (IsLim.const _) (ev_of_forall (fun N => ((g.mean_E 0 N).const _).symm))
  | succ n ih =>
    intro G G'
    have L := IsLim.add (IsLim.add (ih G G') (IsLim.mul h1 (IsLim.add (ih G (fun k => G' (k + 1))) (ih (fun k => G (k + 1)) G'))))
      (IsLim.mul h2 (ih (fun k => G (k + 1)) (fun k => G' (k + 1))))
    rw [Semiring.zero_mul, Semiring.add_zero] at L
    refine lim_congr L (ev_of_forall (fun N => ?_))
    have l := (g.mean_E n N).toLinExp
    have m1 := mean_E1 (g.h N) (g.K N)
    rw [E_snoc, ← l.add, ← l.smul, ← l.smul, ← l.add, ← l.add]
    congr 1; funext y
    have e : ∀ (x : ℝ) (H : Nat → ℝ), TG (fun j => q (upd y n x j)) (n + 1) H
        = TG (fun j => q (y j)) n H + q x * TG (fun j => q (y j)) n (fun k => H (k + 1)) := fun x H => by
      have c : ∀ H', TG (fun j => q (upd y n x j)) n H' = TG (fun j => q (y j)) n H' :=
        TG_congr n (fun j hj => by rw [upd_ne y x (by omega)])
      show TG _ n H + q (upd y n x n) * TG _ n _ = _
      rw [c, c, upd_self]
    simp only [e]
    generalize TG (fun j => q (y j)) n G = A
    generalize TG (fun j => q (y j)) n G' = A'
    generalize TG (fun j => q (y j)) n (fun k => G (k + 1)) = B
    generalize TG (fun j => q (y j)) n (fun k => G' (k + 1)) = B'
    have e2 : (fun a : Int => (A + q (g.h N * (a : ℝ)) * B) * (A' + q (g.h N * (a : ℝ)) * B'))
        = fun a : Int => ((fun _ => A * A') a + q (g.h N * (a : ℝ)) * (A * B' + B * A'))
          + q (g.h N * (a : ℝ)) * q (g.h N * (a : ℝ)) * (B * B') := by
      funext a; show _ = A * A' + _ + _; grind
    rw [e2, m1.toLinExp.add, m1.toLinExp.add, m1.const, lin_mul_right m1.toLinExp, lin_mul_right m1.toLinExp]

theorem E_one (g : GSeq) (N : Nat) (f : ℝ → ℝ) :
    g.E 1 N (fun y => f (y 0)) = E1 (g.h N) (g.K N) (fun a => f (g.h N * (a : ℝ))) := by
  have := g.E_prod 1 N (fun _ => f)
  simp only [prodTo_succ, prodTo_zero, Semiring.one_mul] at this
  exact this

theorem qf_eq {c : Nat → ℝ} {M : Nat} (hc : Cut c M) (y : Nat → ℝ) :
    qf c M (y 0) = sumTo (M + 1) (fun m => poly 1 1 m (phi c 1) y) := by
  have := prod_qf hc 1 y
  rwa [prodTo_succ, prodTo_zero, Semiring.one_mul, Nat.one_mul] at this

theorem cp_one (e : Nat → ℝ) (m : Nat) : cp e 1 m = e m := by
  show sumTo (m + 1) (fun d => e d * iv (m - d = 0)) = _
  rw [sumTo_single (m + 1) m _ (by omega) (fun i _ _ => by rw [iv_false (by omega), Semiring.mul_zero]),
    iv_true (by omega), Semiring.mul_one]

theorem lim_q1 {c : Nat → ℝ} {M : Nat} (hc : Cut c M) (g : GSeq) :
    IsLim (fun N => E1 (g.h N) (g.K N) (fun a => qf c M (g.h N * (a : ℝ)))) 0 := by
  have h := lim_sumTo (M + 1) (x := fun N m => g.E 1 N (poly 1 1 m (phi c 1))) (fun m _ => g.lim_one 1 m (phi c 1))
  rw [sumTo_eq_zero (fun m _ => by
    split
    · unfold phi
      rw [prodTo_succ, List.count_nil, hc.1]; grind
    · rfl)] at h
  refine lim_congr h (ev_of_forall (fun N => ?_))
  rw [← E_one g N (qf c M), ← lin_sumTo (g.mean_E 1 N).toLinExp]
  simp only [qf_eq hc]

theorem lim_q2 {c : Nat → ℝ} {M : Nat} (hc : Cut c M) (g : GSeq) :
    IsLim (fun N => E1 (g.h N) (g.K N) (fun a => qf c M (g.h N * (a : ℝ)) * qf c M (g.h N * (a : ℝ)))) (chi c M) := by
  have h := lim_sum_sq g 1 (M + 1) (fun _ => phi c 1) (fun _ => sym_phi c 1)
  rw [sumTo_congr (fun m _ => by rw [nsq_phi, cp_one])] at h
  refine lim_congr h (ev_of_forall (fun N => ?_))
  rw [← E_one g N (fun v => qf c M v * qf c M v)]
  simp only [qf_eq hc]

end PiecesAux
open PiecesAux

variable {n k M : Nat} {U : Nat → Nat → ℝ} {c : Nat → ℝ}

theorem normEv_many (h : Hada n U) (hc : Cut c M) (g : GSeq) (k0 : Nat) {a : ℝ} (ha : 0 ≤ a)
    (hb : sumTo n (fun k => if k0 ≤ k + 1 then (choose n (k + 1) : ℝ) * chi c M ^ (k + 1) else 0) ≤ a * a) :
    NormEv g n 1 (fun _ y => sumTo n (fun k => if k0 ≤ k + 1 then ek n U c M (k + 1) y else 0)) a := by
  let G : Nat → ℝ := fun k => if 1 ≤ k ∧ k0 ≤ k then 1 else 0
  have G0 : G 0 = 0 := if_neg (by omega)
  have G1 : ∀ k (x : ℝ), G (k + 1) * x = if k0 ≤ k + 1 then x else 0 := fun k x => by
    show (if 1 ≤ k + 1 ∧ k0 ≤ k + 1 then (1 : ℝ) else 0) * x = _
    by_cases e : k0 ≤ k + 1
    · rw [if_pos ⟨by omega, e⟩, if_pos e, Semiring.one_mul]
    · rw [if_neg (fun x => e x.2), if_neg e, Semiring.zero_mul]
  have GG : (fun k => G k * G k) = G := by
    funext k
    show (if _ then (1 : ℝ) else 0) * (if _ then (1 : ℝ) else 0) = if _ then (1 : ℝ) else 0
    split <;> grind
  have TGs : ∀ b : Nat → ℝ, TG b n G = sumTo n (fun k => if k0 ≤ k + 1 then esym n (k + 1) b else 0) := fun b => by
    rw [TG_eq, sumTo_succ', G0, Semiring.zero_mul, sumTo_congr (fun k _ => G1 k _)]; grind
  let F : (Nat → ℝ) → ℝ := fun y => TG (fun j => qf c M (y j)) n G
  have rep : Rep n (n * M + 1) F := by
    have := rep_lin (n := n) (T := n * M + 1) (pos_sumTo (n + 1)).toLinExp (fun k => k < n + 1)
      (fun _ _ h => sumTo_congr h) (F := fun k y => G k * esym n k (fun j => qf c M (y j)))
      (fun k hk => ((rep_esym hc n k).widen (Nat.succ_le_succ (Nat.mul_le_mul_right M (by omega)))).smul (G k))
    obtain ⟨ψ, p1, p2⟩ := this
    exact ⟨ψ, p1, fun y => by rw [← p2 y]; exact TG_eq _ n G⟩
  have lim0 := lim_TG g (qf c M) (lim_q1 hc g) (lim_q2 hc g) n G G
  rw [GG, TGs] at lim0
  have val : sumTo n (fun k => if k0 ≤ k + 1 then esym n (k + 1) (fun _ => chi c M) else 0) ≤ a * a := by
    refine Std.le_trans (Std.le_of_eq (sumTo_congr (fun k _ => ?_))) hb
    have e : esym n (k + 1) (fun _ => chi c M) = (choose n (k + 1) : ℝ) * chi c M ^ (k + 1) := by
      show sumSub n (k + 1) (fun _ => prodTo (k + 1) (fun _ => chi c M)) = _
      rw [prodTo_const, sumSub_const]
    rw [e]
  generalize sumTo n (fun k => if k0 ≤ k + 1 then esym n (k + 1) (fun _ => chi c M) else 0) = L at lim0 val
  classical
  let X : Nat → (Nat → Int) → ℝ := fun N o =>
    if ∀ i, i < n → IsSign (o i) then g.E n N (fun y => F (VV n U o y) * F (VV n U o y)) else L
  have limX := (mean_sgnE n).lim X (fun _ => L) (fun o => by
    by_cases e : ∀ i, i < n → IsSign (o i)
    · exact lim_congr (rep.rot g (orth_sign h e) lim0) (ev_of_forall (fun N => (if_pos e).symm))
    · exact lim_congr (IsLim.const L) (ev_of_forall (fun N => (if_neg e).symm)))
  rw [(mean_sgnE n).const] at limX
  intro a' haa
  have lt : L < a' ^ (2 * 1) := by
    rw [sq_eq]
    have := mul_pos' (show 0 < a' - a by grind) (show 0 < a' + a by grind)
    grind
  refine (lim_ev_le limX lt).mono (fun N hN => Std.le_trans ?_ hN)
  have e1 : ∀ y, sumTo n (fun k => if k0 ≤ k + 1 then ek n U c M (k + 1) y else 0) = sgnE n (fun o => F (VV n U o y)) :=
    fun y => by
      show _ = sgnE n (fun o => TG _ n G)
      simp only [TGs]
      rw [lin_sumTo (lin_sgnE n)]
      apply sumTo_congr; intro k _
      split
      · rfl
      · exact (lin_zero (lin_sgnE n)).symm
  rw [sgnE_congr (F := X N) (G := fun o => g.E n N (fun y => F (VV n U o y) * F (VV n U o y))) (fun o e => if_pos e),
    ← g.comm_E n N _ (sgnE n) (lin_sgnE n)]
  refine (g.mean_E n N).mono _ _ (fun y => ?_)
  show sumTo n _ ^ (2 * 1) ≤ _
  rw [sq_eq, e1]
  exact jensen_sq (mean_sgnE n) _

end Rej
