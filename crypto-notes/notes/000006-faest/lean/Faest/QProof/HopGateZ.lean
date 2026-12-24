import Faest.QProof.HopGateFin
import Faest.Proof.VoleReg
import Faest.Proof.TreeLeaves
namespace Faest
open Prog hiding pure bind
namespace HG0
variable {m d : Nat} {α σ : Type} {S : Sig}

theorem runA_range (h : WH S m σ) {K : α → σ → Fn m → QState d → Rat}
    (hK : ∀ a s H ψ, 0 ≤ K a s H ψ ∧ K a s H ψ ≤ qnorm ψ) (A : QProg S m d α) (s H ψ) :
    0 ≤ runA h A s H ψ K ∧ runA h A s H ψ K ≤ qnorm ψ := by
  induction A generalizing s H ψ with
  | pure a => exact hK ..
  | unif n k ih => exact ⟨avg_nonneg fun i => (ih i ..).1, avg_le fun i => (ih i ..).2⟩
  | query q k ih =>
    constructor
    · have := ev_mono (h q s) H (f := fun _ => 0) fun r => (ih r.1 r.2.1 (wr r.2.2 H) ψ).1
      rwa [ev_const] at this
    · have := ev_mono (h q s) H (g := fun _ => qnorm ψ) fun r => (ih r.1 r.2.1 (wr r.2.2 H) ψ).2
      rwa [ev_const] at this
  | gate U hU k ih => exact ⟨(ih ..).1, Rat.le_trans (ih ..).2 (hU ψ)⟩
  | measure b k ih =>
    have h1 := ih true s H (cut b true ψ)
    have h2 := ih false s H (cut b false ψ)
    have := qnorm_cut b ψ
    simp only [runA]; grind
  | qquery x put hk k ih =>
    have := ih s H fun w => ψ (put (H (x w)) w)
    rw [qnorm_perm ψ (fun w => put (H (x w)) w) fun w => by rw [(hk _ w).1, (hk _ w).2]] at this
    exact this

theorem runA_add (h0 h1 : WH S m σ) (isS : S.Q → Bool) {ε : Rat} (hε : 0 ≤ ε)
    (step : ∀ q s H (F0 F1 : S.R q × σ × Cache m → Rat) (N e : Rat), 0 ≤ N → 0 ≤ e →
      (∀ r, F0 r ≤ N) → (∀ r, 0 ≤ F1 r) → (∀ r, F0 r ≤ F1 r + e) →
      (h0 q s).ev H F0 ≤ (h1 q s).ev H F1 + e + if isS q then ε * N else 0)
    {K : α → σ → Fn m → QState d → Rat} (hK : ∀ a s H ψ, 0 ≤ K a s H ψ ∧ K a s H ψ ≤ qnorm ψ)
    (A : QProg S m d α) (j : Nat) (hj : A.AtMost isS (fun _ => false) j) (s H ψ) :
    runA h0 A s H ψ K ≤ runA h1 A s H ψ K + j * ε * qnorm ψ := by
  have nn : ∀ (j : Nat) (ψ : QState d), 0 ≤ j * ε * qnorm ψ := fun j ψ =>
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hε) (qnorm_nn ψ)
  induction A generalizing j s H ψ with
  | pure a => have := nn j ψ; simp only [runA]; grind
  | unif n k ih =>
    have := avg_mono fun i => ih i j (hj i) s H ψ
    rwa [avg_add, avg_const] at this
  | query q k ih =>
    simp only [runA]
    by_cases hq : isS q = true
    · simp only [QProg.AtMost, hq, ite_true] at hj
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have := step q s H _ _ (qnorm ψ) _ (qnorm_nn ψ) (nn j ψ)
        (fun r => (runA_range h0 hK (k r.1) r.2.1 (wr r.2.2 H) ψ).2)
        (fun r => (runA_range h1 hK (k r.1) r.2.1 (wr r.2.2 H) ψ).1)
        (fun r => ih r.1 j (hj.2 r.1) r.2.1 (wr r.2.2 H) ψ)
      rw [ite_eq_left hq] at this
      push_cast; grind
    · simp only [QProg.AtMost, hq, Bool.false_eq_true, ite_false] at hj
      have := step q s H _ _ (qnorm ψ) _ (qnorm_nn ψ) (nn j ψ)
        (fun r => (runA_range h0 hK (k r.1) r.2.1 (wr r.2.2 H) ψ).2)
        (fun r => (runA_range h1 hK (k r.1) r.2.1 (wr r.2.2 H) ψ).1)
        (fun r => ih r.1 j (hj r.1) r.2.1 (wr r.2.2 H) ψ)
      rw [ite_eq_right hq] at this
      grind
  | gate U hU k ih =>
    have := ih j hj s H (applyGate U ψ)
    have := Rat.mul_le_mul_of_nonneg_left (hU ψ) (Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) hε)
    simp only [runA]; grind
  | measure b k ih =>
    have h1 := ih true j (hj true) s H (cut b true ψ)
    have h2 := ih false j (hj false) s H (cut b false ψ)
    rw [← qnorm_cut b ψ]
    simp only [runA]; grind
  | qquery x put hk k ih =>
    have hj' : k.AtMost isS (fun _ => false) j := by simpa [QProg.AtMost] using hj
    have := ih j hj' s H fun w => ψ (put (H (x w)) w)
    rw [qnorm_perm ψ (fun w => put (H (x w)) w) fun w => by rw [(hk _ w).1, (hk _ w).2]] at this
    exact this

theorem runA_dead (h : WH S m σ) (D : σ → Prop) (hD : ∀ q s, D s → All (fun r => D r.2.1) (h q s))
    {K : α → σ → Fn m → QState d → Rat} (hK : ∀ a s H ψ, D s → K a s H ψ = 0)
    (A : QProg S m d α) (s) (hs : D s) (H ψ) : runA h A s H ψ K = 0 := by
  induction A generalizing s H ψ with
  | pure a => exact hK _ _ _ _ hs
  | unif n k ih => simp only [runA, ih _ s hs, avg_zero]
  | query q k ih =>
    exact (ev_congr_on (hD q s hs) H fun r hr => ih r.1 _ hr _ _).trans (ev_const ..)
  | gate U hU k ih => exact ih s hs _ _
  | measure b k ih => simp only [runA, ih _ s hs]; grind
  | qquery x put hk k ih => exact ih s hs _ _

theorem runA_drop (h0 h1 : WH S m σ) (D : σ → Prop) (hD : ∀ q s, D s → All (fun r => D r.2.1) (h0 q s))
    (step : ∀ q s H (F0 F1 : S.R q × σ × Cache m → Rat), (∀ r, D r.2.1 → F0 r = 0) →
      (∀ r, 0 ≤ F1 r) → (∀ r, F0 r ≤ F1 r) → (h0 q s).ev H F0 ≤ (h1 q s).ev H F1)
    {K : α → σ → Fn m → QState d → Rat} (hK : ∀ a s H ψ, 0 ≤ K a s H ψ ∧ K a s H ψ ≤ qnorm ψ)
    (hK0 : ∀ a s H ψ, D s → K a s H ψ = 0) (A : QProg S m d α) (s H ψ) :
    runA h0 A s H ψ K ≤ runA h1 A s H ψ K := by
  induction A generalizing s H ψ with
  | pure a => exact Rat.le_refl
  | unif n k ih => exact avg_mono fun i => ih i ..
  | query q k ih =>
    exact step q s H _ _ (fun r hr => runA_dead h0 D hD hK0 _ _ hr _ _)
      (fun r => (runA_range h1 hK ..).1) fun r => ih ..
  | gate U hU k ih => exact ih ..
  | measure b k ih =>
    have h1 := ih true s H (cut b true ψ)
    have h2 := ih false s H (cut b false ψ)
    simp only [runA]; grind
  | qquery x put hk k ih => exact ih ..

theorem ev_nonneg (p : Prog (RO m) α) (H : Fn m) {f : α → Rat} (h : ∀ a, 0 ≤ f a) : 0 ≤ p.ev H f := by
  have := ev_mono p H (f := fun _ => 0) h
  rwa [ev_const] at this
theorem ev_le_add (p : Prog (RO m) α) (H : Fn m) {f g : α → Rat} {e : Rat} (h : ∀ a, f a ≤ g a + e) :
    p.ev H f ≤ p.ev H g + e := by
  have := ev_mono p H h
  rwa [ev_add, ev_const] at this
end HG0

namespace Ctx
namespace HG
open HG0
variable {C : Ctx}

theorem all_stageA (mu δ ivpre nodes coms) :
    All (fun x : Mid C => C.Shape x.R) (stageA C mu δ ivpre nodes coms) :=
  all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ =>
    all_bind.2 (all_of_forall (fun _ => shaped_streams ..) _)) _)) _)

theorem avg_off_zero (hC : C.OK) (δ : C.Chal) {R : List (List C.Stream)} (hR : C.Shape R) :
    avg (fun p : Vector C.Stream C.P.tau × BitVec (10 * C.P.w) =>
      ind ((C.signerPre (C.setHid R δ p.1) p.2).u.setWidth C.P.lam = 0)) = 1 / 2 ^ C.P.lam := by
  have := reg_signerPre hC.params hC.tables hR δ fun t => ind (t.1.setWidth C.P.lam = 0)
  refine this.trans ?_
  haveI : Nonempty (Vector (BitVec C.P.ell) (C.P.tau - 1) × Vector C.K 10) :=
    ⟨(Vector.replicate _ 0, Vector.replicate _ 0)⟩
  rw [avg_prod]
  simp only [avg_const]
  exact avg_ind_setWidth_eq hC.params.ell_ge 0

theorem finK_range {d : Nat} {α : Type} (pk : α → C.View → Prog C.O Bool) (r s H) (ψ : QState d) :
    0 ≤ finK C pk r s H ψ ∧ finK C pk r s H ψ ≤ qnorm ψ :=
  ⟨(finK_QF pk r s H).nonneg ψ, (finK_QF pk r s H).le ψ⟩

theorem back_abort {k pk n} (h : Hd C) (x : Mid C) (ω : Om C n) (s H) {F0 F1 : Option Bits × V C × Cache C.P.M → Rat}
    {N e : Rat} (he : 0 ≤ e) (h0 : ∀ r, F0 r ≤ N) (h1 : ∀ r, 0 ≤ F1 r) (h2 : ∀ r, F0 r ≤ F1 r + e) :
    (back C k pk false false h x ω s).ev H F0 ≤
      (back C k pk false true h x ω s).ev H F1 + (e + ind (offO C h x ω = 0) * N) := by
  by_cases z : offO C h x ω = 0
  · have a := ev_mono (back C k pk false false h x ω s) H h0
    have b := ev_nonneg (back C k pk false true h x ω s) H h1
    rw [ev_const] at a
    rw [ind_true z]; grind
  · have e' : back C k pk false true h x ω s = back C k pk false false h x ω s := by
      simp [back]; exact fun e => absurd e z
    rw [e', ind_false z, Rat.zero_mul, Rat.add_zero]
    exact ev_le_add _ H h2

theorem val_abort (hC : C.OK) {d α} {A : QProg C.WSig C.P.M d α} {fin} {q qs} (hA : C.QBnd A q qs) (k pk H) :
    val C k pk false false A fin H ≤ val C k pk false true A fin H + qs / 2 ^ C.P.lam := by
  have hε : (0 : Rat) ≤ 1 / 2 ^ C.P.lam := Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide)))
  have := runA_add (hW C k pk false false) (hW C k pk false true) WQ.isSign hε (fun q s H F0 F1 N e hN he h0 h1 h2 => by
    cases q with
    | ro q => simp only [WQ.isSign, Bool.false_eq_true, ite_false, Rat.add_zero]; exact h2 _
    | sign msg =>
      simp only [WQ.isSign, ite_true, hW, sgn, ev_bind, Rat.add_assoc]
      refine ev_le_add _ H fun h => ?_
      simp only [ev_coins, avg_prod (α := BitVec 128), avg_prod (α := Vector C.Key _),
        avg_prod (α := Vector C.Com _)]
      have up : ∀ {β : Type} [Enum β] [Nonempty β] {f g : β → Rat} {c : Rat}, (∀ b, f b ≤ g b + c) →
          avg f ≤ avg g + c := fun hh => by
        have := avg_mono hh
        rwa [avg_add, avg_const] at this
      haveI : Nonempty (Vector C.Key (C.revealed (C.chalOf h.a3)).length) := ⟨Vector.replicate _ 0⟩
      haveI : Nonempty (Vector C.Com C.P.tau) := ⟨Vector.replicate _ 0⟩
      haveI : Nonempty (Vector C.Stream C.P.tau × BitVec (10 * C.P.w)) := ⟨(Vector.replicate _ 0, 0)⟩
      refine up fun iv => up fun nodes => up fun coms => ?_
      simp only [mid, ev_bind, ← ev_avg]
      have := ev_mono_on (all_stageA h.mu (C.chalOf h.a3) iv nodes.toList coms) H
        (g := fun x => avg (fun p => (back C k pk false true h x (iv, nodes, coms, p) s).ev H F1)
          + (e + 1 / 2 ^ C.P.lam * N)) fun x hx => by
          have := avg_mono fun p => back_abort (k := k) (pk := pk) h x (iv, nodes, coms, p) s H he h0 h1 h2
          rw [avg_add, avg_add, avg_const, avg_mul_right] at this
          rw [← avg_off_zero hC (C.chalOf h.a3) hx]
          exact this
      rw [ev_add, ev_const] at this
      exact this)
    (finK_range fin) A qs hA.2 ([], false) H (qinit d)
  have b := Rat.mul_le_mul_of_nonneg_left (qnorm_qinit (d := d))
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := qs)) hε)
  have c : (qs : Rat) * (1 / 2 ^ C.P.lam) * 1 = qs / 2 ^ C.P.lam := by
    simp only [Rat.div_def]; grind
  unfold val; grind

theorem val_noabort {d α} {A : QProg C.WSig C.P.M d α} {fin} (k pk H) :
    val C k pk true true A fin H ≤ val C k pk true false A fin H := by
  refine runA_drop _ _ (fun s => s.2 = true) (fun q s hs => ?_) (fun q s H F0 F1 h0 h1 h2 => ?_)
    (finK_range fin) (fun a s H ψ hs => ?_) _ _ _ _
  · cases q with
    | ro q => exact fun _ => hs
    | sign msg =>
      refine all_bind.2 (all_of_forall (fun h => all_bind.2 (all_of_forall (fun ω =>
        all_bind.2 (all_of_forall (fun x => ?_) _)) _)) _)
      unfold back; simp only []; split
      · rfl
      · exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => hs) _)) _)
  · cases q with
    | ro q => exact h2 _
    | sign msg =>
      simp only [hW, sgn, mid, ev_bind]
      refine ev_mono _ H fun h => ev_mono _ H fun ω => ev_mono _ H fun x => ?_
      by_cases z : offO C h x ω = 0
      · have e : back C k pk true true h x ω s = .pure (none, (s.1, true), []) := by simp [back, z]
        rw [e, ev_pure, h0 _ rfl]
        exact ev_nonneg _ H h1
      · have e : back C k pk true true h x ω s = back C k pk true false h x ω s := by
          simp [back]; exact fun e => absurd e z
        rw [e]; exact ev_mono _ H h2
  · simp only [finK, finP, ev_bind, ev_pure, hs, Bool.not_true, Bool.false_and, b2r, Bool.false_eq_true,
      ite_false, Rat.zero_mul, ev_const]

end HG
end Ctx
end Faest
