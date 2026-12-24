import IncrementalProofs.FrameBounds
import IncrementalProofs.VerifierQueryTree
/-! The attack bound: the cheater is a mixture of q-query trees, q = 4Sm + O(SMt). -/
open Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option synthInstance.maxSize 2048
namespace IncrementalProofs
open Law Real Rev
section
variable {D Ω α β : Type} [Nonempty Ω]
/-- L is a query tree of depth v -/
def Loc.Tree (L : Loc D Ω α) (v : ℕ) : Prop := Cov (Ω := fun _ => Ω) v fun O p => p ∈ L.pts O
theorem alg_det (g : (D → Ω) → β) : ∀ (A : Alg D (fun _ => Ω) Unit) v (c : (D → Ω) → Prop), A.Depth v →
    (∀ O O', c O → c O' → (∀ p ∈ A.trace O, O p = O' p) → g O = g O') →
    ∃ B : Alg D (fun _ => Ω) β, B.Depth v ∧ ∀ O, c O → B.run O = g O ∧ B.trace O = A.trace O
  | .ret _, _, c, _, h => ⟨.ret (g (Classical.epsilon c)), trivial, fun O hO =>
      ⟨h _ _ (Classical.epsilon_spec ⟨O, hO⟩) hO (by simp [Alg.trace]), rfl⟩⟩
  | .ask _ _, 0, _, d, _ => d.elim
  | .ask y k, v+1, c, d, h => by
      have := fun w => alg_det g (k w) v (fun O => c O ∧ O y = w) (d w) fun O O' a b e =>
        h O O' a.1 b.1 fun p hp => by
          rcases List.mem_cons.1 hp with rfl | hp
          · exact a.2.trans b.2.symm
          · exact e p (a.2 ▸ hp)
      choose B h1 h2 using this
      exact ⟨.ask y B, h1, fun O hO => ⟨(h2 _ O ⟨hO, rfl⟩).1, congrArg (y :: ·) (h2 _ O ⟨hO, rfl⟩).2⟩⟩
theorem Loc.Tree.alg {L : Loc D Ω α} {v} (g : (D → Ω) → β)
    (hg : ∀ O O', (∀ p ∈ L.pts O, O p = O' p) → g O = g O') : L.Tree v →
    ∃ B : Alg D (fun _ => Ω) β, B.Depth v ∧ ∀ O, B.run O = g O ∧ ∀ p ∈ L.pts O, p ∈ B.trace O
  | ⟨A, d, h⟩ => by
      obtain ⟨B, h1, h2⟩ := alg_det g A v (fun _ => True) d fun O O' _ _ e =>
        hg O O' fun p hp => e p (h O p hp)
      exact ⟨B, h1, fun O => ⟨(h2 O trivial).1, (h2 O trivial).2 ▸ h O⟩⟩
theorem Loc.Tree.bind {L : Loc D Ω α} {g : α → Loc D Ω β} {a v} (h : L.Tree a) (hg : ∀ z, (g z).Tree v) :
    (L.bind g).Tree (a+v) := by
  obtain ⟨B, h1, h2⟩ := h.alg L.run fun O O' e => (L.loc O O' e).1.symm
  choose C h3 h4 using hg
  refine ⟨B.bind C, Alg.Depth.bind h3 h1, fun O p hp => ?_⟩
  rw [Alg.trace_bind, (h2 O).1]
  exact List.mem_append.2 ((Finset.mem_union.1 hp).imp ((h2 O).2 p) (h4 _ O p))
theorem Loc.Tree.run {L : Loc D Ω α} {v} (h : L.Tree v) : Comp (Ω := fun _ => Ω) L.run v := by
  obtain ⟨B, h1, h2⟩ := h.alg L.run fun O O' e => (L.loc O O' e).1.symm
  exact ⟨B, h1, fun O => (h2 O).1⟩
theorem Loc.Tree.view [Fintype D] [Fintype Ω] {L : Loc D Ω α} {v} (h : L.Tree v) :
    Comp (Ω := fun _ => Ω) L.view v := by
  obtain ⟨B, h1, h2⟩ := h.alg L.view fun O O' e => ((L.view_eq O O').2 fun x hx => (e x hx).symm).symm
  exact ⟨B, h1, fun O => (h2 O).1⟩
theorem alg_ovr (s : Finset D) (u : D → Ω) : ∀ (A : Alg D (fun _ => Ω) Unit) v, A.Depth v →
    ∃ B : Alg D (fun _ => Ω) Unit, B.Depth v ∧ ∀ O, B.trace O = A.trace (ovr s u O)
  | .ret _, _, _ => ⟨.ret (), trivial, fun _ => rfl⟩
  | .ask _ _, 0, d => d.elim
  | .ask y k, v+1, d => by
      choose B h1 h2 using fun w => alg_ovr s u (k w) v (d w)
      exact ⟨.ask y fun w => B (if y ∈ s then u y else w), fun _ => h1 _,
        fun O => congrArg (y :: ·) (h2 _ O)⟩
theorem Loc.Tree.ovr {L : Loc D Ω α} {v} (s u) : L.Tree v →
    Cov (Ω := fun _ => Ω) v fun O p => p ∈ L.pts (ovr s u O)
  | ⟨A, d, h⟩ => by
      obtain ⟨B, h1, h2⟩ := alg_ovr s u A v d
      exact ⟨B, h1, fun O p hp => h2 O ▸ h _ p hp⟩
end
theorem Push.under {A W R : Type} [Fintype A] [Fintype W] [Fintype R] (a : Law A) {μ : Law W} {ρ : Law R}
    {f : W → R → W} (h : Push (μ.prod ρ) μ fun z => f z.1 z.2) :
    Push ((a.prod μ).prod ρ) (a.prod μ) fun z => (z.1.1, f z.1.2 z.2) :=
  (Push.assoc a μ ρ).trans (Push.right a fun _ => h)

theorem Cfg.att_tree {W0 Fr X Co Pi Vc Z Y H I D Ω : Type} {M t : ℕ} [Fintype W0] [Fintype X] [Fintype Co]
    [Fintype Vc] [Fintype H] [Fintype D] [Nonempty Ω] (P : Cfg W0 Fr X Co Pi Vc Z Y H I D Ω M)
    (hg : ∀ f a x pf, (P.glue f a x pf).Tree t) (hV : ∀ f a x u v, (P.V f a x u v).Tree t) (tb d x v) :
    (P.att tb d x v).Tree (t + t) := by
  unfold Cfg.att
  refine Loc.Tree.bind ?_ fun _ => hV _ _ _ _ _
  exact (hg _ _ _ _).ovr _ _
namespace Frm
variable {Zs C0 B X Co Pi Vc Z D Ω K : Type} {M t n : ℕ} [Fintype Zs] [Fintype C0] [Fintype B] [Nonempty B]
  [Fintype X] [Fintype Co] [Fintype Pi] [Nonempty Pi] [Fintype Vc] [Fintype D] [Fintype Ω] [Nonempty Ω] [NeZero M]
  [Field K] [Fintype K] (F : Frm Zs C0 B X Co Pi Vc Z D Ω M t) (e : K ≃ (Fin (M * t) → Ω))
  (ι : Fin (2 ^ n) ↪ K)
/-- same coins, another oracle -/
def sw : ∀ i, ((F.cfg e ι).proc i).W → (D → Ω) → ((F.cfg e ι).proc i).W
  | 0, w, O => (w.1, w.2.1, O)
  | i+1, z, O => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, sw i z.2.2.2.2 O)
theorem sw_push : ∀ i, Push (((F.cfg e ι).proc i).μ.prod (RO D Ω)) ((F.cfg e ι).proc i).μ
    fun z => F.sw e ι i z.1 z.2
  | 0 => Push.under F.ζ (f := fun w O => (w.1, O))
      (Push.under F.κ0 (f := fun _ O => O) (Push.snd (RO D Ω) (RO D Ω)))
  | i+1 => Push.under _ (f := fun z O => (z.1, z.2.1, z.2.2.1, F.sw e ι i z.2.2.2 O))
      (Push.under _ (f := fun z O => (z.1, z.2.1, F.sw e ι i z.2.2 O))
        (Push.under _ (f := fun z O => (z.1, F.sw e ι i z.2 O)) (Push.under _ (sw_push i))))
theorem sw_pj : ∀ i w O, ((F.cfg e ι).proc i).pj (F.sw e ι i w O) =
    ((((F.cfg e ι).proc i).pj w).1, (((F.cfg e ι).proc i).pj w).2.1, O)
  | 0, _, _ => rfl
  | i+1, _, O => sw_pj i _ O
theorem sw_rows : ∀ i w O, (F.cfg e ι).rows i (F.sw e ι i w O) = (F.cfg e ι).rows i w
  | 0, _, _ => rfl
  | i+1, z, O => congrArg (· + cond z.1 1 0) (sw_rows i _ O)
/-- S proofs of m queries, S public runs, makers, glue and V on any oracle -/
structure Cost (S m : ℕ) : Prop where
  y : ∀ z c, Comp (Ω := fun _ => Ω) (fun O => F.y (z, c, O)) (S * m)
  T : ∀ ρ, (F.T ρ).Tree (S * t)
  mak : ∀ z x c, Comp (Ω := fun _ => Ω) (F.mak z x c) m
  glue : ∀ f a x pf, (F.glue f a x pf).Tree t
  V : ∀ z a x u v, (F.V z a x u v).Tree t
variable {F} {S m : ℕ} (H : F.Cost S m)
include H
theorem sw_comp : ∀ i w, Comp (Ω := fun _ => Ω) (fun O => ((F.cfg e ι).proc i).s.r (F.sw e ι i w O))
    (S * m + S * t + (F.cfg e ι).rows i w * (m + M * t) + i * (t + t))
  | 0, w => ((H.y w.1 w.2.1).bind fun b => (H.T (⟨w.1, ()⟩, b)).view.map
      fun τ => (((⟨w.1, ()⟩ : Σ _ : Zs, Unit), b), τ)).of (by omega) fun _ => rfl
  | i+1, (true, vd, cx, co, w) => by
      let s := (F.cfg e ι).proc i
      have hp : ∀ ρ, (pre (s.cl ρ) M).Tree (M * t) := fun ρ =>
        (Cov.ex (P := fun i O p => ∃ h : i < M, p ∈ (s.cl ρ ⟨i, h⟩).pts O) M fun i hi =>
          (F.tree ((s.fr ρ.1.2).1.1.1, (s.fr ρ.1.2).1.2) ⟨i, hi⟩ ρ.1.1.2 ρ.2 (ρ.1.1.1 ⟨i, hi⟩)).mono le_rfl
            fun _ _ h => h.2).mono le_rfl fun _ _ h => by
          obtain ⟨b, _, h⟩ := (mem_pre _ _ _ _).1 h; exact ⟨b, b.2, b.2, h⟩
      refine ((sw_comp i w).bind fun r => (H.mak (s.fr r).1.1.1 cx.2 co).bind fun pf =>
        (hp (⟨cx, r⟩, pf)).view.map fun τ => (⟨true, .inl ((⟨cx, r⟩, pf), τ)⟩ : s.next.R)).of ?_ fun O => ?_
      · show _ ≤ _ + ((F.cfg e ι).rows i w + 1) * _ + _
        simp only [add_mul]; omega
      · have : O = (F.cfg e ι).O0 (s.pj (F.sw e ι i w O)) := by rw [sw_pj]; rfl
        generalize hw : F.sw e ι i w O = w' at this
        show _ = s.next.s.r (true, vd, cx, co, F.sw e ι i w O)
        rw [hw, this]; rfl
  | i+1, (false, vd, cx, co, w) => by
      let s := (F.cfg e ι).proc i
      have hp : ∀ ρ, (s.aT s.xf ρ).Tree (t + t) := fun ρ =>
        Cfg.att_tree _ (fun _ => H.glue _) (fun _ => H.V _) _ _ _ _
      refine ((sw_comp i w).bind fun r =>
        (hp ⟨vd, r⟩).view.map fun τ => (⟨false, .inr (⟨vd, r⟩, τ)⟩ : s.next.R)).of ?_ fun O => ?_
      · show _ ≤ _ + ((F.cfg e ι).rows i w + 0) * _ + _
        simp only [add_mul]; omega
      · have : O = (F.cfg e ι).O0 (s.pj (F.sw e ι i w O)) := by rw [sw_pj]; rfl
        generalize hw : F.sw e ι i w O = w' at this
        show _ = s.next.s.r (false, vd, cx, co, F.sw e ι i w O)
        rw [hw, this]; rfl

/-- the attack bound from soundness ε against q-query provers on the false statements X(z,a,x) -/
theorem cut_soundness_bound {p : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (h5 : δ < 1/5) (hM : (p + 1) / δ ^ 2 ≤ M) (ht : 3 ≤ t)
    (hS : M ≤ S) (hp : Fintype.card Pi ≤ 2 ^ (p+1)) (hB : Fintype.card B ≤ (2 ^ (p+1)) ^ S)
    (hn : (2 * (p + 1) / δ + 1) / δ + logb 2 (1 / δ) ≤ n) {x} (hx : x ∈ F.Fl) (h0 : 0 ≤ ε)
    (hε : ∀ z a (A : Alg D (fun _ => Ω) Z), A.Depth (4 * S * m + S * t + 5 * S * M * t) →
      (F.β.prod (RO D Ω)).pr (fun y => (F.V z a x (A.run y.2) y.1).run y.2) ≤ ε) :
    (F.cfg e ι).val S x ≤ ε + 2 * δ := by
  refine (F.cut_cheat_bound e ι (g := 0) hδ h5 hM ht hS hp hB hn).2 x hx ε ?_
  have m0 := NeZero.pos M
  have p0 : (0:ℝ) < S * M := by exact_mod_cast Nat.mul_pos (m0.trans_le hS) m0
  rw [div_le_iff₀ p0]
  refine (Finset.sum_le_card_nsmul _ _ ε fun i hi => ?_).trans (le_of_eq (by simp [mul_comm]))
  have hi := Finset.mem_range.1 hi
  let P := F.cfg e ι
  let s := P.proc i
  have p1 := Push.under (P.lc.prod P.ξ) (f := fun z O => (z.1, F.sw e ι i z.2 O))
    (Push.under P.κ (F.sw_push e ι i))
  have p2 : Push ((P.ld.prod s.μ1).prod (P.β.prod (RO D Ω))) s.μ2 _ :=
    ((re2 P.ld s.μ1 P.β (RO D Ω)).trans (Push.both (Push.swap _ _) p1))
  refine (p2 _).symm.trans_le (pr_prod_le _ _ _ fun ⟨d, _, _, w⟩ => ?_)
  dsimp only [Prod.swap]
  simp only [sw_rows]
  by_cases hr : 3 * S < P.rows i w
  · refine le_trans (le_of_eq ?_) h0
    simp [pr, P, hr] at *
  · obtain ⟨A, a1, a2⟩ := (sw_comp e ι H i w).bind fun r => Loc.Tree.run (L := ⟨_, _, fun o o' e =>
      (P.glue (s.tb r).1 d.1 x (P.sel (s.tb r) d x).1).loc
        (Cfg.ex (s.tb r) (P.dec (s.tb r) d.1 x (P.sel (s.tb r) d x).1 d.2.1 (P.h d.2.2 (P.sel (s.tb r) d x).2)) o)
        (Cfg.ex (s.tb r) _ o') fun y hy => by have := e y hy; rw [Cfg.ex, ovr, this]; rfl⟩)
      ((H.glue _ _ _ _).ovr _ _)
    refine le_trans (pr_mono _ fun y h => ?_) (hε (s.pj w).1 d.1 A (a1.mono ?_))
    · have h := h.2
      have e1 : (s.tb (s.s.r (F.sw e ι i w y.2))).1.1.1.1 = (s.pj w).1 := by
        show (s.fr _).1.1.1 = _
        rw [s.hfr, sw_pj]; rfl
      rw [sw_pj] at h
      rw [a2, ← e1]; exact h
    · have b1 := Nat.mul_le_mul_right (m + M * t) (not_lt.1 hr)
      have b2 := Nat.mul_le_mul_right (t + t) (Nat.succ_le_of_lt hi)
      simp only [P] at b1
      nlinarith
end Frm
#print axioms Frm.cut_soundness_bound
end IncrementalProofs
