import IncrementalProofs.CappedAttack
import IncrementalProofs.CompletenessSoundness
/-! Both bounds for a frame with answers in any finite set: decoder, pairwise strings, index length and an
exact search plugged in. -/
open Classical
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048
namespace IncrementalProofs
open Law Real Rev
section
variable {W0 Fr X Co Pi Vc Z Y H I D Ω : Type} {M : ℕ} [Fintype W0] [Fintype Fr] [Fintype X] [Fintype Co]
  [Fintype Pi] [Nonempty Pi] [Fintype Vc] [Fintype Y] [Nonempty Y] [Fintype H] [Fintype I] [Nonempty I]
  [Fintype D] [Fintype Ω] [Nonempty Ω] [NeZero M] (P : Cfg W0 Fr X Co Pi Vc Z Y H I D Ω M)
/-- val(x) = E_c max_u acc; c = (process cut at a uniform step, fresh draw), capped at 3S rows -/
noncomputable def Cfg.val (S : ℕ) (x : X) : ℝ := (∑ i ∈ Finset.range (S * M), let t := P.proc i
  ∑ z, (P.ld.prod t.μ).w z * if 3 * S < P.rows i z.2 then 0 else
    Finset.univ.sup' Finset.univ_nonempty (P.acc (t.tb (t.s.r z.2)) z.1 x)) / (S * M)
theorem rearr {A B C E G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype G]
    (a : Law A) (b : Law B) (c : Law C) (e : Law E) (g : Law G) (q : E → Prop)
    (F : Fin M × A × G → B → E → ℝ) :
    (∑ i : Fin M, ∑ z, ((a.prod b).prod (c.prod e)).w z * if q z.2.2 then 0 else
      ∑ η, g.w η * F (i, z.1.1, η) z.1.2 z.2.2) / M =
    ∑ x, b.w x * ∑ z, (((unif (Fin M)).prod (a.prod g)).prod e).w z * if q z.2 then 0 else F z.1 x z.2 := by
  have h : ∀ i (z : (A × B) × C × E), (if q z.2.2 then 0 else ∑ η, g.w η * F (i, z.1.1, η) z.1.2 z.2.2) =
      ∑ η, g.w η * if q z.2.2 then 0 else F (i, z.1.1, η) z.1.2 z.2.2 := by
    intro i z; split <;> simp
  simp only [h, sum_prod, ← Finset.sum_mul, c.one, one_mul, unif, Fintype.card_fin, Finset.sum_div]
  simp only [Finset.mul_sum, Finset.sum_div]
  rw [eq_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem Cfg.val_mean (S : ℕ) : (∑ i ∈ Finset.range (S * M), (∑ a, P.valc S i a) / M) / (S * M)
    = ∑ x, P.ξ.w x * P.val S x := by
  simp only [Cfg.val, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum (Finset.range _)]
  rw [Finset.sum_comm (s := Finset.univ), Finset.sum_div (Finset.range _) _ (M:ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  convert rearr P.lc P.ξ P.κ (P.proc i).μ P.ν (fun w => 3 * S < P.rows i w) fun d x w =>
    Finset.univ.sup' Finset.univ_nonempty (P.acc ((P.proc i).tb ((P.proc i).s.r w)) d x) using 3
  all_goals first | rfl | (unfold Cfg.valc; congr!) | congr!
end

/-- z = slot, statements, glue coins; y = the S proofs (hidden coins); T = the public runs -/
structure Frm (Zs C0 B X Co Pi Vc Z D Ω : Type) (M t : ℕ) [Fintype Zs] [Fintype C0] [Fintype X]
    [Fintype Co] [Fintype Vc] where
  ζ : Law Zs
  κ0 : Law C0
  y : Zs × C0 × (D → Ω) → B
  T : (Σ _ : Zs, Unit) × B → Loc D Ω Unit
  ξ : Law X
  κ : Law Co
  β : Law Vc
  mak : Zs → X → Co → (D → Ω) → Pi
  glue : Zs × B → Fin M → X → Pi → Loc D Ω Z
  V : Zs → Fin M → X → Z → Vc → Loc D Ω Prop
  tree : ∀ f a x pf v, Cov (Ω := fun _ => Ω) t fun O p =>
    p ∈ ((glue f a x pf).bind fun z => V f.1 a x z v).pts O
  Fl : Finset X
  ne : Fl.Nonempty
namespace Frm
variable {Zs C0 B X Co Pi Vc Z D Ω K : Type} {M t n : ℕ} [Fintype Zs] [Fintype C0] [Fintype B] [Nonempty B]
  [Fintype X] [Fintype Co] [Fintype Pi] [Nonempty Pi] [Fintype Vc] [Fintype D] [Fintype Ω] [Nonempty Ω] [NeZero M]
  [Field K] [Fintype K] (F : Frm Zs C0 B X Co Pi Vc Z D Ω M t) (e : K ≃ (Fin (M * t) → Ω))
  (ι : Fin (2 ^ n) ↪ K)
theorem pre_cov (f x pf) (c : Fin M → Vc) (a : Fin M) : Cov (Ω := fun _ => Ω) (M * t) fun O p =>
    p ∈ (pre (fun a => (F.glue f a x pf).bind fun z => F.V f.1 a x z (c a)) a).pts O :=
  (Cov.ex (P := fun i O p => ∃ h : i < M,
      p ∈ ((F.glue f ⟨i, h⟩ x pf).bind fun z => F.V f.1 ⟨i, h⟩ x z (c ⟨i, h⟩)).pts O) M
    fun i hi => (F.tree f ⟨i, hi⟩ x pf (c ⟨i, hi⟩)).mono le_rfl fun _ _ h => h.2).mono le_rfl fun _ _ h => by
      obtain ⟨b, _, h⟩ := (mem_pre _ _ _ _).1 h; exact ⟨b, b.2, b.2, h⟩
noncomputable def cfg0 (sel : (((Σ _ : Zs, Unit) × B) × (D → Option Ω)) × Finset D × (D → Ω) →
    Fin M × (Fin M → Vc) × (Fin 2 → K) → X → Pi × Fin (2 ^ n)) :
    Cfg (Zs × C0 × (D → Ω)) (((Σ _ : Zs, Unit) × B) × (D → Option Ω))
    X Co Pi Vc Z (Fin (M * t) → Ω) (Fin 2 → K) (Fin (2 ^ n)) D Ω M where
  μ0 := F.ζ.prod (F.κ0.prod (RO D Ω))
  O0 w := w.2.2
  s0 := ((mix fun _ : Zs => (start D Ω).lift C0).reveal F.y).run F.T
  ξ := F.ξ
  κ := F.κ
  β := F.β
  ν := unif _
  h σ i := e (σ 0 + ι i * σ 1)
  mak f := F.mak f.1.1.1
  glue f := F.glue (f.1.1.1, f.1.2)
  V f := F.V f.1.1.1
  dec tb a x pf c σ := (pre (fun a => (F.glue (tb.1.1.1.1, tb.1.1.2) a x pf).bind fun z =>
    F.V tb.1.1.1.1 a x z (c a)) a).view
    (fill (F.pre_cov (tb.1.1.1.1, tb.1.1.2) x pf c a).choose _ tb.2.1 tb.2.2 σ)
  sel := sel
  Fl := F.Fl
  ne := F.ne
/-- the attack takes a best u -/
noncomputable def cfg := F.cfg0 e ι fun tb d x => (Finset.exists_mem_eq_sup' Finset.univ_nonempty
  ((F.cfg0 e ι fun _ _ _ => Classical.arbitrary _).acc tb d x)).choose

/-- hg: column a* accepts and misses but for g = γ + b; hε: the cheater (process on O to the cut or
cap, then the attack) wins on the false x with at most ε -/
theorem cut_cheat_bound {S p : ℕ} {δ g : ℝ} (hδ : 0 < δ) (h5 : δ < 1/5) (hM : (p + 1) / δ ^ 2 ≤ M) (ht : 3 ≤ t)
    (hS : M ≤ S) (hp : Fintype.card Pi ≤ 2 ^ (p+1)) (hB : Fintype.card B ≤ (2 ^ (p+1)) ^ S)
    (hn : (2 * (p + 1) / δ + 1) / δ + logb 2 (1 / δ) ≤ n) :
    let P := F.cfg e ι
    (1 - g ≤ (∑ a, ((P.lc.prod P.ξ).prod (P.κ.prod P.μ0)).pr (P.good a)) / M →
      1 - g - 5 * δ ≤ ∑ x, F.ξ.w x * P.val S x) ∧
    ∀ x ∈ F.Fl, ∀ ε, (∑ i ∈ Finset.range (S * M), let t := P.proc i; t.μ2.pr fun z =>
        ¬ 3 * S < P.rows i z.2.2.2 ∧ (P.att (t.tb (t.s.r z.2.2.2)) z.1.2 x z.1.1).run
          (P.O0 (t.pj z.2.2.2))) / (S * M) ≤ ε → P.val S x ≤ ε + 2 * δ := by
  intro P
  have S0 : 0 < S := (NeZero.pos M).trans_le hS
  have h0 : P.s0.Phi P.μ0 ≤ S * (p + 1) := frame_Phi F.ζ F.κ0 F.y S0 hB F.T
  refine ⟨fun hg => ?_, fun x hx ε hε => P.proc_attack_cap hδ h5 hM S0 hp h0 hx ?_ hε⟩
  · have := P.proc_accept_cap hδ h5 hM hS hp h0 (fun tb a x pf c τ => dec_ok _ _
      (F.pre_cov (tb.1.1.1.1, tb.1.1.2) x pf c a).choose_spec.1
      (F.pre_cov (tb.1.1.1.1, tb.1.1.2) x pf c a).choose_spec.2 _ _ τ) (tw_line ι ι.injective e)
      (by simpa using (index_len hδ h5 hM ht).1 hn) hg
    rw [P.val_mean] at this
    exact le_trans (by linarith) this
  · refine (sub_le_self _ hδ.le).trans (le_of_eq ?_)
    unfold Cfg.val
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine ((Push.right P.ld fun _ => (Push.snd (P.lc.prod P.ξ) _).trans
      (Push.snd P.κ (P.proc i).μ)).sum _).symm.trans (Finset.sum_congr rfl fun z _ => ?_)
    congr 2
    exact (Finset.exists_mem_eq_sup' Finset.univ_nonempty
      ((F.cfg0 e ι fun _ _ _ => Classical.arbitrary _).acc _ _ x)).choose_spec.2
end Frm
/-- e and ι exist for answers of b bits when n ≤ Nb (index_len: the least n fits in N = Mt) -/
theorem strings_exist {N b n : ℕ} (h0 : N * b ≠ 0) (h : n ≤ N * b) :
    Nonempty (GaloisField 2 (N * b) ≃ (Fin N → Fin b → Bool)) ∧
      Nonempty (Fin (2 ^ n) ↪ GaloisField 2 (N * b)) := by
  let _ := Fintype.ofFinite (GaloisField 2 (N * b))
  have c : Fintype.card (GaloisField 2 (N * b)) = 2 ^ (N * b) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 _ h0]
  exact ⟨⟨Fintype.equivOfCardEq (by simp [c, ← pow_mul, mul_comm])⟩, Function.Embedding.nonempty_of_card_le
    (by simpa [c] using Nat.pow_le_pow_right two_pos h)⟩
#print axioms Frm.cut_cheat_bound
#print axioms strings_exist
end IncrementalProofs
