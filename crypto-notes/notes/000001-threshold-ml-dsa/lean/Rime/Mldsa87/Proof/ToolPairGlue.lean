import Quantum.Proof.RangeDepthGame
import Quantum.Proof.WalkChainRuleCut
import Quantum.Proof.WalkCollideRule
import Rime.Mldsa87.Proof.GainsPairsSpec
import Rime.Mldsa87.Proof.ToolPairGlueHost
open Quantum.Range
noncomputable section
namespace Quantum.Deep.Pairs
open Classical Common Common.Walk Finset
open scoped ENNReal
variable {X T α : Type} {Y : X → Type} {S : Regs}
namespace Glue
theorem chance_unit {C V : Type} [Fintype C] [Fintype V] (i : Fintype (C → V)) (p : Prog C (fun _ => V × Unit) α) (E : α → Prop) :
    chance (A := Unit) (fun _ _ => ()) p E = (∑ u : C → V,
      (mean (table fun c => (u c, ())) p () fun y => if E y.1 then 1 else 0).toReal) / Fintype.card (C → V) := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  unfold chance
  refine (Gaming.avg_inst _ _ _).trans ((avg_prod _).trans ?_)
  simp only [Range.avg, Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one]
  rfl

theorem cells_le (hC : Pairs.Core) (F : Finset X) {V : Type} [Fintype V] [Nonempty V] (m : (x : X) → V → Y x)
    {μ : (x : X) → PMF (Y x)} (hm : ∀ x ∈ F, (unif V).map (m x) = μ x) (f : (x : X) → Y x → T) {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : ∀ x x' y', x ≠ x' → (μ x).toOuterMeasure {y | f x y = f x' y'} ≤ .ofReal γ) {G : Finset (Bit X)}
    (hG : ∀ c ∈ G, c.1.point ∈ F) {a : Bit X → Bool} (ha : ∀ c, a c → c.1 matches .ask _)
    {t : Tree S (Bit X) (Bit.Reply Y) α} {J q d N : ℕ} (ht : t.Caps (fun _ => true) (Law.Plain a · J) q d N)
    (hW : t.Within (fun c => (μ c.1.point).support) G) (ψ) (hψ : mass ψ = 1) :
    looked μ (Meet f) (t.shadow ψ) ≤ .ofReal (pair (2 * J * q) (2 * J * d) N γ) := by
  let y₀ (x : X) : Y x := (μ x).support_nonempty.some
  let t' := t.serve (host F m y₀) (fun a D => .ret (a, D)) ∅
  let n := Fintype.card (V × Unit)
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let enc : V × Unit ≃ ZMod n := Fintype.equivOfCardEq (ZMod.card n).symm
  obtain ⟨B, e, hB, cB, sB, lB⟩ := unroll Unit F (α × Set ((x : X) × Y x)) (ZMod n) (fun _ => V × Unit) ⟨S, ψ, fun _ => t'⟩
    (fun _ => true) (fun _ => true) J q d N (fun _ r => enc r) (fun _ _ => enc.injective) hψ fun _ => caps_host F m y₀ ha ht ∅
  have spread : Spread (fun (c : F) v => f c.1 (m c.1 v)) γ := fun c c' u' ne => by
    have := hf c.1 c'.1 (m c'.1 u') fun u => ne (Subtype.ext u)
    rw [← hm c.1 c.2, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply] at this
    have h := ENNReal.toReal_le_of_le_ofReal hγ this
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      div_le_iff₀ (by exact_mod_cast Fintype.card_pos), Fintype.card_subtype] at h
    exact (Nat.cast_le.2 (card_le_card fun v hv => by simpa using hv)).trans h
  have sound : Sound (fun (c : F) v => f c.1 (m c.1 v)) (fun y : α × Set ((x : X) × Y x) => Meet f y.2) (B.tree ()).skel :=
    fun w r hr => sound_serve F m y₀ f hG (fun c v hx => Tie.mem_support hm hx v) hW w r (by rwa [← (sB ()).lawWith_eq])
  have key := hC F V T _ _ γ B.S (B.tree ()) _ _ _ N B.start _ hγ spread (cB ()) hB sound
  let φ (y : α × Set ((x : X) × Y x)) : ℝ≥0∞ := if Meet f y.2 then 1 else 0
  have φ1 (y) : φ y ≤ 1 := by simp only [φ]; split_ifs <;> simp
  have same (u : F → V) : mean (table fun c : F => (u c, ())) ((B.tree ()).shadow B.start) () (fun y => φ y.1) =
      mean (Tie.still (Tie.full μ F m (fun _ => none) u)) (t.shadow ψ) ∅ φ := by
    have l1 := lB () Unit (table fun c : F => (u c, ())) () fun x _ _ => ⟨_, rfl⟩
    have l2 := (shadow_serve (h := host F m y₀) (fun a D => .ret (a, D)) ht (fun g hg => stays_host F m y₀ ha hg) ψ ∅).lawWith_eq
      (table fun c : F => (u c, ())) ()
    unfold mean
    rw [show (B.tree ()).shadow B.start = B.shadow () from rfl, l1]
    rw [show Attacker.shadow ⟨S, ψ, fun _ => t'⟩ () = t'.shadow ψ from rfl, ← l2,
      show (fun r : α × Set ((x : X) × Y x) => (Prog.ret (r.1, r.2) : Prog F (fun _ => V × Unit) _)) = .ret from rfl, bind_ret,
      law_host, tsum_map]
    rfl
  have whole := Tie.lazy_whole hm hG φ (t.shadow ψ) (Tie.within_shadow hW ψ) (fun _ => none) (fun _ _ h => by cases h) ∅
  simp only [← same] at whole
  have fin (u : F → V) : mean (table fun c : F => (u c, ())) ((B.tree ()).shadow B.start) () (fun y => φ y.1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Range.mean_le_one _ _ _ _ fun y => φ1 y.1)
  have one : looked μ (Meet f) (t.shadow ψ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Range.mean_le_one _ _ _ _ fun y => φ1 (y.1, y.2.2))
  have real := congrArg ENNReal.toReal whole
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum fun u _ => fin u] at real
  refine (ENNReal.ofReal_toReal one).symm.trans_le (ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (by push_cast at key ⊢; exact key)))
  have pos : (0 : ℝ) < Fintype.card (F → V) := by exact_mod_cast Fintype.card_pos
  rw [chance_unit inferInstance, eq_div_iff pos.ne', mul_comm]
  exact real
theorem tree_le (hC : Pairs.Core) (M : X → ℕ) (r : (x : X) → Fin (M x + 1) → Y x) (f : (x : X) → Y x → T) {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : ∀ x x' y', x ≠ x' → ((unif _).map (r x)).toOuterMeasure {y | f x y = f x' y'} ≤ .ofReal γ) {a : Bit X → Bool}
    {t : Tree S (Bit X) (Bit.Reply Y) α} {J q d h n n' : ℕ} (H : Counts t a (fun _ => false) J q d h n n') (ψ) (hψ : mass ψ = 1) :
    looked (fun x => (unif _).map (r x)) (Meet f) (t.shadow ψ) ≤ .ofReal (pair (2 * J * q) (2 * J * d) ↑(n + h) γ) := by
  have calls : Law.Calls (fun _ => true) t.skel (n + h) :=
    Law.calls_iff.2 ((spends_two (f' := fun _ => true) (d := 0) (Law.calls_iff.1 H.own) H.peeks
      (fun g _ => by cases g.2 <;> simp) le_rfl).imp fun _ _ _ => trivial)
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  obtain ⟨t', G, cut⟩ := exists_cut (L := fun c : Bit X => ((unif _).map (r c.1.point)).support)
    (fun c => by rw [PMF.support_map]; exact (Set.toFinite _).image _) (fun f hf => noDraw_of_plain hf) t H.caps (η := η)
    (by exact_mod_cast hη)
  let F := G.image fun c => c.1.point
  let m : (x : X) → ((z : F) → Fin (M z + 1)) → Y x := fun x v => if h : x ∈ F then r x (v ⟨x, h⟩) else r x 0
  have hm : ∀ x ∈ F, (unif _).map (m x) = (unif _).map (r x) := fun x hx => by
    have e : m x = r x ∘ fun v : (z : F) → Fin (M z + 1) => v ⟨x, hx⟩ := funext fun v => dif_pos hx
    rw [e, ← PMF.map_comp, unif_coord (T := fun z : F => Fin (M z + 1)) ⟨x, hx⟩]
  have key := cells_le hC F m hm f hγ hf (fun c hc => mem_image_of_mem _ hc) H.asks
    (cut.caps _ _ _ _ _ (caps_of_skel H.caps calls)) cut.within ψ hψ
  refine (cut.above _ (seen _) ψ _ _ fun y => by split_ifs <;> simp).trans (add_le_add (le_trans ?_ key) le_rfl)
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right ?_ _
  rcases y with ⟨_ | x, s⟩
  · exact zero_le
  · exact le_rfl
theorem pair_eq (J q d N γ : ℝ) (hJ : 0 ≤ J) :
    pair (J * q) (J * d) N γ = (14 * J * √((J * q + N) * d * q) + 4 * √(J * q * N) + 2 * N) ^ 2 * γ := by
  rw [pair, show (J * q + N) * (J * d) * (J * q) = J ^ 2 * ((J * q + N) * d * q) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hJ, ← mul_assoc]
end Glue
open Quantum.Deep.Pairs.Glue in
theorem collidePairs_of (hC : Pairs.Core) : CollidePairs := by
  intro α Q R A o j q d h hA k n γ hγ N J W X T Y ω μ f H hf hH
  have J0 : 0 ≤ J := by simp only [J]; positivity
  set K : ℝ := (14 * J * √((J * q + N) * d * q) + 4 * √(J * q * N) + 2 * N) ^ 2 with hK
  have K0 : 0 < K + 1 := by positivity
  have one (w : W) (η : ℝ) (hη : 0 < η) :
      looked μ (Meet (f w)) (((H w).marked o).run (A.shadow ())) ≤ .ofReal (K * (γ + η) + η) := by
    have : Nonempty α := nonempty_of_host (seen μ) (((H w).marked o).run (A.shadow ())) (fun _ => none, ∅)
    obtain ⟨M, r, near, le⟩ := Walk.round μ (Meet (f w)) (((H w).marked o).run (A.shadow ())) (.ofReal η) (ENNReal.ofReal_pos.2 hη)
    have hg : 0 ≤ γ + η := by linarith
    rw [ENNReal.ofReal_add (by positivity) hη.le]
    refine le.trans (add_le_add_left ?_ _)
    refine marked_trees A (H w) o o _ _ (fun _ => false) k (j * k) q d h n 0 (fun c u => by cases c <;> simp_all) hA
      (fun _ u => ⟨j, u⟩) (fun _ _ u v => absurd u v) (fun g s v u => bridgeCounts.1 _ _ _ _ _ (H w) o _ j k g s v (hH w).1 u)
      (hH w) ⟨(hH w).1, Walk.calls_none (fun _ => rfl) _⟩ _ _ _ fun t C => ?_
    refine (Glue.tree_le hC M r (f w) hg (fun x x' y' ne => ?_) C _ hA.1).trans (le_of_eq (congrArg _ ?_))
    · rw [ENNReal.ofReal_add hγ hη.le]; exact (near x _).trans (add_le_add_left (hf w x x' y' ne) _)
    · have eJ : 2 * ((j * k : ℕ) : ℝ) = J := by simp only [J]; push_cast; ring
      have eN : ((n + k * h : ℕ) : ℝ) = N := by simp only [N]; push_cast; ring
      rw [eJ, eN, pair_eq _ _ _ _ _ J0]
  rw [collide_looked ω μ f H o]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e : K * (γ + ε / (K + 1)) + ε / (K + 1) = K * γ + ε := by field_simp; ring
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc _ ≤ ∑' w, ω w * ENNReal.ofReal (K * γ + ε) := ENNReal.tsum_le_tsum fun w => mul_le_mul_right (e ▸ one w _ (div_pos hε K0)) _
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end Quantum.Deep.Pairs
