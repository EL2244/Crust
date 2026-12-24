import Flurry.Proof.OneTarget.Stays
import Flurry.Proof.SampledCalls
import Flurry.Proof.SetupCount
import Flurry.Proof.StrongTop
/-! # The solvers for one target with samplers, and the bounds in numbers -/
set_option exponentiation.threshold 600
noncomputable section
open Common
namespace Flurry.OneTarget
open Classical Finset Function Hop Setup Strong Sampled Ladder
variable {G : Setting} {Q β : Type} {R : Q → Type} {f : Sampler} {ε : ℝ}

theorem few_leaking (A : Mat) (τ t) : Few (leaking (G := G) A τ t) :=
  ⟨fun _ _ => trivial, fun _ K => by
      dsimp only [leaking]; split_ifs; exacts [trivial, ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩],
    fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ K => by
      dsimp only [leaking]; split_ifs; exacts [fun _ => trivial, trivial, ⟨le_rfl, fun _ => trivial⟩]⟩
theorem close_each (n : f.Near ε) (k : ℕ) (χ : Fin k → PMF β) :
    Close (k * ε) (sample (each k χ) : Prog Q R _) (sample (each k fun i => f _ (χ i))) := fun _ _ _ =>
  (statDist_map _ _ _).trans ((statDist_each k _ _).trans ((sum_le_sum fun i _ => (n _ (χ i)).1).trans_eq (by simp)))
theorem samplersServe : SamplersServe := by
  refine fun G f ε n k qD v => ⟨fun Γ a1 a2 σ1 σ2 E 𝒜 τ h => ?_, fun w 𝒜 h => ?_⟩
  · have c (a b) : Close (((G.N + 3) * k + 1) * ε) (toKeyGrid Γ a1 a2 σ1 σ2 E 𝒜 τ a b) (toKeyBy f Γ a1 a2 σ1 σ2 E 𝒜 τ a b) :=
      Close.after fun x => ((close_play n a.2 (few_leaking a.2 τ _) h _).serve _ _).map _
    have r {β : Type} (χ : PMF β) (g : Rho × Mat → β → Vec 6 Fq) := (Close.after (X := World.rom.matrix) fun a =>
      Close.after (X := sample χ) fun s => c a (g a s)).pr World.rom.env
    have r1 := r (gauss₂ σ1 σ2) fun a => image a.2
    have r2 := r (unif _) fun _ t => t
    show |(_ - _) - (_ - _)| ≤ _
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add r1 r2).trans_eq (two_mul _).symm)
  · have c (a t) : Close ((2 * G.U + (G.N + 3) * k + 1) * ε) (toSis 𝒜 a t) (toSisBy f 𝒜 a t) :=
      ((close_each n _ _).bind fun g => (close_each n _ _).bind fun _ => close_play n a.2 (few_solo _) h _).mono (le_of_eq (by ring))
    exact (Close.after (X := World.rom.matrix) fun a => Close.after (X := sample (unif (Vec 6 Fq))) fun t =>
      (c a t).before _).pr World.rom.env

theorem samplerSolvers : SamplerSolvers := by
  intro G I _ K S qI w N0 bd f ε nf n
  refine ⟨fun Γ a1 a2 σ1 σ2 τ => ?_, ?_⟩
  · have one (m : (Bytes ⊕ Ask) ⊕ Own G → Bool) (y n) (l : (m (.inl (.inl y))).toNat ≤ n) :
        Law.Calls (R := Over G (Side Ask fun _ => Option Pair)) m (call (Sum.inl (Sum.inl y))) n := ⟨l, fun _ => trivial⟩
    have s := above_redrawn nf (above_sim (o' := Sum.isLeft) (J := Mat × Vec 6 Fq) (A := (·.1)) (core := fun j => leaking j.1 τ j.2)
      (last := fun j => reading (sim j.1 (leaking j.1 τ j.2)) j.1 (won Past)) (w := 7 * 1) (j := 2) _ (fun _ _ => rfl)
      (fun _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩)
      (fun m j => ⟨fun _ => .act fun K h => by dsimp only [leaking]; split_ifs; exacts [h, fun _ _ _ _ => h],
        fun _ => putOff_within _ _, fun _ _ _ => .act fun K h => by
          dsimp only [leaking]; split_ifs; exacts [⟨Bool.toNat_le _, fun _ => h⟩, h, fun _ _ => h]⟩)
      (fun y => one _ y _ le_rfl) (fun y => one _ y _ le_rfl)
      (fun j rho f s => reading_calls (fun y K => Count.readF_calls (fun y => one _ y _ le_rfl) y K) _ _ _ _ _)
      fun j rho f s => reading_calls (n := 0) (fun y K => Count.readF_calls (fun y => one _ y _ le_rfl) y K) _ _ _ _ _)
    have all := Shaped.comp one_le_two (above_idealL (w := w) S N0 bd) (Shaped.comp one_le_two above_wrapL
      (Shaped.comp one_le_two s (shaped_besideL (α := Prop) (fun _ : (Rho × Mat) × Vec 6 Fq => start (G.machine a1 a2) σ1 σ2 Γ)
        (fun i x => ((i.1.2, i.2 + image i.1.2 x.1), (), x.2)) (fun _ => (G.machine a1 a2).walk Γ) 2)))
    refine solves_of (Shaped.recode all (fun t => t.2.2.1) (fun t => ((), (), t, ())) (fun _ => rfl) fun _ h => h.2.2.1) rfl
      (by simp only [n, id, show max 1 2 = 2 from rfl, max_self]; ring_nf; omega) (fun 𝒜 => funext fun i => ?_)
      (uniform_comp (uniform_layerOf ..) (uniform_comp (uniform_layerOf ..) (uniform_comp uniform_own (uniform_layerOf ..))))
      (small_const _) (fun _ h => Tables.Finite.size h)
      (Fills.lower (sending_idealL S N0 bd) (Fills.lower sending_wrapL
        (Fills.upper (fills_redrawn (adds_sim (core := fun j : Mat × Vec 6 Fq => leaking j.1 τ j.2)
          (fun j => still_leaking j.1 τ j.2) _)))))
      (local_idealL S (.lower (fun x hx => ⟨x, id, hx, fun _ _ e => e, fun _ => rfl⟩) (.upper (local_redrawn (local_sim _)))))
    rw [composes, composes, composes, run_besideL, run_idealL, run_wrapL]
    simp only [run_playBy]
    rfl
  · have one (m : Bytes ⊕ Own G → Bool) (y n) (l : (m (.inl y)).toNat ≤ n) :
        Law.Calls (R := Over G fun _ => Out) m (call (Sum.inl y)) n := ⟨l, fun _ => trivial⟩
    have s := above_redrawn nf (above_sim (o' := fun _ => true) (J := Mat × (Fin G.U → Vec 5 ℤ) × (Fin G.U → Vec 6 Fq)) (A := (·.1))
      (core := fun i => solo (planted i.1 i.2.2))
      (last := fun i => readingAll (w := w) (sim i.1 (solo (planted i.1 i.2.2))) i.1 fun f _ x _ K =>
        let s : Vec 5 ℤ := (K.plant f.r.kid).elim 0 fun p => if h : p.1 < G.U then i.2.1 ⟨p.1, h⟩ else 0
        (((List.ofFn fun i => ((x i).1, (x i).2.1, (f.sig i).z - scale (x i).2.2 (modq s))).find?
          fun y => K.set (y.1 ++ w1Encode y.2.1) = none).getD ([], 0, 0) : World.Target)) (w := 7 * 1 * w) (j := 2) _
      (fun _ _ => rfl) (fun _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩)
      (fun m i => ⟨fun _ => ownKey_within _ _, fun _ => putOff_within _ _, fun _ _ _ => ownHint_within _ _ _ _⟩)
      (fun y => one _ y _ le_rfl) (fun y => one _ y _ le_rfl)
      (fun i rho f s => readingAll_calls (fun y K => Count.readF_calls (fun y => one _ y _ le_rfl) y K) _ _ _ _ _)
      fun i rho f s => Law.calls_mono (readingAll_calls (a := 0) (fun y K => Count.readF_calls (fun y => one _ y _ le_rfl) y K)
        _ _ _ _ _) (by simp))
    have d := shaped_drawL (α := World.Target) (first := fun i : (Rho × Mat) × Vec 6 Fq => do
      let g ← sample (each G.U fun _ => f _ wideShift); let k ← sample (each G.U fun j => f _ (plantedKey i.1.2 i.2 (g j)))
      pure ((i.1.2, g, k), ())) (fun _ _ _ _ _ _ => trivial) 2
    refine solves_of (Shaped.recode (Shaped.comp one_le_two (above_idealL (w := w) S N0 bd) (Shaped.comp one_le_two s d))
      (·.2.1) (fun t => ((), t, ())) (fun _ => rfl) fun _ h => h.2.1) rfl
      (by simp only [n, id, show max 1 2 = 2 from rfl, max_self]; ring_nf; omega) (fun 𝒜 => funext fun i => ?_)
      (uniform_comp (uniform_layerOf ..) (uniform_comp uniform_own (uniform_layerOf ..))) (small_const _)
      (fun _ h => Tables.Finite.size h) (Fills.lower (sending_idealL S N0 bd)
        (Fills.upper (fills_redrawn (adds_sim (fun _ => ⟨ownKey_still _, putOff_still, ownHint_still⟩) _))))
      (local_idealL S (.upper (local_redrawn (local_sim _))))
    refine Eq.symm ((run_over ..).trans ((congrFun (composes ..) i).trans ((run_drawL ..).trans ?_)))
    simp only [run_playBy]
    rfl

/-! ## Calls of classical adversaries -/
section
open Count
theorem leaking_parts (A : Mat) (τ t) : Count.Parts (Count.below Sum.isLeft G) (sim A (leaking A τ t)) 1 0 1 :=
  sim_parts (l := 0) _ A (leaking A τ t) (fun _ => call_once _)
    (fun _ K => by dsimp only [leaking]; split_ifs; exacts [trivial, fun _ _ _ _ => trivial]) (fun _ _ => putOff_calls _ _ _)
    (fun _ _ _ _ => by
      dsimp only [leaking]; split_ifs; exacts [And.intro le_rfl fun _ => trivial, trivial, fun _ _ => trivial]) le_rfl
theorem calls : Calls := by
  refine fun G f ε n q qS qD v a t => ⟨fun Γ a1 a2 σ1 σ2 E 𝒜 τ hq hs => ?_, fun w 𝒜 hq hs => ?_⟩ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · refine ⟨fun _ _ => beside_calls _ (simulate_calls_law (OneTarget.leaking_parts a.2 τ _) hq hs _) _,
      fun _ _ => beside_calls _ (simulate_calls_law (OneTarget.leaking_parts a.2 τ _) hq hs _) _, fun x _ => beside_calls _ ?_ _⟩
    have h := OneTarget.leaking_parts (G := G) a.2 τ (t + image a.2 x.1)
    exact aside_calls _ (Law.calls_mono (calls_add (calls_sample _) fun rho => calls_add
      (serve_calls_law (fun x s => redraw_calls n (h.guard.step rho a.2 x s)) (hq rho a.2) (hs rho a.2).1 _) fun _ =>
      calls_add (b := 0) (h.reading a.2 _ rho _ _) fun _ => trivial) (by omega))
  · refine ⟨fun _ _ k _ => ?_, fun _ _ k _ => ?_⟩ <;> have h := solo_parts (G := G) a.2 (planted a.2 k)
    · exact aside_calls _ (Law.calls_mono (calls_add (calls_sample _) fun rho => calls_add
        (serve_calls_law (fun x s => h.guard.step rho a.2 x s) (hq rho a.2) (hs rho a.2).1 _) fun _ =>
        calls_add (b := 0) (Setup.reading_all h a.2 _ rho _ _) fun _ => trivial) (by omega))
    · exact aside_calls _ (Law.calls_mono (calls_add (calls_sample _) fun rho => calls_add
        (serve_calls_law (fun x s => redraw_calls n (h.guard.step rho a.2 x s)) (hq rho a.2) (hs rho a.2).1 _) fun _ =>
        calls_add (b := 0) (Setup.reading_all h a.2 _ rho _ _) fun _ => trivial) (by omega))
theorem ideal_calls {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w qI q qS qD v : ℕ} (S : Strings G K)
    (N0 : 0 < G.N) (bd : Bounded I K qI) {𝒜 : Adversary G I K w} (mv : Setup.Moves 𝒜 qS qD v)
    (hq : ∀ i, Law.Calls Move.isHash (𝒜 i) q) (rho A) :
    Law.Calls Call.isHash (toIdeal S 𝒜 rho A) (q + 2 * (qI + 1) * G.N ^ 2 * (qS + 2)) := by
  have ht y (_ : y.isHash) : (Call.isHash (G := G) y).toNat ≤ 1 := Bool.toNat_le _
  have l1 := Nat.mul_le_mul_right (qI + 1) (Nat.le_self_pow two_ne_zero G.N)
  rw [toIdeal_eq S 𝒜 (rho, A)]
  have hh (x : Move G I K) (s : Desk G I K × Keys G I K) :
      Law.Calls Call.isHash (hostOf S x s) (if x.isHash then 1 else 2 * G.N ^ 2 * (1 * (qI + 1))) := by
    refine (((costs_host (b := 0) ht bd S True _ 0 (fun _ h _ _ => by simp [h]) N0 x s.1).mono ?_).map).law
    cases x with
    | core x => cases h : x.isHash <;> simp [Move.isHash, h]
    | _ => simp [Move.isHash]
  exact Law.calls_mono (calls_add (calls_draws ht bd).map.law fun y => calls_add
    (serve_calls_law hh (hq y.1) (mv y.1).1 y.2) fun z => (costs_certified ht bd S z.1 z.2.1).map.law) (by nlinarith)
theorem fullCalls : FullCalls := by
  intro G I K S qI w q qS qD v 𝒜 N0 bd mv hq f ε near a t n ℬ
  have c := ideal_calls S N0 bd mv hq
  have s : Sends ℬ (2 * qS) qD v := (Setup.counts G I K S qI w 𝒜 qS qD v (.counted q) N0 bd mv ((Hop.rulesMeet _ _ _ _ _).1 𝒜 q hq)).1
  have cw (rho A) : Law.Calls Call.isHash (wrap ℬ rho A) (q + 2 * (qI + 1) * G.N ^ 2 * (qS + 2) + 7 * w) := by
    rw [wrap_eq]
    exact calls_add (c rho A) fun x => ((after_calls (k := 1) (fun _ => Bool.toNat_le _) rho A x).mono (by omega)).law
  refine ⟨fun Γ a1 a2 σ1 σ2 τ F hF => Law.calls_mono ((calls G f ε near _ _ qD v a t).1 Γ a1 a2 σ1 σ2 Past _ τ cw (sends_wrap s) F hF) ?_,
    fun F hF => Law.calls_mono ((calls G f ε near _ _ qD v a t).2 w ℬ c s F hF) ?_⟩ <;> simp only [n] <;> omega
end

/-! ## The figures -/
theorem sum_cut {U : ℕ} (h : U ≤ 2 ^ 40) (x : ℕ → ℝ) : ∑ τ ∈ range U, (x τ + 1 / 2 ^ 329) ≤ ∑ τ ∈ range U, x τ + 1 / 2 ^ 289 := by
  have U40 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast h
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right U40 (by positivity)).trans_eq (by norm_num))
/-- The solvers lie within `2^-329` of the exact ones. -/
def Within (key : KeySolver) (sis : OneSolver) : Prop := ∀ N T U (C : Finset (Fin N)), #C < T → N ≤ 128 → U ≤ 2 ^ 40 →
  ∀ w (ℬ : Player (Rows.setting true N T U C) (Many _ w)) n qD v, Sends ℬ n qD v → n ≤ 2 ^ 65 →
  (∀ τ, |mlweG 25.2 5.6 (toKey 25.28 6 25.2 5.6 Past (wrap ℬ) τ)| ≤ |mlweG 25.2 5.6 (key Past (wrap ℬ) τ)| + 1 / 2 ^ 329) ∧
  World.rom.stmsis65 (toSis ℬ) ≤ World.rom.stmsis65 (sis ℬ) + 1 / 2 ^ 329
theorem with_of (H : Adversaries) {key : KeySolver} {sis : OneSolver} (near : Within key sis) :
    FiguresWith key sis ∧ QuantumFiguresWith key sis := by
  refine ⟨?_, ?_⟩
  · intro N T U C h1 h2 h3 G I _ K S qI ap bd w q qS qD v 𝒜 mv c hq hS hD hU hU'
    have s := (counts G I K S qI w 𝒜 qS qD v _ (show 0 < N by omega) bd mv ((Hop.rulesMeet _ _ _ _ _).1 𝒜 q c)).1
    obtain ⟨a, b⟩ := near N T U C h1 h3 hU' w _ _ _ _ s (by omega)
    have k := counted_of H N T U C h1 h2 h3 I K S qI ap bd w q qS qD v 𝒜 mv c hq hS hD hU hU' _ a
    have u := sum_cut hU' fun τ => |mlweG 25.2 5.6 (key Past (wrap (toIdeal S 𝒜)) τ)|
    rw [← one_mul (ite _ _ _)] at k
    change _ ≤ outer S 𝒜 + _ at k
    change _ ≤ _ + 1.002 * (∑ τ ∈ range U, _ + _) + _
    linarith
  · intro N T U C h1 h2 h3 G I _ K S qI ap bd w q d h qS qD v c 𝒜 caps mv hq hd hc hS hD hU hU'
    have s := (counts G I K S qI w _ qS qD v _ (show 0 < N by omega) bd mv ((Hop.rulesMeet _ _ _ _ _).2 𝒜 q d h caps)).1
    obtain ⟨a, b⟩ := near N T U C h1 h3 hU' w _ _ _ _ s (by omega)
    have k := quantum_of H N T U C h1 h2 h3 I K S qI ap bd w q d h qS qD v c 𝒜 caps mv hq hd hc hS hD hU hU' _ a
    have u := sum_cut hU' fun τ => |mlweG 25.2 5.6 (key Past (wrap (toIdeal S 𝒜.shadow)) τ)|
    change _ ≤ outer S 𝒜.shadow 1.01 + _ at k
    change _ ≤ _ + 1.01 * (∑ τ ∈ range U, _ + _) + _ + _ + _
    linarith
theorem within_grid {Γ : Grid} (ok : Γ.Serves) : Within (toKeyGrid Γ 25.28 6 25.2 5.6) toSis := fun _ _ _ _ h1 h3 _ _ _ _ _ _ _ _ =>
  ⟨fun τ => (serves_key_le h1 h3 ok Past _ τ).trans (add_le_add le_rfl (by norm_num)), le_add_of_nonneg_right (by positivity)⟩
theorem within_by {Γ : Grid} (ok : Γ.Serves) (nf : f.Near (1 / 2 ^ 512)) : Within (toKeyBy f Γ 25.28 6 25.2 5.6) (toSisBy f) := by
  intro N T U C h1 h3 hU w ℬ n qD v s hn
  have N' : (N : ℝ) ≤ 128 := by exact_mod_cast h3
  have n' : (n : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hn
  have U' : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have e : (((N : ℝ) + 3) * n + 1) * (1 / 2 ^ 512) ≤ 1 / 2 ^ 438 :=
    calc _ ≤ (((128 : ℝ) + 3) * 2 ^ 65 + 1) * (1 / 2 ^ 512) := by gcongr
      _ ≤ _ := by norm_num
  refine ⟨fun τ => ?_, ?_⟩
  · have a := (abs_sub_abs_le_abs_sub _ _).trans ((samplersServe _ f _ nf n qD v).1 Γ 25.28 6 25.2 5.6 Past _ τ (sends_wrap s))
    change _ ≤ 2 * ((((N : ℝ) + 3) * _ + 1) * _) at a
    linarith [serves_key_le h1 h3 ok Past (wrap ℬ) τ]
  · have b := (abs_le.1 ((samplersServe _ f _ nf n qD v).2 w ℬ s)).2
    change _ ≤ (2 * (U : ℝ) + ((N : ℝ) + 3) * _ + 1) * _ at b
    linarith
theorem gridFigures_of (H : Adversaries) : GridFigures ∧ GridQuantumFigures :=
  ⟨fun _ ok => (with_of H (within_grid ok)).1, fun _ ok => (with_of H (within_grid ok)).2⟩
theorem samplerFigures_of (H : Adversaries) : SamplerFigures := fun _ ok _ nf => with_of H (within_by ok nf)
end Flurry.OneTarget
