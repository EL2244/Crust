import MoulinHelped.Proof.CleanBound
import MoulinHelped.Proof.KeyOnly.Solve
open Common Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinHelped.Clean
noncomputable section
namespace MoulinHelped.KeyOnly
open Classical Finset Shared.Games Moulin.Proof Common Real
open Moulin.Proof.Chain (law21 eTable eTable_le psibar psibar_nonneg eCell eMatrix swapped dithered swapped_nonneg dithered_nonneg near_le steps_below root_le swapped_le dithered_le tilted_le)
open Moulin.Proof.Box (Caps Output)
open Common (Gains)
open Common.Hop (tools)
open Common.Hop (chance_nonneg)
open Shared.Gauss.Tidy Shared.Gauss.Four
set_option exponentiation.threshold 6000
variable (C : Caps)

def LightOut (all : Bool) (o : Box.Output) : Prop := (∀ f ∈ o.forgery, weight f.2.2.h ≤ 55) ∧ (all = false → ∀ g ∈ o.guesses, ¬ InRange g.2)
theorem light_core {all : Bool} {B : MoulinMajority.IdealSigner.Caller} (hB : ∀ i, Tidy' (fun _ => True) (LightOut all) (B i)) (A : Mat) :
    Tidy' (fun _ => True) (Light all) ((keyFree C).run B A) := by
  refine tidy_run' (keyFree C) (E' := Light all) (fun _ => True) (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun o s h => And.intro (fun f hf => ?_) fun a g hg => ?_) hB A
  · obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 hf
    split_ifs at e; cases e; exact h.1 y hy
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
    exact h.2 a y (List.mem_filter.1 hy).1
theorem light_one {all : Bool} (κ : ℕ) {B : MoulinMajority.IdealSigner.Caller} (hB : ∀ i, Tidy' (fun _ => True) (LightOut all) (B i)) (i : Unit) :
    Tidy' (fun _ => True) (LightOut all) ((oneKey C κ).run B i) := by
  refine tidy_run' (oneKey C κ) (E' := LightOut all) (fun _ => True) (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun o s h => And.intro (fun f hf => ?_) fun a g hg => ?_) hB i
  · obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 hf
    split_ifs at e; cases e; exact h.1 y hy
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
    exact h.2 a y (List.mem_filter.1 hy).1
theorem far_out : ¬ InRange (fun _ => 16, 0) := fun h => by
  have := (Finset.le_sup (f := fun i : Fin (5 * 256) => (16 : ℤ).natAbs) (mem_univ 0)).trans h.1
  omega
theorem tidy_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : Q' → Prop} {E : α → Prop} {p : Prog Q R α} (h : Leaves E p)
    {r : (x : Q) → Prog Q' R' (R x)} (hr : ∀ x, Tidy' P (fun _ => True) (r x)) : Tidy' P E (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact tidy_bind' (hr x) fun y _ => ih y (h y)
theorem light_sim {G : Setup} (all : Bool) (A : Adversary G Win) (i : Unit) :
    Tidy' (fun _ => True) (LightOut all) ((simulator G).run (fun i => trim all <$> A i) i) := by
  refine tidy_run' (simulator G) (E := fun o => Counts all o ∨ o = .key 0 (fun _ => 16, 0)) (fun _ => True) (fun _ => tidy_free' _)
    (fun _ _ _ => tidy_free' _) (fun o s h => tidy_via ?_ fun _ => ⟨trivial, fun _ => trivial⟩)
    (fun i => tidy_map' (tidy_any' _) fun o _ => by unfold trim; split_ifs with c; exacts [.inl c, .inr rfl]) i
  rcases h with h | rfl
  · cases o with
    | forged no m σ =>
      refine ⟨fun f hf => ?_, fun _ => nofun⟩
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hf
      exact h
    | key no k => exact ⟨nofun, fun a => absurd (a.symm.trans h) nofun⟩
    | shareModP no k => exact ⟨nofun, fun a => absurd (a.symm.trans h) nofun⟩
    | shareModQ no k =>
      simp only [Sim.last]; cases s.2.stored[no]?
      · exact ⟨nofun, fun _ => nofun⟩
      · exact leaves_map _ fun _ => ⟨nofun, fun a => absurd (a.symm.trans h) nofun⟩
  · refine ⟨nofun, fun _ g hg => ?_⟩
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hg)
    exact far_out

theorem nma_nonneg (B) : 0 ≤ nma B := ENNReal.toReal_nonneg
theorem recover_nonneg (B) : 0 ≤ recover B := ENNReal.toReal_nonneg
theorem ends' (all : Bool) {B : MoulinMajority.IdealSigner.Caller} (hB : ∀ i, Tidy' (fun _ => True) (LightOut all) (B i)) (v : Gains) (N : ℕ)
    (hv : v.Bounds Ask.isOra ((keyFree C).run B)) (hN : Common.Sends Ask.isOra ((keyFree C).run B) N) {e : ℝ}
    (he : max 0 (v.search 1 (18 * (N + 2)) (1 / 2 ^ 512)) ≤ e) : (MoulinMajority.Reduction.core C .first true).chance ((keyFree C).run B) ≤
      (1 + 1 / 2 ^ 180) * (nma (forger C B) + (if all then recover (finder C B) else 0) + e) := by
  have a := (unguard C _).trans (split_end C all (light_core C hB))
  have b := split_rest C all ((keyFree C).run B)
  have c := (fixed_le C reduction.1.2.2.2.2 _ v N hv hN).trans he
  have d := named_le C B
  have f : (if all then (by' C found).chance ((keyFree C).run B) else 0) ≤ if all then recover (finder C B) else 0 := by
    split_ifs; exacts [found_le C B, le_rfl]
  have f0 : 0 ≤ if all then recover (finder C B) else 0 := by split_ifs; exacts [recover_nonneg _, le_rfl]
  have e0 : 0 ≤ e := (le_max_left ..).trans he
  have k : (0 : ℝ) ≤ 1 / 2 ^ 180 := by positivity
  generalize (1 / 2 ^ 180 : ℝ) = u at *
  nlinarith [mul_nonneg k f0, mul_nonneg k e0]
theorem core_num (hb : C.blocks ≤ 2 ^ 67) (ho : C.opens ≤ 2 ^ 64) (B : MoulinMajority.Reduction.Inner) (v : Gains) (hv : v.Bounds Ask.isOra B) {Y : ℝ}
    (hY : (MoulinMajority.Reduction.core C .first true).chance B ≤ Y) (small : let E := v.freshE 1 (34 * C.opens + 6) C.opens eCell
      0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 (34 * C.opens + 6) C.opens eCell ≤ √E) :
    (MoulinMajority.Reduction.core C .real false).chance B ≤ 1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134 := by
  have met := reduction.2.2.2.2.1
  have Y0 : 0 ≤ Y := (chance_nonneg _ _).trans hY
  have N : min C.blocks C.opens ≤ 2 ^ 64 := (min_le_right ..).trans ho
  have a := near_le (chance_nonneg _ _) (le_trans (sets tools C B v hv) (add_le_add le_rfl small.2.2))
    ((swaps tools C B).trans (mul_le_mul_of_nonneg_left hY (pow_nonneg swapped_nonneg _)))
  have y := root_le (mul_nonneg (pow_nonneg swapped_nonneg C.opens) Y0) small.1 small.2.1
  have y' : (1 + 1 / 2 ^ 20) * (swapped ^ C.opens * Y) + 2 ^ 21 * (1 / 2 ^ 4996) ≤ 1.00001 * (Y + 1 / 2 ^ 4900) := by
    have := mul_le_mul_of_nonneg_right (swapped_le ho) Y0
    have t : 2 ^ 21 * (1 / 2 ^ 4996) ≤ (1.00001 * (1 / 2 ^ 4900) : ℝ) := by norm_num
    generalize (1 / 2 ^ 4996 : ℝ) = u' at *; generalize (1 / 2 ^ 4900 : ℝ) = u'' at *
    nlinarith
  have z0 : 0 ≤ Y + 1 / 2 ^ 4900 := add_nonneg Y0 (by positivity)
  have z := (rpow_le_rpow (chance_nonneg _ _) (a.trans (y.trans y')) (by norm_num : (0 : ℝ) ≤ 511 / 512)).trans
    ((mul_rpow (by norm_num) z0).trans_le
      (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (rpow_nonneg z0 _)))
  have w : ((min C.blocks C.opens : ℕ) : ℝ) * law21.eps ≤ 1 / 2 ^ 135 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast N) (by unfold law21; positivity) : _ ≤ 2 ^ 64 * law21.eps).trans (by norm_num [law21])
  have b := (tilts tools Chain.gates C law21 B met.1 met.2).trans
    (add_le_add (mul_le_mul (tilted_le N ho) z (rpow_nonneg (chance_nonneg _ _) _) (by norm_num)) w)
  have s := (dithers tools C B).trans (mul_le_mul (dithered_le hb) b (chance_nonneg _ _) (by norm_num))
  have m : eMatrix ≤ 1 / 2 ^ 198 := by norm_num [eMatrix]
  refine (guards tools C B).trans ((add_le_add s m).trans ?_)
  have := rpow_nonneg z0 (511 / 512)
  generalize (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) = Z at *
  norm_num; nlinarith
theorem key_le {r x Y : ℝ} (hr : r ≤ 1.001) (hY : 0 ≤ Y) (h0 : 0 ≤ x)
    (h : x ≤ 1.04 * ((1 + 1 / 2 ^ 180) * Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) :
    r * (eTable + psibar 4096 ^ ((1 + (0 : ℕ)) / 4096 : ℝ) * x ^ (1 - 1 / 4096 : ℝ)) ≤ 1.07 * Y ^ (511 / 512 : ℝ) + 1 / 2 ^ 133 := by
  have y0 : 0 ≤ Y ^ (511 / 512 : ℝ) := rpow_nonneg hY _
  have k : ((1 + 1 / 2 ^ 180) * Y) ^ (511 / 512 : ℝ) ≤ 1.0001 * Y ^ (511 / 512 : ℝ) := (mul_rpow (by positivity) hY).trans_le
    (mul_le_mul_of_nonneg_right ((rpow_le_self_of_one_le (by norm_num) (by norm_num)).trans (by norm_num)) y0)
  have a := outer_le h0 (h.trans (add_le_add (mul_le_mul_of_nonneg_left
    ((inner_le (by positivity)).trans (add_le_add k le_rfl)) (by norm_num)) le_rfl)) (le_add_of_nonneg_left (by positivity))
  have b := add_le_add eTable_le (mul_le_mul psi_le a (rpow_nonneg h0 _) (by norm_num))
  refine (mul_le_mul hr b (add_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg (psibar_nonneg _) _) (rpow_nonneg h0 _)))
    (by norm_num)).trans ?_
  have t : (1.001 : ℝ) * (1 / 2 ^ 1000 + 1.0001 * (1.024 * (1.04 * (1 / 2 ^ 490) + 1 / 2 ^ 134))) ≤ 1 / 2 ^ 133 := by norm_num
  generalize (1 / 2 ^ 1000 : ℝ) = u at *; generalize (1 / 2 ^ 490 : ℝ) = u' at *; generalize (1 / 2 ^ 134 : ℝ) = u'' at *
  generalize (1 / 2 ^ 133 : ℝ) = w at *
  nlinarith
variable {G : Setup}
theorem stock_le (all onMu : Bool) (A : Adversary G Win) :
    (game (stock all onMu)).chance A ≤ (game (adversaryWins onMu)).chance fun i => trim all <$> A i := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  rw [game, game, on_map']
  refine (last_le _ (l' := fun a z => adversaryWins onMu (trim all a) z.2) (l'' := fun _ _ => pure false) (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _)
    (fun g o z _ => le_trans ?_ le_self_add) A).trans_eq (by rw [chance_false, add_zero])
  unfold stock trim
  split_ifs with c
  · simp only [c, decide_true, Bool.and_true, id_map', le_refl]
  · rw [fixed_map, map_true]
    simp [c, indB, avg]
theorem wins_of (ok : G.Ok) {M : ℕ} (hR : G.maxKeys ≤ 2 ^ 23) (hB : G.maxBatches ≤ 2 ^ 64) (hN : G.maxAttempts ≤ 2 ^ 64) (hM₀ : M ≤ 2 ^ 125) (A : Adversary G Win) (v : Gains) (hv : v.Bounds Move.isOra A)
    (hM : Common.Sends Move.isOra A M) {e : ℝ} (he : ∀ j ≤ 4096 * (M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 2 ^ 150, let E := v.freshE 1 j G.maxAttempts eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts eCell ≤ √E) :
    Wins G A e (v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)) := fun all => by
  let A' : Adversary G Win := fun i => trim all <$> A i
  have hv' : v.Bounds Move.isOra A' := bounds_map' _ hv hM
  have hM' : Common.Sends Move.isOra A' M := fun i => Law.calls_map.2 (hM i)
  have e0 : 0 ≤ e := (le_max_left ..).trans (he 0 (Nat.zero_le _))
  have one : (game (adversaryWins true)).chance A' ≤ bound G all A e := by
    obtain ⟨⟨ans, r⟩, Inv, w, m⟩ := profiles G
    have p := tools.passes _ _ _ _ _ _ _ _ (simulator G) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
    have v0 := p.1 ⟨GameState.init⟩ A' v _ ((tools.owns _ _ _ _ _ _ _ _ (simulator G) _ _ A' M hM').1 _ _ (steps_below w)) hv'
    have s0 := p.2.1 A' _ ((tools.owns _ _ _ _ _ _ _ _ (simulator G) _ _ A' M hM').1 _ _ m)
    refine (security.1 G A' ok).trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (MoulinMajority.Reduction.splits tools G.caps _) (exp_pos _).le).trans ?_))
    rw [mul_sum]
    refine sum_le_sum fun κ _ => ?_
    obtain ⟨one', core', core0, core1, -⟩ := MoulinMajority.Reduction.profiles G.caps
    obtain ⟨⟨ans, r1⟩, w1, m1⟩ := one' κ
    obtain ⟨ans', r2⟩ := core'
    have p1 := tools.passes _ _ _ _ _ _ _ _ (oneKey G.caps κ) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r1).1
    have p2 := tools.passes _ _ _ _ _ _ _ _ (keyFree G.caps) _ _ (max · 1) (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r2).1
    have s1 := p1.2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ (oneKey G.caps κ) _ _ _ _ s0).1 _ _ m1)
    have v1 := p1.1 ⟨[]⟩ _ _ _ ((tools.owns _ _ _ _ _ _ _ _ (oneKey G.caps κ) _ _ _ _ s0).1 _ _ (steps_below w1)) v0
    have s2 := p2.2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ (keyFree G.caps) _ _ _ _ s1).1 _ _ core1)
    have v2 := p2.1 ⟨(0, 0, none)⟩ _ _ _ ((tools.owns _ _ _ _ _ _ _ _ (keyFree G.caps) _ _ _ _ s1).1 _ _ (steps_below core0)) v1
    have y := ends' G.caps all (light_one G.caps κ (light_sim all A)) _ _ v2 s2 (e := e) (he _ (by simp only [id, max_self]; omega))
    have c := (plants tools G.caps _).trans (core_num G.caps (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) hN _ _ v2 y
      (small _ (by show 34 * G.maxAttempts + 6 + _ + _ + _ ≤ _; simp only [id, max_self]; omega)))
    have h0 : 0 ≤ advantage G all κ A + e := add_nonneg (add_nonneg (nma_nonneg _) (by split_ifs; exacts [recover_nonneg _, le_rfl])) e0
    exact (mul_le_mul_of_nonneg_left ((tests tools G.caps _).trans (moves_step tools G.caps _ 4096 (by norm_num) (by norm_num)))
      (exp_pos _).le).trans (key_le (ratio_le hR hB) h0 (chance_nonneg _ _) c)
  exact ⟨(stock_le all true A).trans one, (stock_le all false A).trans ((clashes G A' v M hv' hM').trans (add_le_add one le_rfl))⟩
theorem fresh_small {n N : ℕ} (hn : n ≤ 2 ^ 300) (hN : N ≤ 2 ^ 64) : (n : ℝ) * N * eCell ≤ 1 / 2 ^ 4996 := by
  have a : (n : ℝ) ≤ 2 ^ 300 := by exact_mod_cast hn
  have b : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  exact (mul_le_mul_of_nonneg_right (mul_le_mul a b (by positivity) (by positivity)) (by unfold eCell; positivity)).trans
    (by norm_num [eCell])
theorem againstQuantum : AgainstQuantum := fun G M n d h A ok hs hn hA hM => by
  refine wins_of ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ ((tools.meets _ _ _ _ Move.isOra).2 A n d h hA) hM (fun j hj => ?_) fun j hj => ⟨?_, ?_, le_rfl⟩
  · simp only [Gains.quantum]
    have : (j : ℝ) ≤ (4096 * (M + 2) : ℕ) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    gcongr
  · simp only [Gains.quantum]; unfold eCell; positivity
  · have := fresh_small (n := 1 * n + (j + 1 * h)) (by omega) hs.2.2.1
    simp only [Gains.quantum]; exact_mod_cast this
theorem againstClassical : AgainstClassical := fun G M n A ok hs hn hA hM all => by
  have := wins_of ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) A _ ((tools.meets _ _ _ _ Move.isOra).1 A n hA) hM (e := (n + 4096 * (M + 2)) / 2 ^ 512) (fun j hj => ?_)
    (fun j hj => ⟨?_, ?_, sqrt_nonneg _⟩) all
  · refine ⟨this.1, this.2.trans (add_le_add le_rfl ?_)⟩
    simp only [Gains.counted]
    push_cast
    have : (0 : ℝ) ≤ n + 1024 * (M + 2) := by positivity
    rw [one_mul, show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num]
    generalize (n + 1024 * (M + 2) : ℝ) = y at *
    rw [le_div_iff₀ (by positivity)]
    have p : (0 : ℝ) < 2 ^ 512 := by positivity
    generalize (2 : ℝ) ^ 512 = P at *
    field_simp
    nlinarith
  · simp only [Gains.counted]
    have : (j : ℝ) ≤ 4096 * (M + 2) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    rw [Nat.cast_one, one_mul, mul_one_div]
    gcongr
  · simp only [Gains.counted]; unfold eCell; positivity
  · have := fresh_small (n := 1 * n + j) (by omega) hs.2.2.1
    simp only [Gains.counted]; exact_mod_cast this
end MoulinHelped.KeyOnly
