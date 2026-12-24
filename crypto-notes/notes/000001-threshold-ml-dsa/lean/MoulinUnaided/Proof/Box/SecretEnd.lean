import MoulinUnaided.Proof.Box.AlgCurve
import MoulinUnaided.Proof.Box.AlgRead
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Leak
open Moulin Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] {ρ : ℕ} {j : Party G}

theorem lag_ne (hF : Wide F) (hG : G.Ok) (hj : j ∈ G.on ρ \ G.C) : lag F ρ j ≠ 0 := prod_ne_zero_iff.2 fun c hc e => by
  have := node_injOn hF hG ρ (mem_sdiff.1 hj).1 (mem_inter.1 hc).1 ((mul_inv_eq_one₀ (node_ne hF hG c)).1 (sub_eq_zero.1 e).symm)
  exact (mem_sdiff.1 hj).2 (this ▸ (mem_inter.1 hc).2)
theorem curve_fixed (h : ¬ 1 + #(G.on ρ ∩ G.C) < G.t ρ) (k : V) (ψ) : curve F ρ k ψ j = lag F ρ j • k := by
  rw [curve, filter_false_of_mem fun e _ => by omega, sum_empty, add_zero]
theorem curve_hides [Fintype V] [Fintype W] (hF : Wide F) (hG : G.Ok) (hj : j ∈ G.on ρ \ G.C)
    (h : 1 + #(G.on ρ ∩ G.C) < G.t ρ) (π : V →+ W) (hπ : Surjective π) (k : V) (w : W) :
    avg (unif (Fin 127 → V)) (fun ψ => if π (curve F ρ k ψ j) = w then 1 else 0) = (Fintype.card W : ℝ≥0∞)⁻¹ := by
  let f : (Fin 127 → V) →+ W := π.comp ⟨⟨fun ψ => curve F ρ 0 ψ j, by simp [curve]⟩, fun ψ ψ' => by
    simpa using curve_add ρ (0 : V) 0 ψ ψ' j⟩
  have onto : Surjective f := fun y => by
    obtain ⟨v, rfl⟩ := hπ y
    refine ⟨Pi.single 0 ((lag F ρ j * node F (some j))⁻¹ • v), congrArg π ?_⟩
    show curve F ρ 0 _ j = v
    rw [curve, zero_add, sum_eq_single_of_mem 0 (by simpa using h) fun e _ he => by rw [Pi.single_eq_of_ne he, smul_zero],
      Pi.single_eq_same, Fin.val_zero, zero_add, pow_one, smul_smul, smul_smul,
      mul_inv_cancel₀ (mul_ne_zero (lag_ne hF hG hj) (node_ne hF hG j)), one_smul]
  have e (ψ) : π (curve F ρ k ψ j) = π (curve F ρ k 0 j) + f ψ := by
    have := curve_add (F := F) ρ k 0 0 ψ j
    rw [add_zero, zero_add] at this
    rw [this, map_add]; rfl
  rw [mean_congr _ fun ψ _ => by rw [e ψ], mean_unif_onto f onto fun y => if π (curve F ρ k 0 j) + y = w then 1 else 0,
    mean_unif_add' _ fun y => if y = w then 1 else 0]
  exact mean_unif_point w

def guessed : ℝ≥0∞ := ((q : ℝ≥0∞) ^ 1280)⁻¹
theorem card_vec (p : ℕ) [NeZero p] : (Fintype.card (Vec 5 (ZMod p)) : ℝ≥0∞) = (p : ℝ≥0∞) ^ 1280 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_pow]
variable (O : Table) (D : Duo G)
def leakEnd (o : Leak) : ℝ≥0∞ := avg (onBox G O (Sim.leak o D.1) D.2) fun r => fixed O (Proof.Box.verdict r.1 r.2) true
theorem verdict_of_guess {l : List (ℕ × Pair)} {g : ℕ × Pair} (hg : g ∈ l) {k : KeyState} (hk : D.2[g.1]? = some k)
    {x : PK × Vec 6 Fq} (hx : k.live = some x) (h : Finds x.1.A x.2 g.2) : fixed O (Proof.Box.verdict ⟨none, l⟩ D.2) true = 1 := by
  have : ∃ g ∈ l, ∃ k ∈ D.2[g.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 g.2 := ⟨g, hg, k, hk, x, hx, h⟩
  simp only [Proof.Box.verdict, pure_bind, fixed_pure, this, decide_true, Bool.or_true, PMF.pure_apply, if_true]
theorem leak_found (d : D.Found) (o : Leak) : 1 ≤ leakEnd O D o := by
  obtain ⟨g, hg, k, hk, -, x, hx, h⟩ := d
  cases o with
  | modP no y =>
    simp only [leakEnd, Sim.leak, onBox_pure, avg_pure]
    exact (verdict_of_guess O D (List.mem_append_right _ hg) hk hx h).ge
  | modQ no y =>
    simp only [leakEnd, Sim.leak]
    cases D.1.s.stored[no]? with
    | none => simp only [Option.elim, onBox_pure, avg_pure]; exact (verdict_of_guess O D hg hk hx h).ge
    | some z =>
      simp only [Option.elim, onBox_map, onBox_boxed, fixed_call, PMF.pure_map, avg_pure]
      exact (verdict_of_guess O D (List.mem_cons_of_mem _ hg) hk hx h).ge
theorem centred_modq {n : ℕ} {v : Vec n ℤ} (h : size v ≤ 15) : centred (modq v) = v := funext fun i => by
  have := abs_le.1 (size_le_iff_abs.1 h i)
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  constructor <;> simp only [q] <;> push_cast at this ⊢ <;> omega
def firstOf : Auth Fp →+ Vec 5 Fp := ⟨⟨fun k => k.v.s.1, funext fun i => by
    simp only [KeyVec.s, KeyVec.«at», nth]; split_ifs <;> rfl⟩,
  fun k k' => congrArg Prod.fst (Alg.s_add k.v k'.v)⟩
theorem smul_s (c : Fp) (k : Auth Fp) : (c • k).v.s = c • k.v.s := by
  have e (i) : (c • k).v.at i = c * k.v.at i := by simp only [KeyVec.«at», nth]; split_ifs; exacts [rfl, (mul_zero c).symm]
  exact Prod.ext (funext fun _ => e _) (funext fun _ => e _)
theorem leak_ends (ok : G.Ok) (f : D.Facts O) (o : Leak) :
    avg (unif (Noises G)) (fun n => fixed O (leaked o (D.plus O n)) true) ≤ leakEnd O D o + guessed := by
  have := Fact.mk prime_q
  have wP := wide_zmod Moulin.P (by norm_num); have wq := wide_zmod q (by norm_num)
  have true_of (p : Prop) [Decidable p] : fixed O (pure (decide p) : X Bool) true = if p then 1 else 0 := by by_cases p <;> simp [*]
  obtain ⟨no, e⟩ : ∃ no, (∃ x, o = .modP no x) ∨ ∃ y, o = .modQ no y := by cases o; exacts [⟨_, .inl ⟨_, rfl⟩⟩, ⟨_, .inr ⟨_, rfl⟩⟩]
  cases hz : D.1.s.stored[no]? with
  | none => rcases e with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> exact mean_le _ fun n _ => by simp [leaked, hz]
  | some z =>
  by_cases hj : z.1 ∈ G.on z.2.home \ G.C
  swap
  · rcases e with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> refine mean_le _ fun n _ => ?_ <;>
      simp only [leaked, true_of, Duo.plus_recs, hz, Option.mem_def, Option.some.injEq, exists_eq_left', hj, false_and,
        if_false, zero_le]
  obtain ⟨lt, live, ⟨u, hu, key, of, home⟩, -⟩ := f.recs z (List.mem_of_getElem? hz)
  have hk := D.holder_at lt
  obtain ⟨⟨sg, hs⟩, im, -⟩ := f.keys _ (List.mem_of_getElem? hk)
  have range : InRange (D.holder z.2.of).s := hs ▸ reads.2.1 sg
  have held (n : Noises G) : (D.known O n z.2.run u).held (nth n z.2.run) u z.1 =
      (curve Fp z.2.home (whole u.row (D.holder z.2.of).s (nth n u.of).tk) (nth n z.2.run).ψ z.1,
        curve Fq z.2.home (modq (D.holder z.2.of).s.1) (nth n z.2.run).ψq z.1,
        ((D.known O n z.2.run u).held (nth n z.2.run) u z.1).2.2) := by
    rw [← home, ← of]; cases u; exacts [rfl, key.elim, rfl]
  have hr := f.run_lt hu
  rcases e with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have sh (n : Noises G) : ((D.plus O n).sh z.2 z.1).v.s = (D.1.s.sh z.2 z.1).v.s +
        KeyVec.s (Auth.v (curve Fp z.2.home (whole u.row (D.holder z.2.of).s (nth n u.of).tk) (nth n z.2.run).ψ z.1)) := by
      rw [State.sh, Duo.plus_held O n hu, held, Prod.fst_add, add_right_comm]; exact Alg.s_add _ _
    simp only [leaked, true_of, Duo.plus_recs, hz, Option.mem_def, Option.some.injEq, exists_eq_left', hj, true_and, sh]
    by_cases few : 1 + #(G.on z.2.home ∩ G.C) < G.t z.2.home
    · refine le_add_left ?_
      rw [(Noises.field hr Noise.onψ).redraw]
      refine mean_le _ fun n _ => le_trans (mean_mono _ fun ψ _ => ?_) ((curve_hides wP ok hj few firstOf
        (fun w => ⟨Auth.of (.of (w, 0) 0) 0 0, congrArg Prod.fst (Alg.s_of (w, 0) 0)⟩)
        (whole u.row (D.holder z.2.of).s (nth n u.of).tk) (x.1 - (D.1.s.sh z.2 z.1).v.s.1)).trans_le ?_)
      · rw [Noises.field_put, n.nth_set _ hr, n.nth_set_field (Noise.onψ.put (nth n z.2.run) ψ) Noise.tk rfl]
        split_ifs with a b
        exacts [le_rfl, (b (by rw [a]; exact (add_sub_cancel_left ..).symm)).elim, zero_le, le_rfl]
      · rw [card_vec]
        exact ENNReal.inv_le_inv.2 (pow_le_pow_left' (Nat.cast_le.2 (by norm_num)) _)
    · refine mean_le _ fun n _ => le_add_right ?_
      split_ifs with a; swap; · exact zero_le
      simp only [leakEnd, Sim.leak, onBox_pure, avg_pure]
      refine (verdict_of_guess O D (g := (z.2.of, (D.holder z.2.of).s)) ?_ hk live ⟨range, im _ live⟩).ge
      have : x - (D.1.s.sh z.2 z.1).v.s = lag Fp z.2.home z.1 • modP (D.holder z.2.of).s := by
        rw [a, add_sub_cancel_left, curve_fixed few, smul_s]; exact congrArg _ (Alg.s_of ..)
      simp only [hz, Option.map_some, this, inv_smul_smul₀ (lag_ne wP ok hj), reads.2.2 _ range]
      exact List.mem_cons_self
  · have sq (n : Noises G) : (D.plus O n).sq z.2 z.1 = D.1.s.sq z.2 z.1 +
        curve Fq z.2.home (modq (D.holder z.2.of).s.1) (nth n z.2.run).ψq z.1 := by
      rw [State.sq, Duo.plus_held O n hu, held, Prod.snd_add, Prod.fst_add, add_right_comm]; rfl
    simp only [leaked, true_of, Duo.plus_recs, hz, Option.mem_def, Option.some.injEq, exists_eq_left', hj, true_and, sq]
    by_cases few : 1 + #(G.on z.2.home ∩ G.C) < G.t z.2.home
    · refine le_add_left ?_
      rw [(Noises.field hr Noise.onψq).redraw]
      refine mean_le _ fun n _ => le_trans (mean_mono _ fun ψ _ => ?_) ((curve_hides wq ok hj few (.id _) surjective_id
        (modq (D.holder z.2.of).s.1) (y - D.1.s.sq z.2 z.1)).trans_le (by rw [card_vec]; rfl))
      rw [Noises.field_put, n.nth_set _ hr]
      split_ifs with a b
      exacts [le_rfl, (b (by rw [a]; exact (add_sub_cancel_left ..).symm)).elim, zero_le, le_rfl]
    · refine mean_le _ fun n _ => le_add_right ?_
      split_ifs with a; swap; · exact zero_le
      have : y - D.1.s.sq z.2 z.1 = lag Fq z.2.home z.1 • modq (D.holder z.2.of).s.1 := by
        rw [a, add_sub_cancel_left, curve_fixed few]
      have T : z.2.T - (O (.a z.2.rho)).app (modq (D.holder z.2.of).s.1) = modq (D.holder z.2.of).s.2 :=
        sub_eq_of_eq_add' (im _ live).symm
      simp only [leakEnd, Sim.leak, hz, Option.elim, onBox_map, onBox_boxed, fixed_call, PMF.pure_map, avg_pure, this,
        inv_smul_smul₀ (lag_ne wq ok hj), T, centred_modq (range.1.trans (by norm_num)), centred_modq (range.2.trans (by norm_num))]
      exact (verdict_of_guess O D (g := (z.2.of, (D.holder z.2.of).s)) List.mem_cons_self hk live ⟨range, im _ live⟩).ge
end MoulinUnaided.Box
