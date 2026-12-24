import MoulinHelped.Adaptive.Counted.Proof.PlanTop
import MoulinHelped.Adaptive.Counted.Proof.BoundGap
import MoulinHelped.Adaptive.Proof.All
/-! # The bounds from the laws of the programs -/
noncomputable section
set_option exponentiation.threshold 6000
namespace MoulinHelped.Adaptive.Code
open Common Common.Hop Finset Moulin.Proof MoulinHelped.Adaptive.Counted MoulinHelped.Counted.Below
open MoulinHelped.Counted (Caps Prices)
variable {G : Setup} {α : Type} {A : Counted.Adversary G α}

theorem act_isOra (z : Counted.Call G) : z.act.isOra = z.isOra := by cases z <;> rfl
/-- The front makes one call for each call of the adversary. -/
theorem calls_front {c : Counted.Call G → Bool} {c' : Act G → Bool} (h : ∀ z, c' z.act = c z) {n} (hA : ∀ i, Law.Calls c (A i) n) (i) :
    Law.Calls c' ((Counted.front G α).run A i) n := by
  have key (p : Prog (Counted.Call G) Counted.Call.Reply α) : ∀ b n, Law.Calls c p n →
      (Counted.front G α).Mine (fun _ => false) (onBelow fun z => !!c' z) p b n := by
    induction p with
    | ret a => exact fun _ _ _ => trivial
    | draw q k ih => exact fun b n u a ha => ih a b n (u a ha)
    | ask z k ih =>
      refine fun b n u => (if_neg Bool.false_ne_true).mpr ?_
      change (!!c' z.act).toNat ≤ n ∧ ∀ y, (Counted.front G α).Mine _ _ _ _ (n - (!!c' z.act).toNat)
      rw [Bool.not_not, h]
      exact ⟨u.1, fun y => ih _ _ _ (u.2 _)⟩
  simpa only [Bool.not_not] using (tools.passes _ _ _ _ _ _ _ _ (Counted.front G α) (fun _ => false) (!c' ·) id nofun).2.1 A n (fun _ => key _ _ _ (hA ())) i
theorem gains_front {M} {v : Gains} (hM : Common.Sends Counted.Call.isOra A M) (hv : v.Bounds Counted.Call.isOra A) :
    v.Bounds Act.isOra ((Counted.front G α).run A) := by
  have p : (Counted.front G α).Profile Counted.Call.isOra Act.isOra id := fun z b o =>
    ⟨.ask (.inl z.act) fun y => .ret (z.shown b y), by cases z <;> first | rfl | exact absurd o Bool.false_ne_true, fun k => ⟨(act_isOra z).trans o, le_rfl, fun _ => trivial⟩⟩
  have s : (Counted.front G α).Steps Counted.Call.isOra (onBelow Act.isOra) (fun _ => True) 0 := ⟨fun _ => trivial,
    fun z b o _ => ⟨by rw [← act_isOra] at o; exact (congrArg Bool.toNat (Bool.eq_false_iff.2 o)).le, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  simpa [Gains.under] using (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ p).1 ⟨[]⟩ A v _ ((tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 _ _ s) hv
theorem loss_le {a b : ℕ → ℝ} (h0 : ∀ κ, 0 ≤ a κ) (h : ∀ κ < G.maxKeys, a κ ≤ b κ) : lossFalls G a ≤ lossFalls G b :=
  add_le_add le_rfl (sum_le_sum fun κ hκ => add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (h0 κ) (h κ (mem_range.1 hκ)) (by norm_num)) (by norm_num)) le_rfl)
theorem near {Q β : Type} {R : Q → Type} [∀ z, Cost.Data (R z)] {ρ e} {p p' : Prog Q R β} (h : Counted.Within ρ e p p') : Near ρ e p p' := h
theorem bounded : Bounded := by
  intro G x y E c F A pre S _ hA f hs
  have z (j) : (0 : ℝ) ≤ x.ε * Counted.spent x y (c j) G := by positivity
  have e (j) : (x.ε * Counted.spent x y (c j) G : ENNReal) = .ofReal (x.ε * Counted.spent x y (c j) G) := by
    rw [ENNReal.ofReal_mul x.ε.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
  simp only [Follows, e] at f
  set B := (Counted.front G Win).run A
  have hM : Common.Sends Act.isOra B x.M := calls_front (fun z => congrArg (!·) (act_isOra z)) hA.1
  have one (all κ) (h : κ < G.maxKeys) : World.rom.nma65 true (forgerFalls G all κ B) ≤ forging x y E c F A all κ := by
    have := nma_le (z 0) fun i => near ((f κ h i).1 all)
    have := z 0; unfold forging slack; linarith
  have two (κ) (h : κ < G.maxKeys) : World.rom.nma65 true (signerFalls G κ B pre) + 1 / 2 ^ 171 ≤ Counted.signing x y E c F A κ := by
    have := nma_le (z 1) fun i => near (f κ h i).2.1
    have := z 1; unfold Counted.signing slack; linarith
  have both {e e' : ℝ} (e0 : 0 ≤ e) (W : ∀ all, win A all ≤ lossFalls G (advantage G all B · + e) + e') : KeyOnlyBounds x y E c F A e e' :=
    ⟨(W false).trans (add_le_add (loss_le (fun κ => add_nonneg (add_nonneg (MoulinMajority.KeyOnly.nma_nonneg _) le_rfl) e0) fun κ h =>
      add_le_add ((advantage_false B κ).trans_le (one false κ h)) le_rfl) le_rfl),
    (W true).trans (add_le_add (loss_le (fun κ => add_nonneg (advantage_true B pre κ).1 e0) fun κ h =>
      add_le_add ((advantage_true B pre κ).2.trans (add_le_add (one true κ h) (two κ h))) le_rfl) le_rfl)⟩
  refine ⟨fun n hn hq => ?_, fun Q n d h hn hQ eq => both (by simp only [Gains.quantum]; positivity) fun all => ?_⟩
  · have C : CountedFalls G B n x.M := ⟨hs, hn, calls_front act_isOra hq, hM⟩
    have U := unforgeable_of simulated_holds profilesFalls clashesFalls G B n x.M C
    refine ⟨both (by unfold MoulinMajority.fixedPoint; positivity) (classical_of simulated_holds profilesFalls clashesFalls C), fun L l l' =>
      U.trans (add_le_add (loss_le (first_nonneg · B n x.M) fun κ h => add_le_add ?_ le_rfl) le_rfl),
      U.trans (add_le_add (loss_le (first_nonneg · B n x.M) fun κ h => add_le_add ?_ le_rfl) le_rfl)⟩
    · refine ((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le ((LowBits.Main.forStockKeys L l l').1 pre S (2 ^ 38) _).1).trans
        (add_le_add ((euf_le (z 2) fun i => near (f κ h i).2.2.1).trans (add_le_add le_rfl ?_)) LowBits.Main.total)
      have := z 2; unfold slack; linarith
    · have := mlwe_le (z 3) fun a t => near (f κ h (a, t)).2.2.2.1
      have := stmsis_le (z 3) fun a t => near (f κ h (a, t)).2.2.2.2
      have := (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 (forgerFalls G false κ B)).1 Ladder.Main.worlds.1.1
      have := z 3; unfold slack; linarith
  · refine wins_of simulated_holds profilesFalls clashesFalls hs B _ (gains_front hA.1 (eq ▸ (tools.meets _ _ _ _ _).2 Q n d h hQ)) hM
      (fun j hj => ?_) (fun j hj => ⟨?_, ?_, le_rfl⟩) all <;> simp only [Gains.quantum]
    · have : (j : ℝ) ≤ (4096 * (x.M + 2) : ℕ) := by exact_mod_cast hj
      refine max_le (by positivity) ?_
      gcongr
    · unfold Chain.eCell; positivity
    · exact_mod_cast MoulinMajority.KeyOnly.fresh_small (n := 1 * n + (j + 1 * h)) (by omega) hs.2.2.2.1
end MoulinHelped.Adaptive.Code
