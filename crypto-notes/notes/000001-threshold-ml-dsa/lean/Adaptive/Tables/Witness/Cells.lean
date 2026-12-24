import Adaptive.Tables.Witness.Weak
import Adaptive.Tables.Proof.CellTop
import Adaptive.Tables.Proof.CellHybrid
/-! # One cell of two encapsulations -/
noncomputable section
namespace Adaptive.Tables.Witness
open Classical Common Quantum Quantum.Puncture Reset Box Function
open scoped ENNReal
variable {K : Type} [Fintype K] [Nonempty K]

/-- Both encapsulations in one cell. -/
abbrev joint (K : Type) [Fintype K] [Nonempty K] : (pair K).Cells := { Γ := Unit, cell := fun _ => (), home := fun _ => (), dest_cell := fun _ => rfl }
/-- It exposes the second encapsulation, and then uses the secret of the first, which it reads from the ciphertext. -/
def exposer : (pair K).Player None Prop :=
  ⟨Wit.one 1, Wit.first 1, fun pub => .ask (.sender true) fun _ => (asker (·.2 false)).tree pub⟩
/-- The player meets the premises of COne and CBoth with B = 0, since the exposure of one member ends the reduction for the
cell. The first secret is still hidden after that call for single encapsulations, and not for the cell. -/
def Joint (K : Type) [Fintype K] [Nonempty K] : Prop :=
  (exposer (K := K)).Meets strings (Law.Plain (queried fun _ => true) · 1) 0 0 1 ∧
  (∀ pt ∈ [symbols, State.entry], (∀ s J, 0 < s → (joint K).Walks pt .closed exposer s J 0) ∧ (joint K).AtCalls pt .closed exposer 0) ∧
  ∀ s : (pair K).State, s.seen = {true} → ¬ s.Tangled → let c : (pair K).Call Empty := .hash (fun _ => .str (s.key false)) ()
    hiddenCall s c ∧ ¬ (joint K).covered s c
/-- A control. If the ciphertext shows the key and nothing is exposed, CBoth forces the advantages of the cell near 1/2. -/
def Forced : Prop := ∀ B : ℝ, (joint (Fin 1024)).Walks symbols .closed (asker (·.2 false)) 1 0 B →
  (joint (Fin 1024)).Walks State.entry .closed (asker (·.2 false)) 1 0 B →
  (joint (Fin 1024)).AtCalls State.entry .closed (asker (·.2 false)) B → 1 / 2 - 5 / 1024 ≤ B
/-- One slot in one layer on the environment's oracle, with n inputs. -/
def once (n : ℕ) : (toy false).Player (fun _ : Unit => Bool) Prop := ⟨Wit.one n, Wit.first n, fun _ =>
  .layer {0} (fun _ => .ask (.other ()) fun b => .ret (if b = true then 1 else 0)) (.ret True)⟩
abbrev single : (toy false).Cells := ⟨Unit, fun _ => (), fun _ => (), fun _ => rfl⟩
/-- The hybrid around the reduction for that quantum player has one slot, one layer and no classical call. -/
def Counted : Prop := ∀ n > 0, ∀ pt cl j, let B := stepQ (single.solver pt (once n) () cl 1) j
  B.Meets (fun _ => false) (Law.Plain (Sum.elim (Sum.elim (fun _ => true) fun _ => false) fun _ => true) · 1) 1 1 0 ∧
    ∀ i, Law.Calls (fun _ => true) (B.tree i).skel 0

theorem after_meets : (exposer (K := K)).Meets strings (Law.Plain (queried fun _ => true) · 1) 0 0 1 :=
  ⟨one, fun i => ⟨by simp [strings], fun _ => by
    have := (asker_meets (K := K) (·.2 false)).2 i
    simp only [strings, Bool.toNat_false, Nat.sub_zero]; exact this⟩⟩
theorem joint_accepts {pt} (hpt : pt ∈ [symbols, State.entry]) (cl : Bool) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (real : Bool) :
    ENNReal.ofReal ((joint K).accepts pt .closed exposer () cl w real) = (Fintype.card K : ℝ≥0∞)⁻¹ := by
  have zero (s : (pair K).State) : cval (joint K) .closed exposer pt () cl w s = 0 := by
    refine le_antisymm ((val_congr still _ (t' := ⟨.ret (), 0⟩) fun E hE g x => ?_).trans (by simp [Term.val, avg])) zero_le
    refine ((at_wreport after_meets hE (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) _ _ h0 h1 _ s _ g
      x).trans ?_).trans_le zero_le
    simp only [exposer, Weak.wreport]
    rw [if_neg fun ⟨_, _, u⟩ => u, if_pos (.inl ⟨true, rfl, rfl⟩), fm_ret]
    simp [Textbook.ind, Cells.wins]
  have cl' (s : (pair K).State) : (joint K).Clashes () s ↔ s.key true = s.key false :=
    ⟨fun ⟨a, _, b, ab, u⟩ => by cases a <;> cases b <;> first | exact (ab rfl).elim | exact u | exact u.symm,
      fun u => ⟨false, rfl, true, by simp, u⟩⟩
  refine (caccepts_eq (joint K) after_meets still (regular_of hpt) h0 h1 () real).trans ?_
  simp only [zero, ite_self, cl']
  cases real
  · refine Eq.trans (tsum_congr fun z => congrArg _ ?_) (psum_const _ _)
    refine (@funs_at K _ _ ((joint K).In ()) (_) ⟨false, rfl⟩ _).trans ?_
    refine Eq.trans (tsum_congr fun u => congrArg _ ?_) (psum_const _ _)
    refine Eq.trans (tsum_congr fun v => congrArg _ ?_) (point_sum (u ⟨true, rfl⟩))
    refine if_congr ?_ rfl rfl
    simp [withKeys, Cells.patch, update_apply]
  · refine Eq.trans ?_ (over_point false id)
    refine tsum_congr fun z => congrArg _ (Eq.trans (tsum_congr fun u => congrArg _ ?_) (psum_const _ _))
    refine if_congr ?_ rfl rfl
    simp [withKeys, Cells.patch, start, deal]
theorem joint' : Joint K := by
  have adv {pt} (hpt : pt ∈ [symbols, State.entry]) (cl : Bool) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
      ∑ γ, (joint K).advantage pt .closed exposer γ cl w ≤ 0 := by
    have nn (b) : 0 ≤ (joint K).accepts pt .closed exposer () cl w b := ENNReal.toReal_nonneg
    rw [Fintype.sum_unique]
    exact sub_nonpos.2 ((ENNReal.ofReal_le_ofReal_iff (nn _)).1
      ((joint_accepts hpt cl h0 h1 true).trans (joint_accepts hpt cl h0 h1 false).symm).le)
  refine ⟨after_meets, fun pt hpt => ⟨fun s J hs => ⟨fun j _ => adv hpt false (Weak.tanh_nonneg' (by positivity))
    (Weak.tanh_lt_one' _).le, adv hpt false (Weak.tanh_nonneg' (by positivity)) (Weak.tanh_lt_one' _).le⟩,
    adv hpt true zero_le_one le_rfl⟩, fun s hs nt => ⟨⟨nt, false, by simp [hs], 0, rfl, trivial⟩, fun ⟨_, e, u, _⟩ => u ⟨true, by simp [hs], rfl⟩⟩⟩
theorem tw : (pair K).twins = 1 / Fintype.card K := by
  rw [twins, Textbook.pr_eq, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / Fintype.card K by positivity), ← inv_card, ← over_point (K := K) true id]
  refine congrArg _ (tsum_congr fun z => congrArg _ ?_)
  by_cases c : z.2 false = z.2 true <;> simp [Textbook.ind, Distinct, deal, eq_comm, c]
theorem forced : Forced := fun B h₁ h₂ h₃ => by
  have := (cboth _ _ _ _ _ _ _ _ _ _ _ (asker_meets _) still (joint (Fin 1024)) 1 0 B id one_pos h₁ h₂ h₃).2.2
  have f : (pair (Fin 1024)).fails = 0 := by simp [fails, Textbook.pr]
  have p : chance State.point .closed (asker (K := Fin 1024) (·.2 false)) id = 1 := by
    refine (chance_of (Equiv.refl _) _ _ (fun z => ((fun _ => z.2 false : Fin 1 → Fin 1024), ())) (fun z => (fun _ => z.2 false, ())) fun z => ?_).trans (by simp)
    simp [asker, Attacker.shadow, Tree.shadow, Prog.serve, Box.game, host, State.Allows, Prog.bind, bind]; exact ⟨rfl, rfl⟩
  have p' : chance (fun s => ((joint (Fin 1024)).whole s).entry) .closed (asker (K := Fin 1024) (·.2 false)) id = 1 / 2 := by
    refine (chance_of (Equiv.refl _) _ _ (fun _ => ((fun _ => .inl false : Fin 1 → Bool ⊕ Fin 1024), ()))
      (fun z => (fun _ => .inr (z.2 false), ())) fun z => ?_).trans ?_
    · simp [asker, Attacker.shadow, Tree.shadow, Prog.serve, Box.game, host, State.Allows, Prog.bind, bind]
      rw [entry_str _ _ _ (.inr (z.2 false)) fun j => by
        dsimp only [State.symbol]; unfold pickOne; rw [dif_neg fun ⟨_, ⟨_, h, _⟩, _⟩ => h]; rfl]
      exact ⟨rfl, rfl⟩
    · simp only [Prod.mk.injEq, and_true, funext_iff, forall_const, reduceCtorEq, if_false, Reset.psum_const]; simp
  rw [p, p', tw, f] at this
  simp [reach] at this
  have := (abs_le.1 this).2
  norm_num at this ⊢; linarith
set_option maxRecDepth 20000 in
theorem counted : Counted := fun n hn pt cl j => by
  have hA : (once n).Meets strings (Law.Plain (queried fun _ => true) · 1) 1 1 0 :=
    ⟨Wit.mass_first (by omega), fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl, trivial⟩⟩
  have hE : Tabled (Env.fixed (R := fun _ : Unit => Bool) fun _ => true) (fun _ => true) := Puncture.tabled_still fun _ _ _ => ⟨true, rfl⟩
  have c := ccounts (Fin 1024) Unit Prop (fun _ => Bool) (toy false) _ (once n) (fun _ => true) 1 1 0 hA hE single pt () cl 1 zero_le_one le_rfl
  have t := (chybrid (Fin 1024) Unit (fun _ => Bool) (toy false) (single.In ()) (Env.fixed fun _ => true)).2 _ _ _
    (fun _ => unif (toy false).Y) (single.wins ()) (single.solver pt (once n) () cl 1) j
  exact ⟨t.2.1 _ 1 1 c.1, t.2.2 0 (c.2 0 fun _ => trivial)⟩
def CellClaim : Prop := Joint (Fin 1024) ∧ Forced ∧ Counted
theorem cellWitness : CellClaim := ⟨joint', forced, counted⟩
end Adaptive.Tables.Witness
