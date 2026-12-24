import Quantum.Witness.CollideClaims
import Quantum.Proof.BaseLaw
import Quantum.Proof.BaseForm
import Common.OracleGames.Proof.ReprogramWhole
import Common.OracleGames.Proof.Law
import Common.OracleGames.Proof.WholeTop
import Common.OracleGames.Proof.RuleTop
import Common.Prog
import Common.Oracle
/-! # The witness and the control for Collide: proofs -/
noncomputable section
namespace Quantum.CollideWit
open Classical Common Matrix Function
variable {P M K m : ℕ} {α : Type}

/-- On finitely many points, values drawn as they are read are the values of one uniform function. -/
theorem lazy_whole {Z Y : Type} [Fintype Z] [Fintype Y] [Nonempty Y] (p : Prog Z (fun _ => Y) α) (T : Z → Option Y) :
    lazy (fun _ => unif Y) p T = (unif (Z → Y)).bind fun g => fixed (fun z => (T z).getD (g z)) p := by
  induction p generalizing T with
  | ret a => exact (PMF.bind_const _ _).symm
  | draw q k ih => simp only [lazy_draw, ih, fixed]; exact PMF.bind_comm ..
  | ask z k ih =>
    cases h : T z with
    | some v => rw [lazy_ask_some k h, ih]; simp only [fixed, h, Option.getD_some]
    | none =>
      rw [lazy_ask_none k h]
      simp only [ih]
      refine Eq.trans ?_ (Common.Reprogram.unif_update z _)
      refine congrArg _ (funext fun y => congrArg _ (funext fun g => ?_))
      simp only [fixed, h, Option.getD_none, update_self]
      congr 1
      funext z'
      by_cases e : z' = z
      · subst e; simp [h]
      · simp [update_of_ne e]

abbrev Seen (P M : ℕ) := List ((_ : Fin P) × ZMod (M + 1))
/-- The relay and the game together, on the fixed function g. -/
def host (g : Fin P → ZMod (M + 1)) : (x : Fin P ⊕ Fin P × Fin P) → Seen P M → PMF (Reply P M x × Seen P M)
  | .inl x, l => .pure (g x, l)
  | .inr y, l => .pure ((), ⟨y.2, g y.2⟩ :: ⟨y.1, g y.1⟩ :: l)
theorem fixed_run (g : Fin P → ZMod (M + 1)) (p : Prog _ (Reply P M) α) (T l) :
    fixed (V := fun _ => ZMod (M + 1)) g
      ((Prod.fst <$> (Prod.fst <$> p.serve (looks P M).answer ()).serve (keeps (looks P M).ν) T).serve Collide.answer l) =
      lawWith (host g) p l := by
  induction p generalizing T l with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T l)
  | ask x k ih =>
    rcases x with x | y
    · exact (ih _ T l).trans (PMF.pure_bind (g x, l) fun r => lawWith (host g) (k r.1) r.2).symm
    · exact (ih _ T _).trans (PMF.pure_bind ((), _) fun r => lawWith (host g) (k r.1) r.2).symm
theorem own_calls (p : Prog _ (Reply P M) α) (n : ℕ) (h : Law.Calls Sum.isRight p n) (T) :
    Law.Calls (fun c => true && c.2) (Prod.fst <$> (Prod.fst <$> p.serve ((looks P M).marked Sum.isLeft).answer ()).serve
      (keeps ((looks P M).marked Sum.isLeft).ν) T) (2 * n) := by
  induction p generalizing T n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b n (h b hb) T
  | ask x k ih =>
    rcases x with x | y
    · exact ⟨Nat.zero_le _, fun r => ih r n (h.2 r) T⟩
    · have h1 : 1 ≤ n := h.1
      refine ⟨show 1 ≤ 2 * n by omega, fun _ => ⟨show 1 ≤ 2 * n - 1 by omega, fun _ => ?_⟩⟩
      exact Law.calls_mono (ih () (n - 1) (h.2 ()) T) (show 2 * (n - 1) ≤ 2 * n - 1 - 1 by omega)

variable (slot : Fin K → Fin P) (pick : (Fin K → ZMod (M + 1)) → Fin (m + 1)) (pair : Fin (m + 1) → Fin P × Fin P)
theorem mass_single {S : Regs} [d : DecidableEq S.Basis] (z : S.Basis) : mass (Pi.single z 1 : S.Basis → ℂ) = 1 := by
  unfold mass
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp
/-- The projector on the answers with the outcome i. -/
def op (i : Fin (m + 1)) : Matrix (regs P M K).Basis (regs P M K).Basis ℂ := diagonal fun z => if pick z.2.1 = i then 1 else 0
theorem kraus [d : DecidableEq (regs P M K).Basis] : ∑ i, (op (P := P) pick i)ᴴ * op pick i = 1 := by
  ext z z'
  by_cases e : z = z'
  · subst e; simp [op, Matrix.sum_apply, diagonal_conjTranspose, diagonal_mul_diagonal]
  · simp [op, Matrix.sum_apply, diagonal_conjTranspose, diagonal_mul_diagonal, e]
theorem caps : (reader slot pick pair).Caps Sum.isLeft 1 K 1 0 :=
  ⟨mass_single (d := _) _, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin K).le, le_rfl, kraus (d := _) pick,
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem premises : Premises (reader slot pick pair) := by
  refine ⟨fun _ _ _ y' _ => ?_, fun x _ hx => ?_, own_calls _ 1 ?_ _⟩
  · rw [Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card, one_div,
      ENNReal.ofReal_inv_of_pos (by positivity)]
    exact le_of_eq (congrArg _ (by rw [← ENNReal.ofReal_natCast]; simp))
  · rcases x with x | y
    · exact ⟨.ask (.inl (.ask x)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · cases hx
  · refine calls_shadow_skel ((caps slot pick pair).2 ()) (fun f hf => ?_) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) _
    rcases f with _ | _ | ⟨x | y, k⟩
    · trivial
    · exact hf.elim
    · refine ⟨le_rfl, fun r => ?_⟩
      have := hf.2.2 r
      generalize k r = u at this
      rcases u with _ | _ | _
      exacts [trivial, this.elim, absurd this.2.1 (by simp)]
    · cases hf.1
theorem shift_start (g : Fin P → ZMod (M + 1)) : shift (S := regs P M K) Finset.univ g (Pi.single (slot, 0, ()) 1) =
    Pi.single (slot, g ∘ slot, ()) 1 := by
  funext ⟨a, b, _⟩
  simp only [shift, Finset.mem_univ, if_true, Pi.single_apply, Prod.mk.injEq, and_true]
  refine if_congr (and_congr_right fun e => ?_) rfl rfl
  subst e
  simp only [funext_iff, Pi.zero_apply, sub_eq_zero, Function.comp]
theorem born_single (z : (regs P M K).Basis) : born (op pick) (Pi.single z 1) = .pure (pick z.2.1) := by
  ext o
  rw [born_apply (kraus (d := _) pick) (by simp), mass_single (S := regs P M K) (d := _) z, div_one, op, diagonal_mulVec_single, PMF.pure_apply]
  by_cases e : pick z.2.1 = o
  · rw [if_pos e, if_pos e.symm, mul_one, mass_single (S := regs P M K) (d := _) z]; simp
  · simp [e, Ne.symm e]
theorem law_reader (g : Fin P → ZMod (M + 1)) : lawWith (host g) ((reader slot pick pair).shadow ()) [] =
    let a := pair (pick (g ∘ slot)); .pure ((), [⟨a.2, g a.2⟩, ⟨a.1, g a.1⟩]) := by
  refine (lawWith_layer (S := regs P M K) (h := host g) (l := Finset.univ) (f := fun x => .ask (.inl x) .ret)
    (k := .act m (op pick) fun i => .ask (.inr (pair i)) .ret) (v := g) (s := [])
    (fun x => PMF.pure_bind (g x, []) fun r => lawWith (host g) (.ret r.1) r.2) (Pi.single (slot, 0, ()) 1)).trans ?_
  rw [shift_start, shadow_act, born_single]
  exact (PMF.pure_bind _ _).trans (PMF.pure_bind _ _)
theorem fixed_wins (g : Fin P → ZMod (M + 1)) : fixed (V := fun _ => ZMod (M + 1)) g
    (((fun _ => ()) <$> (looks P M).run ((reader slot pick pair).shadow ())).serve Collide.answer []) =
    let a := pair (pick (g ∘ slot)); .pure ((), [⟨a.2, g a.2⟩, ⟨a.1, g a.1⟩]) := by
  rw [serve_map]
  refine (fixed_bind' g _ _).trans ?_
  refine (congrArg (PMF.bind · _) ((fixed_run g _ _ _).trans (law_reader slot pick pair g))).trans ?_
  exact PMF.pure_bind _ _
theorem wins_reader : wins (reader slot pick pair) = ((Finset.univ.filter fun g : Fin P → ZMod (M + 1) =>
    let a := pair (pick (g ∘ slot)); a.1 ≠ a.2 ∧ g a.1 = g a.2).card : ℝ) / (M + 1) ^ P := by
  unfold wins Collide.chance
  rw [lazy_whole, PMF.bind_apply, tsum_fintype, Finset.sum_congr rfl fun g _ => congrArg (_ * · true) (?_ : _ =
    PMF.pure (decide (let a := pair (pick (g ∘ slot)); a.1 ≠ a.2 ∧ g a.1 = g a.2)))]
  · simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← Finset.mul_sum]
    simp [Finset.sum_boole, div_eq_inv_mul, ENNReal.toReal_add]
  · refine (PMF.pure_bind _ _).trans ((fixed_bind' g (((fun _ => ()) <$> (looks P M).run
      ((reader slot pick pair).shadow ())).serve Collide.answer []) _).trans ?_)
    refine (congrArg (PMF.bind · _) (fixed_wins slot pick pair g)).trans ((PMF.pure_bind _ _).trans ?_)
    refine congrArg PMF.pure (decide_eq_decide.2 ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, ne_eq, not_true, false_and,
      false_or, or_false]
    exact ⟨fun h => h.elim (fun h => ⟨Ne.symm h.1, h.2.symm⟩) id, Or.inr⟩

/-- Pairs of values as functions on four points. -/
def four (Y : Type) : (Y × Y) × Y × Y ≃ (Fin 4 → Y) where
  toFun y := ![y.1.1, y.1.2, y.2.1, y.2.2]
  invFun g := ((g 0, g 1), g 2, g 3)
  left_inv _ := rfl
  right_inv g := by funext i; fin_cases i <;> rfl
theorem card_two {Y : Type} [Fintype Y] [f : Fintype (Fin 4 → Y)] (E : (Fin 4 → Y) → Prop) [d : DecidablePred E]
    (hE : ∀ g, E g ↔ g 0 = g 1 ∨ g 2 = g 3) {n : ℕ} (hn : Fintype.card Y = n) :
    (Finset.univ.filter E).card = n ^ 4 - (n * n - n) * (n * n - n) := by
  have h : (Finset.univ.filter fun g => ¬ E g).card = (n * n - n) * (n * n - n) := by
    rw [← hn, ← Finset.card_univ, ← Finset.offDiag_card, ← Finset.card_product]
    refine (Finset.card_equiv (four _) fun y => ?_).symm
    simp only [Finset.mem_product, Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_filter, hE, not_or]
    exact Iff.rfl
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) E
  rw [h, Finset.card_univ, (@Fintype.card_congr _ _ f Pi.instFintype (Equiv.refl _)).trans Fintype.card_fun, hn, Fintype.card_fin] at this
  rw [← this, Nat.add_sub_cancel]
theorem wins_two : wins two = 511 / 65536 := by
  rw [two, wins_reader, card_two (f := _) (d := _) _ (fun g => ?_) (ZMod.card _)]
  · norm_num
  · by_cases e : g 0 = g 1 <;> simp [e]
/-- A chance above e shows that the rule fails at e. -/
theorem fails {A : Attacker Unit (Fin P ⊕ Fin P × Fin P) (Reply P M) Unit} (h : Premises A) {γ e : ℝ}
    (hγ : γ = 1 / (M + 1)) (he : e < wins A) : ¬ Collide.Resists Sum.isLeft (A.shadow ()) 1 2 γ e := fun r =>
  he.not_ge (r Unit (Fin P) (ZMod (M + 1)) (fun _ => ZMod (M + 1)) (.pure ()) (fun _ => unif (ZMod (M + 1)))
    (fun _ _ y => y) (fun _ => looks P M) (by subst hγ; exact h.1) fun _ => by
      convert h.2 using 1; funext x; cases x <;> rfl)
theorem witness : Witness := by
  refine ⟨caps .., premises .., wins_two, ?_, fails (A := two) (premises ..) (by norm_num) (by rw [wins_two]; norm_num), fun p hp => ?_⟩
  · rw [collisionBound, show (2 * 1 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
  · have := (Common.counted.2.1 _ _ _ Sum.isLeft p 0 1 2 (1 / 256) hp).2.2.2 (by norm_num)
    norm_num at this ⊢
    exact this
theorem wins_all : wins all = 1 := by
  rw [all, wins_reader, Finset.filter_true_of_mem fun g _ => ?_, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · norm_num
  · obtain ⟨a, b, hab, e⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by rw [ZMod.card, Fintype.card_fin]; norm_num)
    exact Classical.epsilon_spec (p := fun i : Fin (288 + 1) => let a := finProdFinEquiv.symm (i : Fin (17 * 17))
      a.1 ≠ a.2 ∧ g a.1 = g a.2) ⟨(finProdFinEquiv (a, b) : Fin (17 * 17)), by
        simp only [Equiv.symm_apply_apply]; exact ⟨hab, e⟩⟩
theorem control : Control := by
  have h : collisionBound 0 0 2 (1 / 16) = 1 / 2 := by rw [collisionBound]; norm_num
  exact ⟨caps .., premises .., wins_all, h, fails (A := all) (premises ..) (by norm_num) (by rw [wins_all, h]; norm_num)⟩
end Quantum.CollideWit
