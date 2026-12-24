import Quantum.Witness.Collide
import Common.OracleGames.Proof.ClosedChainTop
import Common.Prog
import Common.Oracle
/-! # Controls for the terms in layers: proofs -/
noncomputable section
namespace Quantum.CollideWit
open Classical Common Matrix Function

theorem card_not_injective {A Y : Type} [Fintype A] [Fintype Y] [f : Fintype (A → Y)] (E : (A → Y) → Prop) [d : DecidablePred E]
    (hE : ∀ g, E g ↔ ¬ Injective g) :
    ((Finset.univ.filter E).card : ℝ) = (Fintype.card Y : ℝ) ^ Fintype.card A - (Fintype.card Y).descFactorial (Fintype.card A) := by
  have h : (Finset.univ.filter fun g => ¬ E g).card = (Fintype.card Y).descFactorial (Fintype.card A) := by
    rw [← Fintype.card_embedding_eq, ← Fintype.card_subtype]
    exact Fintype.card_congr ((Equiv.subtypeEquivRight fun g => by rw [hE, not_not]).trans
      (Equiv.subtypeInjectiveEquivEmbedding A Y))
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) E
  rw [h, Finset.card_univ, (@Fintype.card_congr _ _ f Pi.instFintype (Equiv.refl _)).trans Fintype.card_fun] at this
  rw [eq_sub_iff_add_eq]
  exact_mod_cast this
theorem wins_wide : wins wide = 1 - (Nat.descFactorial 256 17 : ℝ) / 256 ^ 17 := by
  rw [wide, wins_reader, card_not_injective (f := _) (d := _) _ (fun g => ⟨fun h i => h.1 (i h.2), fun h => ?_⟩), ZMod.card,
    Fintype.card_fin]
  · rw [sub_div]; congr 1 <;> norm_num
  · obtain ⟨a, b, e, hab⟩ := Function.not_injective_iff.1 h
    exact Classical.epsilon_spec (p := fun i : Fin (288 + 1) => let a := finProdFinEquiv.symm (i : Fin (17 * 17))
      a.1 ≠ a.2 ∧ g a.1 = g a.2) ⟨(finProdFinEquiv (a, b) : Fin (17 * 17)), by
        simp only [Equiv.symm_apply_apply]; exact ⟨hab, e⟩⟩
theorem lt_wide : 19 / 64 < wins wide := by
  rw [wins_wide]; norm_num [Nat.descFactorial]
theorem needsRoot : NeedsRoot := by
  have h : collisionBound 17 0 2 (1 / 256) = 19 / 64 := by rw [collisionBound]; norm_num
  exact ⟨caps .., premises .., wins_wide, h, fails (A := wide) (premises ..) (by norm_num) (by rw [h]; exact lt_wide)⟩

/-- The game with no point in a part, where each value is its own head. -/
def pairs : HashChain.Game Unit (Fin 17) (ZMod 256) (ZMod 256) := ⟨.pure (), id, fun _ _ => none, fun _ _ => ∅, fun _ _ _ => False⟩
theorem pairs_ok : pairs.Ok ⟨1, 0, 0, 1 / 256, fun _ => 0⟩ := by
  refine ⟨fun t => ?_, fun _ _ => le_rfl, fun _ _ _ h => (nomatch h), fun _ _ _ h => h.elim, fun _ _ _ h => h.elim,
    fun _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ _ _ _ _ h => nomatch h⟩
  show (unif (ZMod 256)).toOuterMeasure {y | y = t} ≤ .ofReal (1 / 256)
  rw [Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity)]
  simp
theorem same_run {X Y : Type} (φ : Unit × Finset (X × Y) → Bool) (φ' : Unit × List ((_ : X) × Y) → Bool)
    (e : ∀ D l, (∀ x y, (x, y) ∈ D ↔ ⟨x, y⟩ ∈ l) → φ ((), D) = φ' ((), l)) (p : Prog (Probe X) (fun _ => Y) Unit)
    (D : Finset (X × Y)) (l : List ((_ : X) × Y)) (h : ∀ x y, (x, y) ∈ D ↔ ⟨x, y⟩ ∈ l) :
    ((p.serve HashChain.answer D).bind fun r => .ret (φ r)) =
      (p.serve (Collide.answer (Y := fun _ => Y)) l).bind fun r => .ret (φ' r) := by
  induction p generalizing D l with
  | ret a => exact congrArg Prog.ret (e D l h)
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b D l h)
  | ask c k ih =>
    rcases c with x | x
    · exact congrArg (Prog.ask x) (funext fun y => ih y D l h)
    · refine congrArg (Prog.ask x) (funext fun y => ih y (insert (x, y) D) (⟨x, y⟩ :: l) fun x' y' => ?_)
      rw [Finset.mem_insert, List.mem_cons, h, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq]
theorem link_eq (p : Prog (Probe (Fin 17)) (fun _ => ZMod 256) Unit) : HashChain.chance pairs (fun _ => p) =
    Collide.chance (Y := fun _ => ZMod 256) (.pure ()) (fun _ => unif (ZMod 256)) (fun (_ : Unit) _ y => y) fun _ => p := by
  unfold Collide.chance HashChain.chance
  refine congrArg (fun p => (lazy _ p _ true).toReal) (congrArg (Prog.draw _) (funext fun _ => ?_))
  simp only [bind, Prog.bind, pure]
  refine same_run _ _ (fun D l h => ?_) p ∅ [] (by simp)
  refine decide_eq_decide.2 ⟨fun w => ?_, fun ⟨a, ha, b, hb, e⟩ => ?_⟩
  · obtain ⟨a, ha, b, hb, e⟩ | ⟨_, _, _, w⟩ := w
    exacts [⟨⟨a.1, a.2⟩, (h _ _).1 ha, ⟨b.1, b.2⟩, (h _ _).1 hb, e⟩, w.elim]
  · exact .inl ⟨(a.1, a.2), (h _ _).2 ha, (b.1, b.2), (h _ _).2 hb, e⟩
theorem passes (a : Probe (Fin 17) → Bool) (ha : ∀ x, a (.ask x) = true) :
    Law.Pointwise Sum.isLeft (Sum.elim a fun _ => true) 1 (looks 17 255).answer := fun
  | .inl x, _, _ => ⟨.ask (.inl (.ask x)) .ret, ⟨ha x, one_pos, fun _ => trivial⟩, rfl⟩
  | .inr _, _, hx => nomatch hx
theorem closed_fails {A : Attacker Unit (Fin 17 ⊕ Fin 17 × Fin 17) (Reply 17 255) Unit} (h : Premises A) {e : ℝ}
    (he : e < wins A) : ¬ HashChain.Closed.Resists Sum.isLeft Sum.isLeft (A.shadow ()) 0 2 0 (1 / 256) 0 e := fun r =>
  he.not_ge ((link_eq _).symm.trans_le (r _ _ _ _ pairs (fun _ => looks 17 255) pairs_ok (fun _ _ _ => rfl) fun _ =>
    ⟨⟨passes _ fun _ => rfl, h.2.2⟩, ⟨passes _ fun _ => rfl, calls_none _⟩, fun _ _ h h' => absurd h h'⟩))
theorem meets {P M K m : ℕ} (slot : Fin K → Fin P) (pick : (Fin K → ZMod (M + 1)) → Fin (m + 1))
    (pair : Fin (m + 1) → Fin P × Fin P) :
    (reader slot pick pair).Meets (fun x => Sum.isLeft x && Sum.isLeft x) (Marked Sum.isLeft Sum.isLeft) K 1 0 :=
  ⟨mass_single (d := _) _, fun _ => ⟨fun _ => ⟨⟨1, rfl, one_pos, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩,
    (Finset.card_fin K).le, le_rfl, kraus (d := _) pick, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem needsLayer : NeedsLayer := by
  have h19 : (2 * √(19 / 256 : ℝ)) ^ 2 = 19 / 64 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc : closedChainBound 0 (1 / 256) 0 17 0 2 0 = 19 / 64 := by rw [← h19, closedChainBound]; norm_num
  have hl : chainBound ⟨1, 0, 0, 1 / 256, fun _ => 0⟩ 0 17 0 2 0 = 19 / 64 := by rw [← h19, chainBound]; norm_num
  have p : Premises wide := premises ..
  exact ⟨meets .., closed_fails p (hc.trans_lt lt_wide),
    fun r => closed_fails p (hl.trans_lt lt_wide) (HashChain.Closed.narrower _ _ _ _ _ _ _ _ _ _ _ _ r)⟩
end Quantum.CollideWit
