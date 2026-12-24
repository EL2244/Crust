import Aggregate.Main
import Aggregate.Witness.Quantum
import Quantum.Witness.GroverTop
/-! Controls for readers: the premises can be met, and a read in superposition tells more than a classical read. -/
noncomputable section
namespace Aggregate.Quantum.Tables.Witness
open Classical Common _root_.Quantum Form Lazy.Proof Quantum.Witness
open scoped ENNReal

/-- Deutsch's algorithm, which says whether two entries are equal. -/
def equal : Test (Fin 2) (ZMod 2) := ⟨Wit.one 2, Wit.first 2, fun _ =>
  .layer {0} (fun x => .ask x .ret) (.act 1 Wit.signs fun i => .ret (i = 0))⟩
/-- Against tables that hold one secret bit at both places, one slot has the advantage 1/2, and one classical read none. -/
def OneSlot : Prop := let make (k : ZMod 2) (_ : Unit) := k
  equal.Caps (fun _ => true) 1 1 1 0 ∧ Lazy.gap make (equal.shadow ()) = 1 / 2 ∧
    ∀ (A : Test (Fin 2) (ZMod 2)) j, A.Caps (fun _ => true) j 0 0 1 → Lazy.gap make (A.shadow ()) = 0

theorem equal_on (T : Fin 2 → ZMod 2) : wp (onTable (equal.shadow ()) T) ind = if T 0 = T 1 then 1 else 0 := by
  have e : (every (S := Wit.one 2) fun x => (.ask x .ret : Prog (Fin 2) (fun _ => ZMod 2) (ZMod 2))).via
      (fun i => (.ret (T i) : Closed _)) = .ret T := by
    simp only [every, map_eq, via_bind]
    rw [via_each _ _ (fun n => T ((Fintype.equivFin (Fin 2)).symm n)) fun _ => rfl]
    simp [via_ret]
  simp only [onTable, equal, Attacker.shadow, Tree.shadow, bind_eq, via_bind, e, ret_bind, via_draw, via_ret, wp_draw,
    wp_ret]
  refine (tsum_congr fun i => congrArg (fun μ : PMF (Fin 2) => μ i * ind (i = 0)) (Wit.born_signs T)).trans ?_
  simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq, ind]
  generalize T 0 = a; generalize T 1 = c
  have : ∀ a c : ZMod 2, ((if a + c = 1 then 1 else 0 : Fin 2) = 0) ↔ a = c := by decide
  simp only [this]
theorem unif_inst {α : Type} {i j : Fintype α} {n m : Nonempty α} : @unif α i n = @unif α j m := by
  rw [Subsingleton.elim i j]
theorem oneSlot : OneSlot := by
  refine ⟨⟨Wit.deutsch_holds.1.1, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl,
    (Wit.deutsch_holds.1.2 ()).2.2.2.1, fun _ => trivial⟩⟩, ?_, fun A j hA => ?_⟩
  · simp only [Lazy.gap, onDemand_unif, onDemand_eq (S := ZMod 2), equal_on, if_true, ENNReal.tsum_mul_right,
      PMF.tsum_coe, one_mul]
    rw [unif_inst (m := inferInstance), ← unif_equiv (finTwoArrowEquiv (ZMod 2)).symm, Lazy.Proof.unif_prod]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite, mul_one, mul_zero,
      tsum_ite_eq', PMF.uniformOfFintype_apply, ZMod.card, Matrix.cons_val_fin_one]
    simp [tsum_fintype]
    norm_num
  · obtain ⟨b, hb, hc⟩ := pruned (calls_shadow (hA.2 ()) A.start)
    refine (gap_congr _ fun T => Same.wp' (Same.via' (same_of_alike hb) _) _).trans ?_
    have one {C : Type} [Fintype C] [Nonempty C] (φ : C → ZMod 2) := in_order (m := 1) φ ind b (fun _ => none) 0 1 hc le_rfl
    simp only [Option.getD_none] at one
    simp only [Lazy.gap, onDemand_unif, onDemand_eq (S := ZMod 2), fun k : ZMod 2 => one fun _ : Unit => k, one fun x => x,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [← unif_equiv (Equiv.funUnique (Fin 1) (ZMod 2)).symm]
    exact abs_eq_zero.2 (sub_self _)
/-- The same program, on a function of its own. -/
def own : Attacker Unit (Empty ⊕ Fin 2) (Two (fun _ => Unit) fun _ => ZMod 2) Prop :=
  equal.inside (relaying (.pure ()) fun _ i => call (Sum.inr i))
/-- It tells the family of constant functions from random functions, and the whole table as a key has the term 0. -/
def Tells : Prop := told ⟨_, unif (ZMod 2), fun k _ => k⟩ (.pure (·.elim)) own = -1 / 2 ∧
  told ⟨_, unif (Fin 2 → ZMod 2), id⟩ (.pure (·.elim)) own = 0
theorem tells : Tells := by
  have caps : own.Caps (fun _ => true) 1 1 1 (1 * 0) := relay_open oneSlot.1 fun _ _ => ⟨rfl, one_pos, fun _ => trivial⟩
  have run (k : Keyed fun _ : Fin 2 => ZMod 2) : (drawn (.pure (·.elim))).Pr ((k.serves own).shadow ()) =
      (∑' κ, k.ω κ * if k.tab κ 0 = k.tab κ 1 then 1 else 0).toReal := by
    rw [pr_closed, chance_eq, shadow_serves, wp_draw]
    refine congrArg _ (tsum_congr fun κ => congrArg _ ?_)
    rw [own, Same.wp' (Same.via' (inside_same equal _ (a := fun _ => true) oneSlot.1
      (fun i x _ => ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩) ()) _), code_run, via_draw, wp_draw,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Lazy.Proof.via_via]
    exact equal_on _
  have w : Wise (V := fun _ : Fin 2 => ZMod 2) (unif (Fin 2 → ZMod 2)) id (2 * 1 * 1 + 1 * 0) := by
    rw [unif_inst]; exact wise_whole _
  have swap (k) := swap_key caps (k₀ := ⟨_, unif (Fin 2 → ZMod 2), id⟩) w k (.pure (·.elim))
  refine ⟨?_, by have := swap ⟨_, unif (Fin 2 → ZMod 2), id⟩; linarith⟩
  have := swap ⟨_, unif (ZMod 2), fun k _ => k⟩
  rw [run, run, ← unif_equiv (finTwoArrowEquiv (ZMod 2)).symm, Lazy.Proof.unif_prod] at this
  simp [tsum_fintype] at this
  linarith

variable (X : Fips204.Xof) (b : Fips204.Bound) (addr : Bytes → Bool) (rel : Aggregate.Shown → Unit → Prop)
/-- The form with the module digest, on a proof that carries its witness. -/
abbrev form := shownForm X b addr
  { In := Bool, Out := ZMod 2, Wit := Unit, Pf := Unit, rel := rel, verify := fun x π => .ret (rel x π), extract := fun _ _ π => π }
@[inherit_doc form] abbrev layout := Layout.short (form X b addr rel) fun o => o.1.map fun e => addr e.1
instance : Fintype (form X b addr rel).proof.In := inferInstanceAs (Fintype Bool)
instance : LinearOrder (form X b addr rel).proof.In := inferInstanceAs (LinearOrder Bool)
instance : Inhabited (form X b addr rel).proof.Out := inferInstanceAs (Inhabited (ZMod 2))
instance : AddCommGroup (form X b addr rel).proof.Out := inferInstanceAs (AddCommGroup (ZMod 2))
/-- One layer reads the entry at the place that its slot names, one queries the hash, and the reader submits one pair. -/
def reader : Reader 1 (layout X b addr rel) Unit 1 := ⟨Pi.single ((fun _ => true), (fun _ => 0), ()) 1, fun _ =>
  .layer Finset.univ (fun c : Bool => .ask (.inl (.inr (.inl c))) fun x =>
    .ret (if Digest.matrixOf x = none then 0 else 1 : ZMod 2))
    (.layer Finset.univ query (.ret (([([], [])], 0), ())))⟩
/-- The premises of the bounds hold together, for the module digest on streams. -/
def Met : Prop := ∃ ks kc, Ready (Lazy.streams Bool) (reader X b addr rel) ⟨1, 1, 0, 1, 1, 0, 2, 0⟩ (fun _ _ _ π => π)
  (fun _ _ _ => 0) ks kc

theorem met : Met X b addr rel := by
  refine ⟨⟨_, _, id⟩, ⟨_, _, id⟩, streams_lawful Digest.Main.moduleAgrees, short _ _ (shown_local X b addr _),
    ⟨?_, fun _ _ => trivial, fun _ => ⟨?_, trivial, le_rfl⟩⟩, fun T s W _ K P ψ q d n _ _ => ?_, wise_whole _, wise_whole _⟩
  · have one {S : Regs} {i : DecidableEq S.Basis} (z : S.Basis) : mass (@Pi.single _ (fun _ => ℂ) _ i z 1) = 1 := by
      rw [mass, Finset.sum_eq_single z (fun y _ hy => by simp [hy]) (by simp)]
      simp
    exact one _
  · refine (if_neg fun h => ?_).mpr ⟨fun _ => ⟨⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, le_rfl, le_rfl,
      (if_pos rfl).mpr ⟨le_rfl, le_rfl, trivial⟩⟩
    have := congrFun h true
    cases this
  · rw [chance_eq]
    refine ENNReal.toReal_le_of_le_ofReal le_rfl ?_
    simp only [bind_eq, wp_bind, pure_eq, wp_ret, ENNReal.ofReal_zero]
    exact (wp_leaves (leaves_ret (fun y : Aggregate.Shown × Unit => rel y.1 y.2) P _ _) fun x hx =>
      (ind_false fun h => h.2 fun _ => cast hx h.1).le).trans (wp_const _ 0).le
end Aggregate.Quantum.Tables.Witness
