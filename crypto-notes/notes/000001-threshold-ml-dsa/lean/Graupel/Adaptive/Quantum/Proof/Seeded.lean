import Graupel.Adaptive.Quantum.Proof.Solvers
import Graupel.Adaptive.Quantum.Statement.Seeded
import Graupel.Adaptive.Quantum.Witness.Claims
/-! # A dealer on seeds under adaptive corruption: quantum programs for the reductions -/
noncomputable section
namespace Graupel.Adaptive.Steady
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.KeySeed Graupel.Proof
open Common (Layer Sends)
open Graupel.Proof.Solver (oracles)
open Graupel.Solver (Counted)
namespace Seeds
variable {I Q α β γ I' Q' α' Z Z₀ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type}

/-- A countable type has a law that gives each value a chance. -/
theorem full (β : Type) [Countable β] [Nonempty β] : ∃ μ : PMF β, ∀ b, b ∈ μ.support := by
  obtain ⟨f, onto⟩ := exists_surjective_nat β
  have sum : ∑' n : ℕ, (2⁻¹ : ENNReal) ^ n = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  refine ⟨(PMF.normalize (fun n : ℕ => (2⁻¹ : ENNReal) ^ n) (by rw [sum]; simp) (by rw [sum]; simp)).map f, fun b => ?_⟩
  obtain ⟨n, rfl⟩ := onto b
  exact (PMF.mem_support_map_iff ..).2 ⟨n, (PMF.mem_support_normalize_iff ..).2 (by simp), rfl⟩
theorem full_expand (z : Expand) : ∃ μ : PMF z.Ans, ∀ b, b ∈ μ.support := by cases z <;> exact full _
/-- The program with each call of the two oracles answered by any value. -/
def opened (p : Prog (Q ⊕ Expand) (Two R Expand.Ans) α) : Prog Q R α :=
  p.via fun | .inl x => call x | .inr z => sample (full_expand z).choose
theorem calls_opened {c : Q → Bool} {p : Prog (Q ⊕ Expand) (Two R Expand.Ans) α} {n} (h : Law.Calls (Sum.elim c fun _ => false) p n) :
    Law.Calls c (opened p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    rcases x with x | z
    exacts [⟨h.1, fun r => ih r (h.2 r)⟩, fun r _ => ih r (h.2 r)]
theorem spends_map {c : Q → Bool} {p : Prog Q R α} {f : α → β} {n} {B : β → ℕ → Prop} (h : Law.Spends c p n fun a m => B (f a) m) :
    Law.Spends c (f <$> p) n B := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_mono {c : Q → Bool} {p : Prog Q R α} {n} {A B : α → ℕ → Prop} (h : Law.Spends c p n A) (u : ∀ a m, A a m → B a m) :
    Law.Spends c p n B := by
  induction p generalizing n with
  | ret a => exact u _ _ h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_right {o : Q → Bool} {p : Prog (Q ⊕ Z) (Two R V) α} {n A} (h : Law.Spends (oracles o) p n A) :
    Law.Spends (oracles o) (right (V₀ := V₀) p) n A := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_right {o : Q → Bool} {p : Prog (Q ⊕ Z) (Two R V) α} {n} (h : Law.Calls (oracles o) p n) :
    Law.Calls (oracles o) (right (V₀ := V₀) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool} {A : Searcher R I α} {k n : ℕ}
/-- Below the layer that keeps the two oracles, a layer makes the own calls that it makes for the opened program. -/
theorem own_opened (h : L.Own o (oracles o') (fun i => opened (A i)) n) :
    ((privately I α R).comp L).Own (Sum.elim o fun _ => true) (oracles o') A n := by
  have mine (p : Prog (Q ⊕ Expand) (Two R Expand.Ans) α) : ∀ s n, L.Mine o (oracles o') (opened p) s n →
      ((privately I α R).comp L).Mine (Sum.elim o fun _ => true) (oracles o') p ((), s) n := by
    induction p with
    | ret a => exact fun s n u => calls_right u
    | draw q f ih => exact fun s n u b m => ih b s n (u b m)
    | ask x f ih =>
      intro s n u
      rcases x with x | z
      · by_cases hx : o x
        · exact (if_pos hx).mpr fun r => ih r s n ((if_pos hx).mp u r)
        · exact (if_neg hx).mpr (spends_map (spends_map (f := fun r : R x × L.σ => ((r.1, ()), r.2))
            (spends_right (spends_mono ((if_neg hx).mp u) fun r m e => ih r.1 r.2 m e))))
      · exact (if_pos rfl).mpr fun r => ih r s n (u r ((full_expand z).choose_spec r))
  exact fun i => spends_map (f := fun y : I × L.σ => (y.1, (), y.2)) (spends_right (spends_mono (h i) fun y m e => mine _ _ m e))
theorem counted (one : 1 ≤ k) (h : Counted L o o' (fun i => opened (A i)) k n) :
    Counted ((privately I α R).comp L) (Sum.elim o fun _ => true) o' A k n :=
  let ⟨⟨c, p, e⟩, mine⟩ := h
  ⟨⟨_, Pass.profile_comp (KeySeed.profile o) p, by show max (c 1) 1 = k; omega⟩, own_opened mine⟩
theorem chance_alike (Γ : Common.Game Unit R Bool) {D D' : Prog Q R Bool} (h : Alike D D') :
    Γ.chance (fun _ => D) = Γ.chance fun _ => D' :=
  congrArg (fun p : PMF Bool => (p true).toReal) ((run_alike Γ (fun _ => h) ()).fixed_eq _)
theorem advantage_alike (Γ : Bool → Common.Game Unit R Bool) {D D' : Prog Q R Bool} (h : Alike D D') : advantage Γ D = advantage Γ D' := by
  unfold advantage; rw [chance_alike _ h, chance_alike _ h]
theorem forgery_alike {B B' : Ladder.KeyOnly .rom} (h : ∀ k, Alike (B k) (B' k)) : World.rom.nma65 true B = World.rom.nma65 true B' :=
  pr_alike _ (Alike.bind_right _ fun _ => Alike.bind_left (h _) _)
end Seeds
open Seeds
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls in
theorem seededLifted : SeededLifted := fun E F T N rel B q d h M _ _ _ caps' sends => by
  intro P A Row
  have run {I Q β : Type} {R : Q → Type} (L : Layer (Falls.Given E) (Falls.Moves F T N) (Forgery types) I R β) (i) :
      Alike ((P.comp L).run B.shadow i) (L.run A i) := KeySeed.below (privately_run B.shadow) L i
  have s : Sends Move.isOracle (fun i => opened (B.shadow i)) M := fun i => calls_opened (sends i)
  have room : 2 ^ 35 * (M + 1) ≤ Solver.own M := by unfold Solver.own; omega
  obtain ⟨m, k⟩ := Solver.named E F T N rel A
  have central : KeySeed.Small (Solver.central F T N).V := (small_nothing.comp ((KeySeed.Small.const Key).two small_cell)).comp small_place
  have tableless : KeySeed.Small (Solver.tableless F T N).V := central.comp small_fixed
  have fresh : KeySeed.Small (Solver.freshBlocks F T N).V := tableless.comp small_label
  have top := (small_inner.two small_label).two small_fixed
  have last : KeySeed.Small (Signer.toForger rel).V := by cases rel <;> exact small_inner
  refine ⟨⟨?_, ?_, k.trans (forgery_alike (run _)).symm⟩,
    ⟨Coded.none.two (small_box.two small_query), (counted le_rfl (Solver.counted_collision F T N s)).row caps' (by omega)
      fun _ => Graupel.Solver.calls_closed _⟩,
    ⟨Coded.none.two (small_box.two (central.comp top)), (counted one_le_two (Solver.counted_tabled F T N rel s _)).row caps' room
      fun i => ((run (Solver.opening F T N rel) i).calls_iff _).2 ?_⟩,
    ⟨Coded.none.two (small_box.two (central.comp top)), (counted one_le_two (Solver.counted_tabled F T N rel s _)).row caps' room
      fun i => ((run (Solver.circular F T N rel) i).calls_iff _).2 ?_⟩,
    ⟨Coded.none.two (small_box.two (tableless.comp (small_inner.two small_label))),
      (counted one_le_two (Solver.counted_generator F T N rel s)).row caps' room fun i => ((run _ i).calls_iff _).2 ?_⟩,
    fun j => ⟨Coded.none.two (small_box.two ((fresh.comp small_nothing).comp small_inner)),
      (counted one_le_two (Solver.counted_lock F T N rel s j)).row caps' room fun i => ((run _ i).calls_iff _).2 ?_⟩,
    ⟨Coded.two (KeySeed.Small.const Out) (small_box.two ((fresh.comp small_nothing).comp last)),
      (counted one_le_two (Solver.counted_forger F T N rel s)).row caps' room fun _ => calls_none _⟩⟩
  · exact congrArg (fun p : PMF Bool => (p true).toReal) (((run (Falls.toCollision F T N) ()).fmap _).fixed_eq _).symm
  · exact m.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (advantage_alike _ (run (Solver.opening F T N rel) ()))
      (advantage_alike _ (run (Solver.circular F T N rel) ()))) (advantage_alike _ (run (Solver.generator F T N rel) ())))
      (sum_congr rfl fun j _ => advantage_alike _ (run (Solver.lock F T N rel j) ()))).symm
  · exact (congrFun (Solver.run_opening F T N rel A) i).symm ▸ Signer.opening_asks rel _
  · exact (congrFun (Solver.run_circular F T N rel A) i).symm ▸ Signer.circular_asks rel _
  · exact (congrFun (Solver.run_generator F T N rel A) i).symm ▸ Signer.asks_blocks rel _
  · exact (congrFun (Solver.run_lock F T N rel A j) i).symm ▸ Signer.asks_lock rel _ j
end Graupel.Adaptive.Steady
