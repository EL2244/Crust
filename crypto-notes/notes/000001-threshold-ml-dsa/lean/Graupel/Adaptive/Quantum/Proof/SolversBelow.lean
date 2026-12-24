import Graupel.Adaptive.Quantum.Proof.CountAll
/-! # The weight of the calls of the layers below the ideal signer, and of the reduction to the hash -/
noncomputable section
namespace Graupel.Falls
open Classical Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (Pays byMark sided costs_map costs_of_calls costs_call costs_via costs_serve)
open Graupel.Proof.Sign (planted_counts marking_use weigh_plant weigh_marks weigh_reading use_calls)
open Graupel.Proof.Sign.Boxed (calls_read calls_written calls_fresh calls_forges)
namespace Signer
variable {Q Z γ : Type} {R : Q → Type} (C : Caps) (E : Engine) (rel : Bool)

/-- A string costs nothing. -/
theorem costs_round {w : Q → ℕ} {e : Last C R} {stage x s} {d g : ℕ} (h : Whole.Costs w (e.serve stage x s) g) :
    Whole.Costs w (e.serve stage x s) (Call.rate (Z := Z) (γ := γ) d 0 g (.round x)) := by
  rcases x with _ | _ | _
  · exact h
  · simp only [Last.serve]; split
    · split_ifs <;> trivial
    · trivial
  · exact h
theorem private_costs {V : Z → Type} {α : Type} {p : Prog (Q ⊕ Z) (Two R V) α} {n m : ℕ}
    (h : Law.Calls (Sum.elim (fun _ => false) fun _ => true) p n) (l : n ≤ m) : Whole.Costs (sided (fun _ => 0) 1) p m :=
  (costs_of_calls (d := 1) h (by rintro (_ | _) <;> rfl)).mono (by omega)
theorem real_calls {mark : Q → Bool} {up : (z : Inner) → Prog Q R z.Ans} (h : ∀ z, Law.Calls mark (up z) 1) (D stage x s) :
    Law.Calls mark ((real C E up D).serve stage x s) 133 :=
  calls_round (d := 1) (w := 5) (e := real C E up D) (fun _ _ _ => h _)
    (fun _ _ _ => calls_le (n := 5 * 1) (m := 0) (calls_each fun _ => h _) (fun _ => calls_sample _) le_rfl) stage x s
theorem profile_costs {I I' α α' Q' : Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool}
    (h : L.Profile o (fun _ => false) fun _ => 1) {x} (hx : o x) (s) : Whole.Costs (sided (fun _ => 0) 1) (L.host x s) 1 := by
  obtain ⟨f, e, w⟩ := h x s hx
  rw [e]; exact costs_map ((Whole.costs_weigh (d := 0) (g := 0) (w 0) le_rfl).weaken (by rintro (_ | _) <;> simp [sided]) le_rfl)
theorem pays_tabled (rows : Holder → Prog Q R (Rowed E)) : Pays (tabled C E rel rows) (fun _ => 0) 1 (Call.rate 1 0 133) 0 35 := by
  have b := planted_counts (R := R) C E (Sum.elim (fun _ => false) fun _ => true) 1 fun _ => le_rfl
  refine ⟨fun _ => private_costs (Sign.drawn fun _ => Sign.drawn fun k => calls_le (n := 0) (m := 0) (Lock.calls_none
    (r := fun x => call (R := Two R (Sign.Top.Ans E)) (Sum.inl x)) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (rows k)) (fun _ => trivial) le_rfl) le_rfl, fun x s => ?_,
    fun o s => private_costs ((b s.1).forges s.1.2.1.pk o _) le_rfl⟩
  rcases x with z | x | x | x
  · exact profile_costs (tabled_profile C E rel rows) rfl s
  · exact costs_map (costs_map (private_costs ((b s.1).serve s.1.2.1.pk (.more x) nofun s.2.1) (show 35 * 1 ≤ 133 by decide)))
  · exact costs_map (costs_map (private_costs ((b s.1).serve s.1.2.1.pk (.use (.moment x)) nofun s.2.1) (show 35 * 1 ≤ 133 by decide)))
  · refine costs_map (costs_map (costs_round C (private_costs (real_calls C E (fun _ => ?_) ..) le_rfl)))
    exact ⟨le_rfl, fun _ => trivial⟩
theorem pays_blocks : Pays (toBlocks C E rel) (fun _ => 0) 1 (Call.rate 1 0 133) 0 35 := by
  have old (y : Sign.Call Mid Batch) (hy : ¬ y.isOra) (s : State (Holder × GeneratorSeed) E.Block Marks) :=
    Law.calls_map.1 (Law.calls_iff.2 (Two.Sign.marking_step C E (R := fun _ : Unit => Streams × E.Block) (fun _ => call ())
      (Sum.elim (fun _ => false) fun _ => true) 1 0 35 (fun _ => le_rfl)
      (fun _ => Lock.calls_none (r := fun y => call (Sum.inl y)) (fun _ => calls_call _ le_rfl) _) y hy (s.1, s.2.1) (fun _ _ => True)
      ⟨le_rfl, fun _ _ _ _ _ => trivial⟩ fun _ _ => ⟨by omega, fun _ _ _ _ _ => trivial⟩))
  refine ⟨fun _ _ _ _ _ => trivial, fun x s => ?_, fun o s => private_costs ((marking_use C E (fun _ => call ()) _ 1 (fun _ => le_rfl)
    s.1).forges s.1.1.pk o _) le_rfl⟩
  rcases x with z | x | x | x
  · exact profile_costs (blocks_profile C E rel) rfl s
  · exact costs_map (costs_map (private_costs (old (.more x) nofun s) (show 35 ≤ 133 by decide)))
  · exact costs_map (costs_map (private_costs (old (.use (.moment x)) nofun s) (show 35 ≤ 133 by decide)))
  · refine costs_map (costs_map (costs_round C (private_costs (real_calls C E (fun _ => ?_) ..) le_rfl)))
    exact ⟨le_rfl, fun _ => trivial⟩
/-- Below toLock an oracle call weighs 1 and a message weighs 16. -/
theorem pays_lock : Pays (toLock C E rel) (byMark Centre.Call.isOracle 1 16) 1 (Call.rate 1 0 144) 0 6 := by
  have u (z) : Law.Calls (onBelow Centre.Call.isOracle) (below C E z) 1 := calls_one _
  have u' (z) : Law.Calls (!onBelow Centre.Call.isOracle ·) (below C E z) 0 := calls_call _ le_rfl
  have two {α : Type} {p : Prog _ (CentreReply C E) α} {a b n : ℕ} (h : Law.Calls (onBelow Centre.Call.isOracle) p a)
      (h' : Law.Calls (!onBelow Centre.Call.isOracle ·) p b) (l : a + 16 * b ≤ n) :
      Whole.Costs (sided (byMark Centre.Call.isOracle 1 16) 1) p n :=
    (costs_of_two (a := 1) (b := 16) h h').weaken (by rintro (x | ⟨⟨⟩⟩); exact le_rfl) (by omega)
  refine ⟨fun _ _ _ => trivial, fun x s => costs_map ?_, fun o s => two
    (calls_forges (d := 1) (c := picking C E s.1) (fun s y => calls_read s u y) ..)
    (calls_forges (d := 0) (c := picking C E s.1) (fun s y => calls_read s u' y) ..) le_rfl⟩
  rcases x with z | x | x | x <;> refine costs_map ?_
  · refine costs_map ?_
    rcases z with (y | _) | _
    exacts [two (calls_read _ u y) (calls_read _ u' y) le_rfl, two (u _) (u' _) le_rfl, two (u _) (u' _) le_rfl]
  · exact costs_map (two (calls_fresh ..) (calls_fresh ..) (Nat.zero_le _))
  · exact two (use_calls (c := picking C E s.1) (d := 1) (a := 1) (w := 3) (fun s y => calls_read s u y)
      (fun _ _ _ _ => trivial) (fun x mu b s => ⟨Nat.zero_le _, fun _ => calls_written s u _ x mu b _ _⟩) (fun _ _ => trivial)
      le_rfl _ (.moment x) _) (use_calls (c := picking C E s.1) (d := 0) (a := 1) (w := 1) (fun s y => calls_read s u' y)
      (fun _ _ _ _ => trivial) (fun x mu b s => ⟨le_rfl, fun _ => calls_written s u' _ x mu b _ _⟩) (fun _ _ => trivial)
      le_rfl _ (.moment x) _) (show 3 + 16 * 1 ≤ 144 by decide)
  · exact costs_round C (two (calls_round (d := 1) (w := 0) (e := requesting C E) (fun _ _ _ => u _)
      (fun _ _ _ => Law.calls_map.2 (calls_call _ le_rfl)) ..) (calls_round (d := 0) (w := 1) (e := requesting C E) (fun _ _ _ => u' _)
      (fun _ _ _ => Law.calls_map.2 (calls_call _ le_rfl)) ..) le_rfl)
theorem profile_core : (toCore C E).Profile Call.isOra Call.isOra (max · 1) := by
  rintro ((z | z) | _ | _ | _) s hx <;> try cases hx
  · exact ⟨call (Sum.inl (Call.ora z)), rfl, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨_, rfl, fun k => weigh_plant s (fun z => Wide.Steady.weigh_cell (le_max_right ..)) z⟩
theorem profile_inner : (toInner C).Profile Call.isOra Call.isOra (max · 1) := by
  rintro ((z | z) | _ | _ | _) s hx <;> try cases hx
  · exact ⟨call (Sum.inl (Call.ora z)), rfl, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨_, rfl, fun k => weigh_marks s (fun z => Wide.Steady.weigh_cell (le_max_right ..)) z⟩
theorem profile_lock : (toLock C E rel).Profile Call.isOra Centre.Call.isOracle id := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨Sign.reading (below C E) s.2.1.2 z, (Functor.map_map ..).trans (Functor.map_map ..),
    fun k => weigh_reading (up := below C E) s.2.1.2 (fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩) z⟩
theorem profile_late : (late C E).Profile Call.isOra Sign.Call.isOra id := by
  have one (z : Inner) (k) : Weigh Sign.Call.isOra k (call (Sum.inl (.ora z)) : Prog _ (Two Sign.InReply Nothing) _) (id k) :=
    ⟨rfl, le_rfl, fun _ => trivial⟩
  rintro (((y | ⟨τ, j, sd⟩) | z) | _ | _ | _) s hx <;> try cases hx
  · exact ⟨_, rfl, one _⟩
  · simp only [late]
    split
    · split
      exacts [⟨.ret _, rfl, fun _ => trivial⟩, ⟨_, rfl, one _⟩]
    · exact ⟨_, rfl, one _⟩
  · exact ⟨_, rfl, one _⟩
theorem profile_forger : (toForger rel).Profile Sign.Call.isOra (fun _ => true) (max · 1) := by
  cases rel
  exacts [Solver.shaped_profile forger_shaped, Solver.shaped_profile (LastMessage.forger_shaped caps engine)]
theorem funded_forger {e : ℕ} (l : e ≤ 1) : ∃ Inv, Funded (toForger rel) (byMark Sign.Call.isOra 1 34)
    (sided (byMark (fun _ => true) 1 0) e) Inv (fun _ => 0) 34 34 := by
  have more {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o c Inv} (h : L.Steps o c Inv 18) :
      L.Steps o c Inv 34 :=
    ⟨fun i => spends_fewer (fun _ => id) (h.first i) (by omega), fun x s hx v => spends_fewer (fun _ => id) (h.host x s hx v) (by omega),
      fun a s v => Law.calls_mono (h.last a s v) (by omega)⟩
  cases rel
  exacts [⟨_, funded_steps (profile_forger false) le_rfl l (more forger_shaped.2)⟩,
    ⟨_, funded_steps (profile_forger true) le_rfl l (LastMessage.forger_shaped caps engine).2⟩]
theorem profile_centre (S : Lock.Setting) (m : Fin 5) : (Centre.reduction S m).Profile Centre.Call.isOracle (fun _ => false) fun _ => 1 :=
  fun x s hx => ⟨_, (centre_cost.1 S m).1.host s x hx, fun k => (centre_cost.1 S m).1.weigh _ x k hx⟩
theorem funded_centre (m : Fin 5) : ∃ Inv, Funded (Centre.reduction (Sign.setup C E) m) (byMark Centre.Call.isOracle 1 16)
    (sided (byMark (fun _ => false) 1 0) 1) Inv (fun _ => 0) 16 16 :=
  ⟨_, funded_steps (profile_centre _ m) le_rfl le_rfl ((centre_cost.1 _ m).2.1 16 (Two.Sign.profiles C E).2.2.2.2.2.1.2.2)⟩
end Signer

/-! ## The reduction to the hash -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
theorem profile_toCollision : (toCollision F T N).Profile Move.isOracle (fun _ => false) fun _ => 1 := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr z), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem pays_toCollision : Pays (toCollision F T N) (fun _ => 0) 1 (fun _ => 2 ^ 14) 3 0 := by
  have low {α : Type} {p : Prog Query Query.Ans α} {n : ℕ} (h : Whole.Costs (fun _ => 1) p n) :
      Whole.Costs (sided (fun _ : Empty => 0) 1) (lower p) n := costs_via (fun z => costs_call (Sum.inr z) le_rfl) h
  refine ⟨fun _ => costs_map (low (costs_map (costs_via (w := fun _ => 1) (fun z => costs_call _ le_rfl)
    (costs_of_calls (c := fun _ => true) (d := 1) (n := 3) (fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩) fun _ => le_rfl)))), fun x ⟨g, l⟩ => low ?_, fun _ _ => trivial⟩
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact costs_map ⟨by norm_num, fun _ => trivial⟩
  · refine Whole.costs_ite (fun _ => costs_map (Whole.costs_elim trivial fun y => costs_map (costs_serve (w := callRate 1 1) ?_
      ((rated_step' ..).mono (by norm_num)) _))) trivial
    rintro (z | x | ⟨j, x⟩) u
    exacts [costs_map (costs_call _ le_rfl), trivial, costs_map (costs_call _ le_rfl)]
  · refine costs_map ?_
    simp only [Model.answer]
    split_ifs <;> trivial
  · exact x.elim
end Graupel.Falls
