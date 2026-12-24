import Glaze.Game.Quantum.Proof.Argument.Answers
import Glaze.Game.Proof.Argument.Argues.Counts
/-! # The calls of the simulator, of the reduction and of the environment -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Reduce
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Game.Argument.Host Hybrid Hybrid.Count
open _root_.Quantum.Extract (Call lift Slot)
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {a b : ℕ}
attribute [local irreducible] each

/-! ## The oracles of the argument -/
section Trees
variable {Q δ : Type} {R : Q → Type} {c : Q → ℕ} {node : δ → δ → Prog Q R δ} (hn : ∀ l r, Paid c (node l r) 0)
include hn
theorem grow_free (d x) : Paid c (HashTree.grow node d x) 0 := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih => exact Count.free (ih _) fun _ => Count.free (ih _) fun _ => Count.free (hn _ _) fun _ => trivial
theorem climb_free (d p x s) : Paid c (HashTree.climb node d p x s) 0 := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    obtain _ | ⟨y, s⟩ := s
    · trivial
    · exact Count.free (ih _ _) fun _ => elim trivial fun _ => map (by split <;> exact hn _ _)
end Trees
attribute [local irreducible] HashTree.grow
/-- Nodes are read from cells or lists alone. -/
def readCost (a : ℕ) : Ora₃ Γ → ℕ | .node .. | .tree .. => 0 | _ => a
theorem node_free (l r) : Paid (readCost a) (ora₃ (Γ := Γ) (.node l r)) 0 := one _ le_rfl
theorem tree_free (l r) : Paid (readCost a) (ora₃ (Γ := Γ) (.tree l r)) 0 := one _ le_rfl
theorem proof_cost (π : Proof) (n : Name Γ) (s d x) : Paid (readCost a) (π.check n s d x) (8197 * a) :=
  seq a (8196 * a) (by omega) (one _ le_rfl) fun _ => seq a (8195 * a) (by omega) (one _ le_rfl) fun _ =>
  seq a (8194 * a) (by omega) (one _ le_rfl) fun _ => seq a (8193 * a) (by omega) (one _ le_rfl) fun _ =>
  seq a (8192 * a) (by omega) (one _ le_rfl) fun _ =>
    Count.rest (loop fun _ => elim trivial fun _ => Count.rest (one _ le_rfl) fun _ => climb_free node_free ..) fun _ => trivial
theorem check_cost (o : Opening) (r : Root Γ) (B s) : Paid (readCost a) (o.check r B s) (8198 * a) :=
  seq a (8197 * a) (by omega) (one _ le_rfl) fun _ => Count.free (climb_free tree_free ..) fun _ =>
    Count.free (climb_free tree_free ..) fun _ => Count.rest (proof_cost ..) fun _ => trivial
theorem front_cost (n : Name Γ) (x t) : Paid (readCost a) (front n x t) (2 * a) := by
  unfold front
  exact Count.free (grow_free node_free ..) fun _ => seq a a (by omega) (one _ le_rfl) fun _ => Count.rest (one _ le_rfl) fun _ => trivial
theorem plant_free (d x p top) : Paid (readCost a) (plant (Γ := Γ) d x p top) 0 := by
  induction d generalizing x p top with
  | zero => trivial
  | succ d ih =>
    refine Count.free (draw _) fun _ => ?_
    dsimp only
    split <;> exact Count.free (ih ..) fun _ => Count.free (grow_free tree_free ..) fun _ => trivial
theorem work_cost (t : Start Γ) (q v n s) : Paid (readCost a) (work t q v n s) (n * a) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih => exact seq a (n * a) (by ring_nf; rfl) (one _ le_rfl) fun _ => by split; exacts [trivial, ih _]
attribute [local irreducible] work
def penCost (a : ℕ) : Ora₃ Γ ⊕ (Σ z : Ora₃ Γ, z.Ans) → ℕ | .inl z => readCost a z | .inr _ => 0
theorem reading_cost {p : Code₃ Γ α} {n} (h : Paid (readCost a) p n) : Paid (penCost a) (reading p) n := via (fun _ => one _ le_rfl) h
theorem prove_cost (m : Faked) (id) (i : Party Γ.ρ) (s) : Paid (penCost a) (m.prove id i s) ((2 ^ 20 + 3) * a) :=
  elim trivial fun _ => Count.free (draw _) fun _ => Count.free (one _ le_rfl) fun _ => Count.free (draw _) fun _ =>
    seq a ((2 ^ 20 + 2) * a) (by omega) (reading_cost (one _ le_rfl)) fun _ => Count.free (draw _) fun _ =>
    seq a ((2 ^ 20 + 1) * a) (by omega) (reading_cost (one _ le_rfl)) fun _ => Count.free (draw _) fun _ => Count.free (draw _) fun _ =>
    Count.free (draw _) fun _ => seq (2 ^ 20 * a) a (by omega) (reading_cost (work_cost ..)) fun _ =>
    Count.rest (reading_cost (one _ le_rfl)) fun _ => Count.free (loop_free fun _ => by
      split; exacts [Count.free (draw _) fun _ => Count.free (one _ le_rfl) fun _ => trivial, trivial]) fun _ => trivial

/-! ## The simulator -/
def deepCost (a : ℕ) : Call (Cell Γ) (Tag Γ) (Apart Γ) → ℕ | .other _ => a | _ => 0
variable (g : Bench Γ) (C : Finset (Party Γ.ρ))
theorem slot_salted {X : Type} (o : Option (B24 × X × Seed)) (x salt) (cell : Option B24 → Cell Γ) :
    (∃ c, salted o x salt cell = narrow <$> stored c) ∨ ∃ v, salted o x salt cell = pure v := by
  unfold salted; cases o.filter _
  · exact .inl ⟨_, rfl⟩
  · rw [Option.elim_some]; split; exacts [.inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩]
/-- A read is one query, a listed value, or one private call, and the last is no read of a node. -/
theorem read_form (z : Ora₃ Γ) : (∃ c, ∃ e : Dig → z.Ans, g.read z = e <$> stored c) ∨ (∃ v, g.read z = pure v) ∨
    readCost 1 z = 1 ∧ ∃ y, ∃ e : Apart.Ans y → z.Ans, g.read z = e <$> apart y := by
  have salt {X : Type} (o : Option (B24 × X × Seed)) (x salt) (cell : Option B24 → Cell Γ) {P : Prop} :
      (∃ c, ∃ e : Dig → Seed, salted o x salt cell = e <$> stored c) ∨ (∃ v, salted o x salt cell = pure v) ∨ P :=
    (slot_salted o x salt cell).imp (fun ⟨c, e⟩ => ⟨c, _, e⟩) .inl
  have own (z : Ora₃ Γ) {P P' : Prop} (m : readCost 1 z = 1) : P ∨ P' ∨ readCost 1 z = 1 ∧ ∃ y, ∃ e : Apart.Ans y → z.Ans,
      (apart (.inl z) : Deep Γ z.Ans) = e <$> apart y := .inr (.inr ⟨m, .inl z, id, rfl⟩)
  cases z with
  | leaf n p x s => rw [Bench.read]; cases short n; exacts [own _ rfl, by rw [Option.elim_some]; exact salt ..]
  | entries n k x s =>
    rw [Bench.read]; split
    · cases short n; exacts [own _ rfl, by rw [Option.elim_some]; exact salt ..]
    · exact own _ rfl
  | node l r => exact .inl ⟨_, _, rfl⟩
  | block n root t => rw [Bench.read]; cases short n; exacts [own _ rfl, .inl ⟨_, _, rfl⟩]
  | tree l r => rw [Bench.read]; cases List.findSome? ..; exacts [.inl ⟨_, id, rfl⟩, .inr (.inl ⟨_, rfl⟩)]
  | finish t q v n => rw [Bench.read]; cases Option.filter ..; exacts [own _ rfl, .inr (.inr ⟨rfl, .inr _, id, rfl⟩)]
  | degree | mix | points => exact own _ rfl
theorem read_cost (z : Ora₃ Γ) : Paid (deepCost a) (g.read z) (readCost a z) := by
  obtain ⟨c, e, h⟩ | ⟨v, h⟩ | ⟨m, y, e, h⟩ := read_form g z <;> rw [h]
  · exact map (one _ (Nat.zero_le _))
  · trivial
  · exact map (one _ (by cases z <;> first | exact le_rfl | cases m))
theorem reads_cost {p : Code₃ Γ α} {n} (h : Paid (readCost a) p n) : Paid (deepCost a) (g.reads p) n := via (read_cost g) h
theorem pen_cost {p : Pen Γ α} {n} (h : Paid (penCost a) p n) (toils) : Paid (deepCost a) (g.pen toils p) n := by
  refine serve (fun x s => ?_) h _
  rcases x with z | ⟨z, v⟩ <;> cases z <;> first | trivial | exact map (read_cost ..)
theorem made_cost (r B) : Paid (deepCost a) (g.made r B) (B * (2 * a)) :=
  Count.rest (loop fun _ => Count.free (draw _) fun _ => Count.free (draw _) fun _ => map (reads_cost g (front_cost ..))) fun _ =>
    Count.free (draw _) fun _ => Count.free (reads_cost g (plant_free ..)) fun _ => trivial
theorem look_cost (r B) : Paid (deepCost a) (g.look C r B) (B * a) := by
  have plan {β : Type} (p : _root_.Quantum.Extract.Plan (Cell Γ) (Tag Γ) β) : Paid (deepCost a) (p.code : Deep Γ β) 0 :=
    via (c := fun _ => 0) (fun x => one (c := deepCost a) (.extract x) le_rfl) (paid_zero p)
  refine elim (map ?_) fun _ => trivial
  split
  · exact Count.rest (loop fun _ => Count.free (plan _) fun _ =>
      map (elim trivial fun _ => map (one _ le_rfl))) fun _ => trivial
  · trivial
theorem opening_cost (id i s) : Paid (deepCost a) (g.opening id i s) ((2 ^ 20 + 3) * a) :=
  elim trivial fun _ => pen_cost g (prove_cost ..) _

/-! ## The reduction -/
def benchCost (a b : ℕ) : Call (Cell Γ) (Tag Γ) (Move (scheme₂ Γ) ⊕ Z ⊕ Apart Γ) → ℕ
  | .other (.inl x) => moveCost a b x | .other (.inr _) => a | _ => 0
theorem bench_cost {p : Deep Γ α} {n} (h : Paid (deepCost a) p n) : Paid (benchCost a b) (bench (V := V) p) n :=
  via (fun x => by cases x <;> exact one _ le_rfl) h
theorem boarded_cost {p : OnBoard Γ α} {n} (h : Paid (moveCost a b) p n) : Paid (benchCost a b) (boarded (V := V) p) n :=
  via (fun _ => one _ le_rfl) h
theorem behind_cost (hK : 8 ≤ Γ.ρ.K) (i s x y) : Paid (benchCost a b) (behind (V := V) i s g x y) ((2 ^ 20 + 4) * a) := by
  cases x <;> cases y <;> first | trivial | skip
  · rename_i B _
    refine map ?_
    split
    · have := Nat.mul_le_mul_left B hK
      exact (bench_cost (made_cost ..)).mono (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
    · trivial
  · exact seq a _ (by omega) (boarded_cost (claim_paid ..)) fun _ => elim trivial fun _ => bench_cost (opening_cost ..)
theorem ahead_cost (hN : Γ.ρ.N ≤ 20) (hK : 8 ≤ Γ.ρ.K) (i s os x) :
    Paid (benchCost a b) (ahead (V := V) C i s os g x) (20 * (8199 * a + b)) := by
  have fold {β : Type} {f : β → Party Γ.ρ → OnBench V Γ β} (h : ∀ s x, Paid (benchCost a b) (f s x) (8199 * a + b)) (s) :=
    (fold_paid h (List.finRange Γ.ρ.N) s).mono (Nat.mul_le_mul_right _ (List.length_finRange.trans_le hN))
  cases x with
  | pool2 id lines =>
    refine map (elim trivial fun p => ?_)
    split
    · rename_i small
      have : p.size / Γ.ρ.K ≤ 8199 := (Nat.div_le_div_left hK (by norm_num)).trans (by omega)
      refine fold (fun _ _ => ?_) _
      split
      · exact seq _ b (Nat.add_le_add_right (Nat.mul_le_mul_right a this) b) (bench_cost (look_cost ..)) fun _ =>
          Count.rest (boarded_cost (one _ le_rfl)) fun _ => trivial
      · trivial
    · trivial
  | answer id j r =>
    rw [ahead_answer]
    refine map (fold (fun _ _ => ?_) _)
    unfold vetting; split
    · refine seq a (8198 * a + b) (by omega) (boarded_cost (claim_paid ..)) fun _ => ?_
      split
      · refine seq _ b le_rfl (bench_cost (reads_cost g (check_cost ..))) fun _ => ?_
        split
        · exact Count.rest (boarded_cost (one _ le_rfl)) fun _ => trivial
        · trivial
      · trivial
    · trivial
  | _ => trivial
omit g
/-- The oracle calls of an adversary with oracles of its own. -/
abbrev isQuery {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} : Move S ⊕ Z → Bool := Sum.elim Move.isOracle fun _ => true
theorem measurer_cost (hN : Γ.ρ.N ≤ 20) (hK : Γ.ρ.K ≤ 375) (hK' : 8 ≤ Γ.ρ.K) (Qa Qs Qr : ℕ) (k x u) :
    Paid (benchCost a b) (measurer (V := V) C Qa Qs Qr k x u) (if isQuery x then a else 2 ^ 21 * a + 2 ^ 5 * b) := by
  have led (i run x l r y) : Paid (moveCost a b) ((control (Γ := Γ) k i run x l).via (echo r y)) (55523 * a) :=
    via (echo_paid r y) (controlled hN hK ..)
  obtain ⟨w, st, d⟩ := u
  rcases x with x | z
  swap; · exact map (one _ le_rfl)
  cases x with
  | oracle y =>
    rcases y with y | y | y
    exacts [map (boarded_cost (one _ le_rfl)), map (boarded_cost (one _ le_rfl)),
      map ((bench_cost (read_cost ..)).mono (by cases y <;> first | exact le_rfl | exact Nat.zero_le _))]
  | corrupt i => trivial
  | ideal c x => exact map (boarded_cost (one _ (by simp [moveCost, Move.isOracle]; omega)))
  | step i run x =>
    rcases x with t | ⟨x, os⟩
    · refine seq b (55523 * a) (by simp [Move.isOracle]; omega) (boarded_cost (one _ le_rfl)) fun _ => ?_
      split; exacts [Count.rest (boarded_cost (led ..)) fun _ => trivial, trivial]
    · rw [measurer_step]; split
      · exact seq _ (b + (55523 * a + (3 * a + (2 ^ 20 + 4) * a))) (by simp [Move.isOracle]; omega) (ahead_cost _ C hN hK' ..) fun _ =>
          seq _ _ le_rfl (boarded_cost (one _ le_rfl)) fun _ => seq _ _ le_rfl (boarded_cost (elim trivial fun _ => map (led ..))) fun _ =>
          seq _ _ le_rfl (boarded_cost (follow_paid ..)) fun _ => Count.rest (behind_cost _ hK' ..) fun _ => trivial
      · trivial

end Glaze.Game.Quantum.Argument.Reduce
