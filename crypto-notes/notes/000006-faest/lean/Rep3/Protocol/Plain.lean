import Rep3.Spec.Plans
import Rep3.Basic.Fields
/-! Every valid listing has valid settings. -/
namespace Faest.Rep3.Three
open List (range)
namespace Plans

theorem nibble_inj (i j) (hi : i < 15) (hj : j < 15) (h : nibble i = nibble j) : i = j :=
  (by decide +kernel : ∀ i, i < 15 → ∀ j, j < 15 → (range 4).map i.testBit = (range 4).map j.testBit → i = j) i hi j hj
    (Subfield.decode_inj (F := .F16) (by simp [Subfield.size]) (by simp [Subfield.size]) h)

theorem degree_le (l : List Nat) (n) : ((range n).map (monomial l)).sum ≤ l.length := by
  suffices ((range n).map (monomial l)).sum = l.countP (· < n) from this ▸ List.countP_le_length
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    clear ih
    simp only [monomial, List.map, List.sum_cons, List.sum_nil]
    induction l <;> grind

theorem mem_square {l : List Nat} {a b} : (a, b) ∈ square l ↔ a ∈ l ∧ b ∈ l := by simp [square]

theorem of_zero : Secret.OfOperands fun _ => 0 := ⟨by simp, by simp⟩
theorem of_x (t) : (cell (.x t)).OfOperands := ⟨fun _ _ => rfl, fun _ _ h => (h t).1⟩
theorem of_y (t) : (cell (.y t)).OfOperands := ⟨fun _ _ => rfl, fun _ _ h => (h t).2⟩
theorem of_mul (c : K) {f : Secret} (h : f.OfOperands) : Secret.OfOperands fun M => c * f M :=
  ⟨fun M N => by simp only [h.1]; grind, fun M N e => by simp only [h.2 M N e]⟩
theorem of_combine {l : List (K × Secret)} (h : ∀ t ∈ l, t.2.OfOperands) : (combine l).OfOperands :=
  ⟨fun M N => (total_congr fun t ht => (of_mul t.1 (h t ht)).1 M N).trans (total_add ..),
   fun M N e => total_congr fun t ht => (of_mul t.1 (h t ht)).2 M N e⟩
theorem of_pairAt {uv : Pairs} (h : uv.OfOperands) (n) : (pairAt uv n).1.OfOperands ∧ (pairAt uv n).2.OfOperands := by
  unfold pairAt
  rw [List.getD_eq_getElem?_getD]
  cases e : uv[n]? with
  | none => exact ⟨of_zero, of_zero⟩
  | some q => exact h q (List.mem_of_getElem? e)
theorem of_weighted (c) {uv : Pairs} (h : uv.OfOperands) : (weighted c uv).OfOperands :=
  List.forall_mem_map.2 fun q hq => ⟨of_mul c (h q hq).1, (h q hq).2⟩
theorem of_single (t) : Pairs.OfOperands [(cell (.x t), cell (.y t))] := List.forall_mem_singleton.2 ⟨of_x t, of_y t⟩

theorem of_plain (p : Plan) (h : ∀ g ∈ p.grids, ∀ a b, (g.relation a b).pairs.OfOperands) (w r) : (p.plain w r).OfOperands := by
  refine List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun g hg => of_weighted _ (List.forall_mem_map.2 fun j _ => ?_),
    List.forall_mem_flatMap.2 fun _ _ => of_weighted _ (of_single _)⟩
  exact ⟨of_combine (List.forall_mem_map.2 (List.forall_mem_map.2 fun ab _ => (of_pairAt (h g hg ab.1 ab.2) j).1)),
    of_combine (List.forall_mem_map.2 (List.forall_mem_map.2 fun ab _ => (of_pairAt (h g hg ab.1 ab.2) j).2))⟩

theorem range_mul (k n) : ((range k).flatMap fun i => (range n).map fun l => i * n + l) = range (k * n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add]; simp

theorem sum_const {α} (l : List α) (n : Nat) : (l.map fun _ => n).sum = l.length * n := by induction l <;> grind

theorem plain_relation (ps) : ∀ g ∈ (plainPlan ps).grids, ∀ a b, (g.relation a b).Valid ps ∧ (g.relation a b).pairs.length ≤ g.width := by
  refine List.forall_mem_map.2 fun h _ a b => ?_
  dsimp only
  split
  · exact ⟨⟨by simp, of_single _, by simp [inner, cell]⟩, by simp⟩
  · exact ⟨⟨by simp, nofun, by simp [inner]⟩, by simp⟩

theorem bound_bits (n) (Q : Bits → Nat → Prop) (h : ∀ v, ∃ B, Q v B) (mono : ∀ v B B', B ≤ B' → Q v B → Q v B') :
    ∃ B, ∀ v, v.length = n → Q v B := by
  induction n generalizing Q with
  | zero => exact (h []).imp fun B hB v e => List.length_eq_zero_iff.1 e ▸ hB
  | succ n ih =>
    obtain ⟨A, hA⟩ := ih (fun v => Q (false :: v)) (fun _ => h _) fun _ => mono _
    obtain ⟨B, hB⟩ := ih (fun v => Q (true :: v)) (fun _ => h _) fun _ => mono _
    refine ⟨A + B, fun | false :: v, e => ?_ | true :: v, e => ?_⟩
    · exact mono _ _ _ (by omega) (hA v (by simpa using e))
    · exact mono _ _ _ (by omega) (hB v (by simpa using e))

theorem bound_branches (L : Listing) (f : List Instr → Nat) : ∃ B, ∀ b, L.Branch b → f b ≤ B := by
  induction L generalizing f with
  | done => exact ⟨f [], fun _ h => by cases h; exact Nat.le_refl _⟩
  | step i next ih =>
    obtain ⟨B, hB⟩ := bound_bits i.opens.length (fun v B => ∀ b, (next v).Branch b → f (i :: b) ≤ B) (fun v => ih v _)
      fun _ _ _ l h b hb => Nat.le_trans (h b hb) l
    exact ⟨B, fun _ h => by cases h with | step v e h => exact hB v e _ h⟩

end Plans
open Plans

theorem plainPlanValid : PlainPlanValid := fun ps => by
  have hw : (plainPlan ps).weights = (range ((ps.length + 63) / 64) ++
      ((range ps.length).filter (!isSmall ps ·)).map ((ps.length + 63) / 64 + ·)).map fun i => monomial [i] := by
    simp [Plan.weights, plainPlan, Function.comp_def]
  refine {
    covers := fun t ht => ?_
    relations := List.forall_mem_flatMap.2 fun g hg => List.forall_mem_map.2 fun ab _ => (plain_relation ps g hg ab.1 ab.2).1
    width := fun g hg a b _ _ => (plain_relation ps g hg a b).2
    points := nibble_inj
    degree := hw ▸ List.forall_mem_map.2 fun i _ => Nat.le_trans (degree_le _ _) (by simp)
    distinct := ?_
    linear := of_plain _ fun g hg a b => (plain_relation ps g hg a b).1.linear
    same := fun _ _ _ _ => rfl
    folds := by simp [plainPlan]
    fit := fun w r _ => ⟨by simp, ?_, .of_eq (range_mul _ _), trivial⟩
    scale := fun _ _ _ _ => (by decide : (1 : K) ≠ 0) }
  · by_cases s : isSmall ps t
    · refine .inl ⟨_, List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (a := t / 64) (List.mem_range.2 (by omega)),
        List.mem_map_of_mem (a := (t / 8 % 8, t % 8)) (mem_square.2 (by simp; omega))⟩, ?_⟩
      simp [show 64 * (t / 64) + 8 * (t / 8 % 8) + t % 8 = t by omega, s]
    · exact .inr (by simp [plainPlan, s, ht])
  · rw [hw, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (R := (· < ·)) (fun {i j} hi _ l => ⟨i, ?_, ?_⟩) ?_
    · simp only [plainPlan]; grind
    · simp [monomial, Nat.ne_of_gt l]
    · exact List.pairwise_append.2 ⟨List.pairwise_lt_range, List.pairwise_map.2 ((List.pairwise_lt_range.filter _).imp (by omega)), by grind⟩
  · have := List.length_filter_le (!isSmall ps ·) (range ps.length)
    simp [Plan.vectors, Plan.plain, Plan.gridPairs, plainPlan, weighted, Function.comp_def, sum_const] at this ⊢
    omega

/-- A listing has finitely many branches, so with any settings it reads a bounded number of bits. -/
theorem readsBounded (C : Choice) (inputs) :
    ∃ B, ∀ branch j, C.listing.Branch branch → bitsRead (C.settings.path inputs branch) j ≤ B :=
  (bound_branches C.listing fun b => let n := bitsRead (C.settings.path inputs b); n 0 + n 1 + n 2).imp fun B h b j hb => by
    have := h b hb
    rcases (by decide : ∀ j : Party, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl <;> grind

theorem keeps_plain (shamir n) : Manner.Keeps { shamir } n := fun x y hx hy h => by
  have e (z : Bits) : Manner.hashed { shamir } z = z := by
    unfold Manner.hashed; split
    · simp [*]
    · exact List.ext_getElem (by simp [fit]) fun i _ h => by simp [fit, h]
  rwa [e, e] at h

theorem settingsExist : SettingsExist := fun L P h => (readsBounded ⟨L, plainSettings⟩ P.inputs).imp fun _ hB _ l =>
  ⟨h, fun _ _ _ => plainPlanValid _, fun _ _ _ _ => keeps_plain _ _, fun b j hb => Nat.le_trans (hB b j hb) l⟩

end Faest.Rep3.Three
