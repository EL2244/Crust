import Glaze.Finer.Game.Proof.Generated.PlantWritesDefs
-- A copy of `Glaze.Game.Proof.Generated.PlantWritesFill` for cells of 11 bits and more signers.
/-! # Writing a deal into the oracles: the distribution of the cells of one view -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {R : ℕ} {ι β : Type}

/-- A family of empty cells, at most one for each index, may be drawn at once. -/
theorem fill_family [Fintype ι] {W : Cells ρ → ℝ≥0∞} (hW : Fills W) (law : ι → PMF β) (place : Cell ρ → Option ι) (T : Cells ρ)
    (full : (ι → β) → Cells ρ) (off : ∀ b c, place c = none → full b c = T c)
    (one : ∀ i, (∀ b c, place c = some i → full b c = T c) ∨ ∃ (c₀ : Cell ρ) (f : β → c₀.Val), c₀.Lazy ∧ T c₀ = none ∧ place c₀ = some i ∧
      c₀.law = (law i).map f ∧ (∀ b, full b c₀ = some (f (b i))) ∧ ∀ b c, place c = some i → c ≠ c₀ → full b c = T c) :
    W T = mean (indep law) fun b => W (full b) := by
  let lay (A : Finset ι) (b : ι → β) : Cells ρ := fun c => if ∃ i ∈ A, place c = some i then full b c else T c
  have loc (b j a c i) (h : place c = some i) (ne : i ≠ j) : full (update b j a) c = full b c := by
    rcases one i with e | ⟨c₀, f, -, -, -, -, e, e'⟩
    · rw [e _ c h, e _ c h]
    · by_cases x : c = c₀
      · subst x; rw [e, e, update_of_ne ne]
      · rw [e' _ c h x, e' _ c h x]
  have other (A : Finset ι) (j) (b a c) (h : place c ≠ some j) : lay (insert j A) (update b j a) c = lay A b c := by
    by_cases x : ∃ i ∈ A, place c = some i
    · obtain ⟨i, m, e⟩ := x
      simp only [lay, if_pos (⟨i, mem_insert_of_mem m, e⟩ : ∃ i ∈ insert j A, place c = some i), if_pos (⟨i, m, e⟩ : ∃ i ∈ A, place c = some i)]
      exact loc b j a c i e fun y => h (y ▸ e)
    · have : ¬ ∃ i ∈ insert j A, place c = some i := fun ⟨i, m, e⟩ => (mem_insert.1 m).elim (fun y => h (y ▸ e)) fun y => x ⟨i, y, e⟩
      simp only [lay, if_neg x, if_neg this]
  have all (A : Finset ι) : W T = mean (indep law) fun b => W (lay A b) := by
    induction A using Finset.induction_on with
    | empty => simp [lay]
    | insert j A hj ih =>
      rw [ih, anew_indep law j fun b => W (lay (insert j A) b), mean_comm (law j)]
      refine congrArg _ (funext fun b => ?_)
      have here (a c) (h : place c = some j) : lay (insert j A) (update b j a) c = full (update b j a) c := if_pos ⟨j, mem_insert_self .., h⟩
      have before (c) (h : place c = some j) : lay A b c = T c := if_neg fun ⟨i, m, e⟩ => hj (Option.some.inj (h.symm.trans e) ▸ m)
      rcases one j with e | ⟨c₀, f, lz, free, pl, lw, e, e'⟩
      · refine (mean_const (law j) _).symm.trans (congrArg _ (funext fun a => congrArg W (funext fun c => ?_)))
        by_cases h : place c = some j
        · rw [here a c h, before c h, e _ c h]
        · rw [other A j b a c h]
      · rw [hW c₀ _ lz ((before c₀ pl).trans free), lw, mean_map]
        refine congrArg _ (funext fun a => congrArg W (funext fun c => ?_))
        by_cases x : c = c₀
        · subst x; rw [update_self, here a _ pl, e, update_self]
        · rw [update_of_ne x]
          by_cases h : place c = some j
          · rw [here a c h, before c h, e' _ c h x]
          · rw [other A j b a c h]
  rw [all univ]
  refine congrArg _ (funext fun b => congrArg W (funext fun c => ?_))
  rcases h : place c with _ | i
  · simp only [lay, h, reduceCtorEq, and_false, exists_false, if_false, off b c h]
  · exact if_pos ⟨i, mem_univ _, h⟩

/-! ## The table of the simulator -/
theorem or_join {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} {o t : Option α} {a : α} (h₁ : q → p ∧ o = some a)
    (h₂ : ¬ q → p → o = none) : Option.or (Option.join (if p then some o else none)) t = if q then some a else t := by
  by_cases h : q
  · simp [h, h₁ h]
  · by_cases h' : p <;> simp [h, h', h₂ h]
variable {C : Finset (Party Γ.ρ)}
theorem part_none {G : Finset (Party Γ.ρ)} (h : Disjoint C G) : (anyOf (· ∈ C ∩ G)) = none :=
  dif_neg fun ⟨_, m⟩ => disjoint_left.1 h (mem_inter.1 m).1 (mem_inter.1 m).2
theorem part_some {G : Finset (Party Γ.ρ)} (h : ¬ Disjoint C G) (x : Drawn Γ.ρ) : ∃ c ∈ C, c ∈ G ∧
    (anyOf (· ∈ C ∩ G)).bind (early C x).2.2 = some (x.2.1.heldBy c, fun l => x.2.2 (min c l) (max c l)) := by
  have e : ∃ c, c ∈ C ∩ G := not_disjoint_iff_nonempty_inter.1 h
  have m := mem_inter.1 e.choose_spec
  exact ⟨_, m.1, m.2, by rw [anyOf, dif_pos e]; exact if_pos m.1⟩
variable (C)
theorem plant_eq (m : Mach Γ R) (v) (x : Fin R → Drawn Γ.ρ) (ψ r salt κ z) :
    plant C m.toLab v (early C (build C x ψ r).1) salt κ z = planted C m v (x r) salt κ (.ora z) := by
  unfold plant planted
  cases z with
  | salt v' c => dsimp only; exact or_join (fun h => ⟨h, rfl⟩) fun h h' => (h h').elim
  | matrix rho => dsimp only; exact or_join (fun h => ⟨h, rfl⟩) fun h h' => (h h').elim
  | piece s salt' U =>
    dsimp only
    refine or_join (fun h => ⟨h.2, ?_⟩) fun h h' => ?_
    · obtain ⟨c, -, m', e⟩ := part_some (C := C) (G := U.1ᶜ) (fun d => h.1 (disjoint_compl_right_iff.1 d)) (build C x ψ r).1
      exact (congrArg _ e).trans (congrArg some (if_neg (mem_compl.1 m')))
    · rw [part_none (by_contra fun d => h ⟨fun s => d (disjoint_compl_right_iff.2 s), h'⟩)]; rfl
  | noiseKey G s =>
    dsimp only
    refine or_join (fun h => ⟨⟨h.1.1, h.1.2.1, h.2⟩, ?_⟩) fun h h' => ?_
    · obtain ⟨c, -, -, e⟩ := part_some h.1.2.2 (build C x ψ r).1
      exact congrArg _ e
    · rw [part_none (by_contra fun d => h ⟨⟨h'.1, h'.2.1, d⟩, h'.2.2⟩)]; rfl
  | noise y salt' G =>
    dsimp only
    refine or_join (fun h => ⟨⟨h.1.1, h.1.2.1, h.2⟩, ?_⟩) fun h h' => ?_
    · obtain ⟨c, -, m', e⟩ := part_some h.1.2.2 (build C x ψ r).1
      refine (congrArg _ e).trans (congrArg some (congrArg₂ _ ?_ (sum_congr rfl fun U o => ?_)))
      · exact (if_pos (.inl m')).trans (update_of_ne (ne_empty_of_mem m') ..)
      · exact if_neg fun u => disjoint_left.1 (mem_filter.1 o).2 u m'
    · rw [part_none (by_contra fun d => h ⟨⟨h'.1, h'.2.1, d⟩, h'.2.2⟩)]; rfl
  | pairKey a b s salt' =>
    dsimp only
    refine or_join (fun h => ⟨⟨h.1.1, h.1.2.1, h.2⟩, ?_⟩) fun h h' => ?_
    · obtain ⟨c, mc, m', e⟩ := part_some h.1.2.2 (build C x ψ r).1
      refine (congrArg _ e).trans (congrArg some ?_)
      have lt := h.1.1.le
      show (x r).2.2 (min c (if a ∈ C then b else a)) (max c (if a ∈ C then b else a)) = _
      rcases mem_insert.1 m' with rfl | e'
      · rw [if_pos mc, min_eq_left lt, max_eq_right lt]
      · obtain rfl := mem_singleton.1 e'
        rw [if_neg fun u => h.1.2.1 (insert_subset u (singleton_subset_iff.2 mc)), min_eq_right lt, max_eq_left lt]
    · rw [part_none (by_contra fun d => h ⟨⟨h'.1, h'.2.1, d⟩, h'.2.2⟩)]; rfl
  | _ => rfl

/-! ## The four families of cells -/
section Families
variable (v : Entries Γ.ρ) (seeds : SeedList Γ.ρ) (salt : Dig) (T : Cells Γ.ρ)
def layKeys (key : Finset (Party Γ.ρ) → B32) : Cells Γ.ρ
  | .ora (.noiseKey G s) => if (¬ G ⊆ C ∧ Γ.ρ.noise G ≠ none ∧ ¬ Disjoint C G) ∧ s = among seeds G then some (key G) else T (.ora (.noiseKey G s))
  | c => T c
def layPieces (p : PieceSet Γ.ρ → Pair) : Cells Γ.ρ
  | .ora (.piece s salt' U) => if ¬ C ⊆ U.1 ∧ salt' = salt ∧ seeds U = some s then some (p U) else T (.ora (.piece s salt' U))
  | .piece (v', U) => if v' = v ∧ C ⊆ U.1 then some (p U) else T (.piece (v', U))
  | c => T c
def layNoises (key : Finset (Party Γ.ρ) → B32) (e : Finset (Party Γ.ρ) → Pair) : Cells Γ.ρ
  | .ora (.noise y salt' G) => if (¬ G ⊆ C ∧ Γ.ρ.noise G ≠ none ∧ ¬ Disjoint C G) ∧ salt' = salt ∧ y = key G then some (e G)
      else T (.ora (.noise y salt' G))
  | .noise (v', G) => if v' = v ∧ Γ.ρ.noise G ≠ none ∧ Disjoint C G then some (e G) else T (.noise (v', G))
  | c => T c
def layPairs (K : PairKeys Γ.ρ) : Cells Γ.ρ
  | .ora (.pairKey a b s salt') => if (a < b ∧ ¬ {a, b} ⊆ C ∧ ¬ Disjoint C {a, b}) ∧ salt' = salt ∧ s = among seeds {a, b} then
      some (K a b) else T (.ora (.pairKey a b s salt'))
  | .pair (v', a, b) => if v' = v ∧ a ∉ C ∧ b ∉ C then some (K a b) else T (.pair (v', a, b))
  | c => T c
variable {W : Cells Γ.ρ → ℝ≥0∞} (hW : Fills W)
include hW
theorem fill_keys : W T = mean (Common.unif (Finset (Party Γ.ρ) → B32)) fun κ =>
    W (layKeys C seeds T fun G => (T (.ora (.noiseKey G (among seeds G)))).getD (κ G)) := by
  rw [← Seeding.pi_unif, ← Seeding.indep_pi]
  refine fill_family hW _ (fun | .ora (.noiseKey G _) => some G | _ => none) T _ (fun b c h => ?_) fun G => ?_
  · rcases c with z | _ | _ | _ <;> try cases z
    all_goals first | rfl | cases h
  by_cases h : (¬ G ⊆ C ∧ Γ.ρ.noise G ≠ none ∧ ¬ Disjoint C G) ∧ T (.ora (.noiseKey G (among seeds G))) = none
  · refine .inr ⟨.ora (.noiseKey G (among seeds G)), id, trivial, h.2, rfl, (PMF.map_id _).symm, fun b => ?_, fun b c e ne => ?_⟩
    · exact (if_pos ⟨h.1, rfl⟩).trans (by simp only [h.2]; rfl)
    · rcases c with z | _ | _ | _ <;> try cases z
      all_goals cases e
      exact if_neg fun a => ne (by rw [a.2])
  · refine .inl fun b c e => ?_
    rcases c with z | _ | _ | _ <;> try cases z
    all_goals cases e
    refine ite_eq_right_iff.2 fun a => ?_
    obtain ⟨a, rfl⟩ := a
    rcases e : T (.ora (.noiseKey G (among seeds G))) with _ | k
    · exact (h ⟨a, e⟩).elim
    · simp only [e]; rfl
theorem fill_pieces (free : ∀ s U, T (.ora (.piece s salt U)) = none) (free' : ∀ U, T (.piece (v, U)) = none) :
    W T = mean (indep fun _ => wide Γ.ρ Γ.ρ.α) fun p => W (layPieces C v seeds salt T p) := by
  refine fill_family hW _ (fun | .ora (.piece _ _ U) | .piece (_, U) => some U | _ => none) T _ (fun b c h => ?_) fun U => ?_
  · rcases c with z | _ | _ | _ <;> try cases z
    all_goals first | rfl | cases h
  by_cases h : C ⊆ U.1
  · refine .inr ⟨.piece (v, U), id, trivial, free' U, rfl, (PMF.map_id _).symm, fun b => if_pos ⟨rfl, h⟩, fun b c e ne => ?_⟩
    rcases c with z | ⟨_, _⟩ | _ | _ <;> try cases z
    all_goals cases e
    · exact if_neg fun a => a.1 h
    · exact if_neg fun a => ne (by rw [a.1])
  rcases e₀ : seeds U with _ | s
  · refine .inl fun b c e => ?_
    rcases c with z | ⟨_, _⟩ | _ | _ <;> try cases z
    all_goals cases e
    · exact if_neg fun a => by cases e₀.symm.trans a.2.2
    · exact if_neg fun a => h a.2
  · refine .inr ⟨.ora (.piece s salt U), id, trivial, free s U, rfl, (PMF.map_id _).symm, fun b => if_pos ⟨h, rfl, e₀⟩, fun b c e ne => ?_⟩
    rcases c with z | ⟨_, _⟩ | _ | _ <;> try cases z
    all_goals cases e
    · exact if_neg fun a => ne (by rw [a.2.1, Option.some.inj (e₀.symm.trans a.2.2)])
    · exact if_neg fun a => h a.2
theorem fill_noises (key) (free : ∀ y G, T (.ora (.noise y salt G)) = none) (free' : ∀ G, T (.noise (v, G)) = none) :
    W T = mean (indep (noiseLaw Γ.ρ)) fun e => W (layNoises C v salt T key e) := by
  refine fill_family hW _ (fun | .ora (.noise _ _ G) | .noise (_, G) => some G | _ => none) T _ (fun b c h => ?_) fun G => ?_
  · rcases c with z | _ | _ | _ <;> try cases z
    all_goals first | rfl | cases h
  by_cases h : Γ.ρ.noise G ≠ none ∧ Disjoint C G
  · refine .inr ⟨.noise (v, G), id, trivial, free' G, rfl, (PMF.map_id _).symm, fun b => if_pos ⟨rfl, h⟩, fun b c e ne => ?_⟩
    rcases c with z | _ | ⟨_, _⟩ | _ <;> try cases z
    all_goals cases e
    · exact if_neg fun a => a.1.2.2 h.2
    · exact if_neg fun a => ne (by rw [a.1])
  by_cases h' : ¬ G ⊆ C ∧ Γ.ρ.noise G ≠ none ∧ ¬ Disjoint C G
  · refine .inr ⟨.ora (.noise (key G) salt G), id, trivial, free _ G, rfl, (PMF.map_id _).symm, fun b => if_pos ⟨h', rfl, rfl⟩, fun b c e ne => ?_⟩
    rcases c with z | _ | ⟨_, _⟩ | _ <;> try cases z
    all_goals cases e
    · exact if_neg fun a => ne (by rw [a.2.1, a.2.2])
    · exact if_neg fun a => h a.2
  · refine .inl fun b c e => ?_
    rcases c with z | _ | ⟨_, _⟩ | _ <;> try cases z
    all_goals cases e
    · exact if_neg fun a => h' a.1
    · exact if_neg fun a => h a.2
theorem fill_pairs (free : ∀ a b s, T (.ora (.pairKey a b s salt)) = none) (free' : ∀ a b, T (.pair (v, a, b)) = none) :
    W T = mean (Common.unif (PairKeys Γ.ρ)) fun K => W (layPairs C v seeds salt T K) := by
  rw [← mean_unif_congr (Equiv.curry ..), ← Seeding.pi_unif, ← Seeding.indep_pi]
  refine fill_family hW _ (fun | .ora (.pairKey a b _ _) | .pair (_, a, b) => some (a, b) | _ => none) T _ (fun b c h => ?_) fun ⟨a, b⟩ => ?_
  · rcases c with z | _ | _ | _ <;> try cases z
    all_goals first | rfl | cases h
  by_cases h : a ∉ C ∧ b ∉ C
  · refine .inr ⟨.pair (v, a, b), id, trivial, free' a b, rfl, (PMF.map_id _).symm, fun _ => if_pos ⟨rfl, h⟩, fun _ c e ne => ?_⟩
    rcases c with z | _ | _ | ⟨_, _, _⟩ <;> try cases z
    all_goals cases e
    · exact if_neg fun x => x.1.2.2 (by simp [h.1, h.2])
    · exact if_neg fun x => ne (by rw [x.1])
  by_cases h' : a < b ∧ ¬ {a, b} ⊆ C ∧ ¬ Disjoint C {a, b}
  · refine .inr ⟨.ora (.pairKey a b (among seeds {a, b}) salt), id, trivial, free .., rfl, (PMF.map_id _).symm, fun _ => if_pos ⟨h', rfl, rfl⟩,
      fun _ c e ne => ?_⟩
    rcases c with z | _ | _ | ⟨_, _, _⟩ <;> try cases z
    all_goals cases e
    · exact if_neg fun x => ne (by rw [x.2.1, x.2.2])
    · exact if_neg fun x => h x.2
  · refine .inl fun _ c e => ?_
    rcases c with z | _ | _ | ⟨_, _, _⟩ <;> try cases z
    all_goals cases e
    · exact if_neg fun x => h' x.1
    · exact if_neg fun x => h x.2
end Families

/-- A deal from its pieces and its noises. -/
theorem mean_deal (g : Deal ρ → ℝ≥0∞) : mean (deal ρ) g = mean (indep fun _ => wide ρ ρ.α) fun p => mean (indep (noiseLaw ρ)) fun e =>
    g ⟨p, fun G => if ρ.noise G = none then 0 else ∑ U with Disjoint U.1 G, p U + e G⟩ := by
  simp only [deal, mean_bind', mean_pure']
  refine congrArg _ (funext fun p => ?_)
  have e (G : Finset (Party ρ)) : ((ρ.noise G).elim (pure 0) fun a => (∑ U with Disjoint U.1 G, p U + ·) <$> wide ρ a) =
      (noiseLaw ρ G).map fun y => if ρ.noise G = none then 0 else ∑ U with Disjoint U.1 G, p U + y := by
    rw [noiseLaw]
    rcases ρ.noise G with _ | a
    · exact ext_mean fun φ => by simp
    · rfl
  simp only [e, Seeding.indep_pi, pi_map, mean_map]
variable {C}
/-- **The cells of one view** follow the draws of a deal, where they are free. -/
theorem fill_law {W : Cells Γ.ρ → ℝ≥0∞} (hW : Fills W) (m : Mach Γ R) (v salt rho) (clean : Clean m.table v (coinsOf m v) rho salt)
    (apart : (∀ U, m.pieces (v, U) = none) ∧ (∀ G, m.noises (v, G) = none) ∧ ∀ a b, m.pairs (v, a, b) = none) :
    W (update (cells m) (.ora (.salt v (coinsOf m v))) (some (salt, rho))) = mean (Common.unif Mat) fun A => mean (deal Γ.ρ) fun d =>
      mean (Common.unif (PairKeys Γ.ρ)) fun K => mean (Common.unif (Finset (Party Γ.ρ) → B32)) fun κ =>
        W (planted C m v ((rho, A), d, K) salt κ) := by
  obtain ⟨-, c₂, c₃, c₄, c₅⟩ := clean
  rw [hW (.ora (.matrix rho)) _ trivial ((update_of_ne (by simp) ..).trans c₂)]
  refine congrArg _ (funext fun A => ?_)
  set T := update (update (cells m) (.ora (.salt v (coinsOf m v))) (some (salt, rho))) (.ora (.matrix rho)) (some A) with hT
  have same (c) (a : c ≠ .ora (.matrix rho)) (b : c ≠ .ora (.salt v (coinsOf m v))) : T c = cells m c :=
    (update_of_ne a ..).trans (update_of_ne b ..)
  have key (κ : Finset (Party Γ.ρ) → B32) : (fun G => (T (.ora (.noiseKey G (among (seedsOf C m v) G)))).getD (κ G)) = keyOf C m v κ :=
    funext fun G => by rw [same _ (by simp) (by simp)]; rfl
  rw [fill_keys C (seedsOf C m v) T hW, mean_deal]
  simp only [key]
  refine .trans (congrArg _ (funext fun κ => fill_pieces C v (seedsOf C m v) salt _ hW (fun s U => (same _ (by simp) (by simp)).trans (c₃ s U))
    fun U => (same _ (by simp) (by simp)).trans (apart.1 U))) ((mean_comm ..).trans (congrArg _ (funext fun p => ?_)))
  refine .trans (congrArg _ (funext fun κ => fill_noises C v salt _ hW (keyOf C m v κ) (fun y G => (same _ (by simp) (by simp)).trans (c₄ y G))
    fun G => (same _ (by simp) (by simp)).trans (apart.2.1 G))) ((mean_comm ..).trans (congrArg _ (funext fun e => ?_)))
  refine .trans (congrArg _ (funext fun κ => fill_pairs C v (seedsOf C m v) salt _ hW
    (fun a b s => (same _ (by simp) (by simp)).trans (c₅ a b s)) fun a b => (same _ (by simp) (by simp)).trans (apart.2.2 a b)))
    ((mean_comm ..).trans (congrArg _ (funext fun K => congrArg _ (funext fun κ => congrArg W (funext fun c => ?_)))))
  have noise (G) (h : Γ.ρ.noise G ≠ none) : some (e G) =
      some ((if Γ.ρ.noise G = none then 0 else ∑ U with Disjoint U.1 G, p U + e G) - ∑ U with Disjoint U.1 G, p U) := by
    rw [if_neg h, add_sub_cancel_left]
  rcases c with z | ⟨v', U⟩ | ⟨v', G⟩ | ⟨v', a, b⟩
  · cases z with
    | salt v' c =>
      show T (.ora (.salt v' c)) = _
      rw [hT, update_of_ne (by simp)]
      by_cases h : v' = v ∧ c = coinsOf m v
      · obtain ⟨rfl, rfl⟩ := h
        exact (update_self ..).trans (if_pos ⟨rfl, rfl⟩).symm
      · exact (update_of_ne (by simpa using h) ..).trans (if_neg h).symm
    | matrix rho' =>
      show T (.ora (.matrix rho')) = _
      by_cases h : rho' = rho
      · subst h; rw [hT, update_self]; exact (if_pos rfl).symm
      · exact (same _ (by simpa using h) (by simp)).trans (if_neg h).symm
    | noise y salt' G => exact ite_congr rfl (fun h => noise G h.1.2.1) fun _ => same _ (by simp) (by simp)
    | piece | noiseKey | pairKey => exact ite_congr rfl (fun _ => rfl) fun _ => same _ (by simp) (by simp)
    | _ => exact same _ (by simp) (by simp)
  · exact ite_congr rfl (fun _ => rfl) fun _ => same _ (by simp) (by simp)
  · exact ite_congr rfl (fun h => noise G h.2.1) fun _ => same _ (by simp) (by simp)
  · exact ite_congr rfl (fun _ => rfl) fun _ => same _ (by simp) (by simp)

end Glaze.Game.Generated.Plant.Writing
