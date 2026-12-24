import SeedEngine.Proof.PagesCore
import SeedEngine.Proof.PagesSize
import SeedEngine.Proof.PlainWires
import SeedEngine.Statement.Pages
import SeedEngine.Witness.ProgramFrame
/-! # Pages: the premises can be met, and the price at size -/
noncomputable section
namespace SeedEngine.Witness.Pages
open Common Finset Function Classical Setting
open scoped ENNReal

/-! ## Pages in the stream of an answer -/

/-- Pages that stand in the stream as they are. Each comes with a tuple, of which the first serves. -/
def kept (G : Setting) {W : Type} [Fintype W] [Nonempty W] {n : ℕ} (d : (Fin (n + 1) → W) ≃ G.Tail) : G.Paging where
  Page := W × G.Expansion
  count := n + 1
  read w := ((w 0).2, d fun p => (w p).1)

/-- If the stream of an answer is a list of pages, this map gives an exactly uniform answer. -/
theorem near_met (G : Setting) {W : Type} [Fintype W] [Nonempty W] {n : ℕ} (d : (Fin (n + 1) → W) ≃ G.Tail) : (kept G d).Near 0 := by
  refine (statDist_eq_zero.2 (ext_mean fun φ => ?_)).le
  rw [mean_map]
  refine (mean_unif_congr (Equiv.arrowProdEquivProdArrow (Fin (n + 1)) (fun _ => W) fun _ => G.Expansion).symm _).symm.trans ?_
  rw [mean_unif_prod, mean_unif_prod, mean_comm]
  refine (mean_unif_congr (Fin.consEquiv fun _ => G.Expansion) _).symm.trans ?_
  rw [mean_unif_prod]
  exact mean_congr _ fun e _ => (mean_congr _ fun _ _ => mean_unif_congr d fun t => φ (e, t)).trans (mean_const ..)

/-! ## Strings that fit -/
section Strings
variable {I α γ : Type}

/-- Entry `i` takes the string with number `pos i` among those that fit. If there is none it takes its entry of the tuple `t`. -/
def reads (pos : I → Option ℕ) {n : ℕ} (t : I → α) (s : Fin n → α ⊕ γ) (i : I) : α :=
  ((pos i).bind fun k => ((List.ofFn s).filterMap Sum.getLeft?)[k]?).getD (t i)

/-- The numbers after a first string that fits. -/
def later (pos : I → Option ℕ) (i : I) : Option ℕ := (pos i).bind fun | 0 => none | k + 1 => some k

/-- No two entries take one string. -/
def Apart (pos : I → Option ℕ) : Prop := ∀ i j k, pos i = some k → pos j = some k → i = j

theorem Apart.later {pos : I → Option ℕ} (h : Apart pos) : Apart (later pos) := fun i j k a b => by
  have up (i) (a : Pages.later pos i = some k) : pos i = some (k + 1) := by
    unfold Pages.later at a
    rcases e : pos i with _ | _ | l <;> rw [e] at a <;> cases a
    rfl
  exact h i j _ (up i a) (up j b)

theorem reads_fit (pos : I → Option ℕ) {n : ℕ} (t : I → α) (v : α) (s : Fin n → α ⊕ γ) :
    reads pos t (Fin.cons (.inl v) s : Fin (n + 1) → α ⊕ γ) = fun i => if pos i = some 0 then v else reads (later pos) t s i := by
  funext i
  rcases e : pos i with _ | _ | l <;> simp [reads, later, e, List.ofFn_succ]

theorem reads_refused (pos : I → Option ℕ) {n : ℕ} (t : I → α) (c : γ) (s : Fin n → α ⊕ γ) :
    reads pos t (Fin.cons (.inr c) s : Fin (n + 1) → α ⊕ γ) = reads pos t s := by
  funext i
  simp [reads, List.ofFn_succ, List.filterMap_cons]

variable [Fintype I] [Fintype α] [AddGroup α] [Fintype γ]

theorem mean_reads (n : ℕ) {pos : I → Option ℕ} (h : Apart pos) (g : (I → α) → ℝ≥0∞) :
    mean (unif (I → α)) (fun t => mean (unif (Fin n → α ⊕ γ)) fun s => g (reads pos t s)) = mean (unif (I → α)) g := by
  induction n generalizing pos g with
  | zero =>
    refine mean_congr _ fun t _ => (mean_congr _ fun s _ => congrArg g (funext fun i => ?_)).trans (mean_const ..)
    cases e : pos i <;> simp [reads, e]
  | succ n ih =>
    let F (a : α ⊕ γ) := mean (unif (I → α)) fun t => mean (unif (Fin n → α ⊕ γ)) fun s =>
      g (reads pos t (Fin.cons a s : Fin (n + 1) → α ⊕ γ))
    have split : mean (unif (I → α)) (fun t => mean (unif (Fin (n + 1) → α ⊕ γ)) fun s => g (reads pos t s)) =
        mean (unif (α ⊕ γ)) F := by
      rw [mean_comm (unif (α ⊕ γ))]
      exact mean_congr _ fun t _ => (mean_unif_congr (Fin.consEquiv fun _ => α ⊕ γ) _).symm.trans (mean_unif_prod _)
    have right (c) : F (.inr c) = mean (unif (I → α)) g := by simp only [F, reads_refused, ih h]
    have left : mean (unif α) (fun v => F (.inl v)) = mean (unif (I → α)) g := by
      have step (v : α) : F (.inl v) = mean (unif (I → α)) fun u => g fun i => if pos i = some 0 then v else u i := by
        simp only [F, reads_fit]
        exact ih h.later fun u => g fun i => if pos i = some 0 then v else u i
      simp only [step]
      by_cases e : ∃ j, pos j = some 0
      · obtain ⟨j, e⟩ := e
        rw [Proof.Pages.redraw j g]
        refine mean_congr _ fun v _ => mean_congr _ fun u _ => congrArg g (funext fun i => ?_)
        by_cases c : i = j
        · rw [c, if_pos e, update_self]
        · rw [if_neg fun a => c (h i j 0 a e), update_of_ne c]
      · simp only [if_neg fun a => e ⟨_, a⟩, mean_const]
    have shift (δ : α) : mean (unif (α ⊕ γ)) (fun a => F (a.map (δ + ·) id)) = mean (unif (α ⊕ γ)) F :=
      mean_unif_equiv ((Equiv.addLeft δ).sumCongr (.refl γ)) F
    rw [split, ← mean_const (unif α) (mean _ F), ← funext shift, mean_comm]
    refine (mean_congr _ fun a _ => ?_).trans (mean_const ..)
    cases a with
    | inl v => exact (mean_unif_equiv (Equiv.addRight v) fun v => F (.inl v)).trans left
    | inr c => exact (mean_const ..).trans (right c)

/-- **Refused strings cost nothing in the model.** From a uniform tuple and a uniform list of strings, of which some are refused, the
entries are exactly uniform if no two take one string. -/
theorem reads_uniform (n : ℕ) {pos : I → Option ℕ} (h : Apart pos) :
    (unif ((I → α) × (Fin n → α ⊕ γ))).map (fun x => reads pos x.1 x.2) = unif (I → α) :=
  ext_mean fun g => by rw [mean_map, mean_unif_prod]; exact mean_reads n h g

variable {G : Setting} {n : ℕ} (e : ((t : G.Sums) → G.Tie t.1 → G.Res t.1) ≃ (I → α)) (d : G.Tail ≃ (Fin n → α ⊕ γ))

/-- The weights of the first coin, read from the stream at the numbers `pos`. -/
def weights (pos : I → Option ℕ) : Bool → G.Expansion × G.Tail → G.Expansion
  | false, x => (e.symm (reads pos (e x.1.1) (d x.2)), x.1.2)
  | true, x => x.1

theorem weights_fair {pos : I → Option ℕ} (h : Apart pos) {P : G.Program} (hc : P.coins = fun _ => Prod.fst)
    (he : P.expand = weights e d pos) : P.Fair := by
  refine ⟨fun r => ?_, fun b => ext_mean fun φ => ?_⟩
  · rw [hc]
    exact ext_mean fun _ => by simp [mean_unif_prod]
  rw [he, mean_map, mean_unif_prod]
  cases b
  · simp only [weights, mean_unif_prod]
    rw [mean_comm, mean_comm (unif _) (unif (G.Sums → ZMod G.star))]
    refine mean_congr _ fun c _ => ?_
    refine (mean_unif_congr e.symm _).symm.trans (Eq.trans (mean_congr _ fun t _ => ?_)
      ((mean_reads (γ := γ) n h fun u => φ (e.symm u, c)).trans (mean_unif_congr e.symm fun w => φ (w, c))))
    rw [Equiv.apply_symm_apply]
    exact mean_unif_congr d fun s => φ (e.symm (reads pos t s), c)
  · simp only [weights, mean_const]
end Strings

/-! ## Programs that read at positions of their own -/

/-- Names for up to four ties. The stream of an answer holds 64 strings of 23 bits, and those from `q` on are refused. -/
@[reducible] def names : Names where
  Place := Empty
  Claim := Empty
  Tie := Fin 4
  Num := Empty
  Digit := Empty
  sort := nofun
  claimSort := nofun
  Car _ := Empty
  Las _ := Empty
  Out _ := Empty
  Stream := Unit
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Unit
  Name := Unit
  Tail := Fin 64 → ZMod q ⊕ Fin (2 ^ 23 - q)

variable (Z : Sizes)

/-- With `m` ties in use, the weight of sum `t` and tie `i` is the residue with number `t * m + i`. -/
def lanes (m : ℕ) (x : (Z.setting names).Sums × Fin 4) : Option ℕ := if x.2.val < m then some (x.1.2.val * m + x.2.val) else none

theorem lanes_apart (m : ℕ) : Apart (lanes Z m) := by
  rintro ⟨⟨⟨⟩, t⟩, i⟩ ⟨⟨⟨⟩, t'⟩, i'⟩ k a b
  simp only [lanes] at a b
  split_ifs at a b with c c'
  have e := (Option.some.inj a).trans (Option.some.inj b).symm
  have pos : 0 < m := by omega
  have hi : i.val = i'.val := by simpa [Nat.mod_eq_of_lt c, Nat.mod_eq_of_lt c'] using congrArg (· % m) e
  have ht : t.val = t'.val := Nat.eq_of_mul_eq_mul_right pos (by omega)
  rw [Fin.ext hi, Fin.ext ht]

/-- The program with no place that reads its weights in this order. -/
def prog (m : ℕ) : (Z.setting names).Program :=
  { Z.empty names with expand := weights (G := Z.setting names) (Equiv.curry _ _ _).symm (.refl _) (lanes Z m) }

/-- **Two layouts in one setting.** For each number of ties in use the program has the stated shape. With two ties the first weight of
the second sum is residue 2 of the stream, and with three ties it is residue 3. -/
theorem lanes_met (parse : Unit → Option (Z.setting names).Request) (width : ℕ) :
    (∀ m, (prog Z m).Shape (Sizes.profile parse width)) ∧
    lanes Z 2 (⟨(), (1 : Fin 9)⟩, 0) = some 2 ∧ lanes Z 3 (⟨(), (1 : Fin 9)⟩, 0) = some 3 := by
  refine ⟨fun m => ?_, rfl, rfl⟩
  have no : ¬ (prog Z m).Linked := not_nonempty_empty
  exact Sizes.Framed.shape (P := prog Z m) ⟨rfl, rfl, rfl, fun h => absurd h no, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ parse width (by simp)
    ⟨fun p => p.elim, fun c => c.elim⟩ (fun _ => .inl rfl) (fun p => p.elim) le_rfl (fun c => c.elim) (fun _ o => o.elim)
    (fun h => absurd h no) (fun j h => absurd h (notMem_empty j)) (fun _ => Proof.Plain.placed_public _ _ _)
    (fair := weights_fair _ _ (lanes_apart Z m) rfl rfl)

/-! ## The price -/

/-- With digests of 64 bytes, at most `2¹²⁹` calls and `δ ≤ 2⁻²⁶⁰`, pages add less than `2⁻¹²⁹` in both worlds together. -/
theorem cost_at_size (G : Setting) (hd : Fintype.card G.Dg = 2 ^ 512) (N : Counts) (m : ℕ) (hn : N.hashes + N.steps + m ≤ 2 ^ 129)
    {δ : ℝ} (h₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 260) : 2 * G.pageCost N m δ < 1 / 2 ^ 129 :=
  Proof.Pages.cost_small G hd N m hn h₀ hδ

end SeedEngine.Witness.Pages
