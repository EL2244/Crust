import Ml87.Quantum.Proof.OpensLayer
import Quantum.Proof.BaseForm
import Common.Prog
-- A copy of `Quantum.Proof.OpensRun` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The ideal run, and what the game gives at each node -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Opened
open Classical Common Common.Tell Finset Function Matrix
open scoped ENNReal
variable {Q α Z Y J K C B : Type} {R : Q → Type} {S : Regs} [Fintype Y] [Fintype J] [Fintype K] [Nonempty K] [Fintype B]
variable (G : Opening R Z Y J K C) (z : Z)

def ctx (xs : List Q) (fit : (J → K) × Y → Prop) : Ctx J K Y C := ⟨G.cell, G.shown xs, G.safe xs, fit⟩
abbrev oa (xs : List Q) (x : Q) (w : (J → K) × Y) : R x := G.oracle (z, w.2, w.1) xs x
abbrev sa (b : Bool) (xs : List Q) (x : Q) (w : (J → K) × Y) : R x := (G.step b (z, w.2, w.1) x xs).1
abbrev vR (xs : List Q) (f : S.X → Prog (Bool × Q) (Flag R) S.V) (w : (J → K) × Y) (x : S.X) : S.V :=
  Joint.value (fun c : Bool × Q => some (G.oracle (z, w.2, w.1) xs c.2)) (f x)
abbrev v₀ (xs : List Q) (f : S.X → Prog (Bool × Q) (Flag R) S.V) (x : S.X) : S.V :=
  Joint.value (fun c : Bool × Q => some (G.table z xs c.2)) (f x)
def askR (c : Ctx J K Y C) (xs : List Q) (x : Q) (r : R x) (Φ : Fam J K Y B) : Fam J K Y B :=
  (G.names x).elim (app (fun _ => one (G.table z xs x = r)) Φ) fun a => stepR c a.1 (fun w => one (oa G z xs x w = r)) Φ
def askI (c : Ctx J K Y C) (xs : List Q) (x : Q) (r : R x) (Φ : Fam J K Y B) : Fam J K Y B :=
  (G.names x).elim (app (fun _ => one (G.table z xs x = r)) Φ) fun a =>
    stepI c a.1 1 (fun w => one (oa G z xs x w = r)) (one (G.table z xs x = r)) Φ
/-- The weight of the ideal family's part with no disturbed key, on the leaves that meet win. -/
def ideal (o : Q → Bool) (b : Bool) (win : α → List Q → Prop) :
    Tree S (Bool × Q) (Flag R) α → Fam J K Y S.Basis → ((J → K) × Y → Prop) → List Q → ℝ≥0∞
  | .ret a, Φ, _, xs => if win a xs then .ofReal (sq (Φ ∅) / Fintype.card ((J → K) × Y)) else 0
  | .draw p k, Φ, fit, xs => ∑' i, p i * ideal o b win (k i) Φ fit xs
  | .act _ op k, Φ, fit, xs => ∑ i, ideal o b win (k i) (app (fun _ => (op i).mulVecLin) Φ) fit xs
  | .layer l f k, Φ, fit, xs =>
      ideal o b win k (layerI l (fun x => named G (f x)) (vR G z xs f) (v₀ G z xs f) (ctx G xs fit) Φ) fit xs
  | .ask c k, Φ, fit, xs => if asks o c then ∑' r, ideal o b win (k r) (askI G z (ctx G xs fit) xs c.2 r Φ) fit xs
      else ∑' r, ideal o b win (k r) (showI (ctx G (c.2 :: xs) fun w => fit w ∧ sa G z b xs c.2 w = r) (sa G z b xs c.2 · = r) Φ)
        (fun w => fit w ∧ sa G z b xs c.2 w = r) (c.2 :: xs)

variable {G z} {xs : List Q} {fit : (J → K) × Y → Prop}
theorem oa_none {x : Q} (h : G.names x = none) (w) : oa G z xs x w = G.table z xs x := by simp [oa, Opening.oracle, h]
theorem oa_tests {x : Q} {j κ} (h : G.names x = some (j, κ)) :
    Tests (ctx G xs fit) j κ (oa G z xs x) (G.table z xs x) := by
  refine ⟨fun w e => ?_, fun w w' e e' => ?_⟩
  · simp [oa, Opening.oracle, h, Option.filter, Ne.symm e]
  · have e' : G.cell w.2 j = G.cell w'.2 j := e'
    by_cases k : κ = w'.1 j <;> simp [oa, Opening.oracle, h, Option.filter, e, e', k]
theorem value_congr {β : Type} [Zero β] {o a} {rd rd' : (c : Bool × Q) → Option (Flag R c)}
    (h : ∀ c : Bool × Q, G.names c.2 = a → rd c = rd' c) (f : Prog (Bool × Q) (Flag R) β) :
    Names G o a f → Joint.value rd f = Joint.value rd' f := by
  induction f with
  | ret b => exact fun _ => rfl
  | draw p k _ => exact fun _ => rfl
  | ask c k ih =>
    intro n
    simp only [Joint.value, h c n.2.1]
    rcases rd' c with _ | r
    exacts [rfl, ih r (n.2.2 r)]
theorem valued {o} {f : S.X → Prog (Bool × Q) (Flag R) S.V} (h : ∀ x, Names G o (named G (f x)) (f x)) :
    Valued (fun x => named G (f x)) (vR G z xs f) (v₀ G z xs f) (ctx G xs fit) := fun x =>
  ⟨fun e w => value_congr (fun _ n => congrArg some (oa_none (n.trans e) w)) _ (h x), fun _ _ e =>
    ⟨fun w k => value_congr (fun _ n => congrArg some ((oa_tests (fit := fit) (n.trans e)).1 w k)) _ (h x),
      fun w w' k k' => value_congr (fun _ n => congrArg some ((oa_tests (fit := fit) (n.trans e)).2 w w' k k')) _ (h x)⟩⟩
theorem sa_update {b x j} (hj : j ∉ G.shown (x :: xs)) (w : (J → K) × Y) (κ : K) :
    sa G z b xs x (update w.1 j κ, w.2) = sa G z b xs x w := by
  have : G.keys (update w.1 j κ) (x :: xs) = G.keys w.1 (x :: xs) := funext fun i => by
    unfold Opening.keys; split_ifs with h
    · rw [update_of_ne fun e : i = j => hj (e ▸ h)]
    · rfl
  simp only [sa, Opening.step, this]
theorem next (hG : G.Law) (b x) (r : R x) :
    Next (ctx G xs fit) (ctx G (x :: xs) fun w => fit w ∧ sa G z b xs x w = r) (sa G z b xs x · = r) :=
  ⟨rfl, hG.1 x xs, hG.2.2.2.1 x xs, fun _ => Iff.rfl, fun _ hj w κ => by simp only [sa_update hj w κ]⟩
theorem next_ok (hG : G.Law) (h : (ctx G xs fit).Ok) (b x) (r : R x) :
    (ctx G (x :: xs) fun w => fit w ∧ sa G z b xs x w = r).Ok :=
  ⟨hG.2.2.1 _ |> fun a Θ Θ' => a Θ Θ', fun j hj w κ =>
    and_congr (h.2 j (fun e => hj (hG.1 x xs e)) w κ) (by rw [sa_update hj w κ])⟩
theorem ask_keeps (kp : Keeps) (h : (ctx G xs fit).Ok) (x : Q) (r : R x) (Φ : Fam J K Y B) :
    (Split (ctx G xs fit) Φ → Split (ctx G xs fit) (askR G z (ctx G xs fit) xs x r Φ)) ∧
    (Good (ctx G xs fit) Φ → Good (ctx G xs fit) (askI G z (ctx G xs fit) xs x r Φ)) ∧
    ∑ T, askR G z (ctx G xs fit) xs x r Φ T = fun w => if oa G z xs x w = r then (∑ T, Φ T) w else 0 := by
  unfold askR askI
  rcases e : G.names x with _ | ⟨j, κ⟩
  · refine ⟨((kp Y J K C B B _ Φ h).2.1 _).1, ((kp Y J K C B B _ Φ h).2.1 _).2, funext fun w => ?_⟩
    simp only [Option.elim, Finset.sum_apply, app, oa_none e, one_apply]
    split_ifs <;> simp
  · obtain ⟨a1, a2, a3⟩ := (kp Y J K C B B _ Φ h).1 j 1 _ _
      ((oa_tests (z := z) e).reads (m := fun a => one (a = r)) fun _ => one_shrinks _)
    exact ⟨a1, a2, a3.trans (funext fun w => one_apply ..)⟩
theorem ask_slack (ad : Address) (h : (ctx G xs fit).Ok) (x : Q) {Φ Φ' : Fam J K Y B} (s : Split (ctx G xs fit) Φ)
    (g : Good (ctx G xs fit) Φ') {b : ℝ} (hb : 0 ≤ b) (F : Finset (R x)) :
    ∑ r ∈ F, slack (ctx G xs fit).ok b (askR G z (ctx G xs fit) xs x r Φ) (askI G z (ctx G xs fit) xs x r Φ') ≤
      slack (ctx G xs fit).ok (b + bs K 1) Φ Φ' := by
  unfold askR askI
  rcases e : G.names x with _ | ⟨j, κ⟩
  · refine (plain_sum (fun _ => G.table z xs x) hb F).trans (Agg.slack_le ⟨le_rfl, le_rfl, ?_, ?_, ?_⟩ (bs_nonneg 1) hb)
    all_goals
      have := bs_nonneg (K := K) 1; have := fn_nonneg (fun _ => True) Φ; have := fn_nonneg (fun _ => True) Φ'
      have := spr_nonneg Φ; have := spr_nonneg Φ'
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_right (by positivity)
    · rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  · exact ask_sum ad h (oa_tests e) s g hb F
theorem act_slack {ok : Finset J → Prop} {m : ℕ} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1)
    (Φ Φ' : Fam J K Y S.Basis) {b : ℝ} (hb : 0 ≤ b) :
    ∑ i, slack ok b (app (fun _ => (op i).mulVecLin) Φ) (app (fun _ => (op i).mulVecLin) Φ') ≤ slack ok b Φ Φ' := by
  let O : (S.Basis → ℂ) →ₗ[ℂ] (Fin (m + 1) × S.Basis → ℂ) :=
    LinearMap.pi fun i => (LinearMap.proj i.2).comp (op i.1).mulVecLin
  have g := kids_of_agg le_rfl hb (agg_app (ok := ok) (Φ := Φ) (Φ' := Φ') (O := fun _ => O) fun _ v => by
    rw [Fintype.sum_prod_type]; exact le_of_eq (sum_mass_op h v))
  rw [add_zero] at g
  exact g

theorem root_sq (f : Vc J K Y B) : √(sq f) = rt fun p : ((J → K) × Y) × B => ‖f p.1 p.2‖ := by
  unfold rt sq; congr 1
  exact (Fintype.sum_prod_type fun p : ((J → K) × Y) × B => ‖f p.1 p.2‖ ^ 2).symm
theorem root_le (f g : Vc J K Y B) : √(sq f) ≤ √(sq g) + √(sq (f - g)) := by
  simp only [root_sq]
  simpa using rt_le zero_le_one (fun _ => norm_nonneg _) fun p : ((J → K) × Y) × B => by
    simpa using norm_le_insert' (f p.1 p.2) (g p.1 p.2)
theorem root_le_fn {p : Finset J → Prop} {T : Finset J} (h : p T) (Φ : Fam J K Y B) : √(sq (Φ T)) ≤ fn p Φ := by
  refine Real.sqrt_le_sqrt ?_
  refine le_trans (le_of_eq (if_pos h).symm) (single_le_sum (f := fun T => if p T then sq (Φ T) else 0) (fun T _ => ?_) (mem_univ T))
  split_ifs
  exacts [sq_nonneg' _, le_rfl]
theorem slack_ge {ok : Finset J → Prop} {b : ℝ} (hb : 0 ≤ b) (Φ Φ' : Fam J K Y B) :
    spr Φ ^ 2 + fn ok (Φ - Φ') * (nn Φ + nn Φ') ≤ slack ok b Φ Φ' := by
  have := poly_step (a := b) (b := 0) hb le_rfl (fn_nonneg (fun _ => True) Φ) (fn_nonneg (fun _ => True) Φ') (spr_nonneg Φ)
    (spr_nonneg Φ') (fn_nonneg ok (Φ - Φ')) le_rfl le_rfl
    (le_add_of_nonneg_right (mul_nonneg hb (fn_nonneg _ _))) (le_add_of_nonneg_right (mul_nonneg hb (fn_nonneg _ _)))
    (by rw [add_assoc]; exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (sq_nonneg _) (fn_nonneg _ _))
      (mul_nonneg hb (add_nonneg (spr_nonneg _) (spr_nonneg _)))))
  simpa [poly, slack] using this
theorem slack_nonneg {ok : Finset J → Prop} {b : ℝ} (hb : 0 ≤ b) (Φ Φ' : Fam J K Y B) : 0 ≤ slack ok b Φ Φ' :=
  le_trans (add_nonneg (sq_nonneg _) (mul_nonneg (fn_nonneg _ _) (add_nonneg (fn_nonneg _ _) (fn_nonneg _ _)))) (slack_ge hb Φ Φ')
theorem leaf (ot : Orth) {c : Ctx J K Y C} (hk : c.ok ∅) {Φ Φ' : Fam J K Y B} (s : Split c Φ) {b : ℝ} (hb : 0 ≤ b) :
    sq (∑ T, Φ T) ≤ sq (Φ' ∅) + slack c.ok b Φ Φ' ∧ sq (Φ' ∅) ≤ sq (∑ T, Φ T) + slack c.ok b Φ Φ' := by
  rw [ot Y J K C B c Φ _ s]
  have a1 : ∑ T, sq (Φ T) ≤ sq (Φ ∅) + spr Φ ^ 2 := by
    rw [spr_eq, wn_sq (fun _ => Nat.cast_nonneg _), ← add_sum_erase _ _ (mem_univ ∅)]
    refine add_le_add le_rfl ((sum_le_sum fun T hT => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      fun T _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg' _)))
    exact le_mul_of_one_le_left (sq_nonneg' _) (by exact_mod_cast card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase hT)))
  have a2 : sq (Φ ∅) ≤ ∑ T, sq (Φ T) := single_le_sum (f := fun T => sq (Φ T)) (fun T _ => sq_nonneg' _) (mem_univ ∅)
  have a3 := slack_ge (ok := c.ok) hb Φ Φ'
  have b1 := root_le (Φ ∅) (Φ' ∅)
  have b2 := root_le (Φ' ∅) (Φ ∅)
  have e : sq (Φ' ∅ - Φ ∅) = sq (Φ ∅ - Φ' ∅) := by simp only [sq, Pi.sub_apply, norm_sub_rev]
  rw [e] at b2
  have b3 : √(sq (Φ ∅ - Φ' ∅)) ≤ fn c.ok (Φ - Φ') := root_le_fn hk (Φ - Φ')
  have b4 : √(sq (Φ ∅)) ≤ nn Φ := root_le_fn trivial Φ
  have b5 : √(sq (Φ' ∅)) ≤ nn Φ' := root_le_fn trivial Φ'
  have c1 := Real.sq_sqrt (sq_nonneg' (Φ ∅))
  have c2 := Real.sq_sqrt (sq_nonneg' (Φ' ∅))
  have p1 := Real.sqrt_nonneg (sq (Φ ∅))
  have p2 := Real.sqrt_nonneg (sq (Φ' ∅))
  have p3 := mul_le_mul_of_nonneg_left (add_le_add b4 b5) (fn_nonneg c.ok (Φ - Φ'))
  have p4 := sq_nonneg (spr Φ)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (b1.trans (add_le_add le_rfl b3)) (add_nonneg p1 p2)]
  · nlinarith [mul_le_mul_of_nonneg_right (b2.trans (add_le_add le_rfl b3)) (add_nonneg p1 p2)]
end Quantum.Opened
