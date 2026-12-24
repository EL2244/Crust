import Moulin.Counted.ControlLaws
import Moulin.Counted.Lay
import MoulinMajority.Counted.Proof.Forgery.AnsCode
import MoulinMajority.Counted.Proof.Forgery.AnsLazy
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Forgery.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common Cost.Circuit Cost.Circuit.Lazy
open Cost.Data (code)
variable {a g b n w : ℕ} {low : Bool} {T t₁ t₂ t₃ : Shape} {l : ℕ → ℕ} {s₀ s₁ s₂ : ℕ}

theorem orVal_rows {t : Shape} (ht : t.value = none) : ∀ {l : List Val}, (∀ v ∈ l, Shape.orVal v t = t) →
    Shape.orVal (l.foldr pair (num 0)) (rows l.length t) = rows l.length t
  | [], _ => rfl
  | v :: l, h => by
    change Shape.both (Shape.orVal v t) (Shape.orVal (l.foldr pair (num 0)) (rows l.length t)) = .node t _
    rw [h v (by simp), orVal_rows ht fun u hu => h u (by simp [hu])]
    cases t <;> first | rfl | cases ht
theorem orVal_code {α : Type} [Data α] {t : Shape} (ht : t.value = none) (f : Fin n → α) (h : ∀ i, Shape.orVal (code (f i)) t = t) :
    Shape.orVal (code f) (rows n t) = rows n t := by
  have := orVal_rows ht (l := List.ofFn fun i => code (f i)) (List.forall_mem_ofFn_iff.2 h)
  rwa [List.length_ofFn, ← Cost.Shape.code_rows] at this
theorem orVal_matrix (A : Mat) : Shape.orVal (code A) (answer 1) = answer 1 :=
  orVal_code rfl A fun i => orVal_code rfl (A i) fun j => orVal_code rfl (A i j) fun k => by
    have : (A i j k).val.size ≤ 23 := Nat.size_le.2 ((ZMod.val_lt _).trans (by decide))
    change Shape.cell (max 23 (A i j k).val.size) _ _ = _
    rw [max_eq_left this]; rfl
theorem at_le {d e : Need} (h : d.Le' e) : ∀ i, (d.at i).Le' (e.at i) := fun i => by
  induction i generalizing d e with
  | zero => exact fst_le' h
  | succ i ih => exact ih (snd_le' h)
theorem at_up : ∀ (i : ℕ) (d : Need), (up' d).at i = up' (d.at i)
  | 0, d => up_fst d | i + 1, d => by rw [Need.at, up_snd, at_up i]; rfl
theorem squeezed_trim (u u' : Shape) (d : Need) : squeezed 1 u' (u.trim d) ≤ squeezed 1 u' d :=
  Finset.sum_le_sum fun i _ => Nat.div_le_div_right (Nat.add_le_add_right ((span_le 256 (at_le (at_le (trim_up' u (le_refl' d)) _) _)).trans
    (by rw [at_up, at_up]; exact span_up 256 _)) _)
theorem flows_pick {L : Lent} {k c c' : Code} {t p q u u' : Shape} {m : ℕ} {n n' : Need → ℕ} (h : Flows L a g k t (.cell w p q) fun _ => m)
    (h1 : Flows L a g c t u n) (h2 : Flows L a g c' t u' n') : Flows L a g (.ite k c c') t (u.join u') fun d =>
      m + n ((u.join u').trim d) + n' ((u.join u').trim d) + (u.join u').text + u'.text + w + 2 + (u.join u').reads d := by
  obtain ⟨k, e, ek, p0⟩ := h; obtain ⟨x, e1, rfl, p1⟩ := h1; obtain ⟨z, e2, rfl, p2⟩ := h2
  unfold Flows; rw [lay, Option.mem_def.1 e, Option.bind_eq_bind, Option.bind_some, ek]
  simp only [Option.mem_def.1 e1, Option.mem_def.1 e2, Option.bind_some]
  exact laid_le fun d => by
    have := p0 (.part (w + 1) .none .none); have := p1 ((x.out.join z.out).trim d); have := p2 ((x.out.join z.out).trim d)
    have := min_le_right x.out.text z.out.text
    dsimp only at *; omega
abbrev string (w : ℕ) : Shape := .cell w (.known (num 0)) (.known (num 0))
theorem string_whole : (string w).whole = w + 5 + w / 2 ^ 64 := by
  simp only [Shape.whole, Shape.reads, Shape.text, Need.cut, Val.size, Nat.size_zero, reads_known]; omega
theorem flows_ownA {x : Shape} : Flows (lends low) a g ownA (.node (.node x (string w)) T) (answer 1) fun d =>
    49006 + w + w / 2 ^ 64 + 25920 * (squeezed 1 (answer 1) d - 1) + g * (2 + w / 1088 + 2 * (squeezed 1 (answer 1) d - 1)) := by
  refine ((flows_fst.comp flows_snd).comp (c := .keep 2) (flows_called (L := lends low) (j := some 2) (lends_out (.inr (.inl rfl))))).le fun d => ?_
  have r1 : (answer 1).reads d ≤ _ := reads_matrix 0 (answer 1) d
  have := string_whole (w := w); have : (string w).size ≤ max (w + 1) 3 := le_rfl
  change 1 + _ + (24576 * squeezed 1 (answer 1) d + (answer 1).reads d) + g * (_ + max 1 (2 * squeezed 1 (answer 1) d)) + _ + 1 ≤ _
  generalize squeezed 1 (answer 1) d = p at *
  have := Nat.mul_le_mul_left g (show ((string w).size - 1) / 1088 + max 1 (2 * p) ≤ 2 + w / 1088 + 2 * (p - 1) by omega)
  omega
theorem units_matrix {u₀ u₁ p₀ : ℕ} (r : Row l 1 [s₀, s₁, s₂, u₀, u₁, 0, 0, 0, 0, 2, 1, 0, p₀, 0, 2, 0]) (ℓ p : ℕ) :
    units l a g 1 ℓ p = u₀ + u₁ * ℓ + p₀ * (p - 1) + g * (2 + ℓ / 1088 + 2 * (p - 1)) := by
  rw [r.units, if_neg (by omega), if_neg (by omega), Nat.add_zero ℓ]; ring
theorem lays_ownA (r : Row l 1 [s₀, s₁, s₂, 49066, 2, 0, 0, 0, 0, 2, 1, 0, 25920, 0, 2, 0]) : Lays l low b T ownA 1 := fun a _ g u v w => by
  obtain ⟨x, h1, -, h2⟩ := flows_ownA (low := low) (a := a) (g := g) (w := u) (T := T) (x := .known (num 10))
  refine ⟨x, h1, fun d => ?_⟩
  have := h2 d
  rw [units_matrix r, show perms 1 d = squeezed 1 (answer 1) d from rfl]
  have := Nat.mul_le_mul_left g (show 2 + u / 1088 + 2 * (squeezed 1 (answer 1) d - 1) ≤ 2 + (u + v + w) / 1088 + 2 * (squeezed 1 (answer 1) d - 1) by omega)
  beta_reduce at *; omega
theorem lays_plantA {rho : Shared.Gauss.Key} {A : Mat} (r : Row l 1 [s₀, s₁, s₂, 135362, 3, 0, 0, 0, 0, 2, 1, 0, 27264, 0, 2, 0]) :
    Lays l low b (.node t₁ (.node t₂ (.node (.known (code (rho, A))) t₃))) plantA 1 := fun a _ g u v w => by
  have down : Flows (lends low) a g planted (.node (.node (.known (num 10)) (string u)) (.node t₁ (.node t₂ (.node (.known (code (rho, A))) t₃))))
      (.known (code (rho, A))) fun _ => 7 := ((flows_snd.comp flows_snd).comp flows_snd).comp flows_fst
  have s : (code rho).size = 258 := Programs.Ans.size_fn rho
  have s' : (code rho).nat.size ≤ 258 := s ▸ Nat.le_succ _
  have eq : Flows (lends low) a g (.op .eq) (.node (string u) (.known (code rho))) (.bits 1) fun _ => 264 + u + u / 2 ^ 64 + (u + 259) / 2 ^ 64 :=
    laid_le fun d => by
      have := string_whole (w := u)
      have : (Shape.known (code rho)).whole = 258 := (Nat.zero_add _).trans s
      change 0 + (u + (code rho).nat.size + 1) / 2 ^ 64 + 1 + _ ≤ _
      dsimp only; split_ifs <;> dsimp only [Shape.left, Shape.right] <;> omega
  have test := ((flows_fst.comp flows_snd).pair (down.comp flows_left)).comp eq
  obtain ⟨x, h1, -, h2⟩ := flows_pick test (down.comp flows_right) flows_ownA
  refine ⟨x, h1, fun d => ?_⟩
  have h3 := h2 d
  beta_reduce at h3
  rw [show (Shape.known (code (rho, A)).snd).join (answer 1) = answer 1 from orVal_matrix A] at h3
  have t1 : (answer 1).text = 30793 := by
    show (rows 6 (rows 5 (rows 256 (Shape.bits 23)))).text = _
    decide +kernel
  have p1 := squeezed_trim (answer 1) (answer 1) d
  have r1 : (answer 1).reads d ≤ _ := reads_matrix 0 (answer 1) d
  rw [units_matrix r, show perms 1 d = squeezed 1 (answer 1) d from rfl]
  generalize squeezed 1 (answer 1) ((answer 1).trim d) = p' at *; generalize squeezed 1 (answer 1) d = p at *
  have := Nat.mul_le_mul_left g (show 2 + u / 1088 + 2 * (p' - 1) ≤ 2 + (u + v + w) / 1088 + 2 * (p - 1) by omega)
  omega
end MoulinMajority.Counted.Forgery.Ans
