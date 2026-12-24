import MoulinMajority.Counted.Kept.Proof.Control
open Cost Cost.Kept
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Kept.Control
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Circuit Cost.Circuit.Shape MoulinMajority.Counted.Kept.Sound Cost.Kept.Sound
open Cost.Data (code)
open Cost.Kept (Table poly)
variable {a g : ℕ} {E : Library} {φ : Shape} {s : Val}

def passes (c : Code) : Reduction := answers (.comp c (.comp .snd .fst))
def calls : Set (Val × ℕ × ℕ × ℕ) := {u | ∃ p z, z ≠ 0 ∧ u = (pair p (num z), 0, 0, z)}
def forward : Chain := ⟨⟨.pair (.num 0) (.pair (.comp .snd .fst) (.num 0)),
  .comp (.keep 16) (.pair (.num 0) (.comp .snd (.comp .snd (.comp .snd .fst)))), 1, 1⟩, .num 0⟩
theorem forward_kept {C : _root_.Cost.Kept.Chain} (h : C.step = forward.step) (z : ℕ) :
    ∀ m, ∃ Λ, C.kept E (fun _ => none) z (num 0) m = some (num 0, Λ) ∧ Λ 0 = z % 2 ^ (1088 * m)
  | 0 => ⟨0, rfl, by simp [Nat.mod_one]⟩
  | m + 1 => by
    obtain ⟨Λ, e, l⟩ := forward_kept h z m
    refine ⟨_, by rw [Chain.kept, e, h]; rfl, ?_⟩
    show Λ 0 + 2 ^ (1088 * m) * (z / 2 ^ (1088 * m) % 2 ^ 1088 % 2 ^ 1088) = _
    rw [l, Nat.mod_mod, Nat.mul_succ, pow_add, Nat.mod_mul]
theorem forward_chained : Chained true a g E forward (fun _ => True) (passes .ask) φ calls (g + 1620)
    (fun k _ d => k + 3300 + (bits 2049).reads d + g * ((k + 4) / 1088 + max 1 (squeezed 0 (bits 2049) d))) s := by
  refine ⟨_, rfl, fun _ => known (num 0), rfl, fun m => ⟨show 1 ≤ 1200 by decide, _, rfl, rfl, show 7 + 0 + 1 * (g + 1600) ≤ _ by omega⟩, ?_⟩
  rintro v x y z' ⟨p, z, z0, e⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ : v = pair p (num z) ∧ x = 0 ∧ y = 0 ∧ z = z' := by cases e; exact ⟨rfl, rfl, rfl, rfl⟩
  intro m ℓ _
  refine ⟨?_, fun w _ => ?_⟩
  · obtain ⟨k, e⟩ : ∃ k, (top z).size = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (top_pos z0)).symm⟩
    have := top_le z
    rw [show top 0 = 0 from rfl, Nat.size_zero, e]
    refine ⟨_, rfl, fun d => ?_⟩
    have q : g * ((1 + max (k + 1 + 1) 3 + 1 - 1) / 1088 + max 1 (squeezed 0 (bits 2049) d)) ≤
      g * ((0 + 0 + (k + 1) + 4) / 1088 + max 1 (squeezed 0 (bits 2049) d)) := Nat.mul_le_mul_left _ (by omega)
    cases d
    · show 1 + 11 + 0 ≤ _; beta_reduce; omega
    all_goals
      show 1 + 11 + ((0 + (k + 1 + 1 + 0 + 0 + 1) + 1 + (1 + (1 + 1 + 1 + (k + 1) / 2 ^ 64) + 1) + ((bits 2049).reads _ + 3200) +
        g * ((1 + max (k + 1 + 1) 3 + 1 - 1) / 1088 + max 1 (squeezed 0 (bits 2049) _))) + 0) ≤ _
      beta_reduce; omega
  · obtain ⟨Λ, e, l⟩ := forward_kept (E := E) (C := forward.toChain) rfl z m
    refine ⟨_, e, ?_⟩
    simp only [forward, passes, value_comp, value_pair, value_num, value_fst, value_snd, value_keep, value_ask, Option.bind_some, Option.map_some]
    refine ((lane_calls (top_ne z0) 0 (q := num 0)).1).trans ?_
    rw [l, low_top]; rfl
def keyed (y z : Code) : Code := .pair (.pair (.num 0) (.pair (.num 0) (.pair y z))) (.num 8)
theorem own_chained {below : Bool} : Chained below a g E
    ⟨⟨forward.step, .comp (.keep 18) (.pair (.num 0) (.comp (keyed (.comp .fst .snd) (.comp .snd .snd)) (.comp .snd .fst))), 0, 1⟩, .num 0⟩
    (fun _ => True) (answers (.comp (.keep 1) (.comp (keyed .fst .snd) (.comp .snd .fst)))) φ
    {u | ∃ p y z, y ≠ 0 ∧ z ≠ 0 ∧ u = (pair p (pair (num y) (num z)), 0, y, z)} (g + 1620)
    (fun k _ d => k + 3300 + (bits 8).reads d + g * ((k + 20) / 1088 + 1)) s := by
  refine ⟨_, rfl, fun _ => known (num 0), rfl, fun m => ⟨show 1 ≤ 1200 by decide, _, rfl, rfl, show 7 + 0 + 1 * (g + 1600) ≤ _ by omega⟩, ?_⟩
  rintro v x y' z' ⟨p, y, z, y0, z0, e⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ : v = pair p (pair (num y) (num z)) ∧ x = 0 ∧ y = y' ∧ z = z' := by cases e; exact ⟨rfl, rfl, rfl, rfl⟩
  intro m ℓ _
  refine ⟨?_, fun w _ => ?_⟩
  · obtain ⟨k, e⟩ : ∃ k, (top z).size = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (top_pos z0)).symm⟩
    obtain ⟨j, e'⟩ : ∃ k, (top y).size = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (top_pos y0)).symm⟩
    have := top_le z; have := top_le y
    rw [show top 0 = 0 from rfl, Nat.size_zero, e, e']
    let t := node (known (num 0)) (node (node (known (num 0)) (node (known (num 0)) (node (bits (j + 1)) (bits (k + 1))))) (known (num 8)))
    have o : (lanes below a 0 1 (known (num 0))).out (some 18) t = some (bits 8) := by
      refine (if_pos (.inr ⟨0, by simp, rfl⟩)).trans ?_
      exact Forgery.Witness.gives.2.1 below (known (num 0)) 8 (by norm_num)
    have c : lay (lanes below a 0 1 (known (num 0))) a g (.keep 18) t = laid (bits 8) 0 fun d =>
        (t.whole + ((bits 8).reads d + 3200) + g * ((t.size - 1) / 1088 + max 1 (squeezed 0 (bits 8) d)), .all) := by
      show Option.bind _ _ = _; rw [o]; rfl
    have w : t.whole ≤ j + k + 40 ∧ t.size ≤ j + k + 20 := by
      simp only [t, Shape.whole, bits, Shape.reads, Shape.text, Shape.size, Need.fst, Need.snd, Need.cut, Val.size, show Nat.size 8 = 4 from rfl, Nat.size_zero]; omega
    obtain ⟨x, hx, ox, px, bx⟩ : ∃ x, lay (lanes below a 0 1 (known (num 0))) a g (.pair (.num 0) (.comp (keyed (.comp .fst .snd) (.comp .snd .snd))
        (.comp .snd .fst))) (node (node (known ℓ) (node (bits 0) (node (bits (j + 1)) (bits (k + 1))))) (node (known (num 0)) (φ.fill s))) = some x ∧
        x.out = t ∧ x.pre ≤ 30 ∧ (x.back .all).1 = 0 := ⟨_, rfl, rfl, show 19 ≤ 30 by decide, rfl⟩
    show ∃ r ∈ lay (lanes below a 0 1 (known (num 0))) a g (.comp _ _) _, _
    rw [lay, Option.bind_eq_bind, hx, Option.bind_some, ox, c]
    refine ⟨_, rfl, fun d => ?_⟩
    have q : max 1 (squeezed 0 (bits 8) d) = 1 := by
      have : d.cut 9 ≤ 9 := by cases d <;> simp [Need.cut]
      show max 1 ((d.cut 9 + 1086) / 1088) = 1; omega
    have := Nat.mul_le_mul_left g (show (t.size - 1) / 1088 + 1 ≤ (0 + (j + 1) + (k + 1) + 20) / 1088 + 1 by omega)
    cases d
    · show 1 + (x.pre + 1 + 1) + 0 ≤ _; beta_reduce; omega
    all_goals
      show 1 + (x.pre + 1 + 1) + ((t.whole + ((bits 8).reads _ + 3200) + g * ((t.size - 1) / 1088 + max 1 (squeezed 0 (bits 8) _))) +
        (x.back .all).1) ≤ _
      rw [q]; beta_reduce; omega
  · obtain ⟨Λ, e, l⟩ := forward_kept (E := E) (C := ⟨forward.step, .comp (.keep 18) (.pair (.num 0)
      (.comp (keyed (.comp .fst .snd) (.comp .snd .snd)) (.comp .snd .fst))), 0, 1⟩) rfl z m
    refine ⟨_, e, ?_⟩
    simp only [keyed, value_comp, value_pair, value_num, value_fst, value_snd, value_keep, Option.bind_some, Option.map_some]
    show (grown 0 y (Λ 0 / 2 ^ (1088 * 0)) m (pair (num 0) (pair (num 0) (pair (num (top y)) (num (top z)))))).bind _ = _
    simp only [grown, headed_top, headed_short (show Nat.size 0 ≤ 1088 by decide), stacked_num (top_ne z0), Nat.mul_zero, pow_zero, Nat.div_one, l, m,
      low_top, Option.bind_eq_bind, Option.bind_some]
    rfl
theorem forgets_blocks {n n'} : ¬ Chained true a g E { forward with fin := .comp .ask (.comp .snd (.comp .snd (.comp .snd .fst))) }
    (fun _ => True) (passes .ask) φ calls n n' s := by
  rintro ⟨_, -, _, -, -, h⟩
  have b : blocks (2 ^ 1088) = 1 := by rw [blocks, Nat.size_pow]
  obtain ⟨u, -, e⟩ := (h _ 0 0 (2 ^ 1088) ⟨num 0, _, by positivity, rfl⟩ (by rw [b]; exact Nat.succ_ne_zero _)).2
    (Sum.elim some fun _ => none) trivial
  simp only [passes, value_comp, value_fst, value_snd, value_ask, Option.bind_some] at e
  have e : top (2 ^ 1088) = 2 ^ 1088 := Val.num.inj (Option.some.inj e)
  have := top_le (2 ^ 1088)
  rw [e, Nat.size_pow] at this; omega
theorem forward_picked {below : Bool} : Picked below a g E ⟨⟨.id, .comp (.keep 15) .fst, 0, 0⟩, .id⟩ (fun _ => True) (passes (.keep 2)) φ calls
    (fun d => 300 + 24576 * perms d + (rows 256 (bits 23)).reads d + g * max 1 (2 * perms d)) s := by
  refine ⟨⟨_, rfl, fun d => ?_⟩, ?_⟩
  · have w : (node (node (bits 3) (bits 3)) (bits 257)).whole ≤ 290 := by decide
    have s : ((node (node (bits 3) (bits 3)) (bits 257)).size - 1) / 1088 = 0 := by decide
    generalize e : rows 256 (bits 23) = u
    have f (d : Need) : (node (node (bits 3) (bits 3)) (bits 257)).whole + (24576 * perms d + u.reads d) +
        g * (((node (node (bits 3) (bits 3)) (bits 257)).size - 1) / 1088 + max 1 (2 * perms d)) + 3 ≤
        300 + 24576 * perms d + u.reads d + g * max 1 (2 * perms d) := by rw [s, Nat.zero_add]; omega
    subst e
    cases d
    · exact le_trans (show 3 ≤ 300 by decide) (by dsimp only; omega)
    all_goals exact le_trans (Nat.add_comm ..).le (f _)
  · rintro w - v x y z ⟨p, z', -, e⟩ i
    obtain ⟨rfl, rfl⟩ : v = pair p (num z') ∧ z' = z := by cases e; exact ⟨rfl, rfl⟩
    simp only [passes, value_comp, value_fst, value_snd, value_keep, Option.bind_some]
    rfl
end MoulinMajority.Counted.Kept.Control
