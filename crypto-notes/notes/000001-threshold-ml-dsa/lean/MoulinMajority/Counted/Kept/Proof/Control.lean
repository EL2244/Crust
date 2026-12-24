import Moulin.Counted.AnsListFold
import Moulin.Counted.Kept.ControlCheat
import MoulinMajority.Counted.Kept.Proof.Carry
import MoulinMajority.Counted.Kept.Proof.Form
import MoulinMajority.Counted.Kept.Proof.SoundFit
open Cost Cost.Kept MoulinMajority.Counted.Forgery MoulinMajority.Counted.Kept.Base
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Kept.Control
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Circuit Cost.Circuit.Shape MoulinMajority.Counted.Kept.Sound
open Cost.Data (code)
open Cost.Kept (Table value poly Truly)
variable {below : Bool} {a g b r m n x y z u v : ℕ} {E : Library} {w : Kept.Table} {Λ : ℕ → ℕ} {τ t c : Shape} {T k p q : Val}

abbrev low (x : ℕ) : ℕ := x % 2 ^ (1088 * blocks x)
theorem lane_drop {L : ℕ} (h : L < 2 ^ (1088 * m)) (i : ℕ) : L / 2 ^ (1088 * i) < 2 ^ (1088 * (m - i)) :=
  Nat.div_lt_of_lt_mul (h.trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)))
theorem headed_key (h : headed x u = some k) : ∃ r, k = num r ∧ blocks r = blocks x ∧ low r = low x ∧ top r = u := by
  simp only [headed] at h
  split_ifs at h with e
  have l : x % 2 ^ (1088 * blocks x) < 2 ^ (1088 * blocks x) := Nat.mod_lt _ (by positivity)
  refine ⟨_, (Option.some.inj h).symm, e, ?_, ?_⟩
  · rw [low, e, Nat.add_mul_mod_self_left, Nat.mod_mod]
  · rw [top, e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt l, Nat.zero_add]
theorem grown_key {L : ℕ} (l : L < 2 ^ (1088 * n)) (h : grown x y L n (pair p (pair (num u) (pair (num v) (num z)))) = some k) :
    ∃ x' y' z', k = pair p (pair (num x') (pair (num y') (num z'))) ∧ (blocks x' = blocks x ∧ low x' = low x ∧ top x' = u) ∧
      (blocks y' = blocks y ∧ low y' = low y ∧ top y' = v) ∧ z' % 2 ^ (1088 * n) = L ∧ z' / 2 ^ (1088 * n) = z := by
  simp only [grown, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, h₁, _, h₂, _, h₃, rfl⟩ := h
  obtain ⟨x', rfl, e₁⟩ := headed_key h₁; obtain ⟨y', rfl, e₂⟩ := headed_key h₂
  have z0 : z ≠ 0 := fun e => by simp [e, stacked] at h₃
  rw [stacked_num z0] at h₃
  exact ⟨x', y', _, by rw [← Option.some.inj h₃], e₁, e₂, (lane_key l z0).1, (lane_key l z0).2.1⟩
theorem lane_calls (h : z ≠ 0) (i : ℕ) : through T 0 0 b m Λ w (.inr (16, pair (num i) (num z))) = w (.inl (num (Λ i + 2 ^ (1088 * m) * z))) ∧
    through T 0 0 b m Λ w (.inr (18, pair (num i) (pair (num z) q))) =
      w (.inr (1, pair (num (Λ i / 2 ^ (1088 * (i - b)) + 2 ^ (1088 * (m - (i - b))) * z)) q)) := by
  constructor
  · show (stacked (Λ i) m (num z)).bind _ = _; rw [stacked_num h]; rfl
  · show (grown 0 0 _ _ (num z)).bind _ = _
    rw [grown, if_pos (show blocks 0 + blocks 0 = 0 from rfl), stacked_num h]; rfl; nofun
def order (x y z : ℕ) : ℕ := low y + 2 ^ (1088 * blocks y) * (low x + 2 ^ (1088 * blocks x) * z)
theorem layout_inj {x' y' z' : ℕ} (h : order x y z = order x' y' z') (e : top x = top x' ∧ top y = top y')
    (e' : blocks x = blocks x' ∧ blocks y = blocks y') : x = x' ∧ y = y' ∧ z = z' := by
  have cut {k l l' s s' : ℕ} (a : l < 2 ^ k) (a' : l' < 2 ^ k) (h : l + 2 ^ k * s = l' + 2 ^ k * s') : l = l' ∧ s = s' := by
    have := congrArg (· % 2 ^ k) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt a'] at this
    exact ⟨this, Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel (this ▸ h))⟩
  have lt (x : ℕ) : low x < 2 ^ (1088 * blocks x) := Nat.mod_lt _ (by positivity)
  unfold order at h
  rw [← e'.1, ← e'.2] at h
  obtain ⟨a, h⟩ := cut (lt y) (e'.2 ▸ lt y') h
  obtain ⟨a', h⟩ := cut (lt x) (e'.1 ▸ lt x') h
  exact ⟨by rw [← low_top x, ← low_top x', ← e.1, ← e'.1]; exact congrArg (· + _) (a'.trans (by rw [low, e'.1])),
    by rw [← low_top y, ← low_top y', ← e.2, ← e'.2]; exact congrArg (· + _) (a.trans (by rw [low, e'.2])), h⟩
def layout (k : Val × ℕ × ℕ × ℕ) : ℕ × Val × ℕ × ℕ × ℕ × ℕ := (order k.2.1 k.2.2.1 k.2.2.2, k.1, top k.2.1, top k.2.2.1, blocks k.2.1, blocks k.2.2.1)
theorem layout_one : Function.Injective layout := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by
  simp only [layout, Prod.mk.injEq] at e
  obtain ⟨h, rfl, a, b, c⟩ := e
  obtain ⟨rfl, rfl, rfl⟩ := layout_inj h ⟨a, b⟩ c; rfl
theorem layout_prefix {L : ℕ} (l : L < 2 ^ (1088 * n)) (h : grown x y L n (pair p (pair (num u) (pair (num v) (num z)))) = some k) :
    ∃ x' y' z', k = pair p (pair (num x') (pair (num y') (num z'))) ∧ order x y L < 2 ^ (1088 * (blocks y + blocks x + n)) ∧
      (layout (p, x', y', z')).1 = order x y L + 2 ^ (1088 * (blocks y + blocks x + n)) * z := by
  obtain ⟨x', y', z', e, ⟨b, a, -⟩, ⟨b', a', -⟩, c, c'⟩ := grown_key l h
  have up {i j s t : ℕ} (a : s < 2 ^ i) (b : t < 2 ^ j) : s + 2 ^ i * t < 2 ^ (i + j) := by
    have := Nat.mul_le_mul_left (2 ^ i) (Nat.succ_le_of_lt b); rw [Nat.mul_succ] at this; rw [pow_add]; omega
  refine ⟨x', y', z', e, ?_, ?_⟩
  · rw [Nat.add_assoc, Nat.mul_add, Nat.mul_add]
    exact up (Nat.mod_lt _ (by positivity)) (up (Nat.mod_lt _ (by positivity)) l)
  · show order x' y' z' = _
    rw [order, order, a, a', b, b', ← Nat.mod_add_div z' (2 ^ (1088 * n)), c, c', Nat.mul_add 1088, Nat.mul_add 1088, pow_add, pow_add]; ring
theorem layout_counts : order (2 ^ 1088) 1 1 = order 1 (2 ^ 1088) 1 ∧ top (2 ^ 1088) = top 1 := by
  have e : blocks (2 ^ 1088) = 1 := by rw [blocks, Nat.size_pow]
  have e' : blocks 1 = 0 := by decide
  simp only [order, low, top, e, e', Nat.mul_one, Nat.mul_zero, pow_zero, Nat.mod_self, Nat.zero_add, Nat.one_mul, Nat.div_one, true_and]
  exact Nat.div_self (by positivity)
theorem strings_eq {G : Setup} (s s' s'' : Bytes) (ρ : Shared.Gauss.Key) : let N (s : Bytes) := (code s).nat
    strings (.h s : Call G) = (0, 0, N s) ∧ strings (.hash s : Call G) = (0, 0, N s) ∧ strings (.a ρ : Call G) = (0, 0, (code ρ).nat) ∧
    strings (.g s s' : Call G) = (0, N s, N s') ∧ strings (.prf s s' s'' : Call G) = (N s, N s', N s'') := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem no_keep {j : ℕ} (h : ∀ u, (lanes below a b r τ).out (some j) t ≠ some u) : lay (lanes below a b r τ) a g (.keep j) t = none := by
  cases e : (lanes below a b r τ).out (some j) t with
  | none => show Option.bind _ _ = none; rw [e]; rfl
  | some u => exact (h u e).elim
theorem own_known (h : Sound.Own b r (known (num n))) : b ≤ n ∧ n < r := by
  obtain ⟨h, -⟩ | ⟨i, l, h⟩ := h
  · cases h
  · cases h; exact Finset.mem_Ico.1 l
theorem lane_named {j : ℕ} (hj : 16 ≤ j) (h : ¬ (n < r ∧ if j = 16 then below ∧ n < b else b ≤ n)) :
    lay (lanes below a b r τ) a g (.keep j) (node (known (num n)) t) = none := no_keep fun u e => h <| by
  obtain ⟨e, -⟩ | ⟨_, _, e, e', c, l, -⟩ | ⟨_, _, _, e, e', -, o, -⟩ | ⟨_, _, e, e', o, -⟩ | ⟨e | e | ⟨e, -⟩, -⟩ := lanes_cases e <;> cases e
  any_goals omega
  · cases e'; exact ⟨by omega, by rw [if_pos rfl]; exact ⟨c, by omega⟩⟩
  all_goals cases e'; exact ⟨(own_known o).2, (own_known o).1⟩
theorem lane_wired {j i : ℕ} {p q : Shape} (hj : 16 ≤ j) (h : ¬ (j ≠ 16 ∧ Shape.cell i p q = bits 1 ∧ b = 0 ∧ r = 2)) :
    lay (lanes below a b r τ) a g (.keep j) (node (Shape.cell i p q) t) = none := no_keep fun u e => h <| by
  obtain ⟨e, -⟩ | ⟨_, _, e, e', -⟩ | ⟨_, _, _, e, e', -, o, -⟩ | ⟨_, _, e, e', o, -⟩ | ⟨e | e | ⟨e, -⟩, -⟩ := lanes_cases e <;> cases e
  any_goals omega
  · cases e'
  all_goals cases e'; obtain o | ⟨_, -, o⟩ := o; exacts [⟨by decide, o⟩, nomatch o]
theorem step_no_call (j : ℕ) : lay bare a g .ask t = none ∧ lay bare a g (.keep j) t = none := ⟨rfl, rfl⟩
theorem wrong_blocks (L : ℕ) : (blocks x ≠ 0 → headed x 0 = none) ∧ (1088 < u.size → headed x u = none) ∧
    (blocks x + blocks y ≠ 0 → grown x y L n (num z) = none) ∧ stacked L n (num 0) = none := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => by rw [grown, if_neg h]; nofun, rfl⟩ <;>
    refine Option.eq_none_iff_forall_ne_some.2 fun k e => ?_ <;> obtain ⟨r, -, e, -, e'⟩ := headed_key e
  · rcases Nat.eq_zero_or_pos r with rfl | l
    exacts [h e.symm, top_ne l.ne' e']
  · have := top_le r; rw [e'] at this; omega
theorem read_short {o : Val} (h : through T x y b m Λ w (.inr (17, k)) = some o) : ∃ k' : Val, k'.size ≤ keyBits ∧ o = T.get k'.path := by
  obtain ⟨k', e, rfl⟩ := Option.map_eq_some_iff.1 (show Option.map (fun k : Val => T.get k.path) _ = some o from h)
  exact ⟨k', of_decide_eq_true (Option.filter_eq_some_iff.1 e).2, rfl⟩
theorem read_narrow (h : ∀ T u, τ = Shape.table T u → u.width < 1088) : lay (lanes below a b r τ) a g (.keep 17) t = none :=
  no_keep fun u e => by
    obtain ⟨e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, _, -, -, e, -, l⟩ | ⟨_, _, e, -⟩ | ⟨e | e | ⟨e, -⟩, -⟩ := lanes_cases e
    all_goals first | exact (h _ _ e).not_ge l | cases e
theorem no_code {ρ : ℕ} (H : Kept.Truly E (fun _ : Bytes => Out) ρ w) : through T x y b m Λ w (.inl (pair p q)) = none ∧
    through T x y b m Λ w (.inr (16, pair k (pair p q))) = none := by
  have z (p q : Val) : w (.inl (pair p q)) = none := Option.eq_none_iff_forall_ne_some.2 fun o h => by
    obtain ⟨_, -, c, -⟩ := H.2 _ o h; cases c
  refine ⟨z p q, show (stacked _ m (pair p q)).bind _ = none from ?_⟩
  rw [stacked]; cases stacked _ m q; exacts [rfl, z ..]
open Cost.Flat Cost.Kept.Control in
theorem cheat_void {ρ : ℕ} (H : Kept.Truly E (fun _ : Bytes => Out) ρ w) (R : Code) (s : Val) :
    Kept.value E (through T x y b m Λ w) (cheat R) (pair (num n) s) = none := by
  have F : To' E (pair (num n) s) .fst (num n) 1 := .now rfl
  have Z := F.sub F
  rw [Nat.sub_self] at Z
  obtain ⟨j, -, e⟩ := (To'.lit 0).pair (Z.no (f := .pair (.num 0) (.pair (.num 1) (.num 0))) (.lit 0))
  rw [Kept.value, cheat, run, run, run, keyB, e]
  change Option.map _ ((through T x y b m Λ w (.inl (pair (num 0) (num 0)))).bind _) = none
  rw [(no_code (k := num 0) H).1]; rfl

theorem nested_refused : let c := Shape.cell 1000 (bits 1000) (known (num 0)); c.size ≤ 1200 ∧ ¬ c.whole ≤ 1200 := by decide

theorem lane_pays {j : ℕ} {l : Laid} {d : Need} (hj : 16 ≤ j) (h : lay (lanes below a b r τ) a g (.keep j) t = some l) (o : l.out.value = none)
    (hd : d ≠ .none) : t.whole + 3200 + g * ((t.size - 1) / 1088 + 1) + (if j = 17 then (640 + l.out.reads d + 2 * a) * a else l.out.reads d) ≤
      (l.back d).1 := by
  obtain ⟨u, e, h⟩ := lay_call h
  obtain rfl := Option.some.inj h
  have f : 3200 + (if j = 17 then (640 + u.reads d + 2 * a) * a else u.reads d) ≤ (lanes below a b r τ).fee (some j) t u d := by
    obtain ⟨e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨e | e | ⟨e, -⟩, -⟩ := lanes_cases e <;> cases e
    any_goals omega
    all_goals exact (Nat.add_comm ..).le
  have := Nat.mul_le_mul_left g (Nat.add_le_add_left (le_max_left 1 ((lanes below a b r τ).squeeze (some j) t u d)) ((t.size - 1) / 1088))
  dsimp only at o ⊢
  rw [o]; cases d; exact (hd rfl).elim
  all_goals dsimp only; omega
end MoulinMajority.Counted.Kept.Control
