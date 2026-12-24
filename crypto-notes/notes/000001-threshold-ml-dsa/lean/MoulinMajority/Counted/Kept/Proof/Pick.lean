import Moulin.Counted.Fits
import Moulin.Counted.Form
import Moulin.Counted.Kept.SoundValue
import MoulinMajority.Counted.Kept.Proof.Form
import MoulinMajority.Counted.Proof.Forgery.AnsLayMat
import MoulinMajority.Counted.Proof.Programs.AnsPick
open Cost Cost.Circuit.Lazy Shared.Gauss MoulinMajority.Counted.Forgery
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Kept
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val Cost.Circuit Cost.Kept.Sound
open Cost.Circuit.Shape (known node bits)
open Cost.Data (code)
open Cost.Kept (Table value poly perms)
open MoulinMajority.Counted.Programs.Ans (dispatch)
open MoulinMajority.Counted.Forgery.Ans (ownA plantA)

namespace Pick
def hops : ℕ → Code → Code | 0, c => c | k + 1, c => .comp .snd (hops k c)
def planted (n : ℕ) : Code := .comp .fst (hops (n % 5) (.comp .fst (hops (n / 5) (.comp .snd .snd))))
def picks : ℕ → Code
  | 0 => .comp (.keep 15) (.comp .fst .snd)
  | n + 1 => .ite (ap .eq .fst (.pair (.num 1) (.pair (.num (n / 5)) (.num (n % 5))))) (planted n) (picks n)
def ready : Code :=
  .pair (.pair (ap .eq (.comp .snd .fst) (.comp .fst Ans.planted)) (.comp .fst .fst)) (.pair .fst (.comp .snd Ans.planted))
end Pick
def chainOwnA : Chain := ⟨⟨.id, .comp (.keep 15) .fst, 0, 0⟩, .num 0⟩
def chainPlantA : Chain := ⟨⟨.id, .comp (Pick.picks 30) Pick.ready, 0, 0⟩, .num 0⟩
theorem size_ownA : chainOwnA.size ≤ 16 := by decide +kernel
theorem size_plantA : chainPlantA.size ≤ 1200 := by decide +kernel
namespace Pick
variable {L : Lent} {low : Bool} {ρ a g m : ℕ} {c : Code} {T : Shape} {v : Val} {E : Library} {w : Kept.Table}
abbrev one : Shape := rows 256 (Shape.bits 23)
abbrev spot : Shape := node (Shape.bits 3) (Shape.bits 3)
theorem flows_hops (h : Flows L a g c T (known v) fun _ => m) : ∀ k, Flows L a g (hops k c) T (known (snd^[k] v)) fun _ => m + 2 * k
  | 0 => h
  | k + 1 => Function.iterate_succ_apply' snd k v ▸ ((flows_hops h k).comp flows_right).le fun _ => by omega
theorem orVal_rows : ∀ {n : ℕ} {v : Val}, (rows n (Shape.bits 23)).Holds v → Shape.orVal v (rows n (Shape.bits 23)) = rows n (Shape.bits 23)
  | 0, _, h => by obtain rfl : _ = Val.num 0 := h; rfl
  | _ + 1, .num _, h => h.elim
  | n + 1, .pair x y, h => by
    change Shape.both (Shape.orVal x (Shape.bits 23)) (Shape.orVal y (rows n (Shape.bits 23))) = node _ _
    rw [orVal_rows h.2, show Shape.orVal x (Shape.bits 23) = Shape.bits 23 from ?_]; · rfl
    rcases x with k | ⟨p, q⟩
    · have e : max 23 k.size = 23 := max_eq_left (bits_iff'.1 h.1)
      exact (show Shape.orVal (Val.num k) (.cell 23 nought' nought') = .cell (max 23 k.size) nought' nought' by rw [Shape.orVal]; rfl).trans (by rw [e]; rfl)
    · obtain ⟨⟨rfl, rfl⟩, -⟩ := h; rfl
theorem perms_trim (u : Shape) (d : Need) : Kept.perms (u.trim d) ≤ Kept.perms d :=
  Nat.div_le_div_right (Nat.add_le_add_right ((Lazy.span_le 256 (trim_up' u (le_refl' d))).trans (Lazy.span_up 256 _)) _)
theorem reads_one (d : Need) : one.reads d ≤ 768 + 1344 * Kept.perms d := by
  have := reads_list (k := 24) (w := 23) (e := 3) (by omega) le_rfl (.inl (by omega)) 256 d
  unfold Kept.perms one; omega
theorem flows_picks {A : Val} (hA : (Circuit.answer ρ 1).Holds A) : ∀ n ≤ 30, Flows (lanes low a 0 0 (Shape.bits 0)) a g (picks n)
    (node (node (Shape.bits 1) spot) (node (node spot (Shape.bits 257)) (known A))) one
    fun d => 1055 + 25920 * Kept.perms d + g * max 1 (2 * Kept.perms d) + n * (2893 + 1344 * Kept.perms d)
  | 0, _ => ((flows_snd.comp flows_fst).comp (c := .keep 15) (flows_called (j := some 15) rfl)).le fun d => by
    have := reads_one d
    change 1 + 282 + (24576 * Kept.perms d + one.reads d) + g * (0 + max 1 (2 * Kept.perms d)) + 3 + 1 ≤ _
    rw [Nat.zero_add]; omega
  | n + 1, h => by
    have s1 : (n / 5).size ≤ 3 := Nat.size_le.2 (by omega)
    have s2 : (n % 5).size ≤ 3 := Nat.size_le.2 (by omega)
    have eq : Flows (lanes low a 0 0 (Shape.bits 0)) a g (.op .eq) (node (node (Shape.bits 1) spot) (known (pair (Val.num 1) (pair (Val.num (n / 5)) (Val.num (n % 5))))))
        (Shape.bits 1) fun _ => 39 := laid_le fun d => by
      change 0 + (0 + 0 + 1) / 2 ^ 64 + 1 + _ ≤ _
      dsimp only; split_ifs
      · omega
      · change _ + (26 + (0 + (Nat.size 1 + 1 + ((n / 5).size + 1 + ((n % 5).size + 1) + 1) + 1))) ≤ _
        rw [Nat.size_one]; omega
    have test := (flows_fst (u := node (Shape.bits 1) spot) (u' := node (node spot (Shape.bits 257)) (known A)) |>.pair ((flows_num 1).pair ((flows_num (n / 5)).pair (flows_num (n % 5))))).comp eq
    have leaf := (flows_hops ((flows_hops ((flows_snd (L := lanes low a 0 0 (Shape.bits 0)) (a := a) (g := g) (u := node (Shape.bits 1) spot)).comp
      (flows_snd (u := node spot (Shape.bits 257)) (u' := known A))) (n / 5)).comp flows_left) (n % 5)).comp flows_left
    have j : (known (snd^[n % 5] (snd^[n / 5] A).fst).fst).join one = one :=
      orVal_rows (rows_at (n := 5) (rows_at (n := 6) hA (by omega)) (by omega))
    have all := Ans.flows_pick test leaf (flows_picks hA n (by omega))
    rw [j] at all
    refine all.le fun d => ?_
    have t : one.text = 1025 := by decide +kernel
    have := perms_trim one d; have := reads_one d
    have := Nat.mul_le_mul_left g (show max 1 (2 * Kept.perms (one.trim d)) ≤ max 1 (2 * Kept.perms d) by omega)
    have := Nat.mul_le_mul_left n (show 2893 + 1344 * Kept.perms (one.trim d) ≤ 2893 + 1344 * Kept.perms d by omega)
    rw [t, Nat.add_one_mul n]; omega
theorem value_hops : ∀ k, value E w (hops k c) v = (value E w c v).map snd^[k]
  | 0 => by simp [hops]
  | k + 1 => by
    rw [hops, value_comp, value_hops k]
    rcases value E w c v with _ | x
    exacts [rfl, congrArg some (Function.iterate_succ_apply' snd k x).symm]
theorem value_picks {f r k : ℕ} (hk : k < 5) (key A : Val) : ∀ n, value E w (picks n) (pair (pair (Val.num f) (pair (Val.num r) (Val.num k))) (pair key A)) =
    if f = 1 ∧ 5 * r + k < n then some (snd^[k] (snd^[r] A).fst).fst else w (.inr (15, key))
  | 0 => by rw [if_neg (by omega), picks, value_comp]; exact value_keep 15
  | n + 1 => by
    simp only [picks, planted, value_ite, value_comp, value_pair, value_fst, value_snd, value_num, value_op, value_hops, value_picks hk key A n,
      Option.bind_some, Option.map_some, Op.run, fst_pair, snd_pair, pair.injEq, num.injEq]
    by_cases e : f = 1 ∧ r = n / 5 ∧ k = n % 5
    · rw [if_pos e, if_neg (by omega), if_pos (by omega), ← e.2.1, ← e.2.2]
    · rw [if_neg e, if_pos rfl]
      exact if_congr (by omega) rfl rfl
theorem seed {G : Setup} {v : Val} {x y z : ℕ} (h : (v, x, y, z) ∈ callsOf G 1) : ∃ rho : Key, v = pair (Val.num 10) (code rho) ∧ Val.num z = code rho := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨rho, rfl⟩ : ∃ rho, u = .a rho := by cases u <;> first | exact ⟨_, rfl⟩ | cases hu
  cases e
  exact ⟨rho, rfl, rfl⟩
theorem value_kind {a₀ a₁ a₂ a₃ a₄ : Code} (s t : Val) :
    value E w (dispatch a₀ a₁ a₂ a₃ a₄) (pair (pair (Val.num 10) s) t) = value E w a₁ (pair (pair (Val.num 10) s) t) := by
  simp [value_ite, value_comp, value_pair, value_fst, value_num, value_op, Op.run, fst_pair, snd_pair, Val.nat]
theorem ends_le {c : ℕ → ℕ} {t : List ℕ} {e₀ e₁ : ℕ} (r : Row c 1 t [e₀ + e₁, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, e₁, 0, 2]) (p : ℕ) :
    e₀ + e₁ * p + g * max 1 (2 * p) ≤ ends c a g 1 257 257 p := by
  have e : ends c a g 1 257 257 p = e₀ + e₁ * (1 + (p - 1)) + g * (2 + 2 * (p - 1)) := by
    rw [r.ends, if_neg (by omega), if_neg (by omega)]; ring
  rw [e]; gcongr <;> omega
end Pick
open MoulinMajority.Counted.Kept.Pick Moulin.Proof.Pick
variable {G : Setup} {E : Library} {c : ℕ → ℕ} {b : ℕ} {low : Bool} {t : List ℕ} {a₀ a₂ a₃ a₄ : Code}
theorem serves_ownA {φ : Shape} {v : Val} (r : Row c 1 t [26973, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 25920, 0, 2]) :
    Serves G E c b low 1 chainOwnA (dispatch a₀ ownA a₂ a₃ a₄) φ v := by
  intro a _ g
  rw [if_pos rfl]
  refine ⟨?_, fun w _ u x y z hu i => ?_⟩
  · obtain ⟨x, h1, -, h2⟩ := (flows_fst (L := lanes low a 0 0 (Shape.bits 0)) (a := a) (g := g) (u := node Pick.spot (Shape.bits 257)) (u' := φ.fill v)).comp
      (c := .keep 15) (flows_called (j := some 15) rfl)
    refine ⟨x, h1, fun d => (h2 d).trans (le_trans ?_ (ends_le (e₀ := 1053) (e₁ := 25920) r _))⟩
    have := reads_one d
    change 1 + 282 + (24576 * Kept.perms d + one.reads d) + g * (0 + max 1 (2 * Kept.perms d)) + 1 + 1 ≤ _
    rw [Nat.zero_add]; omega
  · obtain ⟨rho, rfl, e⟩ := seed hu
    rw [e]
    refine Eq.trans ?_ (congrArg (Option.map _) (value_kind ..)).symm
    simp only [chainOwnA, value_comp, value_fst, value_snd, value_keep, Option.bind_some]; rfl
theorem serves_plantA {p₁ p₂ p₃ : Shape} {t₁ t₂ t₃ : Val} {rho : Key} {A : Mat}
    (r : Row c 1 t [154637, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 66240, 0, 2]) :
    Serves G E c b low 1 chainPlantA (dispatch a₀ plantA a₂ a₃ a₄) (node p₁ (node p₂ (node nought' p₃)))
      (pair t₁ (pair t₂ (pair (code (rho, A)) t₃))) := by
  intro a _ g
  rw [if_pos rfl]
  refine ⟨?_, fun w _ u x y z hu i => ?_⟩
  · let T := node (node Pick.spot (Shape.bits 257)) (node (p₁.fill t₁) (node (p₂.fill t₂) (node (known (code (rho, A))) (p₃.fill t₃))))
    have down : Flows (lanes low a 0 0 (Shape.bits 0)) a g Ans.planted T (known (code (rho, A))) fun _ => 7 :=
      ((flows_snd.comp flows_snd).comp flows_snd).comp flows_fst
    have s : (code rho).size = 258 := Programs.Ans.size_fn rho
    have s' : (code rho).nat.size ≤ 258 := s ▸ Nat.le_succ _
    have eq : Flows (lanes low a 0 0 (Shape.bits 0)) a g (.op .eq) (node (Shape.bits 257) (known (code rho))) (Shape.bits 1) fun _ => 521 :=
      laid_le fun d => by
        change 0 + (257 + (code rho).nat.size + 1) / 2 ^ 64 + 1 + _ ≤ _
        dsimp only; split_ifs
        · omega
        · change _ + (262 + (0 + (code rho).size)) ≤ _
          omega
    have test := ((flows_fst.comp flows_snd).pair (down.comp flows_left)).comp eq
    obtain ⟨x, h1, -, h2⟩ := ((test.pair (flows_fst.comp flows_fst)).pair (flows_fst.pair (down.comp flows_right))).comp
      (flows_picks (ρ := 0) (matrix_holds A) 30 le_rfl)
    refine ⟨x, h1, fun d => (h2 d).trans (le_trans ?_ (ends_le (e₀ := 88397) (e₁ := 66240) r _))⟩
    beta_reduce; omega
  · obtain ⟨s, rfl, e⟩ := seed hu
    have v : value E w plantA (pair (pair (Val.num 10) (code s)) (pair t₁ (pair t₂ (pair (code (rho, A)) t₃)))) =
        if code s = code rho then some (code A) else w (.inr (2, code s)) := by
      rw [show code (rho, A) = pair (code rho) (code A) from rfl]
      simp only [value_ite, value_comp, value_pair, value_fst, value_snd, value_op, value_keep, Option.bind_some, Option.map_some, Op.run,
        fst_pair, snd_pair]
      by_cases q : code s = code rho <;> simp only [q, if_true, if_false, num.injEq, one_ne_zero]
    rw [e]
    refine Eq.trans ?_ (congrArg (Option.map _) ((value_kind ..).trans v)).symm
    change value E _ (.comp (picks 30) ready) (pair (pair (pair (Val.num i.1) (Val.num i.2)) (code s)) _) = _
    rw [value_comp]
    refine (value_picks (f := if code s = code rho then 1 else 0) i.2.isLt (pair (code i) (code s)) (code A) 30).trans ?_
    have := i.1.isLt; have := i.2.isLt
    by_cases q : code s = code rho
    · rw [if_pos q, if_pos q, if_pos ⟨rfl, by omega⟩, Option.map_some, poly]
      change _ = some (snd^[min i.2.val 4] (snd^[min i.1.val 5] _).fst).fst
      rw [min_eq_left (by omega), min_eq_left (by omega)]
    · rw [if_neg q, if_neg q, if_neg (by simp)]; rfl
end MoulinMajority.Counted.Kept
