import Rime.Mldsa87.Masked.Proof.Box.Loop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Constants (Table)
open scoped ENNReal
variable (F : Frame) (A : Mat) (g : Table) (star key : Vec 8 Fq) (a : Try F.t)
abbrev Haunt := Kept × Cover × List Bytes
def haunt (K L : Cover) (S : List Bytes) (w : Vec 8 Fq) (o : Fin 8 → Out) (Z : Option Pair) : Haunt :=
  (keptAt F A g key a K w o Z, (keptAt F A g key a L w o Z).set, S)
def rounds (K : Cover) : ℕ → Cover → List Bytes → PMF (Option Haunt)
  | 0, _, _ => .pure none
  | n + 1, L, S => (roundLaw F g a).bind fun t => if t.Hit F A g star key a then
      .pure (some (haunt F A g key a K L S (t.w F A g star a) t.2.2 (some t.2.1)))
      else rounds K n (t.after F A g star a true L) (List.ofFn (pts F A a (t.w F A g star a)) ++ S)
def joint (ok : Bool) (K L : Cover) (S : List Bytes) : PMF (Option Haunt) :=
  (unif (Vec 8 Fq)).bind fun w => (unif (Fin 8 → Out)).bind fun o => if (pk F A g key a w o).isSome ∧ ok then
    rounds F A g star key a K F.tries (keptAt F A g key a L w o none).set (List.ofFn (pts F A a w) ++ S)
    else .pure (some (haunt F A g key a K L S w o none))
def Haunt.all (r : Haunt) : Kept := { r.1 with set := r.2.1 }
theorem haunt_all (K L S w o Z) : (haunt F A g key a K L S w o Z).all = keptAt F A g key a L w o Z := by
  simp only [Haunt.all, haunt, keptAt]
variable (G : Bytes → Out) (K : Cover)
theorem rounds_kept (n : ℕ) (L S) : (rounds F A g star key a K n L S).map (Option.map (·.1)) =
    fixed G (again F A (some g) star key a .kept n K) := by
  induction n generalizing L S with
  | zero => exact PMF.pure_map ..
  | succ n ih =>
    rw [show Write.kept = how false from rfl, again_succ, rounds, PMF.map_bind]
    refine congrArg _ (funext fun t => ?_)
    split_ifs
    exacts [PMF.pure_map .., ih ..]
theorem rounds_all (n : ℕ) (L S) : (rounds F A g star key a K n L S).map (Option.map Haunt.all) =
    fixed G (again F A (some g) star key a .all n L) := by
  induction n generalizing L S with
  | zero => exact PMF.pure_map ..
  | succ n ih =>
    rw [show Write.all = how true from rfl, again_succ, rounds, PMF.map_bind]
    refine congrArg _ (funext fun t => ?_)
    split_ifs
    · rw [PMF.pure_map, Option.map, haunt_all]
    · exact ih ..
theorem joint_kept (ok : Bool) (L S) : (joint F A g star key a ok K L S).map (Option.map (·.1)) =
    fixed G (attempt F A (some g) star key a (.loop .kept) ok K) := by
  rw [show Write.kept = how false from rfl, attempt_loop, joint]
  simp only [PMF.map_bind]
  refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
  by_cases h : (pk F A g key a w o).isSome ∧ ok
  · rw [if_pos h, if_pos h]; exact rounds_kept F A g star key a G K ..
  · rw [if_neg h, if_neg h, PMF.pure_map]; rfl
theorem joint_all (ok : Bool) (L S) : (joint F A g star key a ok K L S).map (Option.map Haunt.all) =
    fixed G (attempt F A (some g) star key a (.loop .all) ok L) := by
  rw [show Write.all = how true from rfl, attempt_loop, joint]
  simp only [PMF.map_bind]
  refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
  by_cases h : (pk F A g key a w o).isSome ∧ ok
  · rw [if_pos h, if_pos h]; exact rounds_all F A g star key a G K ..
  · rw [if_neg h, if_neg h, PMF.pure_map, Option.map, haunt_all]
def Agree (K L : Cover) (S : List Bytes) : Prop := ∀ y ∉ S, K y = L y
variable {F A g star key a K}
theorem Agree.put {L : Cover} {S : List Bytes} (h : Agree K L S) (y v keep) : Agree (K.put y v keep) (L.put y v keep) S :=
  fun x hx => by unfold Cover.put; split_ifs; exacts [rfl, h x hx]
theorem Agree.ghost {L : Cover} {S : List Bytes} (h : Agree K L S) (y v keep) : Agree K (L.put y v keep) (List.ofFn y ++ S) :=
  fun x hx => by
    rw [List.mem_append, not_or, List.mem_ofFn] at hx
    rw [put_off fun j _ e => hx.1 ⟨j, e⟩]; exact h x hx.2
theorem Agree.haunt {L : Cover} {S : List Bytes} (h : Agree K L S) (w o Z) : let r := Core.haunt F A g key a K L S w o Z
    Agree r.1.set r.2.1 r.2.2 := by simp only [Core.haunt, keptAt]; exact h.put _ _ _
theorem rounds_agree {n : ℕ} {L S} (h : Agree K L S) {r : Haunt} (hr : some r ∈ (rounds F A g star key a K n L S).support) :
    Agree r.1.set r.2.1 r.2.2 := by
  induction n generalizing L S with
  | zero => simp [rounds] at hr
  | succ n ih =>
    obtain ⟨t, -, ht⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    split_ifs at ht
    · obtain rfl := Option.some.inj ((PMF.mem_support_pure_iff _ _).1 ht); exact h.haunt _ _ _
    · simp only [Round.after, if_true] at ht; exact ih (h.ghost _ _ _) ht
theorem joint_agree {ok : Bool} {L S} (h : Agree K L S) {r : Haunt} (hr : some r ∈ (joint F A g star key a ok K L S).support) :
    Agree r.1.set r.2.1 r.2.2 := by
  obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨o, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
  split_ifs at ho
  · simp only [keptAt] at ho; exact rounds_agree (h.ghost _ _ _) ho
  · obtain rfl := Option.some.inj ((PMF.mem_support_pure_iff _ _).1 ho); exact h.haunt _ _ _

variable {φ : Figures} (y : Bytes) (ψ : Kept → ℝ≥0∞)
theorem point_le (fit : F.Fit φ) :
    avg (unif (Vec 8 Fq)) (fun w => if y ∈ List.ofFn (pts F A a w) then 1 else 0) ≤ .ofReal φ.cell := by
  by_cases h : ∃ w j, pts F A a w j = y
  · obtain ⟨w₀, j₀, rfl⟩ := h
    refine le_trans (avg_mono fun w => ?_) ((chance_avg _ _).ge.trans (fit.1.cell A a.off ((a.cells F A w₀).w1 j₀)))
    split_ifs with k k'
    exacts [le_rfl, (List.mem_ofFn.1 k).elim fun j e => (k' ⟨j, (points_eq e).2⟩).elim, zero_le, le_rfl]
  · refine (avg_mono fun w => (if_neg fun k => ?_).le).trans ((avg_zero _).trans_le zero_le)
    exact (List.mem_ofFn.1 k).elim fun j e => h ⟨w, j, e⟩
theorem round_point_le (fit : F.Fit φ) (h : Flat F A a (.ofReal φ.e)) : avg (roundLaw F g a)
    (fun t => if y ∈ List.ofFn (pts F A a (t.w F A g star a)) then 1 else 0) ≤ .ofReal φ.e * .ofReal φ.cell := by
  refine (avg_round (g := g) (star := star) h fun _ w _ _ => if y ∈ List.ofFn (pts F A a w) then 1 else 0).1.trans
    (mul_le_mul_right ?_ _)
  simp only [both, avg_const]; exact point_le y fit
def marked (r : Option Haunt) : ℝ≥0∞ := r.elim 0 fun r => if y ∈ r.2.2 then ψ r.1 else 0
theorem marked_le (n : ℕ) (L S) : avg (rounds F A g star key a K n L S) (marked y ψ) ≤
    hit F A g star key a K (·.elim 0 ψ) * geo (missRate F A g star key a) n := by
  rw [← avg_again K _ (fun _ => 0) rfl, ← rounds_kept F A g star key a _ K n L S, avg_map]
  refine avg_mono fun r => ?_
  cases r with
  | none => exact le_rfl
  | some r => simp only [marked, Option.elim, Option.map]; split_ifs; exacts [le_rfl, zero_le]
theorem rounds_mass {δ : ℝ≥0∞} (hδ : avg (roundLaw F g a)
    (fun t => if y ∈ List.ofFn (pts F A a (t.w F A g star a)) then 1 else 0) ≤ δ) (n : ℕ) (L S) (hy : y ∉ S) :
    avg (rounds F A g star key a K n L S) (marked y ψ) ≤
      n * δ * (hit F A g star key a K (·.elim 0 ψ) * geo (missRate F A g star key a) n) := by
  induction n generalizing L S with
  | zero => simp [rounds, avg_pure, marked]
  | succ n ih =>
    set X := hit F A g star key a K (·.elim 0 ψ) * geo (missRate F A g star key a) n
    have l1 : X ≤ hit F A g star key a K (·.elim 0 ψ) * geo (missRate F A g star key a) (n + 1) :=
      mul_le_mul_right (by simp only [geo, Finset.sum_range_succ]; exact le_self_add) _
    have l2 : missRate F A g star key a * X ≤ hit F A g star key a K (·.elim 0 ψ) * geo (missRate F A g star key a) (n + 1) := by
      rw [geo_succ, mul_add, mul_left_comm]; exact le_add_self
    rw [rounds, avg_bind']
    calc _ ≤ avg (roundLaw F g a) fun t => X * (if y ∈ List.ofFn (pts F A a (t.w F A g star a)) then 1 else 0) +
          n * δ * X * if t.Hit F A g star key a then 0 else 1 := by
          refine avg_mono fun t => ?_
          split_ifs with h k k
          · simp [avg_pure, marked, haunt, hy]
          · simp [avg_pure, marked, haunt, hy]
          · exact (marked_le ..).trans (by rw [mul_one]; exact le_self_add)
          · exact (ih _ _ (by simp only [List.mem_append, not_or]; exact ⟨k, hy⟩)).trans (by simp)
      _ ≤ X * δ + n * δ * (missRate F A g star key a * X) := by
          rw [avg_add, avg_mul, avg_mul, mul_comm (missRate ..), ← mul_assoc (n * δ) X]
          exact add_le_add (mul_le_mul_right hδ _) le_rfl
      _ ≤ _ := by
          rw [Nat.cast_succ, add_mul, add_mul, one_mul, add_comm, mul_comm X]
          exact add_le_add (mul_le_mul_right l2 _) (mul_le_mul_right l1 _)
theorem joint_mass (fit : F.Fit φ) (hg : φ.Even g) (h : Flat F A a (.ofReal φ.e)) (ok : Bool) (L S) (hy : y ∉ S) :
    avg (joint F A g star key a ok K L S) (marked y ψ) ≤ 2 * (F.tries + 1) * (.ofReal φ.e * .ofReal φ.cell) *
      avg (joint F A g star key a ok K L S) fun r => r.elim 0 fun r => ψ r.1 := by
  have e : (avg (joint F A g star key a ok K L S) fun r => r.elim 0 fun r => ψ r.1) =
      avg (fixed (fun _ => 0) (attempt F A (some g) star key a (.loop .kept) ok K)) (·.elim 0 ψ) := by
    rw [← joint_kept F A g star key a _ K ok L S, avg_map]; exact congrArg _ (funext fun r => by cases r <;> rfl)
  cases ok
  · refine le_trans (le_of_eq ?_) zero_le
    simp [joint, avg_bind', avg_pure, marked, haunt, hy, avg_const]
  rw [e, avg_loop K _ _ rfl]
  set X := hit F A g star key a K (·.elim 0 ψ) * geo (missRate F A g star key a) F.tries
  set δ := ENNReal.ofReal φ.e * .ofReal φ.cell
  have half : 1 ≤ 2 * pickRate F A g key a := by
    refine le_trans ?_ (mul_le_mul_right (pick_ge fit A hg key a) _)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.one_le_ofReal.2 (by linarith [fit.1.half.1])
  calc _ ≤ both fun w o => X * (if y ∈ List.ofFn (pts F A a w) then 1 else 0) +
        F.tries * δ * X * if (pk F A g key a w o).isSome then 1 else 0 := by
        rw [joint, avg_bind']
        refine avg_mono fun w => (avg_bind' ..).trans_le (avg_mono fun o => ?_)
        by_cases p : (pk F A g key a w o).isSome
        · beta_reduce
          rw [if_pos ⟨p, rfl⟩, if_pos p]
          split_ifs with k
          · exact (marked_le ..).trans (by rw [mul_one]; exact le_self_add)
          · exact (rounds_mass y ψ (round_point_le y fit h) _ _ _ (by simp only [List.mem_append, not_or]; exact ⟨k, hy⟩)).trans (by simp [δ, X])
        · rw [if_neg fun k => p k.1]; simp [avg_pure, marked, haunt, hy]
    _ ≤ X * δ + F.tries * δ * X * pickRate F A g key a := by
        simp only [both, avg_add, avg_mul, avg_const, pickRate]
        exact add_le_add (mul_le_mul_right ((point_le y fit).trans
          (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 fit.1.e.1))) _) le_rfl
    _ ≤ X * δ * (2 * pickRate F A g key a) + 2 * (F.tries * δ * X * pickRate F A g key a) :=
        add_le_add (le_mul_of_one_le_right' half) (le_mul_of_one_le_left' one_le_two)
    _ = 2 * (F.tries + 1) * δ * (pickRate F A g key a * X) := by ring
    _ ≤ _ := mul_le_mul_right le_add_self _
end Rime.Mldsa87.MaskedForm.Core
