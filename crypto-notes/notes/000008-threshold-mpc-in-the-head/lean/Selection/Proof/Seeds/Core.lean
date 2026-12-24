import Selection.Proof.Seeds.Meet
import Selection.Proof.Seeds.Pairs
import Selection.Proof.Seeds.Crowded
import Selection.Proof.Seeds.Mean
/-! The bound for an ideal cipher, for any game whose challenges are hidden paths. -/
namespace Selection.Seeds.Core
open Faest Selection.Ratio
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s m : Nat} {labT : Labels lam s 2} {labΛ : Labels lam s m} {Q A : Type}

theorem fill_has_paths (t : Paths) : All (fun F : Filled lam m => F.paths = t) (fill t) := by
  induction t with
  | opened v => exact fun _ => rfl
  | leaf v => exact all_bind.2 (all_of_forall (fun _ => rfl) _)
  | node v l r il ir => exact il.bind fun _ ha => ir.bind fun _ hb => by simp [All, Filled.paths, ha, hb]
  | free l r il ir => exact il.bind fun _ ha => ir.bind fun _ hb => by simp [All, Filled.paths, ha, hb]

theorem drawAll_has_paths (ts : List Paths) : All (fun vs : List (Session lam s m) => vs.map (·.2.paths) = ts) (drawAll ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    refine All.bind (P := fun v : Session lam s m => v.2.paths = t) ?_ fun v hv => ih.bind fun vs h => by simp [All, hv, h]
    refine all_bind.2 (all_of_forall (fun salt => ?_) _)
    exact (fill_has_paths t).bind fun F h => (h : All (fun v : Session lam s m => v.2.paths = t) (.pure (salt, F)))

theorem length_allLabels {lam' τ D ν₀ qp ts} (h : Good labT labΛ lam' τ D ν₀ qp ts) {vs : List (Session lam s m)}
    (hv : vs.map (·.2.paths) = ts) : ((allLabels labT labΛ vs).length : Rat) ≤ qp * τ * (2 * D + m) := by
  have h1 : (allLabels labT labΛ vs).length ≤ vs.length * (τ * (2 * D + m)) := by
    have : ∀ v ∈ vs, (labs labT labΛ v.1 v.2.paths).length ≤ τ * (2 * D + m) := fun v hm => by
      have ht : v.2.paths ∈ ts := hv ▸ List.mem_map_of_mem hm
      have := Nat.mul_le_mul_right m (h.leaves _ ht)
      have := h.inner _ ht
      rw [length_labs, Nat.mul_add, Nat.mul_left_comm]; omega
    clear hv
    induction vs with
    | nil => simp [allLabels]
    | cons v vs ih =>
      have h1 := this v List.mem_cons_self
      have h2 := ih fun v hm => this v (List.mem_cons_of_mem _ hm)
      simp only [allLabels, labs, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul] at *
      omega
  have h2 : vs.length ≤ qp := by have := h.length; rwa [← hv, List.length_map] at this
  have := Rat.natCast_le_natCast.2 (Nat.le_trans h1 (Nat.mul_le_mul_right _ h2))
  push_cast at this
  rwa [Rat.mul_assoc]

variable (C : CipherIn O lam lam) (T : Keyed O lam s 2) (Λ : Keyed O lam s m)

/-- A game whose worlds are those of the tree, read through `read`. -/
structure Shaped (real ideal : Q → Prog O A) (shape : Q → Paths) (read : BitVec s × Opening lam m → A) : Prop where
  real : ∀ E q g, (withFns (C.fns E) (real q)).expect g =
    (withFns (C.fns E) (treeReal T Λ (shape q))).expect fun a => g (read a)
  ideal : ∀ E q L g, (withFns (C.fns E) (loggedFrom C (ideal q) L)).expect g =
    (treeIdeal (shape q)).expect fun a => g (read a, L)

variable {C T Λ} {real ideal : Q → Prog O A} {shape : Q → Paths} {read : BitVec s × Opening lam m → A}

theorem Shaped.real_all (h : Shaped C T Λ real ideal shape read) (E qs) (g : List A → Rat) :
    (withFns (C.fns E) (mapList real qs)).expect g =
      (mapList (fun t => withFns (C.fns E) (treeReal T Λ t)) (qs.map shape)).expect fun as => g (as.map read) := by
  induction qs generalizing g with
  | nil => rfl
  | cons q qs ih => simp only [mapList, List.map_cons, withFns_bind, withFns_pure, expect_bind, expect_pure, h.real, ih]

theorem Shaped.ideal_all (h : Shaped C T Λ real ideal shape read) (E qs L) (g : List A × _ → Rat) :
    (withFns (C.fns E) (loggedFrom C (mapList ideal qs) L)).expect g =
      (drawAll (qs.map shape)).expect fun vs => g ((shownOf vs).map read, L) := by
  rw [expect_drawAll _ fun as => g (as.map read, L)]
  induction qs generalizing g with
  | nil => rfl
  | cons q qs ih => simp only [mapList, List.map_cons, loggedFrom_bind, loggedFrom_pure, withFns_bind, withFns_pure,
      expect_bind, expect_pure, h.ideal, ih]

def named (labT : Labels lam s 2) (labΛ : Labels lam s m) (shape : Q → Paths) (read : BitVec s × Opening lam m → A)
    (B : Adv O Q A) : Prog O (Bool × List (Call lam lam)) :=
  B.bind fun r => (coinsOnly (drawAll (r.1.map shape))).bind fun vs => (r.2 ((shownOf vs).map read)).bind fun o =>
    (coinsOnly (hiddenAll labT labΛ vs)).bind fun H => .pure (o, H)

theorem named_real (h : Shaped C T Λ real ideal shape read) (hΛ : Encrypts C Λ labΛ) {B : Adv O Q A}
    (hT : All (fun r => ∀ t ∈ r.1.map shape, t.inner ≠ [] → Encrypts C T labT) B) (E) (g : Bool → Rat) :
    (withFns (C.fns E) (named labT labΛ shape read B)).expect (fun r => weight E r.2 * g r.1) =
      (withFns (C.fns E) (B.play real)).expect g := by
  simp only [named, Adv.play, bind_eq, withFns_bind, withFns_coinsOnly, withFns_pure, expect_bind, expect_pure]
  refine expect_congr_on (Ratio.all_withFns _ hT) fun r hr => ?_
  rw [h.real_all, ← all_weight E hΛ _ hr]
  simp only [expect_mul_right, expect_mul_left]

theorem named_ideal (h : Shaped C T Λ real ideal shape read) {lam' τ D ν₀ ν qp : Nat} (h₀ : 1 ≤ ν₀) (h₁ : 1 ≤ ν)
    {B : Adv O Q A} (hB : All (fun r => Good labT labΛ lam' τ D ν₀ qp (r.1.map shape)) B) (E) (b : Bool) :
    (withFns (C.fns E) (B.play ideal)).expect (fun o => ind (o = b)) ≤
      (withFns (C.fns E) (C.logged (named labT labΛ shape read B))).expect
        (fun r => if clashes r.1.2 r.2 then 0 else ind (r.1.1 = b)) +
      bound lam lam' τ D m ν₀ ν qp ((withFns (C.fns E) (C.logged (B.play ideal))).expect fun r => r.2.eraseDups.length) := by
  let M : Rat := qp * τ * (2 * D + m)
  let c : Rat := (((ν₀ + 1) * ν : Nat) + M / 2 ^ lam) / 2 ^ lam
  let rest : Rat := (qp * τ * (D + (m * (m - 1) / 2 : Nat)) + M * (ν₀ - 1) / 2) / 2 ^ lam + M ^ 2 / 2 ^ (lam + lam') +
    2 * M ^ (ν + 1) / (factorial (ν + 1) * 2 ^ (lam' * ν))
  have hb (x : Rat) : bound lam lam' τ D m ν₀ ν qp x = c * x + rest := by
    simp only [bound, c, rest, M, Rat.div_def]; grind
  rw [hb, ← expect_loggedFrom C _ _ [], ← expect_mul_left, ← expect_const (withFns (C.fns E) (loggedFrom C B [])) rest]
  simp only [named, Adv.play, bind_eq, logged_eq, loggedFrom_bind, loggedFrom_coinsOnly, loggedFrom_pure, withFns_bind,
    withFns_coinsOnly, withFns_pure, expect_bind, expect_pure, h.ideal_all, ← expect_add]
  refine expect_mono_on (all_logged C _ (Ratio.all_withFns _ hB)) fun r hr => ?_
  have hp := pairs_le hr h₀
  have hc := crowded_le hr h₁
  have : (drawAll (r.1.1.map shape)).expect (fun vs =>
        (withFns (C.fns E) (loggedFrom C (r.1.2 ((shownOf vs).map read)) r.2)).expect fun a => ind (a.1 = b)) ≤
      (drawAll (r.1.1.map shape)).expect fun vs =>
        (withFns (C.fns E) (loggedFrom C (r.1.2 ((shownOf vs).map read)) r.2)).expect fun a =>
          ((hiddenAll labT labΛ vs).expect fun H => if clashes H a.2 then 0 else ind (a.1 = b)) +
            c * a.2.eraseDups.length + (((hiddenAll labT labΛ vs).expect fun H => ind (clashes H [] = true)) +
              ind (Crowded labT labΛ ν₀ ν vs)) := by
    refine expect_mono_on (drawAll_has_paths _) fun vs hv => expect_mono _ fun a => ?_
    have h1 := clash_all (ν₀ := ν₀) (ν := ν) vs (length_allLabels hr hv) a.2
    have h2 : ind (a.1 = b) ≤ ((hiddenAll labT labΛ vs).expect fun H => if clashes H a.2 then 0 else ind (a.1 = b)) +
        (hiddenAll labT labΛ vs).expect fun H => ind (clashes H a.2 = true) := by
      rw [← expect_add]
      refine le_expect_on (all_of_forall (fun _ => trivial) _) fun H _ => ?_
      split
      · rename_i hc; rw [ind_true hc]; have := ind_le_one (a.1 = b); grind
      · rename_i hc; rw [ind_false hc]; simp
    simp only [c, M]; grind
  refine Rat.le_trans this ?_
  simp only [expect_add, expect_const]
  simp only [rest, M, Crowded] at *
  grind

theorem bound_mean (lam' τ D ν₀ ν qp : Nat) (f : Cipher lam lam → Rat) :
    icm (fun E => bound lam lam' τ D m ν₀ ν qp (f E)) = bound lam lam' τ D m ν₀ ν qp (icm f) := by
  have hb (x : Rat) : bound lam lam' τ D m ν₀ ν qp x =
      (bound lam lam' τ D m ν₀ ν qp 1 - bound lam lam' τ D m ν₀ ν qp 0) * x + bound lam lam' τ D m ν₀ ν qp 0 := by
    simp only [bound, Rat.div_def]; grind
  rw [hb (icm f)]
  simp only [icm, fun E => hb (f E), expect_add, expect_mul_left, expect_const]

theorem ideal_core (h : Shaped C T Λ real ideal shape read) (hΛ : Encrypts C Λ labΛ) {lam' τ D ν₀ ν qp : Nat}
    (h₀ : 1 ≤ ν₀) (h₁ : 1 ≤ ν) {B : Adv O Q A}
    (hT : All (fun r => ∀ t ∈ r.1.map shape, t.inner ≠ [] → Encrypts C T labT) B)
    (hB : All (fun r => Good labT labΛ lam' τ D ν₀ qp (r.1.map shape)) B) :
    Within (idealAdv C B real ideal) (bound lam lam' τ D m ν₀ ν qp (meanCalls C (B.play ideal))) := by
  have key (b : Bool) : icm (fun E => (withFns (C.fns E) (B.play ideal)).expect fun o => ind (o = b)) ≤
      icm (fun E => (withFns (C.fns E) (B.play real)).expect fun o => ind (o = b)) +
        bound lam lam' τ D m ν₀ ν qp (meanCalls C (B.play ideal)) := by
    have h1 := freshCalls _ lam lam C _ (named labT labΛ shape read B) (·.2) (fun r => ind (r.1 = b))
      fun _ => ind_nonneg _
    have h2 := expect_mono (idealCipher lam lam) fun E => named_ideal h h₀ h₁ hB E b
    rw [expect_add] at h2
    rw [meanCalls, ← bound_mean]
    refine Rat.le_trans h2 (Rat.add_le_add_right.2 (Rat.le_trans h1 (le_of_eq' ?_)))
    unfold icm
    congr 1; funext E
    rw [← named_real h hΛ hT E]
    congr 1; funext r
    unfold weight; split <;> rename_i hc
    · rw [ind_true hc, Rat.one_mul]
    · rw [ind_false hc]; simp
  have h1 := key true
  have h2 := key false
  have h3 (x y : Rat) : x - y = x + -1 * y := by grind
  generalize bound lam lam' τ D m ν₀ ν qp (meanCalls C (B.play ideal)) = x at *
  simp only [Within, idealAdv, Adv.adv, prob_eq, expect_false, icm, h3, expect_add, expect_mul_left,
    expect_const] at h1 h2 ⊢
  grind

end Selection.Seeds.Core
