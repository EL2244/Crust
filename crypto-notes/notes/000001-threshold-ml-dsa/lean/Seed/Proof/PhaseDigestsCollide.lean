import Seed.Proof.PhaseDigestsSame
/-! # The term Collide -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {kem : Kem Sd Cn EK DK Ct K} {c : Code w.toCore Hs} {ω ω' : Om Sd Cn Hs w} {xs ys : List (DCall w.toCore Hs)} {u : DCall w.toCore Hs}
  {N : ℕ} {h : In w.toCore Hs → Hs} {a : St Hs w}

def isRound : DCall w.toCore Hs → Bool := (· matches .act (.round ..))
theorem card_bi {γ : Type} {T : Finset β} {g : β → Finset γ} {a b : ℕ} (h1 : #T ≤ a) (h2 : ∀ t, #(g t) ≤ b) :
    #(T.biUnion g) ≤ a * b := (card_biUnion_le_card_mul _ _ _ fun t _ => h2 t).trans (Nat.mul_le_mul_right _ h1)
theorem card_opt (o : Option β) : #o.toFinset ≤ 1 := by cases o <;> simp
theorem card_or {s t : Finset β} {a b : ℕ} (h1 : #s ≤ a) (h2 : #t ≤ b) : #(s ∪ t) ≤ a + b :=
  (card_union_le _ _).trans (add_le_add h1 h2)
theorem card_getD {γ : Type} {o : Option β} {g : β → Finset γ} {b : ℕ} (h : ∀ t, #(g t) ≤ b) :
    #((o.map g).getD ∅) ≤ b := by
  cases o
  · simp
  · exact h _
variable (hN : #w.base.committee ≤ N)
include hN
theorem card_names (l : Ctx (τ w.toCore Hs)) (b : Body F (τ w.toCore Hs)) : #(namesC l ∪ names b) ≤ 1 + (N + 1) := by
  refine card_or (by cases l <;> simp [namesC]) ?_
  rcases b with _ | _ | _ | _ | (_ | _) | (_ | _) | _ | _ | (_ | _) | _ | _ | _ <;> first
    | exact card_image_le.trans (hN.trans (Nat.le_succ _))
    | exact (card_bi hN fun _ => card_opt _).trans (by omega)
    | simp [names]
theorem card_named : #(named u) ≤ if isRound u then N * (11 * (2 * (N + 2))) else N * N + N + 1 := by
  rcases u with (_ | _ | _ | _) | _ | t | _ | _
  case act.round => exact card_bi hN fun i => card_bi (show #steps ≤ 11 by simp [steps]) fun s =>
    (card_or (card_getD fun _ => card_names hN _ _) (card_getD fun _ => card_names hN _ _)).trans (by omega)
  case hash =>
    refine le_trans ?_ (le_of_eq (if_neg nofun).symm)
    cases t
    case id t => exact (card_insert_le _ _).trans (by have := (card_image_le (f := t.2.2.1)).trans hN; omega)
    case counted t =>
      exact (card_insert_le _ _).trans (by have := card_bi hN fun i => card_opt (t.2 i); omega)
    case read t =>
      have := card_bi hN fun j => card_getD (o := t.2 j) fun y : F → Hs => (card_image_le (f := y)).trans hN
      exact (card_insert_le _ _).trans (by omega)
    all_goals simp [named, inner]
  case hashWeigh d =>
    exact (card_insert_le _ _).trans (by have := card_bi hN fun i => card_opt (d i); simp [isRound]; omega)
  all_goals simp [named, isRound]
theorem card_grown : #(grown kem c ω a u \ a.2.1) ≤ if isRound u then 3 * N + 2 else 1 := by
  rcases u with (_ | _ | ⟨j, y⟩ | _) | _ | t | _ | _
  case act.round =>
    refine (card_le_card (by rw [grown, union_sdiff_left]; exact sdiff_subset)).trans (card_getD fun o => ?_)
    refine (card_or (card_or (card_or (card_image_le.trans hN) (card_image_le.trans hN)) (b := 1) ?_) (b := N + 1)
      ?_).trans (by simp only [isRound, if_true]; omega)
    · split <;> simp
    · split
      · exact (card_bi (b := 1) hN fun i => by split <;> simp).trans (by omega)
      all_goals simp
  case hash => exact (card_le_card (t := {t}) fun _ m => by
    obtain ⟨m1, m2⟩ := mem_sdiff.1 m
    exact mem_singleton.2 ((mem_insert.1 m1).resolve_right m2)).trans (by simp [isRound])
  all_goals simp [grown]
/-- The most inputs in one hidden layer of a round. -/
def width (N : ℕ) : ℕ → ℕ | 0 => 2 * N * N + 9 * N + 2 | 1 => 2 * N | 2 => 2 | 3 => 3 | _ => 0
theorem card_attached {τ' : Types} (y : Inbox F τ') (p s) : #(attached (w := w) (Hs := Hs) y p s) ≤ N * 3 :=
  card_bi hN fun _ => card_or (card_or (card_opt _) (card_opt _)) (card_opt _)
theorem card_unseen (n : ℕ) : #(unseen kem c ω a n u) ≤ if isRound u then width N n else 0 := by
  rcases u with (_ | _ | ⟨j, y⟩ | _) | _ | t | _ | _
  case act.round =>
    rcases n with _ | _ | _ | _ | n
    · refine (card_or (card_or (card_or card_le_two (card_attached hN _ _ _)) (card_bi hN fun i => card_bi hN fun l =>
        (card_insert_le _ _).trans (Nat.succ_le_succ (card_opt _))))
        (card_or (card_attached hN _ _ _) (card_attached hN _ _ _))).trans (le_of_eq ?_)
      simp only [isRound, width, if_true]; ring
    · exact (card_or (card_bi hN fun i => card_or (card_opt _) (card_opt _)) (b := 0) (by simp)).trans
        (by simp [isRound, width]; omega)
    · exact card_or card_le_two (b := 0) (by simp)
    · exact card_or card_le_three (b := 0) (by simp)
    · simp [unseen, hidden]
  all_goals simp [unseen]
theorem card_hid (n : ℕ) : #(hid kem c ω n xs) ≤ width N n * xs.countP isRound := by
  induction xs with
  | nil => simp [hid]
  | cons u xs ih =>
    refine (card_or ih (card_unseen hN n)).trans ?_
    rw [List.countP_cons]
    cases isRound u <;> simp [mul_add]
theorem card_dict (h1 : 1 ≤ N) : #(hafter kem c ω xs).2.2 + #(hafter kem c ω xs).2.1 ≤
    (N + 1) ^ 2 * xs.countP (fun _ => true) + (22 * N * N + 47 * N + 2) * xs.countP isRound + 2 := by
  induction xs with
  | nil => simp [hafter]
  | cons u xs ih =>
    rw [hafter_cons]
    generalize hafter kem c ω xs = a at ih
    have h2 := card_named (u := u) hN
    have h3 := card_grown (kem := kem) (c := c) (ω := ω) (a := a) (u := u) hN
    have h4 : #(barred ω a u) ≤ #a.2.2 + #(named u) := card_or le_rfl (card_filter_le _ _)
    have h5 := card_le_card_sdiff_add_card (s := grown kem c ω a u) (t := a.2.1)
    simp only [hstep, List.countP_cons, if_true]
    generalize List.countP (fun _ => true) xs = q at *
    cases hx : isRound u <;> simp only [hx, if_true, Bool.false_eq_true, if_false] at h2 h3 ⊢ <;> nlinarith

omit hN in
theorem below_succ {n} : below kem c ω xs (n + 1) = below kem c ω xs n ∪ hid kem c ω n xs := by
  rw [below, below, range_add_one, biUnion_insert, union_comm (hid ..), union_assoc]
omit hN in
theorem below_zero : below kem c ω xs 0 = (hafter kem c ω xs).2.1 := by simp [below]
variable [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Hs] [Nonempty Hs]
omit hN in
instance : Fintype (Om Sd Cn Hs w) := instFintypeProd _ _
omit hN in
instance : Nonempty (Om Sd Cn Hs w) := ⟨(choice inferInstance, choice inferInstance)⟩
theorem collide_le (h0 : (0 : F) ∉ w.base.committee) (h1 : 1 ≤ N) (𝒜 : DAdversary w.toCore Hs Sd Cn α)
    (q n : ℕ) (hq : 𝒜.Calls (fun _ => true) q) (hn : 𝒜.Calls isRound n) :
    (Tree.prob (hrep kem c) 𝒜 fun _ ω xs => ¬ Fine kem c ω xs).toReal ≤ collide Hs N q n := by
  have up : ∀ {ω : Om Sd Cn Hs w} {t g} {L : Finset (In w.toCore Hs)}, t ∉ L →
      ∀ s ∈ L, Function.update ω.2.1 t g s = ω.2.1 s :=
    fun b s m => Function.update_of_ne (ne_of_mem_of_not_mem m b) _ _
  have key := Tree.collide_le (fun ω : Om Sd Cn Hs w => ω.2.1) (fun ω t g => reh ω (Function.update ω.2.1 t g))
    (fun _ _ _ => rfl) (fun _ _ _ => by simp [reh]) (hrep kem c) (below kem c) (fun ω xs => (hafter kem c ω xs).2.2)
    isRound (.part none) (.slice none) nofun 4 (3 * N + 2) ((N + 1) ^ 2 * (q + 26 * n) + 2) (width N)
    (fun ω => ⟨below_zero, rfl⟩)
    (fun ω xs u => let k := dict_mono (kem := kem) (c := c) (ω := ω) (List.suffix_cons u xs)
      ⟨union_subset_union k.1 (biUnion_mono (t₁ := (hid kem c ω · xs)) fun n _ => k.2.2 n), k.2.1⟩)
    (fun _ _ _ => by rw [below_succ]; exact subset_union_left)
    (fun ω xs u t m e => (mem_union.1 e).resolve_right fun e => (mem_filter.1 e).2 ⟨t, by rwa [below_zero] at m, rfl⟩)
    (fun ω xs t g hf b => ?_) (fun ω xs l t g hf b => ?_)
    (fun ω xs u => by rw [below_zero, below_zero]; exact card_grown hN)
    (fun ω xs l => (card_le_card (by rw [below_succ, union_sdiff_left]; exact sdiff_subset)).trans (card_hid hN l))
    𝒜 q n hq hn fun ω xs a b => ?_
  · refine (ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) key).trans ?_
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, collide]
    gcongr
    have : 1 + (q + (3 * N + 2) * n + (∑ l ∈ range 4, width N l) * n) * ((N + 1) ^ 2 * (q + 26 * n) + 2) ≤
        ((N + 1) ^ 2 * (q + 26 * n) + 2) ^ 2 := by
      have : q + (3 * N + 2) * n + (∑ l ∈ range 4, width N l) * n ≤ (N + 1) ^ 2 * (q + 26 * n) := by
        simp only [sum_range_succ, sum_range_zero, width]
        nlinarith [Nat.zero_le (N * q), Nat.zero_le (N * N * q), Nat.zero_le (N * n), Nat.zero_le (N * N * n)]
      generalize (N + 1) ^ 2 * (q + 26 * n) = W at this ⊢
      nlinarith
    exact_mod_cast this
  · simp only [below_zero] at hf b ⊢
    have e := after_same h0 hf (up (g := g) b) List.suffix_rfl
    have e' := fun u => step_same (u := u) h0 (tame_after h0 hf) (up (g := g) b) hf
    exact ⟨fun u ys m => rep_same h0 hf (up b) m, by rw [e], by rw [e], fun u => by
      simp only [hafter_cons, e, e', and_self]⟩
  · rw [below_zero] at hf
    have b' : t ∉ (hafter kem c ω xs).2.1 := fun m => b (mem_union_left _ m)
    unfold below
    rw [after_same h0 hf (up b') List.suffix_rfl]
    refine congrArg _ (biUnion_congr rfl fun l' m =>
      hid_same h0 hf (up b') (fun l'' p s e => up b s ?_) List.suffix_rfl)
    exact mem_union_right _ (mem_biUnion.2 ⟨l'', mem_range.2 (by have := mem_range.1 m; omega), e⟩)
  · have k1 := card_dict (kem := kem) (c := c) (ω := ω) (xs := xs) hN h1
    have k2 : #(below kem c ω xs 4) ≤ #(hafter kem c ω xs).2.1 + ∑ l ∈ range 4, width N l * xs.countP isRound :=
      card_or le_rfl (card_biUnion_le.trans (sum_le_sum fun l _ => card_hid hN l))
    simp only [sum_range_succ, sum_range_zero, width] at k2
    have k3 := Nat.mul_le_mul_left ((N + 1) ^ 2) a
    have k4 := Nat.mul_le_mul_left (26 * (N + 1) ^ 2) b
    have k5 : 24 * N * N + 58 * N + 9 ≤ 26 * (N + 1) ^ 2 := by nlinarith [sq_nonneg ((N : ℤ) - 2)]
    have k6 := Nat.mul_le_mul_right (xs.countP isRound) k5
    nlinarith
end Seed.Phase.Real
