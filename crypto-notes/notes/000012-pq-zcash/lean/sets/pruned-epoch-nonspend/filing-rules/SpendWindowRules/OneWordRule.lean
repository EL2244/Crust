import SpendWindowRules.PrunedNode
/-! The one-word rule. The position of a filing is the version's epoch plus the epoch of its block. -/
set_option linter.unusedSectionVars false
namespace SpendWindowRules

/-- ep t is the epoch of height t, st e the first height of epoch e, and idx h the epoch of a version anchored at h. -/
structure Clock where
  ep : Nat → Nat
  st : Nat → Nat
  idx : Nat → Nat

structure Clock.OK (C : Clock) : Prop where
  le_ep : ∀ e t, C.st e ≤ t ↔ e ≤ C.ep t
  st_lt : ∀ e, C.st e + 1 < C.st (e+1)
  idx_le : ∀ h, C.idx h ≤ C.ep h ∧ C.ep h ≤ C.idx h + 1

def oneWordOn (C : Clock) : Rule where
  idx := C.idx
  exp x := C.st (x+2) - 1
  hold x t b := if x + b.toNat = C.ep t then C.st (C.ep t + 2) - 1 else 0
  pos x t := x + C.ep t
  born t := 2 * C.ep t - 1
  need x := 2*x - 1
  low k := 2*k - 1
  high k := 2*k + 1
  cl k := C.st (k+1) - 1
  req x := List.range x

def uniClock (E L : Nat) : Clock := ⟨(· / E), (· * E), fun h => (h - L) / E⟩
/-- The one-word rule with epochs of E blocks and lag L. -/
def oneWord (E L : Nat) : Rule := oneWordOn (uniClock E L)

theorem Clock.OK.st_mono {C : Clock} (ok : C.OK) {a b : Nat} (h : a ≤ b) : C.st a ≤ C.st b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (Nat.lt_of_succ_lt (ok.st_lt _)))

theorem Clock.OK.ep_mono {C : Clock} (ok : C.OK) {a b : Nat} (h : a ≤ b) : C.ep a ≤ C.ep b :=
  (ok.le_ep _ _).1 (Nat.le_trans ((ok.le_ep _ _).2 (Nat.le_refl _)) h)

theorem Clock.OK.le_end {C : Clock} (ok : C.OK) (e t : Nat) : t ≤ C.st (e+1) - 1 ↔ C.ep t ≤ e := by
  have := ok.le_ep (e+1) t; have := ok.st_lt e; omega

theorem oneWord_val {C : Clock} (ok : C.OK) {x t : Nat} (v : (oneWordOn C).Val x t) : x ≤ C.ep t ∧ C.ep t ≤ x + 1 := by
  obtain ⟨⟨h, l, e⟩, v⟩ := v
  have := ok.idx_le h; have := ok.ep_mono (Nat.le_of_lt l)
  exact ⟨by simp only [oneWordOn] at e; omega, (ok.le_end _ _).1 v⟩

theorem oneWordOn_ok {C : Clock} (ok : C.OK) : (oneWordOn C).OK where
  born_le := by
    intro t0 h t a b _
    have := ok.idx_le h; have := ok.ep_mono a; have := ok.ep_mono (Nat.le_of_lt b)
    simp only [oneWordOn]; omega
  file := by
    intro x t k v h1 h2
    obtain ⟨v1, v2⟩ := oneWord_val ok v
    simp only [oneWordOn] at h1 h2 ⊢
    have e : C.ep t = k := by omega
    have : C.st (k+1) + 1 < C.st (k+2) := ok.st_lt (k+1)
    by_cases c : k = x
    · left; simp only [e, c, Bool.toNat_false, Nat.add_zero, ite_true] at this ⊢; exact ⟨trivial, by omega⟩
    · right
      have c : x + 1 = k := by omega
      simp only [e, c, Bool.toNat_true, ite_true]; exact ⟨trivial, by omega⟩
  shut := by
    intro x t k v h
    obtain ⟨v1, v2⟩ := oneWord_val ok v
    exact (ok.le_end k t).2 (by simp only [oneWordOn] at h; omega)
  win := by
    intro x t x' t' v v' l n
    obtain ⟨v1, v2⟩ := oneWord_val ok v
    obtain ⟨u1, u2⟩ := oneWord_val ok v'
    have := ok.ep_mono l
    simp only [oneWordOn] at n ⊢
    have := (ok.le_end (C.ep t + 1) t').2 (by omega)
    by_cases c : x = C.ep t
    · left; exact ⟨by omega, by simp [← c] at this ⊢; exact this⟩
    · right
      have c : x + 1 = C.ep t := by omega
      exact ⟨by omega, by simp [c, this]⟩
  cl_lt k := by have := ok.st_lt (k+1); have := ok.st_lt k; simp only [oneWordOn]; omega
  cover := fun {x p} h => ⟨(p+1)/2, by simp only [oneWordOn, List.mem_range] at *; omega, by simp only [oneWordOn]; omega⟩
  avail := by
    intro h k hk
    have := ok.idx_le h
    have := (ok.le_ep (k+1) h).2 (by simp only [oneWordOn, List.mem_range] at hk; omega)
    simp only [oneWordOn]; omega

theorem uniClock_ok {E L : Nat} (h : 1 < E) (l : L ≤ E) : (uniClock E L).OK where
  le_ep e t := (Nat.le_div_iff_mul_le (by omega)).symm
  st_lt e := by simp only [uniClock, Nat.add_mul]; omega
  idx_le a := by
    refine ⟨Nat.div_le_div_right (Nat.sub_le _ _), ?_⟩
    simp only [uniClock]
    rw [← Nat.add_div_right _ (by omega : 0 < E)]
    exact Nat.div_le_div_right (by omega)

theorem oneWord_ok {E L : Nat} (h : 1 < E) (l : L < E) : (oneWord E L).OK := oneWordOn_ok (uniClock_ok h (Nat.le_of_lt l))

variable {W Rec : Type} [DecidableEq W] {C : Clock} {mk : Nat → List W → Rec} {s : St W Rec}

/-- F_k holds the words dated k that were shown in blocks of epoch k. -/
theorem oneWord_file (ok : C.OK) (I : Inv (oneWordOn C) mk s) {k : Nat} {g : W} :
    g ∈ file (oneWordOn C) s.store k ↔ ∃ e ∈ s.store, e.v = g ∧ e.w = k ∧ C.ep e.t = k := by
  simp only [file, List.mem_map, List.mem_filter, inFile, Bool.and_eq_true, decide_eq_true_eq]
  refine exists_congr fun e => ⟨fun ⟨⟨m, ⟨a, b⟩, c⟩, d⟩ => ⟨m, d, a, ?_⟩, fun ⟨m, d, a, b⟩ => ⟨⟨m, ⟨a, ?_⟩, ?_⟩, d⟩⟩ <;>
    have := oneWord_val ok (I.ent e m).2 <;> simp only [oneWordOn, Ent.w] at * <;> split at a <;> omega

/-- The machine is the page's rule: a version is accepted exactly within its life, with its first word outside F_e
and its second outside F_(e+1). -/
theorem oneWord_step (ok : C.OK) (I : Inv (oneWordOn C) mk s) (a : Act W) : let e := C.idx a.h
    (step (oneWordOn C) mk s (.act a)).isSome = true ↔ a.h < s.ht ∧ s.ht < C.st (e+2) ∧
      a.g0 ∉ file (oneWordOn C) s.store e ∧ a.g1 ∉ file (oneWordOn C) s.store (e+1) := by
  intro e
  have s1 : C.st (e+1) + 1 < C.st (e+2) := ok.st_lt (e+1)
  have s2 : C.st (e+2) + 1 < C.st (e+1+2) := ok.st_lt (e+2)
  have w : ∀ y : Ent W, y.x + y.fwd.toNat = y.w := fun y => by unfold Ent.w; cases y.fwd <;> rfl
  rw [step_isSome, oneWord_file ok I, oneWord_file ok I]
  show _ ∧ s.ht ≤ C.st (e+2) - 1 ∧ (∀ y ∈ s.store, s.ht ≤ (if y.x + y.fwd.toNat = C.ep y.t then C.st (C.ep y.t + 2) - 1 else 0) →
    ¬ (y.w = e ∧ _) ∧ ¬ (y.w = e + 1 ∧ _)) ↔ _
  simp only [w]
  refine and_congr_right fun l => ⟨fun ⟨b, c⟩ => ⟨by omega, ?_, ?_⟩, fun ⟨b, c, d⟩ => ⟨by omega, fun y m t => ?_⟩⟩
  · rintro ⟨y, m, p, q, r⟩; exact (c y m (by rw [q, r, if_pos rfl]; exact b)).1 ⟨q, p⟩
  · rintro ⟨y, m, p, q, r⟩; exact (c y m (by rw [q, r, if_pos rfl]; omega)).2 ⟨q, p⟩
  · split at t
    · exact ⟨fun z => c ⟨y, m, z.2, z.1, by omega⟩, fun z => d ⟨y, m, z.2, z.1, by omega⟩⟩
    · omega

/-- The window: a validator with final height fl > 0 keeps one word of an action, up to the end of the next epoch. -/
theorem oneWord_window (ok : C.OK) {fl : Nat} (z : 0 < fl) {e : Ent W} (m : e ∈ (prune (oneWordOn C) fl s).store) :
    e.w = C.ep e.t ∧ C.ep fl ≤ C.ep e.t + 1 := by
  have w : e.w = e.x + e.fwd.toNat := by unfold Ent.w; cases e.fwd <;> rfl
  have m : fl ≤ if e.x + e.fwd.toNat = C.ep e.t then C.st (C.ep e.t + 2) - 1 else 0 := of_decide_eq_true (List.mem_filter.1 m).2
  split at m
  · exact ⟨by omega, (ok.le_end _ _).1 m⟩
  · omega

theorem div_bounds {E : Nat} (h : 0 < E) (t : Nat) : t / E * E ≤ t ∧ t < t / E * E + E := by
  have := Nat.div_add_mod t E; have := Nat.mod_lt t h; rw [Nat.mul_comm] ; omega

/-- Theorem 1(v): a version anchored at a ≥ L lives for E - L to 2E - 1 - L blocks. -/
theorem oneWord_life {E L a : Nat} (h : L < E) (l : L ≤ a) : let x := (oneWord E L).exp ((oneWord E L).idx a)
    a + (E - L) ≤ x ∧ x ≤ a + (2*E - 1 - L) := by
  have := div_bounds (E := E) (by omega) (a - L)
  simp only [oneWord, oneWordOn, uniClock, Nat.add_mul]; omega

/-- Theorem 1(v): every owed set was closed more than L blocks below the anchor. -/
theorem oneWord_lag {E L a k : Nat} (h : L < E) (hk : k ∈ (oneWord E L).req ((oneWord E L).idx a)) :
    (oneWord E L).cl k + L < a := by
  simp only [oneWord, oneWordOn, uniClock, List.mem_range] at hk ⊢
  have := (Nat.le_div_iff_mul_le (by omega)).1 hk
  simp only [Nat.succ_eq_add_one, Nat.add_mul] at *
  omega

end SpendWindowRules
