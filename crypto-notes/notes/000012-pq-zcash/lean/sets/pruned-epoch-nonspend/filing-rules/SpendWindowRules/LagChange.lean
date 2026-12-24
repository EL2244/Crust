import SpendWindowRules.RecordChain
/-! A change of lag under the one-word rule. A chain that runs under S below height U and under S' from U on is a chain of S'. -/
set_option linter.unusedSectionVars false
namespace SpendWindowRules
variable {W Rec : Type} [DecidableEq W]

/-- a and b are equal, or both at or above U. -/
def Same (U a b : Nat) : Prop := a = b ∨ (U ≤ a ∧ U ≤ b)

structure Agree (U : Nat) (S S' : Rule) (mk mk' : Nat → List W → Rec) : Prop where
  idx : ∀ h, h < U → S.idx h = S'.idx h
  exp : ∀ x, Same U (S.exp x) (S'.exp x)
  hold : ∀ x t b, t < U → Same U (S.hold x t b) (S'.hold x t b)
  cl : ∀ k, Same U (S.cl k) (S'.cl k)
  file : ∀ k, S.cl k < U → mk k = mk' k ∧ ∀ e : Ent W, e.t < U → inFile S k e = inFile S' k e

theorem step_agree {U : Nat} {S S' : Rule} {mk mk' : Nat → List W → Rec} (A : Agree U S S' mk mk')
    {s : St W Rec} (l : s.ht < U) (b : ∀ e ∈ s.store, e.t ≤ s.ht) (o : Op W) : step S mk s o = step S' mk' s o := by
  cases o with
  | act a =>
    by_cases c : a.h < s.ht
    · have i := A.idx a.h (by omega)
      have e1 : (s.ht ≤ S.exp (S'.idx a.h)) = (s.ht ≤ S'.exp (S'.idx a.h)) := by
        have := A.exp (S'.idx a.h); unfold Same at this; apply propext; omega
      have e2 : s.store.any (hit S s.ht a) = s.store.any (hit S' s.ht a) := by
        rw [Bool.eq_iff_iff]
        simp only [List.any_eq_true]
        refine exists_congr fun e => and_congr_right fun he => ?_
        have := A.hold e.x e.t e.fwd (Nat.lt_of_le_of_lt (b e he) l)
        have : (s.ht ≤ S.hold e.x e.t e.fwd) = (s.ht ≤ S'.hold e.x e.t e.fwd) := by
          unfold Same at this; apply propext; omega
        simp only [hit, i, this]
      simp only [step, ents, i, e1, e2]
    · simp [step, c]
  | tick =>
    have h := A.cl s.recs.length
    unfold Same at h
    by_cases c : s.ht = S.cl s.recs.length
    · have c' : s.ht = S'.cl s.recs.length := by omega
      obtain ⟨f1, f2⟩ := A.file s.recs.length (by omega)
      have : file S s.store s.recs.length = file S' s.store s.recs.length := by
        simp only [file]; congr 1
        exact List.filter_congr fun e he => f2 e (Nat.lt_of_le_of_lt (b e he) l)
      simp only [step, ← c, ← c', f1, this]
    · have c' : ¬ s.ht = S'.cl s.recs.length := by omega
      simp only [step, c, c']
      rfl

theorem run_agree {U : Nat} {S S' : Rule} (ok : S'.OK) {mk mk' : Nat → List W → Rec} (A : Agree U S S' mk mk') :
    ∀ (p : List (Op W)) (s : St W Rec), Inv S' mk' s → s.ht + ticks p < U →
      run S mk s (p ++ [.tick]) = run S' mk' s (p ++ [.tick])
  | [], s, I, h => by
    simp only [List.nil_append, run, step_agree A (s := s) (by omega) (fun e he => (I.ent e he).1)]
  | o :: p, s, I, h => by
    simp only [List.cons_append, run, step_agree A (s := s) (by omega) (fun e he => (I.ent e he).1)]
    cases e : step S' mk' s o with
    | none => rfl
    | some u =>
      have r : run S' mk' s [o] = some u := by simp [run, e]
      have := run_ht _ _ _ r
      exact run_agree ok A p u (inv_step ok s o u I e) (by cases o <;> simp [ticks] at * <;> omega)

/-- UPGRADE: blocks below U under the old rule and format, the rest under the new: one run of the new rule. -/
theorem upgrade {U : Nat} {S S' : Rule} (ok : S'.OK) {mk mk' : Nat → List W → Rec} (A : Agree U S S' mk mk')
    (p q : List (Op W)) (h : ticks p < U) :
    ((run S mk init (p ++ [.tick])).bind fun s => run S' mk' s q) = run S' mk' init ((p ++ [.tick]) ++ q) := by
  rw [run_agree ok A p init (inv_init _ _) (by simpa [init] using h), ← run_append]

/-- What the old node erased, the new rule does not need. -/
theorem prune_agree {U : Nat} {S S' : Rule} {mk mk' : Nat → List W → Rec} (A : Agree U S S' mk mk')
    {fl : Nat} (l : fl ≤ U) {s : St W Rec} (b : ∀ e ∈ s.store, e.t < U) : prune S fl s = prune S' fl s := by
  simp only [prune]; congr 1
  refine List.filter_congr fun e he => ?_
  have := A.hold e.x e.t e.fwd (b e he)
  unfold Same at this
  simp; omega

/-- The lag is L for anchors below U, and L' from U on. -/
def lagChange (E L L' U : Nat) : Clock := { uniClock E L with idx := fun h => (h - if h < U then L else L') / E }
theorem lagChange_ok {E L L' : Nat} (h : 1 < E) (l : L ≤ E) (l' : L' ≤ E) (U : Nat) : (lagChange E L L' U).OK where
  le_ep := (uniClock_ok h l).le_ep
  st_lt := (uniClock_ok h l).st_lt
  idx_le a := by
    simp only [lagChange]; split
    · exact (uniClock_ok h l).idx_le a
    · exact (uniClock_ok h l').idx_le a
theorem lagChange_agree (E L L' U : Nat) (mk : Nat → List W → Rec) :
    Agree U (oneWord E L) (oneWordOn (lagChange E L L' U)) mk mk :=
  ⟨fun h l => by simp [oneWord, oneWordOn, lagChange, uniClock, l], fun _ => .inl rfl, fun _ _ _ _ => .inl rfl,
    fun _ => .inl rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩

end SpendWindowRules
