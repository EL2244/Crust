import NistP.GoSmall.Trace.Link.Fine
/-! # Runs without a depth, and the checks of signatures over them -/
namespace NistP.GoSmall.Trace
open Classical Ssa

/-- From s on, over the primitives Φ and from the state σ, the code makes the calls l, returns v and leaves τ.  The data decide at each fork. -/
inductive Ssa.Run {p : ℕ} {I : Impl p} (P : Linked) (Φ : Call → St I → Option (St I)) : S → St I → List Call → List Arg → St I → Prop
  | go {s s' σ l v τ} : Ssa.step P s = .go s' → Run P Φ s' σ l v τ → Run P Φ s σ l v τ
  | ask {s c h y n σ σ' l v τ} : Ssa.step P s = .ask c h y n → c.reverse.foldlM (Trace.step Φ) σ = some σ' →
      Run P Φ (if I.truth (σ'.env h) then y else n) σ' l v τ → Run P Φ s σ (c.reverse ++ l) v τ
  | ret {s c v σ τ} : Ssa.step P s = .ret c v → c.reverse.foldlM (Trace.step Φ) σ = some τ → Run P Φ s σ c.reverse v τ

/-- The code makes the call c on some path from s. -/
inductive Ssa.Reaches (P : Linked) (c : Call) : S → Prop
  | go {s s'} : Ssa.step P s = .go s' → Reaches P c s' → Reaches P c s
  | here {s l h y n} : Ssa.step P s = .ask l h y n → c ∈ l → Reaches P c s
  | yes {s l h y n} : Ssa.step P s = .ask l h y n → Reaches P c y → Reaches P c s
  | no {s l h y n} : Ssa.step P s = .ask l h y n → Reaches P c n → Reaches P c s
  | ret {s l v} : Ssa.step P s = .ret l v → c ∈ l → Reaches P c s

/-- L has good calls that `main` makes on some path. -/
def Ssa.Source.Makes (files : Ssa.Source) (F : Forms) (main : String) (L : List Call) : Prop :=
  ∀ c ∈ L, files.good c ∧ Reaches (link F.prims files.whole files.package) c (start files.package ("main_" ++ main))

/-- With the inputs ι and zeros at `keep`, `main` runs to its end by calls among L, with zeros at `out` and a result that has the property Q. -/
def Ssa.Source.Ends {p : ℕ} {I : Impl p} (files : Ssa.Source) (F : Forms) (Φ : Call → St I → Option (St I)) (L : List Call)
    (main : String) (keep out : List Src) (inputs : List ℕ) (ι : ℕ → List ℕ) (Q : List (List ℕ) → Prop) : Prop :=
  ∀ σ : St I, σ.Kept keep → (∀ h ∈ inputs, I.is (σ.env h) (ι h)) → ∃ l vs τ r,
    Run (link F.prims files.whole files.package) Φ (start files.package ("main_" ++ main)) σ l vs τ ∧ l ⊆ L ∧ τ.Kept out ∧ List.Forall₂ τ.Has vs r ∧ Q r

/-- What a statement says of an entry: `Reads`, or one of the two below. -/
abbrev Reading := Ideal → String → List Src → List Src → List ℕ → (ℕ → List ℕ) → (List (List ℕ) → Prop) → Prop

/-- It follows from `Reads`, which also speaks of the paths that the data do not take. -/
def Ends (C : Curve) (files : Ssa.Source) (F : Forms) : Reading := fun D main keep out inputs ι Q =>
  ∃ L : List Call, files.Makes F main L ∧ ∀ I : Impl C.p, I.toLayout = F.layout → ∀ Φ, (∀ c ∈ L, Meets I D Φ c) → files.Ends F Φ L main keep out inputs ι Q

/-- It follows from `Link.Runs` in the same way. -/
def Link.Ends {F : Forms} {C : Curve} (h : Link.Pair C F) (lanes : Bool) (files : Ssa.Source) : Reading := fun D main keep out inputs ι Q =>
  ∃ L : List Call, files.Makes F main L ∧ (∃ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), ∀ c ∈ L, Does D sizes Φ c) ∧
    ∀ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), (∀ c ∈ L, Does D sizes Φ c) → files.Ends F Φ L main keep out inputs ι Q

/-! The statements of `Says.lean` on checks, for any reading. -/
namespace By
variable (X : Reading) (C : Curve) (R : ℕ) (U : Use)

def Verifies : Prop :=
  ∀ Q ≠ 0, ∀ (digest sig : Bytes) ι, digest.length ≤ 128 → ι 0 = bytes digest → ι 1 = bytes sig → ι 6 = bytes (C.encodeU Q) → ι 999 = [] → HasBase C U ι 0 → HasTables C U ι 200 0 1 Q → HasHead C U ι 310 1 Q →
    X (ideal C R Q ⟨U.shape, none⟩) "verify" U.keep U.keep ([0, 1, 6, 310, 999] ++ U.base ++ U.tables 200) ι
      (· = [[if digest ≠ [] ∧ sig.length = 2 * C.bytes ∧ Valid C Q digest sig then 1 else 0]])

def VerifiesOnce (once : Use) : Prop :=
  ∀ (q digest sig : Bytes) ι, digest.length ≤ 128 → ι 0 = bytes digest → ι 1 = bytes sig → ι 6 = bytes q → ι 999 = [] → HasBase C U ι 0 →
    X (ideal C R (pointOf C q) ⟨U.shape, once.shape⟩) "verifyOnce" once.keep once.keep ([0, 1, 6, 999] ++ U.base) ι
      (· = [[if pointOf C q ≠ 0 ∧ digest ≠ [] ∧ sig.length = 2 * C.bytes ∧ Valid C (pointOf C q) digest sig then 1 else 0]])

def VerifiesDER : Prop :=
  ∀ Q ≠ 0, ∀ (digest der : Bytes) ι, digest.length ≤ 128 → ι 0 = bytes digest → ι 1 = bytes der → ι 6 = bytes (C.encodeU Q) → ι 999 = [] → HasBase C U ι 0 → HasTables C U ι 200 0 1 Q → HasHead C U ι 310 1 Q →
    X (ideal C R Q ⟨U.shape, none⟩) "verifyDER" U.keep U.keep ([0, 1, 6, 310, 999] ++ U.base ++ U.tables 200) ι
      (· = [[if digest ≠ [] ∧ ∃ r < C.n, ∃ σ < C.n, der = Der.signature r σ ∧ C.EcdsaValid Q (Exec.bits2int C.toParams digest : ℕ) r σ then 1 else 0]])

def ChecksDER (once : Use) : Prop :=
  ∀ Q ≠ 0, ∀ (refused : Bool) (digest der : Bytes) ι, digest.length ≤ 128 → ι 0 = bytes digest → ι 1 = bytes der → ι 5 = [refused.toNat] → (¬ refused → ι 6 = bytes (C.encodeU Q)) → ι 999 = [] → HasBase C U ι 0 →
    X (ideal C R Q ⟨U.shape, once.shape⟩) "verifyDEROnce" once.keep once.keep ([0, 1, 5, 6, 999] ++ U.base) ι
      (· = [[if ¬ refused ∧ digest ≠ [] ∧ ∃ r < C.n, ∃ σ < C.n, der = Der.signature r σ ∧ C.EcdsaValid Q (Exec.bits2int C.toParams digest : ℕ) r σ then 1 else 0]])

def Checks (main : String) (error : Bool) (once : Option Use := none) : Prop :=
  ∀ Q ≠ 0, ∀ (refused : Bool) (digest sig : Bytes) ι, digest.length ≤ 128 → ι 0 = bytes digest → ι 1 = bytes sig → ι 5 = [refused.toNat] →
    (¬ refused → ι 6 = bytes (C.encodeU Q)) → ι 999 = [] → X (ideal C R Q ⟨U.shape, once.map (·.shape)⟩) main (once.getD U).both (once.getD U).both [0, 1, 5, 6, 999] ι
      (· = [if ¬ refused ∧ digest ≠ [] ∧ sig.length = 2 * C.bytes ∧ Valid C Q digest sig then 1 else 0] :: if error then [[refused.toNat]] else [])

end By

section
variable {p : ℕ} {I : Impl p} {P : Linked} {Φ : Call → St I → Option (St I)}

/-- STATUS: a run has one course and one result. -/
theorem Ssa.Run.unique {s σ l v τ l' v' τ'} (h : Run P Φ s σ l v τ) (h' : Run P Φ s σ l' v' τ') : l = l' ∧ v = v' ∧ τ = τ' := by
  induction h generalizing l' with
  | go e _ ih => cases h' with
    | go e' k => cases e.symm.trans e'; exact ih k
    | ask e' | ret e' => cases e.symm.trans e'
  | ask e a _ ih => cases h' with
    | ask e' a' k => cases e.symm.trans e'; cases a.symm.trans a'; exact (ih k).imp_left (congrArg _)
    | go e' | ret e' => cases e.symm.trans e'
  | ret e a => cases h' with
    | ret e' a' => cases e.symm.trans e'; cases a.symm.trans a'; exact ⟨rfl, rfl, rfl⟩
    | go e' | ask e' => cases e.symm.trans e'

theorem Ssa.Follows.run {d s t} (h : Follows P d s t) {σ v τ} (e : eval Φ t σ = some (v, τ)) : ∃ l, Run P Φ s σ l v τ ∧ l ⊆ t.calls := by
  induction h generalizing σ with
  | go a _ ih => exact (ih e).imp fun _ k => ⟨.go a k.1, k.2⟩
  | ask a _ _ iy in' =>
    simp only [eval, Option.bind_eq_some_iff] at e
    obtain ⟨u, b, e⟩ := e
    split at e <;> rename_i c
    · obtain ⟨l, r, k⟩ := iy e
      exact ⟨_, .ask a b (by rwa [if_pos c]), fun x hx => by simp only [Tree.calls, List.mem_append] at hx ⊢; exact hx.elim (.inl ∘ .inl) fun y => .inl (.inr (k y))⟩
    · obtain ⟨l, r, k⟩ := in' e
      exact ⟨_, .ask a b (by rwa [if_neg c]), fun x hx => by simp only [Tree.calls, List.mem_append] at hx ⊢; exact hx.elim (.inl ∘ .inl) fun y => .inr (k y)⟩
  | ret a =>
    simp only [eval, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨u, b, rfl, rfl⟩ := e
    exact ⟨_, .ret a b, fun _ => id⟩
  | more | cut => cases e

theorem Ssa.Follows.reaches {d s t} (h : Follows P d s t) {c} (m : c ∈ t.calls) : Reaches P c s := by
  induction h with
  | go a _ ih => exact .go a (ih m)
  | ask a _ _ iy in' =>
    simp only [Tree.calls, List.mem_append, List.mem_reverse] at m
    exact m.elim (·.elim (.here a) fun y => .yes a (iy y)) fun y => .no a (in' y)
  | ret a => exact .ret a (List.mem_reverse.1 m)
  | more | cut => cases m
end

theorem Ssa.Source.Tree.makes {files : Ssa.Source} {F main t} (h : files.Tree F main t) : files.Makes F main t.calls :=
  fun c m => ⟨List.all_eq_true.1 h.2 c m, h.1.reaches m⟩

/-- STATUS: what is read of a tree holds of the run, for all entries. -/
theorem ends {C files F D main keep out inputs ι Q} (h : Reads C files F D main keep out inputs ι Q) : Ends C files F D main keep out inputs ι Q := by
  obtain ⟨t, f, h⟩ := h
  refine ⟨t.calls, f.makes, fun I hI Φ m σ k i => ?_⟩
  obtain ⟨vs, τ, r, e, a⟩ := h I hI Φ m σ k i
  obtain ⟨l, x, y⟩ := f.1.run e
  exact ⟨l, vs, τ, r, x, y, a⟩

/-- STATUS: the same over words. -/
theorem Link.ends {F C} {h : Link.Pair C F} {lanes files D main keep out inputs ι Q} (k : Link.Runs h lanes files D main keep out inputs ι Q) : Link.Ends h lanes files D main keep out inputs ι Q := by
  obtain ⟨t, f, w, k⟩ := k
  refine ⟨t.calls, f.makes, w, fun Φ m σ a i => ?_⟩
  obtain ⟨vs, τ, r, e, a⟩ := k Φ m σ a i
  obtain ⟨l, x, y⟩ := f.1.run e
  exact ⟨l, vs, τ, r, x, y, a⟩

/-- Both readings. -/
def EndsBoth {F : Forms} {C : Curve} (h : Link.Pair C F) (lanes : Bool) (files : Ssa.Source) : Reading := fun D main keep out inputs ι Q =>
  Ends C files F D main keep out inputs ι Q ∧ Link.Ends h lanes files D main keep out inputs ι Q

theorem both {F C} {h : Link.Pair C F} {lanes files} (w : Link.OnWords h lanes files) {R : ℕ} (e : R = 2 ^ (64 * F.words)) {Q sh main keep out inputs ι P}
    (k : Reads C files F (ideal C R Q sh) main keep out inputs ι P) : EndsBoth h lanes files (ideal C R Q sh) main keep out inputs ι P := by
  subst e; exact ⟨ends k, Link.ends (w _ _ _ _ _ _ _ _ k)⟩

namespace By
variable {C : Curve} {R : ℕ} {U once : Use} {files : Ssa.Source} {F : Forms}

/-- STATUS: for `Reads` these are the statements of `Says.lean`. -/
theorem asSaid {main error o} : (Verifies (Reads C files F) C R U ↔ Trace.Verifies C R files F U) ∧ (VerifiesOnce (Reads C files F) C R U once ↔ Trace.VerifiesOnce C R files F U once) ∧
    (VerifiesDER (Reads C files F) C R U ↔ Trace.VerifiesDER C R files F U) ∧ (ChecksDER (Reads C files F) C R U once ↔ Trace.ChecksDER C R files F U once) ∧
    (Checks (Reads C files F) C R U main error o ↔ Trace.Checks C R files F U main error o) := ⟨.rfl, .rfl, .rfl, .rfl, .rfl⟩

variable {h : Link.Pair C F} {lanes : Bool} (w : Link.OnWords h lanes files) (e : R = 2 ^ (64 * F.words))
include w e
theorem verify (k : Trace.Verifies C R files F U) : Verifies (EndsBoth h lanes files) C R U := fun _ a _ _ _ b c d f g i j l => both w e (k _ a _ _ _ b c d f g i j l)
theorem verifyOnce (k : Trace.VerifiesOnce C R files F U once) : VerifiesOnce (EndsBoth h lanes files) C R U once := fun _ _ _ _ a b c d f g => both w e (k _ _ _ _ a b c d f g)
theorem verifyDER (k : Trace.VerifiesDER C R files F U) : VerifiesDER (EndsBoth h lanes files) C R U := fun _ a _ _ _ b c d f g i j l => both w e (k _ a _ _ _ b c d f g i j l)
theorem verifyDEROnce (k : Trace.ChecksDER C R files F U once) : ChecksDER (EndsBoth h lanes files) C R U once := fun _ a _ _ _ _ b c d f g i j => both w e (k _ a _ _ _ _ b c d f g i j)
theorem wholeVerify {main error o} (k : Trace.Checks C R files F U main error o) : Checks (EndsBoth h lanes files) C R U main error o := fun _ a _ _ _ _ b c d f g i => both w e (k _ a _ _ _ _ b c d f g i)
end By

/-- STATUS: of the numbers with as many bits as n, fewer than one in 2^193 is refused as a key. -/
theorem refusals_rare : ∀ C ∈ [P384, P521], ((Finset.range (2 ^ C.bits)).filter fun d => ¬ (0 < d ∧ d < C.n)).card * 2 ^ 193 < 2 ^ C.bits := by
  intro C hC
  have b : 0 < C.n ∧ C.n ≤ 2 ^ C.bits ∧ (2 ^ C.bits - C.n + 1) * 2 ^ 193 < 2 ^ C.bits := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> decide +kernel
  generalize 2 ^ C.bits = N at *
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) b.2.2
  refine (Finset.card_le_card (t := insert 0 (Finset.Ico C.n N)) fun d hd => ?_).trans ((Finset.card_insert_le ..).trans (by simp))
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hd ⊢
  omega

end NistP.GoSmall.Trace
