import MoulinHelped.Adaptive.Static.Proof.Redraw.Shape
import MoulinHelped.Adaptive.Static.Proof.Packed.ShapeWalk
/-! # The results of the programs are 0 past their sizes -/
open Moulin Moulin.Proof.Nonce
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Shared.Games Moulin.Proof
variable {S α β : Type}

/-- Each result meets P, where no round gets more replies than it has relations. -/
def Yields (P : β → Prop) : Program S β → Prop
  | .done b => P b | .fail => True | .step c k => ∀ r, r.length ≤ c.length → Yields P (k r)
variable {P : α → Prop} {Q : β → Prop} {p : Program S α} {q : Program S β}
theorem Yields.any (p : Program S α) : Yields (fun _ => True) p := by
  induction p with
  | done => trivial
  | fail => trivial
  | step c k ih => exact fun r _ => ih r
theorem Yields.bind {f : α → Program S β} (h : Yields P p) (hf : ∀ a, P a → Yields Q (f a)) : Yields Q (p >>= f) := by
  induction p with
  | done a => exact hf a h
  | fail => trivial
  | step c k ih => exact fun r hr => ih r (h r hr)
theorem Yields.map {f : α → β} (h : Yields P p) (hf : ∀ a, P a → Q (f a)) : Yields Q (f <$> p) := h.bind (f := fun a => .done (f a)) hf
theorem Yields.par (h : Yields P p) (h' : Yields Q q) : Yields (fun z => P z.1 ∧ Q z.2) (p.par q) := by
  induction p generalizing q with
  | done a => rw [Program.par]; exact h'.map fun b hb => ⟨h, hb⟩
  | fail => cases q <;> trivial
  | step c k ih =>
    cases q with
    | done b => rw [Program.par]; exact h.map fun a ha => ⟨ha, h'⟩
    | fail => trivial
    | step c' k' =>
      rw [Program.par]
      intro r hr
      rw [List.length_append] at hr
      exact ih _ (h _ (by simp)) (h' _ (by simp; omega))
theorem Yields.mono {P' : α → Prop} (h : Yields P p) (hp : ∀ a, P a → P' a) : Yields P' p := by
  induction p with
  | done a => exact hp a h
  | fail => trivial
  | step c k ih => exact fun r hr => ih r (h r hr)
theorem Yields.left {R : α × β → Prop} (h : Yields P p) (hp : ∀ a b, P a → R (a, b)) : Yields R (p.par q) :=
  (h.par (Yields.any q)).mono fun z hz => hp z.1 z.2 hz.1
theorem Yields.both {R : α × β → Prop} (h : Yields P p) (h' : Yields Q q) (hp : ∀ a b, P a → Q b → R (a, b)) : Yields R (p.par q) :=
  (h.par h').mono fun z hz => hp z.1 z.2 hz.1 hz.2
theorem yields_all [Zero α] {n : ℕ} {p : ℕ → Program S α} (h : ∀ i, Yields P (p i)) (h0 : P 0) : Yields (fun x => ∀ i, P (x i)) (all n p) := by
  have fold (L : List ℕ) : Yields (fun l : List α => ∀ a ∈ l, P a)
      ((L.map p).foldr (fun x y => (fun z : α × List α => z.1 :: z.2) <$> x.par y) (pure [])) := by
    induction L with
    | nil => exact nofun
    | cons a L ih => exact ((h a).par ih).map fun z hz b hb => (List.mem_cons.1 hb).elim (· ▸ hz.1) (hz.2 b)
  refine (fold _).map fun l hl i => ?_
  rw [List.getD_eq_getElem?_getD]
  rcases e : l[i]? with _ | a
  · exact h0
  · exact hl a (List.mem_of_getElem? e)
/-- The vector is 0 from place n on. -/
def Short [Zero α] (n : ℕ) (x : ℕ → α) : Prop := ∀ i, n ≤ i → x i = 0
theorem short_zero [Zero α] (n : ℕ) : Short n (0 : ℕ → α) := fun _ _ => rfl
variable [AddCommGroup S] [Module Fp S] [One S]
omit [Module Fp S] [One S] in
theorem short_below (n : ℕ) (x : ℕ → S) : Short n (below n x) := fun _ h => if_neg (not_lt.2 h)
omit [Module Fp S] [One S] in
theorem yields_masked (kept : Bool) (n : ℕ) (p : Pairs S) (v : ℕ → S) : Yields (Short n) (maskedOpen kept n p v) := fun r hr i hi => by
  simp only [List.length_map, List.length_range] at hr
  show (r.getD i 0).2 = 0
  rw [List.getD_eq_default _ _ (by omega)]; rfl
omit [AddCommGroup S] [Module Fp S] [One S] in
theorem yields_pure {b : β} (h : Q b) : Yields (S := S) Q (pure b) := h
section
attribute [local irreducible] Yields
theorem yields_noise (K : ℕ) (b : ℕ → ℕ → S) : Yields (fun coin => ∀ i f, coin i = some f → Short 121 f) (noiseAndMasks K b) := by
  unfold noiseAndMasks
  refine (Yields.any _).bind fun p _ => (Yields.any _).bind ?_
  rintro ⟨lt, hot⟩ -
  refine ((Yields.any _).par (yields_all (P := Short 121) (fun k => yields_masked _ _ _ _) (short_zero _))).bind ?_
  rintro ⟨y, tied⟩ ⟨-, h⟩
  refine yields_pure fun i f e => ?_
  split_ifs at e
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact h x
/-- The sizes mod P of the outputs of key generation. -/
def madeSize : Output → ℕ | .key => 2944 | .quotient => 1536 | .testBits => 2 | .tieMask => 21 | .seedCoin => 12 | .macKeys => 2968 | .tagTest => 56 | _ => 0
/-- Those of a batch. -/
def batchSize (m : ℕ) (Rv : ℕ → Prop) : Output → ℕ
  | .keyMask => 2816 | .macKeys => m | .nonce τ => if Rv τ then 2816 else 0 | .cross τ => if Rv τ then 256 else 0 | .noise τ => if Rv τ then 121 else 0 | _ => 0
omit [One S] in
theorem yields_gram (r : Row) (s : ℕ → S) : Yields (fun z => Short 128 z.1) (gram r s) := by
  unfold gram
  refine Yields.bind (Yields.any _) fun _ _ => ?_
  dsimp only
  refine Yields.bind (Yields.any _) fun _ _ => ?_
  exact yields_pure (short_below _ _)
theorem yields_test (r : Row) (c : ℕ → Num S) (x : ℕ → S) : Yields (Short 2) (keyTest r c x) := by
  unfold keyTest
  refine Yields.bind (Yields.any _) fun _ _ => ?_
  dsimp only
  refine Yields.bind (Yields.any _) fun _ _ => ?_
  exact yields_masked _ _ _ _
theorem yields_make (r : Row) (kept e : ℕ → S) :
    Yields (fun out => (∀ τ, out.revealed τ = none) ∧ ∀ x, Short (madeSize x) (out.shared x)) (keygenProgram r kept e) := by
  unfold keygenProgram
  dsimp only
  refine Yields.bind (P := fun z => Short 4352 z.1.1 ∧ Short 128 z.1.2.1) ?_ ?_
  · refine Yields.left (P := fun z : (ℕ → S) × (ℕ → S) × S => Short 4352 z.1 ∧ Short 128 z.2.1) ?_ fun _ _ h => h
    refine Yields.bind (Yields.any _) fun t _ => ?_
    exact Yields.both (yields_masked _ _ _ _) (yields_gram _ _) fun _ _ h h' => ⟨h, h'⟩
  rintro ⟨⟨tied, g, x1⟩, gates⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  refine Yields.bind (Yields.any _) fun _ _ => ?_
  refine Yields.bind (yields_test _ _ _) fun bits hb => ?_
  refine yields_pure ⟨fun _ => rfl, fun x => ?_⟩
  cases x
  case key => exact fun i hi => (if_neg (by simp only [madeSize] at hi; omega)).trans (h2 _ (by simp only [madeSize] at hi; omega))
  case quotient => exact fun i hi => h1 _ (by simp only [madeSize] at hi; omega)
  case testBits => exact hb
  case tieMask => exact short_below _ _
  case seedCoin => exact short_below _ _
  case macKeys => exact short_below _ _
  case tagTest => exact short_below _ _
  all_goals exact short_zero _
theorem yields_batch (r : Row) (kept e : ℕ → S) (K : ℕ) (live : ℕ → ℕ) :
    Yields (fun out => ∀ x, Short (batchSize (4 + 1284 * K) (fun τ => (out.revealed τ).isSome) x) (out.shared x)) (batchProgram r kept e K live) := by
  unfold batchProgram
  refine Yields.bind (Yields.par (P := fun z : (ℕ → ℕ → Fp) × (ℕ → ℕ → S) × (ℕ → ℕ → S) => (∀ i, Short 2816 (z.2.1 i)) ∧ ∀ i, Short 256 (z.2.2 i))
    ((Yields.any _).bind fun y _ => ?_) (yields_noise _ _)) ?_
  · refine Yields.bind (yields_all (P := Short 256) (fun k => yields_masked _ _ _ _) (short_zero _)) fun u hu => ?_
    exact yields_pure ⟨fun i => short_below _ _, hu⟩
  rintro ⟨⟨shown, nx, u⟩, coin⟩ ⟨⟨h1, h2⟩, h3⟩
  refine yields_pure fun x => ?_
  cases x
  case keyMask => exact short_below _ _
  case macKeys => exact short_below _ _
  case nonce τ => rcases e : coin τ with _ | f <;> simp only [batchSize, e] <;> first | exact short_zero _ | exact h1 τ
  case cross τ => rcases e : coin τ with _ | f <;> simp only [batchSize, e] <;> first | exact short_zero _ | exact h2 τ
  case noise τ => rcases e : coin τ with _ | f <;> simp only [batchSize, e] <;> first | exact short_zero _ | exact h3 τ f e
  all_goals exact short_zero _
end
variable {G : Setup}
theorem yields_walk {P : β → Prop} : ∀ (p : Program Affine β) n seen (γ : List (Broadcast G)) y, walk p n seen γ = some y → Yields P p → P y.1
  | .done _, _, _, _, _, h, hp => by simp only [walk, Option.some.injEq] at h; subst h; exact hp
  | .fail, _, _, _, _, h, _ => by simp [walk] at h
  | .step _ _, _, _, [], _, h, _ => by simp [walk] at h
  | .step _ k, _, _, _ :: γ, y, h, hp => yields_walk (k _) _ _ γ y h (hp _ (by simp [results]))
theorem yields_prog (t : Task G) (n : ℕ) : Yields (fun coin => ∀ i f, coin i = some f → Short 121 f) (Packed.prog t n) := by
  induction n with
  | zero => exact fun _ _ => yields_noise _ _
  | succ n ih =>
    rw [Packed.prog.eq_2]
    generalize Packed.prog t n = p at ih
    cases p with
    | step c k => exact ih _ (by simp)
    | done b => exact ih
    | fail => trivial
theorem short_coin {t : Task G} {γ : ℕ → Broadcast G} {τ : ℕ} {f : ℕ → Affine} (h : Packed.coinOf t γ τ = some f) : Short 121 f := by
  unfold Packed.coinOf at h
  split_ifs at h
  obtain ⟨o, ho, hf⟩ := Option.bind_eq_some_iff.1 h
  have c := yields_prog t 7
  unfold Packed.ends at ho
  generalize Packed.prog t 7 = p at ho c
  cases p with
  | step cl k =>
    dsimp only at ho
    have c' := c ((List.range cl.length).map (Packed.got t γ (τ % t.slots))) (by simp)
    generalize k ((List.range cl.length).map (Packed.got t γ (τ % t.slots))) = p at ho c'
    cases p with
    | done x => cases ho; exact c' _ _ hf
    | _ => cases ho
  | _ => cases ho
end MoulinHelped.Adaptive.More
