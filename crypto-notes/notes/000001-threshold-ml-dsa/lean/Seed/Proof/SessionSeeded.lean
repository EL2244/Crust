import Seed.Proof.SessionSeededSim
import Seed.Proof.CapsulesLong
import Seed.Proof.SessionSigned
/-! # The game with expanded seeds follows the simulator until a call meets a hidden seed -/
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {Ω Q α I G : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] [Fintype G] [Nonempty G]
theorem pair_le (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (get : Ω → I → G) (put : Ω → I → G → Ω)
    (h1 : ∀ ω i g, get (put ω i g) = Function.update (get ω) i g) (h2 : ∀ ω i, put ω i (get ω i) = ω)
    (h3 : ∀ ω i g g', put (put ω i g) i g' = put ω i g') (i j : I) :
    prob rep 𝒜 (fun _ ω _ => i ≠ j ∧ get ω i = get ω j) ≤ (Fintype.card G : ℝ≥0∞)⁻¹ := by
  rw [prob_draws]
  by_cases n : i = j
  · simp [n]
  have := card_meets_le (fun ω => get ω i) (put · i) (fun _ _ => by simp [h1]) (h2 · i) (h3 · i) univ
    (fun _ _ _ => mem_univ _) (fun ω => {get ω j}) (fun ω _ g => by simp [h1, Function.update_of_ne (Ne.symm n)]) 1
    fun _ _ => (card_singleton _).le
  have l0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have z0 : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.div_le_iff z0 (ENNReal.natCast_ne_top _), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl l0) (.inl (ENNReal.natCast_ne_top _))]
  refine le_trans ?_ (this.trans_eq (by simp))
  gcongr ?_ * _
  exact Nat.cast_le.2 (card_le_card fun z hz => Uq.mem_filter'.2 ⟨mem_univ _,
    mem_singleton.2 (Uq.mem_filter'.1 hz).2.2⟩)
omit [Fintype Ω] [Nonempty Ω] in
/-- The number of draws in A on which E holds. -/
def size (A : Finset Ω) (E : Ω → Prop) : ℝ≥0∞ := #{ω ∈ A | E ω}
theorem size_meets (get : Ω → G) (set : Ω → G → Ω) (get_set : ∀ ω g, get (set ω g) = g)
    (set_get : ∀ ω, set ω (get ω) = ω) (set_set : ∀ ω g g', set (set ω g) g' = set ω g') (A : Finset Ω) (S : Ω → Prop)
    (hA : ∀ ω ∈ A, S ω → ∀ g, set ω g ∈ A ∧ S (set ω g)) (b : G) :
    size A (fun ω => S ω ∧ get ω = b) ≤ (Fintype.card G : ℝ≥0∞)⁻¹ * #A := by
  unfold size
  convert meets_one get set get_set set_get set_set A S hA b
omit [Fintype Ω] [Nonempty Ω] in
theorem size_cover {A : Finset Ω} (s : Finset I) {E : I → Ω → Prop} {D : Ω → Prop} {c : ℝ≥0∞} {n : ℕ} (hn : #s ≤ n)
    (h1 : ∀ i, size A (E i) ≤ c * #A) (h2 : ∀ z, D z → ∃ i ∈ s, E i z) : size A D ≤ n * c * #A := by
  calc size A D ≤ ∑ i ∈ s, size A (E i) := by
        unfold size
        rw [← Nat.cast_sum, Nat.cast_le]
        refine (card_le_card fun z hz => ?_).trans card_biUnion_le
        obtain ⟨i, a, b⟩ := h2 z (mem_filter.1 hz).2
        exact mem_biUnion.2 ⟨i, a, mem_filter.2 ⟨(mem_filter.1 hz).1, b⟩⟩
    _ ≤ #s • (c * #A) := sum_le_card_nsmul _ _ _ fun i _ => h1 i
    _ ≤ _ := by rw [nsmul_eq_mul, mul_assoc]; gcongr
end Seed.Tree

set_option linter.unusedSectionVars false
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK O Rn Sg Gs Lg : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Gs] [Nonempty Gs] [Fintype Lg]
  [Nonempty Lg] (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (real : Bool) (kem : Kem Sd Cn EK DK Ct K)

theorem anyOf_some {T : Type} [Fintype T] {E : T → Prop} {t : T} (h : anyOf E = some t) : E t :=
  of_decide_eq_true (List.find?_some (p := fun t => decide (E t)) h)
theorem anyOf_none {T : Type} [Fintype T] {E : T → Prop} (h : anyOf E = none) (t : T) : ¬ E t := fun a =>
  List.find?_eq_none.1 h t (mem_toList.2 (mem_univ t)) (decide_eq_true a)
theorem anyOf_not {T : Type} [Fintype T] {E : T → Prop} (h : ¬ ∃ t, E t) : anyOf E = none :=
  List.find?_eq_none.2 fun t _ a => h ⟨t, of_decide_eq_true a⟩
theorem anyOf_eq {T : Type} [Fintype T] {E : T → Prop} {t : T} (h : E t) (u : ∀ t', E t' → t' = t) :
    anyOf E = some t := by
  cases e : anyOf E with
  | none => exact absurd h (anyOf_none e t)
  | some s => rw [u s (anyOf_some e)]

/-- No two processes at one address have one seed, and no two parties one secret. -/
def Apart (z : XDraws w Dg Y Ss Gs Lg) : Prop :=
  (∀ π ρ, w.attempt ρ = w.attempt π → w.point ρ = w.point π → z.2.1 ρ = z.2.1 π → ρ = π) ∧ Function.Injective z.2.2.1
/-- The tables with the draws of y at the holders' seeds. -/
def bartered (z : XDraws w Dg Y Ss Gs Lg) : Expand w Ss Gs Lg where
  pre s i u := ((anyOf fun π => w.attempt π = s ∧ w.point π = i ∧ z.2.1 π = u).map fun π =>
    (z.1.1.1.1 (.inl π), z.1.2 (.inl π))).getD (z.2.2.2.pre s i u)
  post r i u := (((ownerAt r i).filter (z.2.1 · = u)).map fun _ =>
    (z.1.1.1.2.2 r i, z.1.1.2.part r i, z.1.1.2.blind r i)).getD (z.2.2.2.post r i u)
  lasting u := ((anyOf fun a => z.2.2.1 a = u).map fun a => (z.1.1.1.1 (.inr a), z.1.1.1.2.1 a)).getD
    (z.2.2.2.lasting u)
def barter (z : XDraws w Dg Y Ss Gs Lg) : XDraws w Dg Y Ss Gs Lg :=
  if Apart z then (expand z, z.2.1, z.2.2.1, bartered z) else z
theorem barter_apart {z : XDraws w Dg Y Ss Gs Lg} : Apart (barter z) ↔ Apart z := by
  unfold barter; split_ifs <;> rfl
theorem barter_barter (z : XDraws w Dg Y Ss Gs Lg) : barter (barter z) = z := by
  by_cases h : Apart z
  swap
  · simp only [barter, h, if_false]
  have e : barter z = (expand z, z.2.1, z.2.2.1, bartered z) := if_pos h
  rw [barter, if_pos (barter_apart.2 h), e]
  obtain ⟨⟨⟨⟨sd, own, cn⟩, d⟩, ss⟩, g, l, T⟩ := z
  have p1 : ∀ π, (anyOf fun ρ => w.attempt ρ = w.attempt π ∧ w.point ρ = w.point π ∧ g ρ = g π) = some π := fun π =>
    anyOf_eq ⟨rfl, rfl, rfl⟩ fun ρ a => h.1 π ρ a.1 a.2.1 a.2.2
  have p2 : ∀ a, (anyOf fun b => l b = l a) = some a := fun a => anyOf_eq rfl fun b e => h.2 e
  refine Prod.ext (Prod.ext (Prod.ext (Prod.ext (funext fun a => ?_) (Prod.ext (funext fun a => ?_) ?_)) ?_)
    (funext fun a => ?_)) (Prod.ext rfl (Prod.ext rfl ?_))
  · cases a <;> simp [expand, bartered, p1, p2]
  · simp [expand, bartered, p2]
  · funext r i j b
    cases e : ownerAt (w := w) r i <;> simp [expand, bartered, e, Option.filter_some]
  · cases d
    simp only [expand, Draws.mk.injEq, true_and, and_true]
    constructor <;> funext r i <;> cases e : ownerAt (w := w) r i <;> simp [bartered, e, Option.filter_some]
  · cases a <;> simp [expand, bartered, p1]
  · cases T
    simp only [bartered, Expand.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext s i u
      cases e : anyOf fun π => w.attempt π = s ∧ w.point π = i ∧ g π = u with
      | none => simp
      | some π => obtain ⟨rfl, rfl, rfl⟩ := anyOf_some e; simp [expand]
    · funext r i u
      cases e : (ownerAt (w := w) r i).filter (g · = u) with
      | none => simp
      | some π =>
        obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
        obtain rfl : g π = u := by simpa using e2
        simp [expand, e1]
    · funext u
      cases e : anyOf fun a => l a = u with
      | none => simp
      | some a => obtain rfl := anyOf_some e; simp [expand]

/-- The call holds the seed or secret of a holder that has not been read. -/
def Finds (z : XDraws w Dg Y Ss Gs Lg) (xs : List (XCall w Dg O Rn Sg Gs Lg)) : XCall w Dg O Rn Sg Gs Lg → Prop
  | .pre s i u => ∃ π, (w.attempt π = s ∧ w.point π = i) ∧ π ∉ exAfter sig kem z.1 xs ∧ z.2.1 π = u
  | .coins r i u .. | .part r i u => ∃ π, ownerAt r i = some π ∧ π ∉ exAfter sig kem z.1 xs ∧ z.2.1 π = u
  | .lasting u => ∃ a, a ∉ coAfter sig kem z.1 xs ∧ z.2.2.1 a = u
  | _ => False
def Spoilt (z : XDraws w Dg Y Ss Gs Lg) (xs : List (XCall w Dg O Rn Sg Gs Lg)) : Prop :=
  ¬ Apart z ∨ ∃ x ys, x :: ys <:+ xs ∧ Finds sig kem z ys x

theorem answer_barter {z : XDraws w Dg Y Ss Gs Lg} {xs x} (h : Apart z) (hf : ¬ Finds sig kem (barter z) xs x) :
    xAnswer sig real kem z xs x = simRep sig real kem (barter z) xs x := by
  rw [show barter z = (expand z, z.2.1, z.2.2.1, bartered z) from if_pos h] at hf ⊢
  have post : ∀ {β : Type} r i u (f : _ → β), (¬ ∃ π, ownerAt r i = some π ∧ π ∉ exAfter sig kem (expand z) xs ∧
      z.2.1 π = u) → f (z.2.2.2.post r i u) = shownBy (exAfter sig kem (expand z) xs) (coAfter sig kem (expand z) xs)
        (((ownerAt r i).filter (z.2.1 · = u)).map .inl) (f ((bartered z).post r i u)) fun _ =>
          f ((expand z).1.1.2.2 r i, (expand z).1.2.part r i, (expand z).1.2.blind r i) := fun r i u f hf => by
    cases e : (ownerAt (w := w) r i).filter (z.2.1 · = u) with
    | none => simp [shownBy, bartered, e]
    | some π =>
      obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
      obtain rfl : z.2.1 π = u := by simpa using e2
      have : π ∈ exAfter sig kem (expand z) xs := by_contra fun n => hf ⟨π, e1, n, rfl⟩
      exact Eq.trans (by simp [expand, e1]) (if_pos this).symm
  cases x with
  | signed x => rfl
  | processSeed π => exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  | longTerm a => exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  | coins r i u j t => exact post r i u (·.1 j t) hf
  | part r i u => exact post r i u (·.2) hf
  | pre s i u =>
    simp only [xAnswer, simRep]
    cases e : anyOf fun π => w.attempt π = s ∧ w.point π = i ∧ z.2.1 π = u with
    | none => simp [shownBy, bartered, e]
    | some π =>
      obtain ⟨rfl, rfl, rfl⟩ := anyOf_some e
      have : π ∈ exAfter sig kem (expand z) xs := by_contra fun n => hf ⟨π, ⟨rfl, rfl⟩, n, rfl⟩
      exact Eq.trans (by simp [expand]) (if_pos this).symm
  | lasting u =>
    simp only [xAnswer, simRep]
    cases e : anyOf fun a => z.2.2.1 a = u with
    | none => simp [shownBy, bartered, e]
    | some a =>
      obtain rfl := anyOf_some e
      have : a ∈ coAfter sig kem (expand z) xs := by_contra fun n => hf ⟨a, n, rfl⟩
      exact Eq.trans (by simp [expand]) (if_pos this).symm

/-! ## The chance of a find -/
theorem step_grows {w' : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} (z : Draws w' Dg Y) (σ : State w' Dg)
    (u : Call w' Dg) : σ.book.corrupt ⊆ (step z σ Safe u).book.corrupt ∧
      σ.book.exposed ⊆ (step z σ Safe u).book.exposed := by
  have bk : ∀ c, σ.book.corrupt ⊆ (σ.book.step Safe c).corrupt ∧ σ.book.exposed ⊆ (σ.book.step Safe c).exposed :=
    fun c => by
      unfold Book.step
      split_ifs
      exacts [⟨(move_grows _ c).1, (move_grows _ c).2.1⟩, ⟨Subset.refl _, Subset.refl _⟩]
  cases u with
  | round π x => simp only [step]; split <;> exact ⟨Subset.refl _, Subset.refl _⟩
  | fix t => simp only [step]; split_ifs <;> exact ⟨Subset.refl _, Subset.refl _⟩
  | hash x => cases x <;> exact ⟨Subset.refl _, Subset.refl _⟩
  | corrupt a => exact bk _
  | erase π b => exact bk _
  | vote => exact bk _
  | tail => exact bk _
  | testSeed => exact bk _
  | testTail => exact bk _
  | _ => exact ⟨Subset.refl _, Subset.refl _⟩
theorem after_grows (y : SDraws w Dg Y Ss) {xs ys : List (XCall w Dg O Rn Sg Gs Lg)} (h : ys <:+ xs) :
    coAfter sig kem y ys ⊆ coAfter sig kem y xs ∧ exAfter sig kem y ys ⊆ exAfter sig kem y xs := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => exact ⟨Subset.refl _, Subset.refl _⟩
  | cons x l ih =>
    suffices coAfter sig kem y (l ++ ys) ⊆ coAfter sig kem y (x :: (l ++ ys)) ∧
      exAfter sig kem y (l ++ ys) ⊆ exAfter sig kem y (x :: (l ++ ys)) from ⟨ih.1.trans this.1, ih.2.trans this.2⟩
    cases x with
    | signed x =>
      change _ ⊆ (sStep sig _ _ _ (sState sig kem y _) x).book.corrupt ∧
        _ ⊆ (sStep sig _ _ _ (sState sig kem y _) x).book.exposed
      cases x with
      | kem u =>
        cases u with
        | game u =>
          simp only [sStep]
          split_ifs
          exacts [⟨Subset.refl _, Subset.refl _⟩, step_grows _ _ _]
        | _ => exact ⟨Subset.refl _, Subset.refl _⟩
      | round => simp only [sStep]; split <;> exact ⟨Subset.refl _, Subset.refl _⟩
      | fix => simp only [sStep]; split_ifs <;> exact ⟨Subset.refl _, Subset.refl _⟩
      | _ => exact ⟨Subset.refl _, Subset.refl _⟩
    | _ => exact ⟨Subset.refl _, Subset.refl _⟩

/-- The same answers, with the search among holders that have been read. -/
def readRep (z : XDraws w Dg Y Ss Gs Lg) (xs : List (XCall w Dg O Rn Sg Gs Lg)) :
    (x : XCall w Dg O Rn Sg Gs Lg) → x.Reply Y Ss
  | .pre s i u => ((anyOf fun π => π ∈ exAfter sig kem z.1 xs ∧ w.attempt π = s ∧ w.point π = i ∧ z.2.1 π = u).map
      fun π => (z.1.1.1.1 (.inl π), z.1.2 (.inl π))).getD (z.2.2.2.pre s i u)
  | .lasting u => ((anyOf fun a => a ∈ coAfter sig kem z.1 xs ∧ z.2.2.1 a = u).map fun a =>
      (z.1.1.1.1 (.inr a), z.1.1.1.2.1 a)).getD (z.2.2.2.lasting u)
  | x => simRep sig real kem z xs x
theorem readRep_eq {z : XDraws w Dg Y Ss Gs Lg} (h : Apart z) : simRep (O := O) (Rn := Rn) (Sg := Sg) sig real kem z =
    readRep sig real kem z := by
  funext xs x
  cases x with
  | pre s i u =>
    simp only [simRep, readRep]
    cases e : anyOf fun π => w.attempt π = s ∧ w.point π = i ∧ z.2.1 π = u with
    | none => rw [show anyOf _ = none from anyOf_not fun ⟨π, a⟩ => anyOf_none e π a.2]; rfl
    | some π =>
      obtain ⟨rfl, rfl, rfl⟩ := anyOf_some e
      by_cases hπ : π ∈ exAfter sig kem z.1 xs
      · rw [anyOf_eq (t := π) ⟨hπ, rfl, rfl, rfl⟩ fun ρ a => h.1 π ρ a.2.1 a.2.2.1 a.2.2.2]
        exact if_pos hπ
      · rw [show anyOf _ = none from anyOf_not fun ⟨ρ, a⟩ => hπ (h.1 π ρ a.2.1 a.2.2.1 a.2.2.2 ▸ a.1)]
        exact if_neg hπ
  | lasting u =>
    simp only [simRep, readRep]
    cases e : anyOf fun a => z.2.2.1 a = u with
    | none => rw [show anyOf _ = none from anyOf_not fun ⟨π, a⟩ => anyOf_none e π a.2]; rfl
    | some a =>
      obtain rfl := anyOf_some e
      by_cases ha : a ∈ coAfter sig kem z.1 xs
      · rw [anyOf_eq (t := a) ⟨ha, rfl⟩ fun b c => h.2 c.2]
        exact if_pos ha
      · rw [show anyOf _ = none from anyOf_not fun ⟨b, c⟩ => ha (h.2 c.2 ▸ c.1)]
        exact if_neg ha
  | _ => rfl
/-- The answers read the seeds and secrets of holders that have been read alone. -/
theorem readRep_congr {z : XDraws w Dg Y Ss Gs Lg} {g : Pr → Gs} {l : P → Lg} {xs x}
    (hg : ∀ π ∈ exAfter sig kem z.1 xs, g π = z.2.1 π) (hl : ∀ a ∈ coAfter sig kem z.1 xs, l a = z.2.2.1 a) :
    readRep (O := O) (Rn := Rn) (Sg := Sg) sig real kem (z.1, g, l, z.2.2.2) xs x = readRep sig real kem z xs x := by
  have post : ∀ {β : Type} r i u (v : β) f, shownBy (exAfter sig kem z.1 xs) (coAfter sig kem z.1 xs)
      (((ownerAt (w := w) r i).filter (g · = u)).map .inl) v f = shownBy (exAfter sig kem z.1 xs)
        (coAfter sig kem z.1 xs) (((ownerAt r i).filter (z.2.1 · = u)).map .inl) v f := fun r i u v f => by
    cases ownerAt (w := w) r i with
    | none => rfl
    | some π =>
      by_cases hπ : π ∈ exAfter sig kem z.1 xs
      · simp only [Option.filter_some, hg π hπ]
      · by_cases a : g π = u <;> by_cases b : z.2.1 π = u <;> simp [Option.filter_some, a, b, shownBy, HolderIn, hπ]
  cases x with
  | signed x => rfl
  | coins r i u j t => exact post r i u _ _
  | part r i u => exact post r i u _ _
  | pre s i u =>
    simp only [readRep]
    rw [show (fun π => π ∈ exAfter sig kem z.1 xs ∧ w.attempt π = s ∧ w.point π = i ∧ g π = u) = _ from
      funext fun π => propext (and_congr_right fun a => by rw [hg π a])]
  | lasting u =>
    simp only [readRep]
    rw [show (fun a => a ∈ coAfter sig kem z.1 xs ∧ l a = u) = _ from
      funext fun a => propext (and_congr_right fun b => by rw [hl a b])]
  | processSeed π => exact ite_congr rfl (fun a => congrArg some (hg π a)) fun _ => rfl
  | longTerm a => exact ite_congr rfl (fun b => congrArg some (hl a b)) fun _ => rfl

/-- The call is one of the three oracles. -/
def isExpand : XCall w Dg O Rn Sg Gs Lg → Bool := (· matches .pre .. | .lasting _ | .coins .. | .part ..)
section Step
variable {xs : List (XCall w Dg O Rn Sg Gs Lg)} {A : Finset (XDraws w Dg Y Ss Gs Lg)}
  (hA : Tree.Whole (readRep sig real kem) xs A)
include hA
theorem seed_le (π u) : Tree.size A (fun z => π ∉ exAfter sig kem z.1 xs ∧ z.2.1 π = u) ≤
    (Fintype.card Gs : ℝ≥0∞)⁻¹ * #A :=
  Tree.size_meets (fun z : XDraws w Dg Y Ss Gs Lg => z.2.1 π) (fun z g => (z.1, Function.update z.2.1 π g, z.2.2))
    (fun _ _ => by simp) (fun _ => by simp) (fun _ _ _ => by simp) A (fun z => π ∉ exAfter sig kem z.1 xs)
    (fun z hz hs g => ⟨hA z hz _ fun y ys hy => readRep_congr sig real kem (fun ρ a => Function.update_of_ne
      (fun e : ρ = π => hs ((after_grows sig kem z.1 ((List.suffix_cons y ys).trans hy)).2 (e ▸ a))) _ _)
      fun _ _ => rfl, hs⟩) u
theorem secret_le (a u) : Tree.size A (fun z => a ∉ coAfter sig kem z.1 xs ∧ z.2.2.1 a = u) ≤
    (Fintype.card Lg : ℝ≥0∞)⁻¹ * #A :=
  Tree.size_meets (fun z : XDraws w Dg Y Ss Gs Lg => z.2.2.1 a)
    (fun z g => (z.1, z.2.1, Function.update z.2.2.1 a g, z.2.2.2))
    (fun _ _ => by simp) (fun _ => by simp) (fun _ _ _ => by simp) A (fun z => a ∉ coAfter sig kem z.1 xs)
    (fun z hz hs g => ⟨hA z hz _ fun y ys hy => readRep_congr sig real kem (fun _ _ => rfl) fun b c =>
      Function.update_of_ne
        (fun e : b = a => hs ((after_grows sig kem z.1 ((List.suffix_cons y ys).trans hy)).1 (e ▸ c))) _ _, hs⟩) u
theorem find_le {R : ℕ} (hR : Restarts w R) (x) : Tree.size A (Finds sig kem · xs x) ≤ (isExpand x).toNat *
    (R * (Fintype.card Gs : ℝ≥0∞)⁻¹ + Fintype.card P * (Fintype.card Lg : ℝ≥0∞)⁻¹) * #A := by
  have owned : ∀ r i u, Tree.size A (fun z => ∃ π, ownerAt (w := w) r i = some π ∧ π ∉ exAfter sig kem z.1 xs ∧
      z.2.1 π = u) ≤ R * (Fintype.card Gs : ℝ≥0∞)⁻¹ * #A := fun r i u =>
    Tree.size_cover (ownerAt r i).toFinset (le_trans (by cases ownerAt (w := w) r i <;> simp) hR.1)
      (seed_le sig real kem hA · u) fun z ⟨π, a, b⟩ => ⟨π, by simp [a], b⟩
  have up : ∀ {a b c d : ℝ≥0∞}, a ≤ b * d → a ≤ ((1 : ℕ) : ℝ≥0∞) * (b + c) * d := fun h =>
    h.trans (by rw [Nat.cast_one, one_mul]; gcongr; exact le_self_add)
  cases x with
  | pre s i u =>
    exact up (Tree.size_cover {π | w.attempt π = s ∧ w.point π = i} (hR.2 s i) (seed_le sig real kem hA · u)
      fun z ⟨π, a, b⟩ => ⟨π, mem_filter.2 ⟨mem_univ _, a⟩, b⟩)
  | coins r i u j t => exact up (owned r i u)
  | part r i u => exact up (owned r i u)
  | lasting u =>
    rw [add_comm]
    exact up (Tree.size_cover univ card_univ.le (secret_le sig real kem hA · u) fun z ⟨a, b⟩ => ⟨a, mem_univ _, b⟩)
  | _ => exact le_of_eq_of_le (Nat.cast_eq_zero.2 (card_eq_zero.2 (eq_empty_of_forall_notMem fun z hz =>
      (mem_filter.1 hz).2))) zero_le
end Step
theorem finds_le {R : ℕ} (hR : Restarts w R) (𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg α) (q : ℕ)
    (hq : 𝒜.Calls isExpand q) :
    Tree.prob (readRep sig real kem) 𝒜 (fun _ z xs => ∃ x ys, x :: ys <:+ xs ∧ Finds sig kem z ys x) ≤
      q * (R * (Fintype.card Gs : ℝ≥0∞)⁻¹ + Fintype.card P * (Fintype.card Lg : ℝ≥0∞)⁻¹) := by
  have h2 := Tree.hits_le (readRep sig real kem) (fun z xs x => Finds sig kem z xs x) (fun _ _ => False) (fun _ => 0)
    isExpand _ (fun xs x A hA => by
      rw [zero_mul, add_zero, zero_add]
      exact find_le sig real kem hA hR x) (fun _ _ _ => by simp) 𝒜 q hq
  exact (Tree.prob_mono _ 𝒜 fun _ z xs h => .inr h).trans (h2.trans_eq (zero_add _))

theorem apart_le {R : ℕ} (hR : Restarts w R) (rep) (𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg α) :
    Tree.prob rep 𝒜 (fun _ (z : XDraws w Dg Y Ss Gs Lg) _ => ¬ Apart z) ≤
      Fintype.card Pr * (R * (Fintype.card Gs : ℝ≥0∞)⁻¹) +
        Fintype.card P * (Fintype.card P * (Fintype.card Lg : ℝ≥0∞)⁻¹) := by
  have a := fun π ρ => Tree.pair_le rep 𝒜 (fun z : XDraws w Dg Y Ss Gs Lg => z.2.1)
    (fun z i g => (z.1, Function.update z.2.1 i g, z.2.2)) (fun _ _ _ => rfl) (fun _ _ => by simp)
    (fun _ _ _ _ => by simp) ρ π
  have b := fun a a' => Tree.pair_le rep 𝒜 (fun z : XDraws w Dg Y Ss Gs Lg => z.2.2.1)
    (fun z i g => (z.1, z.2.1, Function.update z.2.2.1 i g, z.2.2.2)) (fun _ _ _ => rfl) (fun _ _ => by simp)
    (fun _ _ _ _ => by simp) a a'
  have sum : ∀ {I : Type} (s : Finset I) (E : I → α → XDraws w Dg Y Ss Gs Lg → _ → Prop) (c : ℝ≥0∞) (n : ℕ), #s ≤ n →
      (∀ i, Tree.prob rep 𝒜 (E i) ≤ c) → Tree.prob rep 𝒜 (fun a z xs => ∃ i ∈ s, E i a z xs) ≤ n * c :=
    fun s E c n hn h => (Tree.prob_exists_le rep 𝒜 s E).trans ((sum_le_card_nsmul _ _ _ fun i _ => h i).trans
      (by rw [nsmul_eq_mul]; gcongr))
  refine (Tree.prob_mono rep 𝒜 fun _ z _ h => ?_).trans ((Tree.prob_or_le rep 𝒜 _ _).trans (add_le_add
    (sum univ _ _ _ card_univ.le fun π => sum {ρ | w.attempt ρ = w.attempt π ∧ w.point ρ = w.point π} _ _ R
      (hR.2 _ _) (a π)) (sum univ _ _ _ card_univ.le fun a => sum univ _ _ _ card_univ.le (b a))))
  rcases not_and_or.1 h with h | h
  · simp only [not_forall] at h
    obtain ⟨π, ρ, h1, h2, h3, h4⟩ := h
    exact .inl ⟨π, mem_univ _, ρ, mem_filter.2 ⟨mem_univ _, h1, h2⟩, h4, h3⟩
  · obtain ⟨a, b, e, n⟩ := Function.not_injective_iff.1 h
    exact .inr ⟨a, mem_univ _, b, mem_univ _, n, e⟩

theorem expands : Expands Y Gs Lg sig kem := fun α real 𝒜 E R q hR hq => by
  rw [signed_eq, xPlay, Tree.chance_list (xAnswer sig real kem)]
  refine (Tree.close_until (Function.Involutive.toPerm barter barter_barter) _ (simRep sig real kem) (Spoilt sig kem)
    (fun z x xs => Or.imp_right fun ⟨y, ys, a, b⟩ => ⟨y, ys, a.trans (List.suffix_cons x xs), b⟩)
    (fun z xs x hb => ?_) _ _ (fun a z xs hb => ?_) 𝒜).trans ?_
  · exact answer_barter sig real kem (barter_apart.1 (by_contra fun n => hb (.inl n)))
      fun a => hb (.inr ⟨x, xs, List.suffix_rfl, a⟩)
  · have h : Apart z := barter_apart.1 (by_contra fun n => hb (.inl n))
    show _ ↔ E a _ ((barter z).1.1.2.to _) (sState sig kem (barter z).1 _)
    rw [show barter z = (expand z, z.2.1, z.2.2.1, bartered z) from if_pos h]
  · have mid : Tree.prob (simRep sig real kem) 𝒜 (fun _ z xs => Apart z ∧
        ∃ x ys, x :: ys <:+ xs ∧ Finds sig kem z ys x) ≤ Tree.prob (readRep sig real kem) 𝒜
          fun _ z xs => ∃ x ys, x :: ys <:+ xs ∧ Finds sig kem z ys x :=
      Tree.prob_le_of_equiv (Equiv.refl _) _ _ 𝒜 _ _ fun z => by
        by_cases h : Apart z
        · rw [readRep_eq sig real kem h]
          exact le_of_eq (Tree.val_congr _
            (fun _ _ => ite_congr (propext (and_iff_right h)) (fun _ => rfl) fun _ => rfl) _ _)
        · simp only [h, false_and, if_false, Tree.val_const, zero_le]
    have g0 : (Fintype.card Gs : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have l0 : (Fintype.card Lg : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    refine (ENNReal.toReal_mono (by finiteness) ((Tree.prob_mono _ 𝒜 fun _ z xs h =>
      (Classical.em (Apart z)).symm.imp_right fun a => ⟨a, h.resolve_left (not_not.2 a)⟩).trans
        ((Tree.prob_or_le _ 𝒜 _ _).trans (add_le_add (apart_le hR _ 𝒜)
          (mid.trans (finds_le sig real kem hR 𝒜 q hq)))))).trans_eq ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [guess, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
    ring

theorem ifRead_calls {β : Type} {o : SCall w Dg O Rn Sg → Bool} {a v}
    {q : Pr ⊕ P → Ss → SProg w Dg Y Ss O Rn Sg (Option β)} {n c : ℕ} (h0 : ∀ a, (o (.signSeed a)).toNat ≤ c)
    (h : ∀ a s, (q a s).Calls o n) : (ifRead a v q).Calls o (c + n) := by
  cases a with
  | none => exact Prog.Calls.pure _ _
  | some a =>
    refine ((Prog.Calls.call _).mono (h0 a)).bind fun x => ?_
    cases x with
    | none => exact Prog.Calls.pure _ _
    | some s => exact (h a s).map
/-- The simulator's own calls cost c each under the mark o, and o' marks the calls that it passes on. -/
theorem toSigned_calls {o : SCall w Dg O Rn Sg → Bool} {o' : XCall w Dg O Rn Sg Gs Lg → Bool} (c k : ℕ)
    (h : ∀ x, (o x).toNat ≤ k * (o' (.signed x)).toNat) (h1 : ∀ a, (o (.signSeed a)).toNat ≤ c)
    (h2 : ∀ x, (x matches .keySeed _ | .lasting _ | .kemCoins .. | .game (.coins ..)) → (o (.kem x)).toNat ≤ c)
    (h3 : ∀ x, 3 * c ≤ k * (o' x).toNat) {𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg α} {n : ℕ} (hn : 𝒜.Calls o' n) :
    (toSigned 𝒜).Calls o (k * n) := by
  refine Prog.Calls.sample_bind fun e => Prog.Calls.via (fun x => ?_) hn
  have ask := fun x hx => (Prog.Calls.call (R := SCall.Reply Y Ss) (o := o) (.kem x)).mono (h2 x hx)
  cases x with
  | signed y => exact (Prog.Calls.call _).mono (h y)
  | pre s i u => exact (ifRead_calls h1 fun _ _ => (ask _ rfl).map).mono (le_trans (by omega) (h3 _))
  | coins r i u j t => exact (ifRead_calls h1 fun _ _ => (ask _ rfl).map).mono (le_trans (by omega) (h3 _))
  | part r i u => exact (ifRead_calls h1 fun _ _ => (ask _ rfl).map).mono (le_trans (by omega) (h3 _))
  | processSeed π =>
    unfold seededHost
    refine (ifRead_calls (n := 0) h1 fun _ _ => ?_).mono (le_trans (by omega) (h3 _))
    exact Prog.Calls.pure _ _
  | longTerm a =>
    unfold seededHost
    refine (ifRead_calls (n := 0) h1 fun _ _ => ?_).mono (le_trans (by omega) (h3 _))
    exact Prog.Calls.pure _ _
  | lasting u =>
    refine (ifRead_calls (n := c + (c + 0)) h1 fun a _ => (ask _ rfl).bind fun _ => Prog.Calls.bind ?_
      fun _ => Prog.Calls.pure _ 0).mono (le_trans (by omega) (h3 _))
    cases a with
    | inl π => exact Prog.Calls.pure _ _
    | inr a => exact ask _ rfl

/-- The claims with expanded seeds follow from those with signatures. -/
theorem xbounds_of {T} (hS : SBounds Y sig kem T) : XBounds Y Gs Lg sig kem T := by
  intro N B R ε η γ hw hR hγ h1 h2 h3
  obtain ⟨holds, hidden⟩ := hS N B ε η γ hw hγ h1 h2 h3
  have all : ∀ {α : Type} {𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg α} {q}, 𝒜.Calls (fun _ => true) q →
      (toSigned 𝒜).Calls (fun _ => true) (3 * q) := fun hq =>
    toSigned_calls 1 3 (fun _ => by simp) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) hq
  have some : ∀ {α : Type} {𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg α} {n} {o : SCall w Dg O Rn Sg → Bool} {o'},
      𝒜.Calls o' n → (∀ x, o x = o' (.signed x)) → (∀ a, o (.signSeed a) = false) →
      (∀ a, o (.kem (.keySeed a)) = false) → (∀ a, o (.kem (.lasting a)) = false) →
      (∀ r i j b, o (.kem (.kemCoins r i j b)) = false) → (∀ r i, o (.kem (.game (.coins r i))) = false) →
      (toSigned 𝒜).Calls o n := fun {_ _ n o _} hn a b c d e f => by
    rw [← one_mul n]
    refine toSigned_calls 0 1 (fun x => by simp [a]) (fun x => by simp [b]) (fun x hx => ?_) (by simp) hn
    rcases x with x | _ | _ | _ | _
    · cases x <;> first | exact Nat.le_of_eq (congrArg Bool.toNat (f _ _)) | cases hx
    · cases hx
    all_goals simp [c, d, e]
  have ex : ∀ {α : Type} real (𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg α) E {q}, 𝒜.Calls (fun _ => true) q → _ :=
    fun real 𝒜 E q hq => abs_le.1 (expands sig kem _ real 𝒜 E R q hR (hq.of_le fun _ _ => rfl))
  have six : ∀ q : ℕ, 2 * (3 * q) = 6 * q := fun q => by omega
  refine ⟨fun real 𝒜 q c n l hq hc hn hl => ?_, fun 𝒜 q c n l m hq hc hn hl hm => ?_⟩
  · have := holds real (toSigned 𝒜) (3 * q) c n l (all hq)
      (some hc (fun x => by rcases x with (x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases x <;> rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)
      (some hn (fun x => by rcases x with (x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases x <;> rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)
      (some hl (fun x => by rcases x with (x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases x <;> rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)
    rw [six] at this
    obtain ⟨a, b, c, d⟩ := this
    exact ⟨by linarith [(ex real 𝒜 (fun _ _ _ σ => TwoRecords σ) hq).2],
      by linarith [(ex real 𝒜 (fun _ _ z σ => Untrue z σ) hq).2],
      by linarith [(ex real 𝒜 (fun _ _ z σ => OtherValue z σ) hq).2],
      by linarith [(ex real 𝒜 (fun _ _ z σ => FalseField z σ) hq).2]⟩
  · have := hidden (toSigned 𝒜) (3 * q) c n l m (all hq)
      (some hc (fun x => by rcases x with (x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases x <;> rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)
      (some hn (fun x => by rcases x with (x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases x <;> rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)
      (some hl (fun x => by rcases x with (x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases x <;> rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)
      (some hm (fun x => by rcases x with (x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases x <;> rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)
    rw [six, abs_le] at this
    have a := ex true 𝒜 (fun b _ _ _ => b = true) hq
    have b := ex false 𝒜 (fun b _ _ _ => b = true) hq
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2, this.1, this.2]
theorem xclaim : XClaim Y Gs Lg sig kem := ⟨expands sig kem, xbounds_of sig kem (sclaim sig kem).2.2⟩
end Seed.Session.Real
