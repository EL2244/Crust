import Seed.Statement.Capsules
import Seed.Proof.Hidden
import Seed.Proof.CapsulesTree
/-! # A run with real capsules as a run of the ideal game

For fixed key seeds and coins, each call of the game with real capsules is a call of the ideal game: a forged
ciphertext becomes the key that it decapsulates to, or none if it is the helper's own honest ciphertext. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Caps
open Classical Finset Common Hide
variable {F S U V P K Y Sd Cn EK DK C : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K)

/-- The key seeds and the capsules' coins. -/
abbrev Seeds (F S P Sd Cn : Type) := (P → Sd) × (S → F → F → Cn)
variable (p) in
def cap (t : Seeds F S P Sd Cn) (s : S) (j h : F) : C × K := kem.encaps (kem.keygen (t.1 (p.party s j))).1 (t.2 s j h)
def dec (t : Seeds F S P Sd Cn) (a : P) (ct : C) : K := kem.decaps (kem.keygen (t.1 a)).2 ct
variable (p) in
/-- Both parties of the capsule sit in the committee. -/
def Inside (s : S) (j h : F) : Prop := j ∈ p.committee s ∧ h ∈ p.committee s

variable (t : Seeds F S P Sd Cn)
variable (p) in
/-- The key of a forged capsule: none for the helper's own honest ciphertext. -/
def trCap (s : S) (j h : F) (o : Option C) : Option K :=
  o.bind fun ct => if ct = (cap p kem t s j h).1 then none else some (dec kem t (p.party s j) ct)
def trFix (s : S) (X : p.Fix C) : p.Fix K :=
  ⟨X.listed, X.forged, fun j h => trCap p kem t s j h (X.capsule j h), X.file⟩
def tr : p.RCall K C → Option (p.Call K)
  | .game (.fix ..) => none
  | .game y => some y
  | .fix s X => some (.fix s (trFix kem t s X))
  | _ => none
def trs (xs : List (p.RCall K C)) : List (p.Call K) := xs.filterMap (tr kem t)
/-- The state that the calls xs leave in the game with real capsules. -/
abbrev rafter (xs : List (p.RCall K C)) : p.RState K C := Tree.after (rStep Safe) ({}, fun _ => none) xs
/-- That state as a state of the ideal game. -/
def lower (σ : p.RState K C) : p.State K := { σ.1 with fix := fun s => (σ.2 s).map (trFix kem t s) }
/-- The two records of files agree. -/
def Paired (σ : p.RState K C) : Prop := ∀ s, σ.1.fix s = (σ.2 s).map shape

theorem step_lower {σ : p.RState K C} (h : Paired σ) (y : p.Call K) (hy : ∀ s X, y ≠ .fix s X) :
    step (lower kem t σ) Safe y = lower kem t (step σ.1 Safe y, σ.2) ∧ (step σ.1 Safe y).fix = σ.1.fix := by
  have e : ∀ s, (lower kem t σ).fix s ≠ none ↔ σ.1.fix s ≠ none := fun s => by
    simp only [lower, h s]; cases σ.2 s <;> simp
  have m : move (lower kem t σ) y = lower kem t (move σ.1 y, σ.2) ∧ (move σ.1 y).fix = σ.1.fix := by
    cases y with
    | fix s X => exact (hy s X rfl).elim
    | vote s v j =>
      simp only [move, e]
      split_ifs <;> exact ⟨rfl, rfl⟩
    | deal s D =>
      have : ((lower kem t σ).deal s = none ∧ DealOk (lower kem t σ) s D) = (σ.1.deal s = none ∧ DealOk σ.1 s D) := rfl
      simp only [move, this]
      split_ifs <;> exact ⟨rfl, rfl⟩
    | tail s v =>
      have : ((lower kem t σ).deal s ≠ none ∧ (s, v) ∉ (lower kem t σ).tailTests) =
        (σ.1.deal s ≠ none ∧ (s, v) ∉ σ.1.tailTests) := rfl
      simp only [move, this]
      split_ifs <;> exact ⟨rfl, rfl⟩
    | testSeed s u =>
      have : ((lower kem t σ).deal s ≠ none) = (σ.1.deal s ≠ none) := rfl
      simp only [move, this]
      split_ifs <;> exact ⟨rfl, rfl⟩
    | testTail s v =>
      have : ((lower kem t σ).deal s ≠ none ∧ (s, v) ∉ (lower kem t σ).tails) =
        (σ.1.deal s ≠ none ∧ (s, v) ∉ σ.1.tails) := rfl
      simp only [move, this]
      split_ifs <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  unfold step
  rw [m.1]
  have : ((∀ z ∈ (lower kem t (move σ.1 y, σ.2)).seedTests, Safe (lower kem t (move σ.1 y, σ.2)) z.1 (p.row z.2) false) ∧
      ∀ z ∈ (lower kem t (move σ.1 y, σ.2)).tailTests, Safe (lower kem t (move σ.1 y, σ.2)) z.1 z.2 true) =
      ((∀ z ∈ (move σ.1 y).seedTests, Safe (move σ.1 y) z.1 (p.row z.2) false) ∧
      ∀ z ∈ (move σ.1 y).tailTests, Safe (move σ.1 y) z.1 z.2 true) := rfl
  simp only [this]
  split_ifs
  · exact ⟨rfl, m.2⟩
  · exact ⟨rfl, rfl⟩

theorem step_fix {σ : p.RState K C} (h : Paired σ) (s : S) (X : p.Fix C) :
    step (lower kem t σ) Safe (.fix s (trFix kem t s X)) = lower kem t (rStep Safe (.fix s X) σ) ∧
      Paired (rStep Safe (.fix s X) σ) := by
  have e : (lower kem t σ).fix s = none ↔ σ.1.fix s = none := by
    simp only [lower, h s]; cases σ.2 s <;> simp
  have ok : ((lower kem t σ).deal s ≠ none ∧ (lower kem t σ).fix s = none ∧ FixOk (lower kem t σ) s (trFix kem t s X)) ↔
      (σ.1.deal s ≠ none ∧ σ.1.fix s = none ∧ FixOk σ.1 s (shape (K := K) X)) := by
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, e.1 b, c⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, e.2 b, c⟩
  by_cases hc : σ.1.deal s ≠ none ∧ σ.1.fix s = none ∧ FixOk σ.1 s (shape (K := K) X)
  · by_cases hr : (∀ z ∈ σ.1.seedTests, Safe σ.1 z.1 (p.row z.2) false) ∧ ∀ z ∈ σ.1.tailTests, Safe σ.1 z.1 z.2 true
    · have a : step σ.1 Safe (.fix s (shape X)) = move σ.1 (.fix s (shape X)) := by
        unfold step; rw [if_pos]; simp only [move, if_pos hc]; exact hr
      have b : step (lower kem t σ) Safe (.fix s (trFix kem t s X)) = move (lower kem t σ) (.fix s (trFix kem t s X)) := by
        unfold step; rw [if_pos]; simp only [move, if_pos (ok.2 hc)]; exact hr
      have c : rStep Safe (.fix s X) σ = (move σ.1 (.fix s (shape X)), Function.update σ.2 s (some X)) := by
        simp only [rStep, a]
        rw [if_pos]
        simp [move, hc.1, hc.2.1, hc.2.2]
      rw [b, c]
      simp only [move, if_pos hc, if_pos (ok.2 hc)]
      refine ⟨?_, fun s' => ?_⟩
      · simp only [lower]
        congr 1
        funext s'
        by_cases es : s' = s
        · subst es; simp
        · simp [Function.update_of_ne es]
      · by_cases es : s' = s
        · subst es; simp
        · simp [Function.update_of_ne es, h s']
    · have a : step σ.1 Safe (.fix s (shape X)) = σ.1 := by
        unfold step; rw [if_neg]; simp only [move, if_pos hc]; exact hr
      have b : step (lower kem t σ) Safe (.fix s (trFix kem t s X)) = lower kem t σ := by
        unfold step; rw [if_neg]; simp only [move, if_pos (ok.2 hc)]; exact hr
      have c : rStep Safe (.fix s X) σ = σ := by simp [rStep, a]
      rw [b, c]; exact ⟨rfl, h⟩
  · have a : step σ.1 Safe (.fix s (shape X)) = σ.1 := by
      unfold step; simp only [move, if_neg hc, ite_self]
    have b : step (lower kem t σ) Safe (.fix s (trFix kem t s X)) = lower kem t σ := by
      unfold step; simp only [move, if_neg (mt ok.1 hc), ite_self]
    have c : rStep Safe (.fix s X) σ = σ := by simp [rStep, a]
    rw [b, c]; exact ⟨rfl, h⟩

theorem after_trs (xs : List (p.RCall K C)) : after (trs kem t xs) = lower kem t (rafter xs) ∧ Paired (rafter xs) := by
  induction xs with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons x xs ih =>
    have game : ∀ y : p.Call K, (∀ s X, y ≠ .fix s X) → tr kem t (.game y : p.RCall K C) = some y →
        rStep Safe (.game y) (rafter xs) = (step (rafter xs).1 Safe y, (rafter xs).2) →
        after (trs kem t (.game y :: xs)) = lower kem t (rafter (.game y :: xs)) ∧ Paired (rafter (.game y :: xs)) := by
      intro y hy h1 h2
      have := step_lower kem t ih.2 y hy
      refine ⟨?_, fun s => ?_⟩
      · rw [trs, List.filterMap_cons_some h1]
        show step (after (trs kem t xs)) Safe y = lower kem t (rStep Safe (.game y) (rafter xs))
        rw [ih.1, this.1, h2]
      · show (rStep Safe (.game y) (rafter xs)).1.fix s = ((rStep Safe (.game y) (rafter xs)).2 s).map shape
        rw [h2, this.2]; exact ih.2 s
    cases x with
    | game y =>
      cases y with
      | fix s X => exact ih
      | _ => exact game _ (by intro _ _ h; cases h) rfl rfl
    | fix s X =>
      have := step_fix kem t ih.2 s X
      refine ⟨?_, this.2⟩
      show step (after (trs kem t xs)) Safe _ = _
      rw [ih.1]; exact this.1
    | _ => exact ih

theorem trs_suffix {xs ys : List (p.RCall K C)} (hs : ys <:+ xs) : trs kem t ys <:+ trs kem t xs := hs.filterMap _

omit kem t in
theorem step_fix_same (σ : p.State K) (y : p.Call K) (hy : ∀ s X, y ≠ .fix s X) : (step σ Safe y).fix = σ.fix := by
  unfold step
  split_ifs
  · cases y with
    | fix s X => exact (hy s X rfl).elim
    | _ => first | rfl | (simp only [move]; (try split_ifs) <;> rfl)
  · rfl

omit kem t in
theorem move_fix (σ : p.State K) (s : S) (Xk : p.Fix K) : (move σ (.fix s Xk)).fix =
    if σ.deal s ≠ none ∧ σ.fix s = none ∧ FixOk σ s Xk then Function.update σ.fix s (some Xk) else σ.fix := by
  simp only [move]; split_ifs <;> rfl

omit kem t in
theorem fix_of_step (σ : p.State K) (s : S) (Xk : p.Fix K) (s' : S) :
    (step σ Safe (.fix s Xk)).fix s' =
      if s' = s ∧ σ.fix s = none ∧ (step σ Safe (.fix s Xk)).fix s ≠ none then some Xk else σ.fix s' := by
  have e : (step σ Safe (.fix s Xk)).fix = if (∀ y ∈ (move σ (.fix s Xk)).seedTests,
      Safe (move σ (.fix s Xk)) y.1 (p.row y.2) false) ∧ ∀ y ∈ (move σ (.fix s Xk)).tailTests,
      Safe (move σ (.fix s Xk)) y.1 y.2 true then (move σ (.fix s Xk)).fix else σ.fix := by
    unfold step; split_ifs <;> rfl
  rw [e, move_fix]
  by_cases hr : (∀ y ∈ (move σ (.fix s Xk)).seedTests, Safe (move σ (.fix s Xk)) y.1 (p.row y.2) false) ∧
      ∀ y ∈ (move σ (.fix s Xk)).tailTests, Safe (move σ (.fix s Xk)) y.1 y.2 true
  · by_cases hc : σ.deal s ≠ none ∧ σ.fix s = none ∧ FixOk σ s Xk
    · simp only [if_pos hr, if_pos hc]
      by_cases es : s' = s
      · subst es; simp [hc.2.1]
      · simp [es]
    · simp only [if_pos hr, if_neg hc]
      split_ifs with h
      · obtain ⟨rfl, h1, h2⟩ := h; exact absurd h1 h2
      · rfl
  · simp only [if_neg hr]
    split_ifs with h
    · obtain ⟨rfl, h1, h2⟩ := h; exact absurd h1 h2
    · rfl

omit kem t in
theorem paired (xs : List (p.RCall K C)) : Paired (rafter xs) := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro s
    show (rStep Safe x (rafter xs)).1.fix s = ((rStep Safe x (rafter xs)).2 s).map shape
    cases x with
    | game y =>
      cases y with
      | fix => exact ih s
      | _ => simp only [rStep]; rw [step_fix_same _ _ (by intro _ _ h; cases h)]; exact ih s
    | fix s' X =>
      simp only [rStep]
      rw [fix_of_step]
      by_cases hc : (step (rafter xs).1 Safe (.fix s' (shape X))).fix s' ≠ none ∧ (rafter xs).1.fix s' = none
      · rw [if_pos hc]
        by_cases es : s = s'
        · subst es; rw [if_pos ⟨rfl, hc.2, hc.1⟩]; simp
        · rw [if_neg (fun a => es a.1), Function.update_of_ne es]; exact ih s
      · rw [if_neg hc, if_neg (fun a => hc ⟨a.2.2, a.2.1⟩)]; exact ih s
    | _ => exact ih s

omit kem t in
theorem step_keeps (x : p.RCall K C) {σ : p.RState K C} (h : Paired σ) :
    Grows σ.1 (rStep Safe x σ).1 ∧ ∀ s X, σ.2 s = some X → (rStep Safe x σ).2 s = some X := by
  cases x with
  | game y => cases y <;> first | exact ⟨.rfl _, fun _ _ e => e⟩ | exact ⟨grows_step _ _, fun _ _ e => e⟩
  | fix s X =>
    refine ⟨grows_step _ _, fun s' X' e => ?_⟩
    simp only [rStep]
    split_ifs with hc
    · have : s' ≠ s := fun a => by subst a; simp [h s', e] at hc
      rw [Function.update_of_ne this, e]
    · exact e
  | _ => exact ⟨.rfl _, fun _ _ e => e⟩

/-- Later states keep what is known and the forged records. -/
theorem rafter_keeps {xs ys : List (p.RCall K C)} (hs : ys <:+ xs) :
    Grows (rafter ys).1 (rafter xs).1 ∧ ∀ s X, (rafter ys).2 s = some X → (rafter xs).2 s = some X := by
  obtain ⟨l, rfl⟩ := hs
  induction l with
  | nil => exact ⟨.rfl _, fun _ _ e => e⟩
  | cons x l ih =>
    have := step_keeps x (paired (l ++ ys))
    exact ⟨ih.1.trans this.1, fun s X e => this.2 s X (ih.2 s X e)⟩

theorem rinv (xs : List (p.RCall K C)) : Inv (lower kem t (rafter xs)) := (after_trs kem t xs).1 ▸ inv _

/-! ## Votes that read honest capsules by the encapsulated key -/
/-- The key at the place h, with a forged ciphertext opened by d and an honest one read by the capsule's secret. -/
def derived0 (ω : p.Draws K Y) (d : P → C → K) (X : p.Fix C) (s : S) (v : V) (j h : F) : K :=
  match (if h ≠ 0 ∧ h ∈ X.forged then X.capsule j h else none) with
  | some ct => ω.key s v j h (d (p.party s j) ct)
  | none => trueKey ω s v j h
def vote0 (ω : p.Draws K Y) (d : P → C → K) (σ : p.RState K C) (s : S) (v : V) (j : F) : F → Option K := fun h =>
  (σ.1.deal s).bind fun D => (σ.2 s).bind fun X =>
    if (s, v, j) ∈ σ.1.votes ∧ h ∈ places D (shape (K := K) X) j then some (derived0 ω d X s v j h) else none

omit kem t in
theorem derived_elim (ω : p.Draws K Y) (d : C → K) (X : p.Fix C) (s : S) (v : V) (j h : F) :
    rDerived ω (fun h o => o.elim (ω.secret (.capsule s j h)) d) X s v j h = derived0 ω (fun _ => d) X s v j h := by
  unfold rDerived derived0
  by_cases h0 : h = 0
  · simp [h0]
  · simp only [h0, if_false, ne_eq, not_false_eq_true, true_and]
    cases (if h ∈ X.forged then X.capsule j h else none) with
    | none => simp [trueKey, Setup.name, h0]
    | some ct => rfl
omit kem t in
theorem vote_elim (ω : p.Draws K Y) (d : C → K) (σ : p.RState K C) (s : S) (v : V) (j : F) :
    rVote ω (fun h o => o.elim (ω.secret (.capsule s j h)) d) σ s v j = vote0 ω (fun _ => d) σ s v j := by
  funext h; simp only [rVote, vote0, derived_elim]

/-! ## Draws that agree on all that the plain answers read -/
structure Near (ω ω' : p.Draws K Y) : Prop where
  own : ∀ s v i, truePad ω' s v i 0 = truePad ω s v i 0
  inside : ∀ s v j h, Inside p s j h → truePad ω' s v j h = truePad ω s v j h
  part : ω'.part = ω.part
  coef : ω'.coef = ω.coef
  seed : ω'.seed = ω.seed
  freshSeed : ω'.freshSeed = ω.freshSeed
  freshTail : ω'.freshTail = ω.freshTail
/-- The calls whose answers read no hash table of keys or pads directly, and no secret. -/
def Quiet : p.Call K → Prop
  | .hashKey .. | .hashPad .. | .secret _ | .vote .. => False
  | _ => True

omit kem t in
theorem Near.reply {ω ω' : p.Draws K Y} (h : Near ω ω') (σ : p.State K) (b : Bool) {y : p.Call K} (hy : Quiet y) :
    reply σ b ω' y = reply σ b ω y := by
  have e1 : ∀ s, honest ω' s = honest ω s := fun s => by
    funext i x; simp only [honest, h.own, h.part, h.coef]
  have e2 : ∀ s D, dealt ω' s D = dealt ω s D := fun s D => by funext i x; simp only [dealt, e1]
  have e3 : ∀ s D, coin ω' s D = coin ω s D := fun s D => by funext x; simp only [coin, e2]
  have e4 : ∀ s D v, check ω' s D v = check ω s D v := fun s D v => by funext y; simp only [check, e3]
  have e5 : ∀ s D v, column ω' s D v = column ω s D v := fun s D v => by funext j x; simp only [column, e2]
  have e6 : ∀ s D v, point ω' s D v = point ω s D v := fun s D v => by funext j; simp only [point, e5]
  cases y with
  | deal s D =>
    simp only [Setup.reply]
    congr 1
    funext D v j k
    split_ifs with hc
    · simp only [trueFile, e5, h.inside s v j k ⟨(mem_sdiff.1 hc.1).1, hc.2⟩]
    · rfl
  | hashSeed => simp only [Setup.reply, h.seed]
  | corrupt => rfl
  | erase => rfl
  | inspect => simp only [Setup.reply, e1, h.coef, h.part]
  | fix => simp only [Setup.reply, e2, e3, e4, e5]
  | tail => simp only [Setup.reply, e6]
  | testSeed => simp only [Setup.reply, e6, h.seed, h.freshSeed]
  | testTail => simp only [Setup.reply, e6, h.freshTail]
  | _ => exact hy.elim
end Seed.Setup.Caps
