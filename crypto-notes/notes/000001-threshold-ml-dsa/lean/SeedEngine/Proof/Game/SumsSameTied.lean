import SeedEngine.Proof.Game.SumsSame
import SeedEngine.Proof.Game.SumsKnown
/-! Lists and true replies under tied worlds of values, and the run on values by rounds. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {W W' : G.World} {h h' : G.Hand} {v v' : G.Seen} {n : ℕ} {j : G.H}

/-- Worlds that agree on what a holder sees, and on its points of carried wires, are near at this holder. -/
theorem Sees.near (hs : Sees P j W W') (hc : ∀ s c, (P.reads s c).isSome → W.car s c = W'.car s c) :
    Near P (some j) W.toHand W'.toHand :=
  ⟨fun U hU => (hs.t U (hU j rfl)).1, fun s c hk => hs.vals s c (hk j rfl), hc⟩

theorem Sees.tied (hP : P.Shape X) (hs : Sees P j W W') (hc : ∀ s c, (P.reads s c).isSome → W.car s c = W'.car s c)
    (hl : ∀ s l, P.needs s l → W.las s l = W'.las s l) :
    Tied P (some j) W W' := (hs.near hc).tied hP (fun _ => hl) fun U hU => (hs.t U (hU j rfl)).2

/-- The term of a holder reads its streams, the values that it knows and its points only. -/
theorem Sees.term (hP : P.Shape X) (hs : Sees P j W W') (hc : ∀ s c, (P.reads s c).isSome → W.car s c = W'.car s c)
    {y : G.Spot} (hl : ∀ s l, P.needs s l → W.las s l = W'.las s l) (v : G.Seen) :
    P.term (some j) W v y = P.term (some j) W' v y :=
  (hs.tied hP hc hl).term_same hP v fun p _ => (hs.near hc).tiedLoose hP hl p

theorem Sees.blinded (hP : P.Shape X) (hs : Sees P j W W') (hc : ∀ s c, (P.reads s c).isSome → W.car s c = W'.car s c)
    (hl : ∀ s l, P.needs s l → W.las s l = W'.las s l) (c : G.Rg) (v : G.Seen) {b b' : G.Sets → G.Tested → (G.ring c).Λ} (hb : ∀ U : G.Sets, j ∉ U.1 → b U = b' U) :
    P.blinded c (some j) W v b = P.blinded c (some j) W' v b' :=
  (hs.tied hP hc hl).blinded hP (.refl _ v) le_rfl c fun U hU => hb U (hU j rfl)

namespace Tied

theorem total (hP : P.Shape X) (hW : Tied P none W W') (h₁ : P.Values W.toHand) (h₂ : P.Values W'.toHand) (hv : Agree n v v')
    (hn : P.tied + 1 ≤ n) (hj : j ∈ P.dealers) : P.total j W v = P.total j W' v' := by
  funext t
  rw [total_values hP h₁ hj, total_values hP h₂ hj, hv.hatted hn]
  exact sum_congr rfl fun l hl => by rw [hW.num hv (by omega) hj hl]

theorem quotient (hP : P.Shape X) (hW : Tied P none W W') (h₁ : P.Values W.toHand) (h₂ : P.Values W'.toHand)
    (hv : Agree n v v') (hn : P.tied + 1 ≤ n) (hj : j ∈ P.dealers) : P.quotient j W v = P.quotient j W' v' := by
  funext t
  unfold Program.quotient
  rw [hW.total hP h₁ h₂ hv hn hj, hW.nu]

/-- The lists of the link. -/
theorem listed (hP : P.Shape X) (hW : Tied P none W W') (h₁ : P.Values W.toHand) (h₂ : P.Values W'.toHand) {y : G.Spot}
    (hy : P.when y ≠ 0) (hp : ∀ p, y ≠ .prog p) (x x' : G.Priv) (v : G.Seen) (d d' : G.Replies) (z : ℕ → G.K.Λ) :
    P.listed W x v d z y = P.listed W' x' v d' z y := by
  have hs : W.side = W'.side := funext fun U => hW.side U (reads_none U)
  cases y with
  | prog p => exact absurd rfl (hp p)
  | nbit j t i => simp only [Program.listed, hW.nu, hs]
  | note j t =>
    simp only [Program.listed, hW.nu, hW.total hP h₁ h₂ (.refl _ v) le_rfl (dealer_of_when hy rfl hp)]
  | kbit j t i =>
    simp only [Program.listed, hs, hW.quotient hP h₁ h₂ (.refl _ v) le_rfl (dealer_of_when hy rfl hp)]
  | part j i =>
    have hj := dealer_of_when hy rfl hp
    simp only [Program.listed, leaves_inside hP h₁ hj, leaves_inside hP h₂ hj, hW.leaves hP (.refl _ v) le_rfl hj, hW.partMask]
  | _ => rfl

/-- The true reply, if the place is tied when it is loose and has one list when it is an input or a note of the program. -/
theorem actual (hP : P.Shape X) (hW : Tied P none W W') (h₁ : P.Values W.toHand) (h₂ : P.Values W'.toHand) {y : G.Spot}
    (hy : P.when y ≠ 0) (hl : ∀ p, y = .prog p → TiedLoose P none W.toHand W'.toHand p) {x x' : G.H → G.Priv} (v : G.Seen)
    (z : ℕ → G.K.Λ)
    (hi : ∀ p j, y = .prog p → P.owner y = some j → P.listed W (x j) v 0 z y = P.listed W' (x' j) v 0 z y) :
    actual P W x v z y = actual P W' x' v z y := by
  cases ho : P.owner y with
  | none => rw [actual_none ho, actual_none ho, hW.term_same hP v hl]
  | some j =>
    rw [actual_some ho, actual_some ho]
    by_cases hp : ∃ p, y = .prog p
    · obtain ⟨p, e⟩ := hp
      exact hi p j e ho
    · exact hW.listed hP h₁ h₂ hy (fun p e => hp ⟨p, e⟩) _ _ v _ _ z

end Tied

/-- In a program that is not sealed, the pieces of loose places move no true reply but those of loose places and notes. -/
theorem actual_of_apart {N : G.Matching} (hP : P.Shape X) (hA : P.Apart N) (hs : ¬ P.Sealed) (h₁ : P.Values W.toHand)
    (h₂ : P.Values W'.toHand) (hN : N.Alike W.toHand W'.toHand) (hside : W.side = W'.side)
    (hp : ∀ p, P.Matched p → ¬ P.Loose p → N.piece W.t p = N.piece W'.t p) {y : G.Spot} (hy : P.when y ≠ 0)
    (hl : ¬ P.IsLoose y) (hn : ∀ p j a, y = .prog p → P.role p ≠ .note j a) (x : G.H → G.Priv) (v : G.Seen) (z : ℕ → G.K.Λ) :
    actual P W x v z y = actual P W' x v z y := by
  refine Tied.actual hP ⟨.of_apart hA hs h₁ hN hp, fun U _ => by rw [hside]⟩ h₁ h₂ hy
    (fun p e => .of_not fun h => hl ⟨p, e, h⟩) v z ?_
  rintro p j rfl ho
  cases hr : P.role p with
  | input i a =>
    obtain rfl : i = j := by simpa only [Program.owner, hr, Option.some.injEq] using ho
    rw [listed_input hr, listed_input hr]
    exact input_of_apart hA hs h₁ hN hp hr x _
  | note i a => exact absurd hr (hn p i a rfl)
  | _ => simp only [Program.listed, hr]

/-! ## The run on values by rounds -/
namespace Runs
variable {x : G.H → G.Priv} {named named' : G.Replies} {r r' : ℕ} {p : G.Place}

theorem late (hp : r < P.round p) : P.run h x named r p = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Program.run, if_neg hp.ne', ih (by omega)]

theorem zero (hp : P.round p = 0) : P.run h x named r p = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Program.run, if_neg (show P.round p ≠ r + 1 by omega), ih]

theorem stable (hp : P.round p ≤ r) (hr : r ≤ r') : P.run h x named r' p = P.run h x named r p := by
  induction r', hr using Nat.le_induction with
  | base => rfl
  | succ k hk ih => simp only [Program.run, if_neg (show P.round p ≠ k + 1 by omega), ih]

theorem before {k : ℕ} (hk : k ≤ r + 1) (hr : r ≤ r') : P.before k (P.run h x named r') = P.before k (P.run h x named r) :=
  before_congr fun _ hp => stable (by omega) hr

/-- A round that is run holds true replies where they are formed, and named values elsewhere. -/
theorem apply (h1 : 1 ≤ P.round p) (hp : P.round p ≤ r) :
    P.run h x named r p = if P.Formed p then P.truth h x (P.run h x named r) p else named p := by
  obtain ⟨k, hk⟩ : ∃ k, P.round p = k + 1 := ⟨P.round p - 1, by omega⟩
  rw [stable (r := k + 1) hk.le (by omega), truth_before (before (r := k) hk.le (by omega)) h x]
  simp only [Program.run, if_pos hk]

theorem named_congr (hn : ∀ p, P.round p ≤ r → ¬ P.Formed p → named p = named' p) : P.run h x named r = P.run h x named' r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext p
    simp only [Program.run, ih fun p hp => hn p (by omega)]
    split_ifs with h1 h2
    exacts [rfl, hn p h1.le h2, rfl]

/-- Replies that are true where they are formed and named elsewhere are the run. -/
theorem unique {e : G.Replies} (h0 : ∀ p, P.round p = 0 → e p = 0)
    (he : ∀ p, 1 ≤ P.round p → P.round p ≤ r → e p = if P.Formed p then P.truth h x e p else named p) :
    P.run h x named r = P.before (r + 1) e := by
  induction r with
  | zero =>
    funext p
    unfold Program.before
    split_ifs with hp
    exacts [(h0 p (by omega)).symm, rfl]
  | succ r ih =>
    funext p
    simp only [Program.run, ih fun p h1 hp => he p h1 (by omega)]
    by_cases h1 : P.round p = r + 1
    · rw [if_pos h1, truth_before (before_before h1.le e) h x, ← he p (by omega) h1.le]
      unfold Program.before
      rw [if_pos (by omega)]
    · rw [if_neg h1]
      unfold Program.before
      split_ifs <;> first | rfl | omega

end Runs

end SeedEngine.Proof.Game
