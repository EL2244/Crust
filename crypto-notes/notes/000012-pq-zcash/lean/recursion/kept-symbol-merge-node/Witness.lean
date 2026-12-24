import PeelingError
import RaceErrorRecursion
import RunCountFloor
import WaldRuns
open Finset Classical
/-! Instances that meet the hypotheses of the theorems in this folder, and show that their factors and side conditions are needed. -/
namespace Witness
open Depth

/-- Descent depth 1, on a chain top > mid > low. The run is a pair of bits: the symbol of low is true, the symbol of mid is true,
each with probability 1/5. The fork of mid comes after the symbol of low, so it carries that bit. No reader succeeds. -/
inductive Node | top | low | mid (b : Bool) deriving DecidableEq, Fintype

def par : Node → Bool × Bool → Node
  | .low, w => .mid w.1
  | _, _ => .top
def needed : Node → Bool × Bool → Prop
  | .mid b, w => w.1 = b
  | _, _ => True
def trueSym : Node → Bool × Bool → Prop
  | .low, w => w.1 = true
  | _, w => w.2 = true
noncomputable def weight (w : Bool × Bool) : ℝ := (if w.1 then 1/5 else 4/5) * (if w.2 then 1/5 else 4/5)

lemma chain_one {u w} (h : chain needed (fun u _ => u = .top) par 1 u w) : u = .low := by
  have a := (h 0 (by omega)).2
  have b := (h 1 le_rfl).2
  cases u <;> simp_all [anc, par]

noncomputable def game : Game (Bool × Bool) Node Node Unit 1 where
  mW := weight
  hW w := by unfold weight; split_ifs <;> norm_num
  nd := needed
  top u _ := u = .top
  par := par
  par_nd u w _ _ := by cases u <;> simp [par, needed]
  pos i u w := anc par i u w
  node := id
  node_pos _ _ _ _ := rfl
  mt u w _ := trueSym u w
  det i hi u w u' w' c c' e m hm := by
    obtain rfl : i = 1 := by omega
    obtain rfl : m = 0 := by omega
    rw [chain_one c, chain_one c'] at e ⊢
    simp_all [anc, par, trueSym]
  sealFail _ := False
  readOK _ _ _ := False
  X i m u w := anc par i u w = .top ∧ (m = 0 ∨ w.2 = true)
  X_top _ _ _ h _ := ⟨h, .inl rfl⟩
  X_read _ _ _ _ h := h.elim
  A u w := if trueSym u w then some () else none
  A_mt u w o h := by by_contra n; simp [n] at h

abbrev list : Node → Finset Unit := fun _ => {()}

lemma getOK_iff (u w) : game.getOK u w ↔ u = .top ∨ (u ≠ .low ∧ w.2 = true) := by
  constructor
  · rintro ⟨i, hi, h, x, y⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> cases u <;> simp_all [game, anc, par]
  · rintro (rfl | ⟨h, t⟩)
    · exact ⟨0, by omega, by simp, rfl, .inl rfl⟩
    · cases u with
      | top => exact ⟨0, by omega, by simp, rfl, .inl rfl⟩
      | low => exact absurd rfl h
      | mid b => exact ⟨1, le_rfl, by simp [game, anc], rfl, .inr t⟩

lemma U_zero (p w) : game.U 0 p w ↔ p ≠ .top ∧ needed p w := by
  constructor
  · rintro ⟨u, c, rfl⟩
    exact ⟨(c 0 le_rfl).2, (c 0 le_rfl).1⟩
  · rintro ⟨a, b⟩
    exact ⟨p, fun m hm => by obtain rfl : m = 0 := by omega
                             exact ⟨b, a⟩, rfl⟩

lemma U_one (p w) : game.U 1 p w ↔ p = .mid w.1 := by
  constructor
  · rintro ⟨u, c, rfl⟩
    rw [chain_one c]; rfl
  · rintro rfl
    refine ⟨.low, fun m hm => ?_, rfl⟩
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp [game, anc, par, needed]

lemma light (i) (hi : i ≤ 1) (u w) (c : game.ch i u w) : game.light (1/4) list i (game.pos i u w) := by
  intro o _
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · have := (c 0 le_rfl).2
    simp only [Pr, U_zero]
    rcases u with _ | _ | _ | _ <;>
      simp_all [game, anc, needed, trueSym, weight, Fintype.sum_prod_type] <;> norm_num
  · rw [chain_one c]
    simp only [Pr, U_one]
    rcases w with ⟨_ | _, _⟩ <;>
      simp [game, anc, par, trueSym, weight, Fintype.sum_prod_type] <;> norm_num

lemma Ev_iff (w) : game.Ev (1/4) list w ↔ ¬ (w.1 = true ∧ w.2 = true) := by
  constructor
  · rintro (h | ⟨i, hi, u, c, h, -⟩ | ⟨i, hi, m, hm, u, -, -, x, h⟩ | ⟨u, -, -, -, h⟩ | ⟨u, o, -, -, -, h⟩) ⟨a, b⟩
    · exact h
    · exact h (light i hi u w c)
    · exact h ⟨x.1, .inr b⟩
    · cases u <;> simp [game, trueSym, a, b] at h
    · simp at h
  · intro h
    refine .inr (.inr (.inr (.inl ?_)))
    by_cases b : w.2 = true
    · exact ⟨.low, trivial, by simp [game], (getOK_iff _ _).2 (.inr ⟨by simp [game, par], b⟩),
        by simp_all [game, trueSym]⟩
    · exact ⟨.mid w.1, rfl, by simp [game], (getOK_iff _ _).2 (.inl rfl), by simp [game, trueSym, b]⟩

def height : Node → ℕ | .top => 3 | .mid _ => 2 | .low => 1

/-- The hypotheses of depth_bound_count (K = 1, al = 1/4, D = 2) and of depth_bound_prod (d = 3) hold. Extraction always
fails, while Ev has probability 1 - (1/5)^2: the two coincidences multiply, and the factor on Pr[Ev] cannot be replaced by 1. -/
theorem descent_instance :
    (∀ u, (list u).card ≤ 1) ∧ ((2 : ℕ) : ℝ) * ((((1 : ℕ) : ℝ) * (1/4))^(1+1) / (1 - (1 : ℕ) * (1/4))) < 1 ∧
    (∀ w u, game.nd u w → ¬ game.top u w → height u < height (game.par u w)) ∧
    (∀ w, (univ.filter fun u => game.nd u w ∧ ¬ game.top u w).card ≤ 2) ∧
    Pr game.mW game.Fail = 1 ∧ Pr game.mW (game.Ev (1/4) list) = 24/25 ∧
    (∀ w u, game.nd u w → ¬ game.top u w → 1 ≤ height u ∧ height u < 3) ∧
    (∀ w u v, game.nd u w → ¬ game.top u w → game.nd v w → ¬ game.top v w → height u = height v → u = v) ∧
    (∀ b w, game.getOK (.mid b) w ↔ w.2 = true) := by
  refine ⟨by simp, by norm_num, ?_, fun w => ?_, ?_, ?_, ?_, ?_, by simp [getOK_iff]⟩
  · intro w u _ h; cases u <;> simp_all [game, par, height]
  · refine (card_le_card (t := {.low, .mid w.1}) fun u hu => ?_).trans (card_le_two)
    obtain ⟨a, b⟩ := (mem_filter.1 hu).2
    cases u with
    | top => exact absurd rfl b
    | low => simp
    | mid c => obtain rfl : w.1 = c := a; simp
  · have : ∀ w, game.Fail w := fun w => ⟨.low, trivial, by simp [getOK_iff]⟩
    simp only [Pr, this, if_true]
    simp [game, weight, Fintype.sum_prod_type]; norm_num
  · simp only [Pr, Ev_iff]
    simp [game, weight, Fintype.sum_prod_type]; norm_num
  · intro w u _ h; cases u <;> simp_all [game, height]
  · intro w u v a b c d e; cases u <;> cases v <;> simp_all [game, height, needed]

/-- Descent depth 0, on the chain 3 > 2 > 1 > 0 with top 3. Node 2 always shows a true symbol and is read. Node 1 shows one with
probability 1/5, node 0 never, and neither is read. -/
def sym (u : Fin 4) (w : Bool) : Prop := u = 2 ∨ (u = 1 ∧ w = true)
noncomputable def coin (w : Bool) : ℝ := if w then 1/5 else 4/5
noncomputable def flat : Game Bool (Fin 4) (Fin 4) Unit 0 where
  mW := coin
  hW w := by unfold coin; split_ifs <;> norm_num
  nd _ _ := True
  top u _ := u = 3
  par u _ := u + 1
  par_nd _ _ _ _ := trivial
  pos i u w := anc (fun u _ => u + 1) i u w
  node := id
  node_pos _ _ _ _ := rfl
  mt u w _ := sym u w
  det i hi _ _ _ _ _ _ _ m hm := by omega
  sealFail _ := False
  readOK _ p _ := p = 2
  X i _ u w := 2 ≤ anc (fun u _ => u + 1) i u w
  X_top _ _ _ h _ := by rw [h]; decide
  X_read _ _ _ _ h := by rw [h]
  A u w := if sym u w then some () else none
  A_mt u w o h := by by_contra n; simp [n] at h

/-- The hypotheses of depth_bound_zero (D = 3) and depth_bound_prod (d = 4, heights u + 1) hold with K = 1, al = 1/4. Ev is
only the false symbol at node 1: a heavy node that is read, and a node whose parent is missed, are no local failures. -/
theorem flat_instance :
    ((3 : ℕ) : ℝ) * ((1 : ℕ) * (1/4)) < 1 ∧
    (∀ w u, ¬ flat.top u w → u.val + 1 < (flat.par u w).val + 1 ∧ u.val + 1 < 4) ∧
    (∀ w, (univ.filter fun u => flat.nd u w ∧ ¬ flat.top u w).card ≤ 3) ∧
    (∀ u w, flat.getOK u w ↔ 2 ≤ u) ∧
    Pr flat.mW flat.Fail = 1 ∧ Pr flat.mW (flat.Ev (1/4) fun _ => {()}) = 4/5 := by
  have ok : ∀ u w, flat.getOK u w ↔ 2 ≤ u := fun u w => by simp [Game.getOK, flat, anc]
  have U : ∀ p w, flat.U 0 p w ↔ p ≠ 3 := fun p w => by simp [Game.U, chain, flat, anc]
  have li : ∀ p, p ≠ 3 → p ≠ 2 → flat.light (1/4) (fun _ => {()}) 0 p := fun p a b o _ => by
    simp only [Pr, U]
    fin_cases p <;> simp_all [flat, sym, coin] <;> norm_num
  have ev : ∀ w, flat.Ev (1/4) (fun _ => {()}) w ↔ w = false := fun w => by
    constructor
    · rintro (h | ⟨i, hi, u, c, h, r⟩ | ⟨i, hi, m, hm, -⟩ | ⟨u, -, t, g, h⟩ | ⟨u, o, -, -, -, h⟩)
      · exact h.elim
      · obtain rfl : i = 0 := by omega
        exact absurd (li _ (c 0 le_rfl).2 r) h
      · omega
      · rw [ok] at g
        fin_cases u <;> simp_all [flat, sym]
      · simp at h
    · rintro rfl
      exact .inr (.inr (.inr (.inl ⟨1, trivial, by simp [flat], (ok _ _).2 (by simp [flat]), by simp [flat, sym]⟩)))
  refine ⟨by norm_num, fun w u h => ?_, fun w => ?_, ok, ?_, ?_⟩
  · fin_cases u <;> simp_all [flat]
  · refine (card_le_card (t := univ.erase 3) fun u hu => ?_).trans (by simp)
    exact mem_erase.2 ⟨(mem_filter.1 hu).2.2, mem_univ _⟩
  · have : ∀ w, flat.Fail w := fun w => ⟨0, trivial, by simp [ok]⟩
    simp only [Pr, this, if_true]
    simp [flat, coin]; norm_num
  · simp only [Pr, ev]; simp [flat, coin]

/-- The same chain in the game with race trials. -/
noncomputable def raced : RaceRecursion.Game Bool Unit (Fin 3) Unit 1 where
  mW := coin
  mZ _ := 1
  hW w := by unfold coin; split_ifs <;> norm_num
  hZ _ := zero_le_one
  hZ1 := by simp
  U _ _ := True
  par s _ := if s = 2 then none else some (s + 1)
  par_U _ _ _ _ _ := trivial
  sealFail _ := False
  getOK s _ := s = 2
  A s w := if s = 2 ∨ (s = 1 ∧ w = true) then some () else none
  own _ _ := {()}
  own_card := by simp

theorem raced_instance :
    (∀ s w q, raced.par s w = some q → s < q) ∧ (∀ p, raced.Fail p) ∧ ∀ p, raced.E (1/4) p ↔ p.1 = false := by
  have li : ∀ s, s ≠ 2 → ¬ raced.heavy (1/4) s := fun s a ⟨o, h⟩ => by
    fin_cases s <;> simp_all [raced, RaceRecursion.Pr, coin] <;> norm_num at h
  refine ⟨fun s w q h => ?_, fun p => .inr ⟨0, trivial, by simp [raced]⟩, fun p => ⟨?_, fun h => ?_⟩⟩
  · fin_cases s <;> simp_all [raced] <;> subst h <;> decide
  · rintro (h | ⟨s, -, h, r⟩ | ⟨s, -, g, h⟩ | ⟨s, o, -, -, h⟩)
    · exact h.elim
    · exact absurd h (li s r)
    · fin_cases s <;> simp_all [raced, RaceRecursion.Game.parOK]
    · simp [raced] at h
  · exact .inr (.inr (.inl ⟨1, trivial, by simp [raced, RaceRecursion.Game.parOK], by simp [raced, h]⟩))

/-- Descent depth 0, on a chain of D nodes under a top, for any D. Each node has a good fork, which is read, and a bad fork,
which is not. The run w < D takes the bad forks up to node w, and only node w of these shows a true symbol. The run D takes all
bad forks, with false symbols, and the run D + 1 all good forks. -/
def bad (D : ℕ) (j : Fin (D + 1)) (w : Fin (D + 2)) : Bool := decide (j.val ≤ w.val ∧ j.val < D ∧ w.val ≠ D + 1)
def up (D : ℕ) (u : Fin (D + 1) × Bool) (w : Fin (D + 2)) : Fin (D + 1) × Bool :=
  (⟨min (u.1.val + 1) D, by omega⟩, bad D ⟨min (u.1.val + 1) D, by omega⟩ w)
noncomputable def mass (D : ℕ) (al e : ℝ) (w : Fin (D + 2)) : ℝ :=
  if w.val < D then al * e else if w.val = D then e else 1 - e * (1 + D * al)
noncomputable def deep (D : ℕ) (al e : ℝ) (h : ∀ w, 0 ≤ mass D al e w) :
    Game (Fin (D + 2)) (Fin (D + 1) × Bool) (Fin (D + 1) × Bool) Unit 0 where
  mW := mass D al e
  hW := h
  nd u w := u.2 = bad D u.1 w
  top u _ := u.1.val = D
  par := up D
  par_nd _ _ _ _ := rfl
  pos i u w := anc (up D) i u w
  node := id
  node_pos _ _ _ _ := rfl
  mt u w _ := u.2 = false ∨ u.1.val = w.val
  det i hi _ _ _ _ _ _ _ m hm := by omega
  sealFail _ := False
  readOK _ p _ := p.2 = false
  X i _ u w := (anc (up D) i u w).2 = false ∨ (anc (up D) i u w).1.val = D
  X_top _ _ _ h _ := .inr h
  X_read _ _ _ _ h := .inl h
  A u w := if u.2 = false ∨ u.1.val = w.val then some () else none
  A_mt u w o h := by by_contra n; simp [n] at h

lemma Pr_one {X : Type*} [Fintype X] (m : X → ℝ) (A : X → Prop) (a : X) (h : ∀ x, A x ↔ x = a) : Pr m A = m a := by
  simp [Pr, h]

/-- The count and product forms at descent depth 0, K = 1 and al = y/D, on a chain of any depth D and with Ev of any probability
e ≤ 1/2. The weights are probabilities, every run needs D nodes below the top, and extraction fails with probability (1 + y)e.
The bound of depth_bound_zero is e/(1 - y), and depth_bound_count has a larger number in place of y. -/
theorem chain_instance (D : ℕ) (hD : 0 < D) (y e : ℝ) (y0 : 0 < y) (y1 : y < 1) (e0 : 0 < e) (e1 : e ≤ 1 / 2) :
    ∃ h, let G := deep D (y / D) e h
      ∑ w, G.mW w = 1 ∧ (∀ w, (univ.filter fun u => G.nd u w ∧ ¬ G.top u w).card = D) ∧
      Pr G.mW (G.Ev (y / D) fun _ => {()}) = e ∧ Pr G.mW G.Fail = (1 + y) * e ∧
      Pr G.mW (fun w => G.Ev (y / D) (fun _ => {()}) w ∨ G.Fail w) ≤ e / (1 - y) ∧
      (y / D < 1 ∧ Pr G.mW (fun w => G.Ev (y / D) (fun _ => {()}) w ∨ G.Fail w) ≤ (1 + y / D / (1 - y / D)) ^ D * e) ∧
      y < D * (y / D / (1 - y / D)) := by
  have d1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have dy : (D : ℝ) * (y / D) = y := by field_simp
  have a0 : 0 < y / D := by positivity
  have a1 : y / D < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h : ∀ w, 0 ≤ mass D (y / D) e w := fun w => by
    unfold mass; split_ifs
    · positivity
    · exact e0.le
    · rw [dy]; nlinarith
  refine ⟨h, ?_⟩
  intro G
  have ok : ∀ u w, G.getOK u w ↔ u.2 = false ∨ u.1.val = D := fun u w => by simp [Game.getOK, G, deep, anc]
  have U : ∀ p w, G.U 0 p w ↔ p.2 = bad D p.1 w ∧ p.1.val ≠ D := fun p w => by
    simp [Game.U, chain, G, deep, anc]
  have tot : ∑ w, G.mW w = 1 := by
    change ∑ w, mass D (y / D) e w = 1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp [mass, dy]
    nlinarith [dy]
  have cnt : ∀ w, (univ.filter fun u => G.nd u w ∧ ¬ G.top u w).card = D := fun w => by
    have : (univ.filter fun u => G.nd u w ∧ ¬ G.top u w) =
        univ.image fun j : Fin D => (j.castSucc, bad D j.castSucc w) := by
      ext ⟨j, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, G, deep, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, t⟩
        exact ⟨⟨j.val, by omega⟩, rfl, rfl⟩
      · rintro ⟨i, rfl, rfl⟩
        exact ⟨rfl, by simp; omega⟩
    rw [this, card_image_of_injective _ fun i j e => Fin.castSucc_injective _ (Prod.mk.inj e).1]
    simp
  have li : ∀ j : Fin (D + 1), j.val ≠ D → G.light (y / D) (fun _ => {()}) 0 (j, true) := fun j t o _ => by
    have j1 : j.val < D := by omega
    have a : Pr G.mW (fun w => G.U 0 (j, true) w ∧ G.mt (G.node (j, true)) w o) = y / D * e := by
      rw [Pr_one _ _ ⟨j.val, by omega⟩ fun w => by rw [U]; simp [G, deep, bad, Fin.ext_iff]; omega]
      simp [G, deep, mass, j1]
    have b := Pr_split G.mW (G.U 0 (j, true)) fun w => G.mt (G.node (j, true)) w o
    have c : Pr G.mW (fun w => w = ⟨D, by omega⟩) ≤
        Pr G.mW (fun w => G.U 0 (j, true) w ∧ ¬ G.mt (G.node (j, true)) w o) :=
      Pr_mono G.hW fun w hw => by subst hw; rw [U]; simp [G, deep, bad]; omega
    rw [Pr_one _ _ _ fun _ => Iff.rfl] at c
    have c' : G.mW ⟨D, by omega⟩ = e := by simp [G, deep, mass]
    rw [a, b, a]
    nlinarith [mul_pos a0 (mul_pos a0 e0)]
  have ev : ∀ w, G.Ev (y / D) (fun _ => {()}) w ↔ w = ⟨D, by omega⟩ := fun w => by
    constructor
    · rintro (h | ⟨i, hi, ⟨j, b⟩, c, h, r⟩ | ⟨i, hi, m, hm, -⟩ | ⟨⟨j, b⟩, n, t, g, h⟩ | ⟨u, o, -, -, -, h⟩)
      · exact h.elim
      · obtain rfl : i = 0 := by omega
        obtain rfl : b = true := by simpa [G, deep, anc] using r
        exact absurd (li j (c 0 le_rfl).2) h
      · omega
      · rw [ok] at g
        simp [G, deep, bad, up, Fin.ext_iff] at n t g h ⊢
        obtain ⟨rfl, h⟩ := h
        simp at n
        omega
      · simp at h
    · rintro rfl
      refine .inr (.inr (.inr (.inl ⟨(⟨D - 1, by omega⟩, true), ?_, ?_, (ok _ _).2 (.inr ?_), ?_⟩))) <;>
        simp [G, deep, bad, up] <;> omega
  have pe : Pr G.mW (G.Ev (y / D) fun _ => {()}) = e := by
    rw [Pr_one _ _ _ ev]; simp [G, deep, mass]
  have fl : ∀ w, ¬ G.Fail w ↔ w = Fin.last (D + 1) := fun w => by
    constructor
    · intro n
      by_contra ne
      refine n ⟨(⟨0, by omega⟩, true), ?_, ?_⟩
      · have ne' : w.val ≠ D + 1 := fun e => ne (Fin.ext e)
        change true = decide _
        simp [hD, ne']
      · rw [ok]; simp; omega
    · rintro rfl ⟨⟨j, b⟩, n, f⟩
      rw [ok] at f
      simp_all [G, deep, bad]
  have pf : Pr G.mW G.Fail = (1 + y) * e := by
    have s := Pr_split G.mW (fun _ => True) G.Fail
    simp only [true_and] at s
    rw [Pr_one _ _ _ fl] at s
    have t : Pr G.mW (fun _ => True) = 1 := by simpa [Pr] using tot
    have l : G.mW (Fin.last (D + 1)) = 1 - e * (1 + y) := by simp [G, deep, mass, dy]
    linarith
  have hp : ∀ w u, G.nd u w → ¬ G.top u w → u.1.val + 1 < (G.par u w).1.val + 1 := fun w u _ t => by
    have := u.1.2
    simp [G, deep, up] at t ⊢; omega
  refine ⟨tot, cnt, pe, pf, ?_, ⟨a1, ?_⟩, ?_⟩
  · have := G.depth_bound_zero (y / D) (fun _ => {()}) (K := 1) (by simp) a0.le D (by simpa [dy] using y1)
      (fun _ u => u.1.val + 1) hp fun w => (cnt w).le
    simpa [pe, dy] using this
  · have := G.depth_bound_prod (y / D) (fun _ => {()}) (K := 1) (by simp) a0.le (by simpa using a1)
      (fun u => u.1.val + 1) (D + 1) hp
      (fun w u _ t => by have := u.1.2; simp [G, deep] at t ⊢; omega)
      (fun w u v a _ b _ e => by
        have e' : u.1 = v.1 := Fin.ext (by omega)
        exact Prod.ext e' (by rw [show u.2 = _ from a, show v.2 = _ from b, e']))
    simpa [pe] using this
  · rw [← mul_div_assoc, dy, lt_div_iff₀ (by linarith)]
    nlinarith [mul_pos y0 a0]

/-- Races with K = 2 on trials that show 0, 0, 1, 2. The races for 0 and 1 end with their own value, so race_own is sharp, and
the race for 3 pays three trials. -/
theorem race_cases :
    let v : ℕ → ℕ := fun n => n - 1
    Race.Own 2 (fun n => some (v n, true)) 0 ∧ Race.Own 2 (fun n => some (v n, true)) 1 ∧
    Wald.trials (fun t : Fin 4 => {(t, true)}) 2 3 ![0, 0, 1, 2] = 3 := by
  refine ⟨⟨0, rfl, by decide⟩, ⟨2, rfl, by decide⟩, ?_⟩
  have : (univ.filter fun n => Wald.running (fun t : Fin 4 => {(t, true)}) 2 3 n ![0, 0, 1, 2]) = {0, 1, 2} := by
    ext n
    have s : Wald.seen (fun t : Fin 4 => {(t, true)}) ![0, 0, 1, 2] n = ![∅, {0}, {0}, {0, 1}] n := by
      ext x; fin_cases n <;> fin_cases x <;> simp [Wald.seen, Fin.exists_fin_succ]
    rw [mem_filter, Wald.running, s, @erase_eq_of_notMem _ (_) _ _ (by fin_cases n <;> simp)]
    fin_cases n <;> simp [Fin.forall_fin_succ]
  rw [Wald.trials]; exact (congrArg card this).trans (by decide)

open RunCountFloor in
/-- Theorem 2 needs n < 2^d. At depth 2 over Z/3, with challenges 1 and -1 and no leak, nesting takes four runs and
always wins. -/
theorem four_runs_win :
    let c : Bool → ZMod 3 ≃ ZMod 3 := fun q => if q then Equiv.refl _ else Equiv.neg _
    let f : Bool → ZMod 3 → ZMod 3 → Unit := fun _ _ _ => ()
    let X : Extractor (ZMod 3) Bool Unit :=
      .ask true [] fun _ => .ask false [] fun _ => .ask true [true] fun a => .ask false [true] fun b =>
      .ask true [false] fun a' => .ask false [false] fun b' =>
      .out (a.2.getD 0 + b.2.getD 0 + a'.2.getD 0 + b'.2.getD 0)
    ∀ ω, Legal c f 2 ω X {[]} ∧ runs (vis c f 2 ω X {[]}) 2 [] = 4 ∧ guess c f 2 ω X = ω.1 := by
  intro c f X ω
  refine ⟨by simp [X, Legal], ?_, ?_⟩
  · simp only [X, vis]; decide
  · simp only [X, c, guess, ans, acc]
    simp
    generalize ω.1 = x; generalize ω.2 [] = y; generalize ω.2 [true] = z; generalize ω.2 [false] = t
    revert x y z t; decide

open RunCountFloor in
/-- Leaks are seen. If a leak may be a whole group element, one run wins at depth 2, by leaking the first accumulator or by
leaking both witnesses. The bound for homomorphic leaks is then 1, so it is sharp at n = 1. -/
theorem one_run_wins {G : Type} [AddCommGroup G] :
    let c : Bool → G ≃ G := fun _ => Equiv.refl _
    let f : Bool → G → G → G := fun q x w => if q then x else w
    let X : Extractor G Bool G := .ask true [] fun a => .out a.1
    let Y : Extractor G Bool G := .ask false [] fun a => .ask false [false] fun b => .out (b.2.getD 0 - a.1 - b.1)
    ∀ ω, (Legal c f 2 ω X {[]} ∧ runs (vis c f 2 ω X {[]}) 2 [] = 1 ∧ guess c f 2 ω X = ω.1) ∧
      (Legal c f 2 ω Y {[]} ∧ runs (vis c f 2 ω Y {[]}) 2 [] = 1 ∧ guess c f 2 ω Y = ω.1) := by
  intro c f X Y ω
  refine ⟨⟨by simp [X, Legal], ?_, ?_⟩, by simp [Y, Legal], ?_, ?_⟩
  · simp only [X, vis]; decide
  · simp [X, f, guess, ans, acc]
  · simp only [Y, vis]; decide
  · simp [Y, c, f, guess, ans, acc]; abel
end Witness
#print axioms Witness.descent_instance
#print axioms Witness.flat_instance
#print axioms Witness.raced_instance
#print axioms Witness.chain_instance
#print axioms Witness.race_cases
#print axioms Witness.four_runs_win
#print axioms Witness.one_run_wins
