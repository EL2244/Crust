import Seed.Proof.TimelockLast
/-! # The values of the reductions, and the step that hides the seed of rejection -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Timelock
open Classical Common Finset Seed.Keys Seed.Tree
open scoped ENNReal
variable {C Lb : Type} (k : Kem C) [Fintype C] [Fintype Lb] (𝒜 : Adversary Lb C)
attribute [local irreducible] secret

abbrev yes (a : Bool) : ℝ≥0∞ := @ite _ (a = true) (propDecidable _) 1 0
theorem sv_unif {T Q : Type} {R : Q → Type} [Fintype T] [Nonempty T] (O : (x : Q) → R x) (f : T → Prog Q R Bool) :
    (sv O yes (sample (unif T) >>= f)).toReal = mean T fun t => (sv O yes (f t)).toReal :=
  toReal_unif _ fun _ => ne_top_of_le_ne_top ENNReal.one_ne_top (sv_le_one _ (· = true) _)
abbrev Bits := Fin 8192 → Bool
/-- The values behind the squares, and the pick of ω. -/
abbrev Side := (Fin 8224 → Zp) × Pick
instance : Fintype Side := .ofFinite _
theorem mean_side (f : Side → ℝ) : mean Side f = mean (Fin 8224 → Zp) fun a => mean Pick fun p => f (a, p) :=
  (mean_inst _ (instFintypeProd _ _) f).trans (mean_prod f)
theorem mean_fresh (f : Fresh Lb C → ℝ) : mean (Fresh Lb C) f =
    mean Word fun m => mean Side fun s => mean (Bool × Tables Lb C) fun y => f (s.1, s.2, m, y) := by
  rw [mean_inst _ (instFintypeProd _ _), mean_prod, mean_comm (Ω := Word), mean_side]
  exact mean_congr fun a => (mean_prod _).trans (mean_congr fun p => mean_prod _)

/-- The game on a key with the seed of rejection z and κ for the key of c. -/
def onZ (key : Ek × Keys.Vec) (c : C) (κ : Word) (s : Side) (z : Word) (y : Bool × Tables Lb C)
    (E : Bool → List (Call Lb C) → Prop) : ℝ :=
  pv 𝒜 (info s.1 (fit key.1.1 s.2) key.1.2) ((secret s.1).isSome) (upto (k.decaps key z) c κ) (κ, c) y.1 y.2 E
/-- The chance to win on a key when z is H(reject; pack s). -/
def wonReal (key : Ek × Keys.Vec) (m : Word) : ℝ := mean Side fun s => mean (Bool × Tables Lb C) fun y =>
  onZ k 𝒜 key (k.encaps key.1 m).2 (k.encaps key.1 m).1 s (y.2.2.2 (pack key.2)) y fun a _ => a = y.1
/-- The chances to win and to fire toFind when z is apart from the tables. -/
def won (key : Ek × Keys.Vec) (c : C) (κ z : Word) : ℝ := mean Side fun s => mean (Bool × Tables Lb C) fun y =>
  onZ k 𝒜 key c κ s z y fun a _ => a = y.1
def found (key : Ek × Keys.Vec) (c : C) (κ z : Word) : ℝ := mean Side fun s => mean (Bool × Tables Lb C) fun y =>
  onZ k 𝒜 key c κ s z y fun _ xs => ∃ v, .reject v ∈ xs ∧ k.decaps (key.1, unpack v) 0 c = κ

theorem onKey_eq (O : (x : Empty) → Unit) (r : Rho) (b : Bits) :
    (sv O yes (onKey k 𝒜 r b)).toReal =
      mean Word (wonReal k 𝒜 (k.keyOf r (cbd b))) := by
  unfold onKey
  rw [sv_via (R := fun _ => Word) (fun c => k.decaps (k.keyOf r (cbd b)) 0 c), sv_unif, mean_fresh]
  refine mean_congr fun m => mean_congr fun s => mean_congr fun y => ?_
  rw [sv_map]
  exact sv_run k _ _ _ _ _ _ (fun _ _ => rfl) _ _ _ 𝒜 (fun o => o.1 = true) _ fun _ _ => beq_iff_eq
theorem upto_skip (r : C → Word) (c : C) (κ : Word) : upto (fun c' => if c' = c then 0 else r c') c κ = upto r c κ := by
  funext c'
  by_cases h : c' = c <;> simp [upto, h]
theorem toCca_eq (key : Ek × Keys.Vec) (c : C) (κ z : Word) :
    (sv (fun c' => if c' = c then 0 else k.decaps key z c') yes
      (toCca k 𝒜 key.1 (κ, c))).toReal = won k 𝒜 key c κ z := by
  unfold toCca
  rw [sv_unif, mean_fresh]
  refine (mean_congr fun m => ?_).trans (mean_const _)
  refine mean_congr fun s => mean_congr fun y => ?_
  rw [sv_map, onZ, ← upto_skip]
  exact sv_run k _ _ _ _ _ _ (fun _ _ => rfl) _ _ _ 𝒜 (fun o => o.1 = true) _ fun _ _ => beq_iff_eq
theorem toFind_eq (key : Ek × Keys.Vec) (c : C) (κ z : Word) :
    (sv (fun c' => if c' = c then 0 else k.decaps key z c') yes
      (toFind k 𝒜 key.1 (κ, c))).toReal = found k 𝒜 key c κ z := by
  unfold toFind
  rw [sv_unif, mean_fresh]
  refine (mean_congr fun m => ?_).trans (mean_const _)
  refine mean_congr fun s => mean_congr fun y => ?_
  rw [sv_bind, onZ, ← upto_skip]
  exact sv_run k _ _ _ _ _ _ (fun _ _ => rfl) _ _ _ 𝒜
    (fun o => decide (∃ v ∈ o.2, k.decaps (key.1, unpack v) 0 c = κ) = true) _
    fun _ _ => decide_eq_true_iff.trans (exists_congr fun v => and_congr_left' (both_snd _ v))

/-- The key that stock key generation gives. -/
abbrev stock (d : Word) : Ek × Keys.Vec := k.keyOf (k.gen d).1 (cbd (k.prf (k.gen d).2))
theorem cca_eq (B : Ek → Word × C → Prog C (fun _ => Word) Bool) (V : Ek × Keys.Vec → C → Word → Word → ℝ)
    (hB : ∀ key c κ z, (sv (fun c' => if c' = c then 0 else k.decaps key z c') yes
      (B key.1 (κ, c))).toReal = V key c κ z) (real : Bool) :
    cca k B real = mean Word fun d => mean Word fun m => mean Word fun z => mean Word fun u =>
      V (stock k d) (k.encaps (stock k d).1 m).2 (if real then (k.encaps (stock k d).1 m).1 else u) z := by
  unfold cca
  rw [odds_mean, mean_prod]
  refine mean_congr fun d => ?_
  simp only [mean_prod]
  rw [mean_comm]
  exact mean_congr fun m => mean_congr fun z => mean_congr fun u => hB _ _ _ _

theorem decaps_true (key : Ek × Keys.Vec) (m z : Word) (h : k.dec key.2 (k.encaps key.1 m).2 = m) :
    k.decaps key z (k.encaps key.1 m).2 = (k.encaps key.1 m).1 := by
  rw [Kem.decaps, h, if_pos rfl]
/-- The seed of rejection trades places with the table's value at pack s. -/
def swapZ (v : Fin 205 → Zp) (ω : Word × Bool × Tables Lb C) : Word × Bool × Tables Lb C :=
  (ω.2.2.2.2 v, ω.2.1, ω.2.2.1, ω.2.2.2.1, Function.update ω.2.2.2.2 v ω.1)
theorem swapZ_swapZ (v) (ω : Word × Bool × Tables Lb C) : swapZ v (swapZ v ω) = ω := by
  simp [swapZ]
theorem hide_z (key : Ek × Keys.Vec) (hs : unpack (pack key.2) = key.2) (m : Word) :
    |wonReal k 𝒜 key m - mean Word (won k 𝒜 key (k.encaps key.1 m).2 (k.encaps key.1 m).1)| ≤
      mean Word (found k 𝒜 key (k.encaps key.1 m).2 (k.encaps key.1 m).1) +
        if k.dec key.2 (k.encaps key.1 m).2 ≠ m then 1 else 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x = k.encaps key.1 m := ⟨_, rfl⟩
  unfold wonReal won found
  rw [← hx, mean_comm (Ω := Word), mean_comm (Ω := Word), ← mean_const (T := Side) (ite _ _ _), ← mean_add]
  refine mean_abs_le fun s => ?_
  let rep : (Word × Bool × Tables Lb C → Word) → Rep (Word × Bool × Tables Lb C) (Call Lb C) Call.Reply :=
    fun z ω xs u => reply (info s.1 (fit key.1.1 s.2) key.1.2) ((secret s.1).isSome) (upto (k.decaps key (z ω)) x.2 x.1)
      (x.1, x.2) ω.2.1 ω.2.2 (heldAt xs) u
  have h := close_on (rep := rep fun ω => ω.2.2.2.2 (pack key.2)) (ideal := rep (·.1))
    (good := fun _ xs => .reject (pack key.2) ∉ xs) (E₁ := fun a ω _ => a = ω.2.1) (E₂ := fun a ω _ => a = ω.2.1)
    (fun _ => swapZ (pack key.2)) (fun _ => Function.LeftInverse.injective (swapZ_swapZ _))
    (fun xs ω hg u ys hu => ?_) (fun _ _ _ => Iff.rfl) 𝒜
  · simp only [prob_toReal, mean_prod (Ω := Word)] at h
    have h' : |(mean Word fun _ => mean (Bool × Tables Lb C) fun y =>
        onZ k 𝒜 key x.2 x.1 s (y.2.2.2 (pack key.2)) y fun a _ => a = y.1) -
        mean Word fun z => mean (Bool × Tables Lb C) fun y => onZ k 𝒜 key x.2 x.1 s z y fun a _ => a = y.1| ≤
        mean Word fun z => mean (Bool × Tables Lb C) fun y =>
          onZ k 𝒜 key x.2 x.1 s z y fun _ xs => ¬ .reject (pack key.2) ∉ xs := h
    rw [mean_const] at h'
    refine h'.trans ?_
    rw [← mean_const (T := Word) (ite _ _ _), ← mean_add]
    refine mean_mono fun z => ?_
    rw [← mean_const (T := Bool × Tables Lb C) (ite _ _ _), ← mean_add]
    refine mean_mono fun y => pv_or 𝒜 _ _ _ _ _ _ _ fun a xs hq => ?_
    by_cases hd : k.dec key.2 x.2 = m
    · refine .inl ⟨_, not_not.1 hq, ?_⟩
      rw [hs, hx]
      exact decaps_true k key m 0 (hx ▸ hd)
    · exact .inr hd
  cases u with
  | reject v =>
    refine Function.update_of_ne (fun e => hg ?_) _ _
    exact e ▸ hu.subset List.mem_cons_self
  | verdict l b =>
    simp only [rep, swapZ, Function.update_self]
    rfl
  | _ => rfl
variable {h N : ℕ} (hh : 𝒜.Calls isHash h) (hN : 𝒜.Calls isAsk N) (key : Ek × Keys.Vec) (c : C) (z : Word)
include hh hN
theorem won_close : |mean Word (fun u => won k 𝒜 key c u z) - 1 / 2| ≤ (N + h) / 2 ^ 256 := by
  unfold won
  rw [mean_comm]
  exact mean_close fun s => uniform_close _ _ _ _ 𝒜 hh hN
theorem found_le : mean Word (fun u => found k 𝒜 key c u z) ≤ (N + h) / 2 ^ 256 := by
  unfold found
  rw [mean_comm]
  exact (mean_mono fun s => uniform_found _ _ _ _ (fun v => k.decaps (key.1, unpack v) 0 c) 𝒜 hh hN).trans_eq
    (mean_const _)
end Seed.Timelock
