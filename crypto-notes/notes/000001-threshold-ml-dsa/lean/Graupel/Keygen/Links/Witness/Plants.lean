import Graupel.Keygen.Links.Witness.Run
import Graupel.Keygen.Links.Proof.Starts
/-! # From fixed answers to chances: the tapes and the public values may be drawn before the run -/
noncomputable section
namespace Graupel.Keygen.Links.Relay
open Classical Finset Function Common Common.Threshold Whole Planting
open Graupel.Control (Sure sure_random)
open Tapes (even unif_eq)
open _root_.Graupel.Keygen.Links.Control (Player trial)
open Whole.Control (rate Sizes)
open scoped ENNReal

/-! ## Tables -/
section
variable {Z β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) {t : Tab V} {n : ℕ}
/-- The chance that p returns a true value, from the table t. -/
def worth (t : Tab V) : ℝ≥0∞ := mean (lawWith (ro ν) p t) fun r => ind r.1
def Agrees (g : (z : Z) → V z) (t : Tab V) : Prop := ∀ z, ∀ v ∈ t z, g z = v
theorem le_worth {c : Prop} (h : ∀ g, Agrees g t → c → Sure g p id) : ind c ≤ worth ν p t :=
  le_mean _ fun r m => ind_mono fun hc => sure_random ν p t (fun g e => h g e hc) r m
theorem worth_le {c : Prop} (h : ∀ g, Agrees g t → Sure g p (· → c)) : worth ν p t ≤ ind c :=
  mean_le _ fun r m => ind_mono (sure_random ν p t h r m)
theorem worth_early (z : Z) (h : t z = none) : worth ν p t = mean (ν z) fun v => worth ν p (update t z (some v)) := early ν z p t h ind
def plant : {n : ℕ} → (z : Fin n → Z) → ((i : Fin n) → V (z i)) → Tab V → Tab V
  | 0, _, _, t => t
  | _ + 1, z, y, t => plant (fun i => z i.succ) (fun i => y i.succ) (update t (z 0) (some (y 0)))
theorem plant_other {z : Fin n → Z} {y x} (h : ∀ i, z i ≠ x) : plant z y t x = t x := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact (ih fun i => h i.succ).trans (update_of_ne (h 0).symm ..)
theorem plant_self {z : Fin n → Z} (hz : Injective z) (y i) : plant z y t (z i) = some (y i) := by
  induction n generalizing t with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ((plant_other fun i e => Fin.succ_ne_zero i (hz e)).trans (update_self ..)) (fun i => ?_) i
    exact ih (hz.comp (Fin.succ_injective n)) _ i
theorem worth_each (μ : PMF β) {z : Fin n → Z} (hz : Injective z) (c : (i : Fin n) → β → V (z i))
    (hc : ∀ i G, mean (ν (z i)) G = mean μ fun b => G (c i b)) (free : ∀ i, t (z i) = none) :
    worth ν p t = mean (each n fun _ => μ) fun a => worth ν p (plant z (fun i => c i (a i)) t) := by
  induction n generalizing t with
  | zero => exact Eq.symm (mean_pure Fin.elim0 fun _ => worth ν p t)
  | succ n ih =>
    rw [worth_early ν p (z 0) (free 0), hc, each_succ, mean_bind']
    refine congrArg _ (funext fun b => ?_)
    rw [ih (hz.comp (Fin.succ_injective n)) (fun i => c i.succ) (fun i => hc i.succ)
      fun i => (update_of_ne (hz.ne (Fin.succ_ne_zero i)) ..).trans (free _), mean_bind']
    exact congrArg _ (funext fun a => by rw [mean_pure']; rfl)
theorem Agrees.update {g : (z : Z) → V z} {z v} (h : Agrees g (update t z (some v))) (free : t z = none) : g z = v ∧ Agrees g t :=
  ⟨h z v (update_self ..), fun x u m => h x u ((update_of_ne (by rintro rfl; rw [free] at m; cases m) ..).trans m)⟩
theorem Agrees.plant {g : (z : Z) → V z} {z : Fin n → Z} {y} (h : Agrees g (plant z y t)) (hz : Injective z) (free : ∀ i, t (z i) = none) :
    (∀ i, g (z i) = y i) ∧ Agrees g t :=
  ⟨fun i => h _ _ (plant_self hz y i), fun x u m => h x u ((plant_other fun i => by rintro rfl; rw [free] at m; cases m).trans m)⟩
theorem even_each (α : Type) [Finite α] [Nonempty α] : even (Fin n → α) = each n fun _ => even α :=
  (unif_eq _).symm.trans (@unif_pi α n (Fintype.ofFinite α) _)
end

/-! ## The values of a run -/
variable {Λ : Tools} (T N : ℕ) {E : Evaluator} (F : Primitives E)
local instance : Finite Coins := inferInstance
local instance : Finite Lines := inferInstance
abbrev Spots (Λ : Tools) := Public ⊕ Λ.Secret Λ.Name Λ.Hist
abbrev Spots.Ans : Spots Λ → Type := Two Public.Ans (Tools.Secret.Ans Λ)
def law : (z : Spots Λ) → PMF z.Ans | .inl z => z.dist | .inr z => Tools.Secret.dist Λ z
abbrev Shown := Mat × Halves × Checks.Bits × Checks.Weights layout × (Form → Moulin.F)
/-- The engine's values, the two tapes of each party, and the answers on the coins. -/
structure Seed where (d : Whole.Drawn) (a b : Party → Coins) (y : Shown)
namespace Seed
variable (x : Seed)
def draws (i : Party) : Draw := { masks (x.a i).1 with e := errors (x.b i).2.1 }
def pub : Whole.Public := withCoins x.d.coin x.y
def Good (Q : Made → Prop) : Prop := Q x.d.made ∧ Sizes T N ∅ x.d.made x.draws x.pub
def walk (g : (z : Spots Λ) → z.Ans) (mark : Echoed → Prop) (pads : Prop) : Walk Λ :=
  ⟨⟨g, N, fun _ _ => default, mark, pads⟩, T, default, [], handed N ∅ 0 x.d.whole, x.d, x.draws, x.pub⟩
end Seed
def maskAt (i : Party) : Spots Λ := .inr (.inr (.masks default i))
def errorAt (h : Λ.Hist) (i : Party) : Spots Λ := .inr (.inr (.errors default i h))
theorem maskAt_inj : Injective (maskAt (Λ := Λ)) := fun _ _ e => by cases e; rfl
theorem errorAt_inj (h : Λ.Hist) : Injective (errorAt h) := fun _ _ e => by cases e; rfl
theorem maskAt_ne (h : Λ.Hist) (i j) : maskAt i ≠ errorAt h j := fun e => by cases e
def tapes (d : Whole.Drawn) (a b : Party → Coins) : Tab (Spots.Ans (Λ := Λ)) :=
  plant (errorAt (dealtOn T N default [] d (fun i => masks (a i).1) (d.coin 0))) b (plant maskAt a fun _ => none)
theorem tapes_free (d a b) {z : Spots Λ} (h : ∀ y, .inr (.inr y) ≠ z) : tapes T N d a b z = none :=
  (plant_other fun _ => h _).trans (plant_other fun _ => h _)
def showing (t : Tab (Spots.Ans (Λ := Λ))) (P : Whole.Public) : Tab (Spots.Ans (Λ := Λ)) :=
  update (update (update (update (update (update t (.inl (.inl (.inl (.expandA P.table.ρ)))) (some P.A))
    (.inl (.inl (.inl (.halvesSk P.table.seed)))) (some P.halves.1)) (.inl (.inl (.inl (.halvesOk P.table.seed)))) (some P.halves.2))
    (.inl (.inl (.inr (.projection (P.coin 1))))) (some P.bits)) (.inl (.inl (.inr (.claims (P.coin 2))))) (some P.weights))
    (.inl (.inl (.inr (.forms (P.coin 3))))) (some P.factors)
def Seed.table (x : Seed) : Tab (Spots.Ans (Λ := Λ)) := showing (tapes T N x.d x.a x.b) x.pub
/-- The mean over all values of a run. -/
def overSeeds (G : Seed → ℝ≥0∞) : ℝ≥0∞ := mean Whole.Drawn.law fun d => mean (even (Party → Coins)) fun a => mean (even (Party → Coins)) fun b =>
  mean Planting.answers fun y => G ⟨d, a, b, y⟩
variable {T N}
theorem overSeeds_mono {G G' : Seed → ℝ≥0∞} (h : ∀ x, x.d ∈ Whole.Drawn.law.support → G x ≤ G' x) : overSeeds G ≤ overSeeds G' :=
  mean_mono _ fun _ m => mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => h _ m
theorem overSeeds_add (G : Seed → ℝ≥0∞) (c) : overSeeds (fun x => G x + c) = overSeeds G + c := by simp only [overSeeds, mean_add_const]
theorem overSeeds_const (c) : overSeeds (fun _ => c) = c := by simp only [overSeeds, mean_const]
theorem rate_eq (Q : Made → Prop) : .ofReal (rate T N ∅ Q) = overSeeds fun x => ind (x.Good T N Q) := by
  refine Eq.trans ?_ (congrArg (mean Whole.Drawn.law) (funext fun d => (Tapes.mean_draws fun f => mean Planting.answers fun y =>
    ind (Q d.made ∧ Sizes T N ∅ d.made f (withCoins d.coin y))).symm))
  rw [rate, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true]
  simp only [Whole.Drawn.law, Planting.answers, withCoins, mean_bind', mean_pure', mean_const]
  exact congrArg _ (funext fun _ => mean_comm ..)
theorem worth_showing (p : Base Λ Prop) {t : Tab (Spots.Ans (Λ := Λ))} (free : ∀ z, t (.inl z) = none) (ω : Fin 4 → Coin) :
    worth law p t = mean Planting.answers fun y => worth law p (showing t (withCoins ω y)) := by
  simp only [Planting.answers, mean_bind', mean_pure']
  refine (worth_early law p (.inl (.inl (.inl (.expandA ((ω 0).bytes 10))))) (free _)).trans (congrArg _ (funext fun A => ?_))
  refine Eq.trans ?_ (mean_unif_prod _).symm
  refine (worth_early law p (.inl (.inl (.inl (.halvesSk ((ω 0).bytes 12))))) (by simp [free])).trans (congrArg _ (funext fun a => ?_))
  refine (worth_early law p (.inl (.inl (.inl (.halvesOk ((ω 0).bytes 12))))) (by simp [free])).trans (congrArg _ (funext fun a' => ?_))
  refine (worth_early law p (.inl (.inl (.inr (.projection (ω 1))))) (by simp [free])).trans (congrArg _ (funext fun b => ?_))
  refine (worth_early law p (.inl (.inl (.inr (.claims (ω 2))))) (by simp [free])).trans (congrArg _ (funext fun w => ?_))
  exact worth_early law p (.inl (.inl (.inr (.forms (ω 3))))) (by simp [free])
theorem worth_seeds (p : Whole.Drawn → Base Λ Prop) :
    (mean Whole.Drawn.law fun d => worth law (p d) fun _ => none) = overSeeds fun x => worth law (p x.d) (x.table T N) := by
  refine congrArg _ (funext fun d => ?_)
  rw [even_each]
  refine (worth_each law _ (even Coins) maskAt_inj (fun _ => id) (fun _ _ => congrArg (mean · _) (unif_eq _)) fun _ => rfl).trans
    (congrArg _ (funext fun a => ?_))
  refine (worth_each law _ (even Coins) (errorAt_inj (dealtOn T N default [] d (fun i => masks (a i).1) (d.coin 0))) (fun _ => id)
    (fun _ _ => congrArg (mean · _) (unif_eq _)) fun _ => plant_other fun _ => maskAt_ne _ _ _).trans (congrArg _ (funext fun b => ?_))
  exact worth_showing _ (fun _ => tapes_free T N d a b fun _ => nofun) d.coin
theorem Seed.tied (x : Seed) (pos : 0 < T) (room : T ≤ N) (most : N ≤ 128) {g : (z : Spots Λ) → z.Ans} (h : Agrees g (x.table T N))
    (mark pads) : (x.walk T N g mark pads).Tied := by
  have tape : Agrees g (tapes T N x.d x.a x.b) := fun z v m => h z v <| by
    rcases z with z | z
    · rw [tapes_free T N _ _ _ fun _ e => by cases e] at m; cases m
    · simpa [Seed.table, showing] using m
  have e := tape.plant (errorAt_inj _) fun _ => plant_other fun _ => maskAt_ne _ _ _
  have m := (e.2.plant maskAt_inj fun _ => rfl).1
  refine ⟨pos, room, most, fun i j _ _ y => ?_, (sum_congr ?_ fun _ _ => rfl).trans (Whole.Relay.Path.sum_handed (C := ∅) ⟨room, most, pos, nofun⟩ _),
    fun i _ => congrArg (fun c : Coins => masks c.1) (m i), fun i _ => ?_, ?_, rfl⟩
  · rw [Store.str, min_comm, max_comm]; rfl
  · exact Finset.ext fun j => (mem_filter.trans (and_iff_right (mem_univ j))).trans mem_all.symm
  · have own (f : Draw) (e) : ({ f with e := e } : Draw).own = f.own := rfl
    have same : (x.walk T N g mark pads).dealt = dealtOn T N default [] x.d (fun i => masks (x.a i).1) (x.d.coin 0) := by
      simp only [Walk.dealt, dealtOn, Seed.walk, Seed.draws, own]; rfl
    rw [same]; exact congrArg (fun c : Coins => errors c.2.1) (e.1 i)
  · constructor <;> apply h <;> simp [Seed.table, showing, Seed.walk, update_of_ne]

/-! ## The game -/
variable (T N) in
def first : Stage Λ T N F := (false, (Seat.blank, firstConfig T N ∅ F, []), ⟨default, 0, fun _ => none⟩)
theorem trial_eq {β : Type} (cut) (p : Player Λ T N F β) (test) : .ofReal (trial Λ T N F cut p test) = mean Whole.Drawn.law fun d =>
    worth law ((fun r => test d r.1 r.2.2.1) <$> p.serve (answers T N F cut d.whole) (first T N F)) fun _ => none := by
  rw [trial, Env.ofReal_pr, Env.law_true]
  exact (mean_pure ..).trans (mean_lawWith_sample_seq ..)
end Graupel.Keygen.Links.Relay
