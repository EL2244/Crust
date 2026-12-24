import Adaptive.ContainsKit
/-! Controls: the statements under adaptive corruption bound each static play with the same budgets;
with a clock, on coins that end in eight zero bytes. No theorem uses them. -/
namespace Threshold.Moulin.Contains
open Skel Classical Control Processor
open E2E (Y advMLWE succSTM)
open E2E.AK (advOpen)

/-- **The static play keeps the premises**, with n replies to round 1 and 2^128 sets. -/
theorem within_raised {C D F : Type} {cmd : C → Option (Cmd XQ)} {up : D → C} {get : D → Cmd XQ} (e : ∀ c, cmd (up c) = some (get c))
    {W : Num → Com} {A : Prog D Ans F} {q n k r g : Nat} {γ : Rat} (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (b : Moves get A q n k r g) : Within cmd W (raised (A.mapQ up)) ⟨q, n, k, r, g, n⟩ (2 ^ 128) γ := by
  have u : ∀ (f : Cmd XQ → Nat) a x, A.Budget (fun c => f (get c)) x →
      (raised (σ := Lang.Store) (A.mapQ up)).Budget (·.cost (fun c => ((cmd c).map f).getD 0) a) x :=
    fun f a x h => budget_raised a (budget_up (by simp only [e]; exact h))
  exact ⟨fun d => ⟨hW d, Nat.le_trans (sets_le ..) (Nat.pow_le_pow_right (by decide) (hW d).2.2.2.1)⟩, hγ, hq, hn, u _ _ _ b.xof, u _ _ _ b.call,
    u _ _ _ b.make, u _ _ _ b.run, u _ _ _ b.gen, u _ _ _ (budget_less (fun c => first_call _) b.call)⟩
theorem within_plain {C F : Type} {get : C → Cmd XQ} {W : Num → Com} {A : Prog C Ans F} {q n k r g : Nat} {γ : Rat} (hW : ∀ d, (W d).Fit)
    (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves get A q n k r g) :
    Within (fun c => some (get c)) W (raised A) ⟨q, n, k, r, g, n⟩ (2 ^ 128) γ := by
  have := within_raised (cmd := fun c => some (get c)) (up := id) (fun _ => rfl) hW hγ hq hn b
  rwa [mapQ_id] at this
/-- **A play with a clock keeps them too, and its ticks are free.** -/
theorem within_ticks {D F : Type} (get : D → Timed XQ) {W : Num → Com} {A : Prog D Ans F} {q n k r g : Nat} {γ : Rat} (hW : ∀ d, (W d).Fit)
    (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b0 : A.Budget (fun c => paid Cmd.isXof (get c)) q)
    (b1 : A.Budget (fun c => paid Cmd.isCall (get c)) n) (b2 : A.Budget (fun c => paid Cmd.isMake (get c)) k)
    (b3 : A.Budget (fun c => paid Cmd.isKeyRun (get c)) r) (b4 : A.Budget (fun c => paid Cmd.isKeygen (get c)) g) :
    Within (fun c => (get c).cmd) W (raised A) ⟨q, n, k, r, g, n⟩ (2 ^ 128) γ := by
  have u : ∀ (f : Cmd XQ → Nat) a x, A.Budget (fun c => paid f (get c)) x →
      (raised (σ := Lang.Store) A).Budget (·.cost (fun c => ((get c).cmd.map f).getD 0) a) x :=
    fun f a x h => budget_raised a (budget_less (fun c => by cases get c <;> exact Nat.le_refl _) h)
  exact ⟨fun d => ⟨hW d, Nat.le_trans (sets_le ..) (Nat.pow_le_pow_right (by decide) (hW d).2.2.2.1)⟩, hγ, hq, hn, u _ _ _ b0, u _ _ _ b1,
    u _ _ _ b2, u _ _ _ b3, u _ _ _ b4, u _ _ _ (budget_less (fun c => by cases get c; exact Nat.le_refl _; exact first_call _) b1)⟩
/-- The terms of the store and of the checks, beside y. -/
noncomputable def beside (y : Rat) (D : KemA) (γ : Rat) (q n k r : Nat) : Rat :=
  21 / 20 * (y + advOpen mlkem k r D + deltaA γ (q + 2 ^ 34 * (n + 1)) n (k * r))
noncomputable def checked (u : Nat) : Rat := u * (2 ^ 128 + 2 ^ 110 : Nat) / 2 ^ 384
noncomputable def keyed (S : RedA) (q n g : Nat) : Rat := g * (153 / 100 * (advMLWE S.dist + succSTM S.solve) + 1 / 2 ^ 195 + seeds (q + 2 ^ 34 * (n + 1)) n)
theorem bounds_le {x x' y S γ q n k r g} (e : x ≤ x') (h : Bounds x' y S ⟨q, n, k, r, g, n⟩ (2 ^ 128) γ) : x ≤ beside (keyed S q n g + checked n + y) S.kem γ q n k r :=
  Rat.le_trans e h.1.1

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} (W : Num → Com) (C : Clock)
/-- **SecureA bounds the static play, and SecureTA the play on coins that end in eight zero bytes.** -/
theorem secureA_case {red} (h : SecureA code red) (A : Adv XQ)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    let S := red W (raised A) ⟨q, n, k, r, g, n⟩
    succ (codeMachine code) W Fips.verify A ≤ beside (keyed S q n g + checked n + 0) S.kem γ q n k r :=
  bounds_le (le_of (raised_static _ _ A).symm) (h W _ _ _ γ (within_plain hW hγ hq hn b))
theorem secureTA_still {red} (h : SecureTA code red) (A : Adv XQ) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    let S := red W C (raised (A.mapQ .base)) ⟨q, n, k, r, g, n⟩
    succ (codeMachine code) W Fips.verify (A.mapQ zeroed) ≤ beside (keyed S q n g + checked n + 0) S.kem γ q n k r :=
  bounds_le (Rat.le_trans (clock_still _ C _ A l) (le_of (static_clock _ C _ _).symm)) (h W C _ _ _ γ c (within_raised (up := Timed.base) (fun _ => rfl) hW hγ hq hn b))
theorem secureOnA_case {red} (h : SecureOnA B code red) (A : Prog (CmdOn ι) Ans Forgery)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (off B code) 0) (b : Moves (·.1) A q n k r g) :
    let S := red W (raised A) ⟨q, n, k, r, g, n⟩
    succOn code (machine B code) W A ≤ beside (keyed S q n g + checked n + 0) S.kem γ q n k r :=
  bounds_le (le_of (static_on B code W _ A).symm) (h W _ _ _ γ (within_plain hW hγ hq hn b) (budget_raised 0 o))
theorem secureOnTA_still {red} (h : SecureOnTA B code red) (A : Prog (CmdOn ι) Ans Forgery) (c : 0 < C.per) (l : 0 < C.life)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
    (o : A.Budget (fun c => off B code (zeroedOn c)) 0) (b : Moves (·.1) A q n k r g) :
    let S := red W C (raised (A.mapQ baseOn)) ⟨q, n, k, r, g, n⟩
    succOn code (machine B code) W (A.mapQ zeroedOn) ≤ beside (keyed S q n g + checked n + 0) S.kem γ q n k r :=
  bounds_le (Rat.le_trans (clock_on C A l) (le_of (static_onT B code W C _ _).symm))
    (h W C _ _ _ γ c (within_raised (up := baseOn) (fun _ => rfl) hW hγ hq hn b) (budget_raised 0 (off_base o)))
/-- **SureA and HiddenA bound the plays of Sure and Hidden.** -/
theorem sureA_case {red} (h : SureA code red) (A : Prog (Cmd XQ) Ans Unit)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    chance (stepL (codeMachine code) W) (start _, []) (fun _ s => lost W (codeMachine code) s) A ≤
      beside (g * tieLoss (q + 2 ^ 34 * (n + 1)) + checked n) (red W (raised A) ⟨q, n, k, r, g, n⟩) γ q n k r :=
  Rat.le_trans (le_of (raised_left (evenL _) [] (fun W _ s => lost W (codeMachine code) s) A).symm) (h W _ _ _ γ (within_plain hW hγ hq hn b)).1
theorem hiddenA_case {red} (h : HiddenA code red) (A : Prog (Cmd XQ) Ans Guess)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    let S := red W (raised A) ⟨q, n, k, r, g, n⟩
    chance (stepL (codeMachine code) W) (start _, []) (fun o s => .ret (decide (found (codeMachine code) W s o))) A ≤
      beside (keyed S q n g + checked n + (g * tieLoss (q + 2 ^ 34 * (n + 1)) + checked n)) S.kem γ q n k r :=
  bounds_le (le_of (raised_left (evenL _) [] (fun W o s => .ret (decide (found (codeMachine code) W s o))) A).symm)
    (h W _ _ _ γ (within_plain hW hγ hq hn b))
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.within_raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.within_raised
/-- info: 'Threshold.Moulin.Contains.secureA_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureA_case
/-- info: 'Threshold.Moulin.Contains.secureTA_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureTA_still
/-- info: 'Threshold.Moulin.Contains.secureOnA_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureOnA_case
/-- info: 'Threshold.Moulin.Contains.secureOnTA_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secureOnTA_still
/-- info: 'Threshold.Moulin.Contains.sureA_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.sureA_case
/-- info: 'Threshold.Moulin.Contains.hiddenA_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.hiddenA_case
/-- info: 'Threshold.Moulin.Control.static_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.static_case
/-- info: 'Threshold.Moulin.Control.static_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.static_clock
/-- info: 'Threshold.Moulin.Control.static_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.static_record
/-- info: 'Threshold.Moulin.Control.static_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.static_on
/-- info: 'Threshold.Moulin.Control.static_onT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.static_onT
/-- info: 'Threshold.Moulin.Control.static_onL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.static_onL
/-- info: 'Threshold.Moulin.Control.play_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.play_succ
/-- info: 'Threshold.Moulin.Control.play_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.play_clock
/-- info: 'Threshold.Moulin.Contains.within_ticks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.within_ticks
