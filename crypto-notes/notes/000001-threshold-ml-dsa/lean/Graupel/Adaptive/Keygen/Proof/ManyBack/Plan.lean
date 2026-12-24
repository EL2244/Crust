import Graupel.Adaptive.Keygen.Statement.ManyBack
import Graupel.Adaptive.Keygen.Proof.NetBack.Plan
/-! # Part (b) for many key generations: the plan -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor)
open Graupel.Keygen.Whole (Made Padded Halves Public lead)
open Graupel.Keygen.Program (layout rules reduce Attacker)
open Net (Seat Base World rivals)
open Many (Target)
open NetBack (Firsts Mid mid empty strings Kernel)
open Back.Gather (Low low inCell desk bare)
open scoped ENNReal
variable (T N : ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ) (h : Seat N) (m : ℕ)

/-- A host for the moves of Network, where only the session of run m of h may pass, with the question on sessions. -/
def widened {τ : Type} (s : Crs (Base N)) (down : τ → Finset Party)
    (H : (x : Net.Move T N F) → World N × Firsts N × τ → Mid T N F (x.Ans T N D F × World N × Firsts N × τ)) :
    (x : Bare T N F) → World N × Firsts N × τ → Mid T N F (x.Ans T N D F × World N × Firsts N × τ)
  | .inr x, u => pure (side N s (fun _ => Target N h m) u.1 (down u.2.2) x, u)
  | .inl (.pass y), u => if Target N h m y then H (.pass y) u else pure ((), u)
  | .inl x, u => H x u
variable (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded)
def guessed (s : Crs (Base N)) (π : Trapdoor (Base N)) :=
  widened T N D F h m s (·.1.2.fallen) (NetBack.guessed T N loads D F n h P d b o s π)
def owned (s : Crs (Base N)) (π : Trapdoor (Base N)) := widened T N D F h m s (·.2.fallen) (NetBack.owned T N loads D F n h P d b o s π)
abbrev Asker := Crs (Base N) → Prog (Bare T N F) (Bare.Ans T N D F) (Forgery types)
/-- The cell around X, from the state k of the layer. -/
def around (X : Asker T N D F) (k : Desk D) : Attacker (Net.alone T N F c h) N N (rivals N h) 0 := fun y => do
  let s := Net.string y.2
  let r ← aside (fun _ => unif _) ((X s).serve (serving T N loads D F c n h m s) (False, empty N, k))
  pure (NetBack.ending N D h r.1 (r.2.1, r.2.2.1, r.2.2.2, fun _ => none))

/-! ## Steps -/
/-- The engine's simulator around the cell gives way to the parties' own code on exact draws. -/
def Natives : Prop := NetBack.Setting fun T N loads D _ F c n h U P d b o l => ∀ m (X : Asker T N D F) (k : Desk D) (z : Solo), k.fallen = ∅ →
  mean (lawWith (low U) ((reduce (Net.alone T N F c h) N N (rivals N h) 0 1 (around T N loads D F c n h m X k) ()).serve
      (Back.alone T N h.party F P d.made b d.whole o (Back.totalOf d)) (false, z, ∅)) l) (fun r => U.wins r.1.1 r.2.2) ≤
    (mean (strings N h) fun y => mean (lawWith (mid U) ((X y.1).serve (guessed T N loads D F n h m P d b o y.1 y.2)
      (empty N, fun _ => [], (False, k), false, z, ∅)) (fun _ => none, l)) fun r => let u := r.1.2.2.2.1
        U.wins (if u.1 ∨ ¬ r.1.2.1.passed then { r.1.1 with sig := ⟨[], 0, fun _ => false⟩ } else kept N h.party u.2.fallen r.1.1) r.2.2.2) +
      .ofReal (2 ^ (-200 : ℝ))
def Ties : Prop := NetBack.Setting fun T N loads D _ F _ n h U P d b o l => ∀ m s π y x a z
    (X : Prog (Bare T N F) (Bare.Ans T N D F) (Forgery types)),
  (mean (lawWith (mid U) (X.serve (guessed T N loads D F n h m P d b o s π)
      (empty N, fun _ => [], (False, bare h.party D y x), false, .start a.1 z 0, ∅)) (fun _ => none, l)) fun r => let u := r.1.2.2.2.1
        U.wins (if u.1 ∨ ¬ r.1.2.1.passed then { r.1.1 with sig := ⟨[], 0, fun _ => false⟩ } else kept N h.party u.2.fallen r.1.1) r.2.2.2) ≤
    mean (lawWith (mid U) (X.serve (owned T N loads D F n h m P d b o s π)
      (empty N, fun _ => [], false, desk D (update y h.party a) (update x h.party z))) (fun _ => none, l)) fun r =>
        ind (r.1.2.1.passed ∧ ¬ r.1.2.2.2.1) * inCell h.party U r.1.1 r.1.2.2.2.2.fallen r.2.2.2
def Carries : Prop := NetBack.Setting fun T N loads D _ F _ n h U P d b o l => ∀ m s π y x (X : Player T N D F),
  (mean (lawWith (mid U) ((covering T N D F X s).serve (owned T N loads D F n h m P d b o s π)
      (empty N, fun _ => [], false, desk D y x)) (fun _ => none, l)) fun r =>
        ind (r.1.2.1.passed ∧ ¬ r.1.2.2.2.1) * inCell h.party U r.1.1 r.1.2.2.2.2.fallen r.2.2.2) ≤
    mean (lawWith (under (low U) (keeps (laws (fun _ => unif _) fun _ => unif _))) ((X s).serve
      (answer T N loads D F n P d b o s π (· = h) fun _ => Target N h m)
      (⟨empty N, fun _ => [], .start (Back.carrier N o), 0, 0, desk D y x, false⟩, none)) (fun _ => none, l)) fun r =>
        ind (r.1.2.2.isSome ∧ ¬ r.1.2.1.lost) * inCell h.party U r.1.1 r.1.2.1.desk.fallen r.2.2.2
/-- The split by the party that never falls and by its run, on exact draws of all other runs. -/
def Parts : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Adversary T N D F), 1 ≤ T → T ≤ N → N ≤ 128 →
  forge T N loads D F c n A ≤ Real.exp (N * n * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) * ∑ h : Seat N with h.val < T, ∑ m ∈ range n,
    (((Keygen.Program.rest (Net.alone T N F c h) N N (rivals N h) 0).after layout).real (rules N N (rivals N h) 0 1)).chance
      (cell T N loads D F c n h m A)
/-- One cell lies inside the run on dummy secrets that keeps this cell alone. -/
def Gathers : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (h : Seat N) m (A : Adversary T N D F) κ
  (U : Back.Under T N F) u t, T ≤ N → N ≤ 128 → h.val < T → U.fallen u = ∅ →
  U.worth (Back.trueAll T N h.party F c (reduce (Net.alone T N F c h) N N (rivals N h) 0 1 (cell T N loads D F c n h m A)) κ (t, fun _ => none)) u ≤
    (mean (strings N h) fun y => U.worth (dummy T N loads D F c n y.1 y.2 (· = h) (fun _ => Target N h m)
      (fun C d => lead N C = h.party ∧ d.isSome) κ A (t, fun _ => none)) u) + .ofReal (2 ^ (-200 : ℝ))
/-- On a string with no short kernel, any short reading serves as well as that of h. -/
def Widens : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (h : Seat N) m (A : Adversary T N D F) κ
  (U : Back.Under T N F) u t s π, T ≤ N → N ≤ 128 → h.val < T → U.fallen u = ∅ → Kernel s →
  U.worth (dummy T N loads D F c n s π (· = h) (fun _ => Target N h m) (fun C d => lead N C = h.party ∧ d.isSome) κ A (t, fun _ => none)) u ≤
    U.worth (dummy T N loads D F c n s π (fun _ => True) (fun _ => Target N h m) (fun C d => lead N C = h.party ∧ d.isSome) κ A (t, fun _ => none)) u
/-- The session of each pair (h, m) has a number under n, and the pairs split the run for each number. -/
def Sorts : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Adversary T N D F) κ (U : Back.Under T N F) u t s π,
  1 ≤ T → T ≤ N → N ≤ 128 → U.fallen u = ∅ →
  ∑ h : Seat N with h.val < T, ∑ m ∈ range n, U.worth (dummy T N loads D F c n s π (fun _ => True) (fun _ => Target N h m)
      (fun C d => lead N C = h.party ∧ d.isSome) κ A (t, fun _ => none)) u ≤
    ∑ k ∈ range n, U.worth (dummy T N loads D F c n s π (fun _ => True) (fun j _ => j = k) (fun _ _ => True) κ A (t, fun _ => none)) u
end Graupel.Adaptive.Keygen.ManyBack
