import Graupel.Adaptive.Keygen.Statement.NetBack
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Plan
import Graupel.Adaptive.Keygen.Proof.Net.Link
/-! # Part (b) on the lattice engine: the plan -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins FirstDraws Field O cen size scene distM lawD)
open Graupel.Keygen.Whole (Names Made Draw Point Padded Halves Public Stream lead)
open Graupel.Keygen.Program (layout rules reduce Attacker)
open Net (Seat Base World Opens Tosses rivals)
open Back.Gather (Low low offing inCell desk bare)
open scoped ENNReal
variable (T N : ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ) (h : Seat N)

/-! ## Reading the rows -/
section
variable {N}
/-- No short multiple of the first element a is short modulo Q. -/
def Kernel (s : Crs (Base N)) : Prop := ∀ d f : O, size d ≤ 2 ^ 29 → size f ≤ 2 ^ 73 → cen Moulin.Engine.Q (s.a 0 * d + f) = 0 → d = 0
/-- The key and the noise that a party draws first are short. -/
def Modest {G : Moulin.Engine.Setup} (x : FirstDraws G) : Prop := size (x.w .sk) ≤ 2 ^ 27 ∧ ∀ i, size (x.nz i) ≤ 2 ^ 71
end
def Kernels : Prop := ∀ N, mean (distM 0 (Moulin.Engine.crs : Moulin.Engine.M (Crs (Base N)))) (fun s => ind (¬ Kernel s)) ≤ .ofReal (2 ^ (-200 : ℝ))
def Tails : Prop := ∀ (G : Moulin.Engine.Setup) (j : Moulin.Engine.Party G),
  mean (lawD true (Moulin.Engine.drawn j)) (fun x => ind (¬ Modest x)) ≤ .ofReal (2 ^ (-200 : ℝ))
/-- Two short readings give the same whole phases. -/
def Agrees : Prop := ∀ N (s : Crs (Base N)) π V j j' x x', Kernel s → Short s π V j x → Short s π V j' x' →
  let D := scene (rules N N ∅ 0 0) s (Net.task _)
  ∀ i ∈ D.cts, otherPhase s π V j x i + D.phase x i = otherPhase s π V j' x' i + D.phase x' i

/-! ## The engine on exact draws, over any later game -/
abbrev Firsts := Seat N → List (Option (FirstDraws (Base N)))
abbrev Mid := Prog ((After.Call After.ideal F T N ⊕ Stream) ⊕ Echo × Net.Digest N)
  (Two (Two (After.Reply After.ideal F T N) Stream.Ans) fun _ => Coins (Base N))
variable {T N F} in
/-- The host below, with the table of the tosses. -/
def mid (U : Back.Under T N F) := under (low U) (keeps fun _ : Echo × Net.Digest N => unif (Coins (Base N)))
/-- All parties run the engine on exact draws. H answers the later game, down gives the fallen parties, and enter takes the rows
and their sum as h reads it. -/
def netted {τ : Type} (s : Crs (Base N)) (π : Trapdoor (Base N)) (down : τ → Finset Party)
    (H : (x : Call T N F) → τ → Below T N F (x.Ans T N D F × τ)) (enter : (Party → Keygen.Whole.Held) → Option Keygen.Whole.Held → τ → τ) :
    (x : Net.Move T N F) → World N × Firsts N × τ → Mid T N F (x.Ans T N D F × World N × Firsts N × τ) := fun x (w, f, u) =>
  let C := down u; let toss (e : Echo) (y : Net.Digest N) : Mid T N F (Coins (Base N)) := call (Sum.inr (e, Net.root y))
  match x with
  | .base x => (fun r => (r.1, w, f, r.2)) <$> (H x u).via fun z => call (Sum.inl z)
  | .start j => if j.party ∉ C ∧ (w.runs j).length < n then (fun r => (r.2.1, r.2.2, update f j (f j ++ [r.1]), u)) <$>
      sample (begin N s j (w.runs j).length (w.fresh j)) else pure (none, w, f, u)
  | .reply j i r x => (fun r => (r.1, r.2, f, u)) <$> Net.engine N n C toss (fun _ _ w => pure (none, w))
      (fun j i r x a w => sample (goes N j i r x a w)) (.inr (j, i, r, x)) w
  | .coin e y => if Opens e ∧ w.Opened C e y then (fun x => (some x, w, f, u)) <$> toss e y else pure (none, w, f, u)
  | .pass y => pure ((), if ¬ w.passed ∧ w.Tagged C .final y then
      ({ w with passed := true }, f, enter (w.rows s y) (total s π (· = h) w f C y) u) else (w, f, u))
  | .tape j => pure (if j.party ∈ C then w.tape j else [], w, f, u)
def empty : World N := ⟨fun _ => [], [], fun _ => [], false⟩
variable (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded)
/-- The layer playing with its flag, over the true code of h. -/
def guessed (s : Crs (Base N)) (π : Trapdoor (Base N)) := netted T N D F n h s π (τ := (Prop × Desk D) × Back.Lone) (·.1.2.fallen)
  (fun x u => (fun r => (r.1.1, (u.1.1 ∨ x = .fall h.party ∧ #u.1.2.fallen + 1 < T, r.1.2), r.2)) <$>
    (playing T N h.party F loads D x u.1.2).serve (Back.alone T N h.party F P d.made b d.whole o (Back.totalOf d)) u.2)
  fun x y u => ((u.1.1 ∨ y = none, { u.1.2 with run := { u.1.2.run with held := update x h.party 0, round := fun _ => 22 } }),
    true, { u.2.2.1 with held := x h.party + (d.whole - y.getD 0), round := 22 }, u.2.2.2)
/-- The parties' own code, where h holds the move and adds o in round 23. The flag says that no reading was short. -/
def owned (s : Crs (Base N)) (π : Trapdoor (Base N)) := netted T N D F n h s π (τ := Bool × Desk D) (·.2.fallen)
  (fun x k => (fun r => (r.1, k.1, r.2.2)) <$> offing h.party loads D P d b o (.inl x) (true, k.2))
  fun x y k => (y.isNone, { k.2 with run := { k.2.run with
    held := update x h.party (x h.party + (d.whole - y.getD 0)), round := fun _ => 22 } })
/-- A string with trapdoors at all places but h. -/
def strings : PMF (Crs (Base N) × Trapdoor (Base N)) := (distM 0 (Moulin.Engine.crs : Moulin.Engine.M (Crs (Base N)))).bind fun s =>
  (distM 0 (trapdoors N)).map fun π => (planted s π fun i _ => i ≠ h, π)
abbrev Player := Crs (Base N) → Prog (Net.Move T N F) (Net.Move.Ans T N D F) (Forgery types)
/-- The cell around X, from the state k of the layer. -/
def around (X : Player T N D F) (k : Desk D) : Attacker (Net.alone T N F c h) N N (rivals N h) 0 := fun y => do
  let s := Net.string y.2
  let r ← (X s).serve (serving T N loads D F c n h s) (False, empty N, k, fun _ => none)
  pure (ending N D h r.1 r.2)

/-! ## Steps -/
def Setting (p : ∀ T N (_ : Table → Prop) (_ : Tape) (E : Evaluator) (F : Primitives E) (_ : Count) (_ : ℕ) (_ : Seat N) (U : Back.Under T N F),
    Public → Keygen.Whole.Drawn → Halves → Padded → Low U → Prop) : Prop :=
  ∀ T N loads D E F c n h U P d b o l, T ≤ N → N ≤ 128 → h.val < T → o.2.2.2 = 0 → U.fallen l.2 = ∅ → p T N loads D E F c n h U P d b o l
/-- The engine's simulator around the cell gives way to the parties' own code on exact draws. -/
def Natives : Prop := Setting fun T N loads D _ F c n h U P d b o l => n = 1 → ∀ (X : Player T N D F) (k : Desk D) (z : Solo),
  k.fallen = ∅ → k.run.handle = none → (∀ j, k.run.round j = 21) → z.round = 21 → ¬ z.changed →
  mean (lawWith (low U) ((reduce (Net.alone T N F c h) N N (rivals N h) 0 n (around T N loads D F c n h X k) ()).serve
      (Back.alone T N h.party F P d.made b d.whole o (Back.totalOf d)) (false, z, ∅)) l) (fun r => U.wins r.1.1 r.2.2) ≤
    (mean (strings N h) fun y => mean (lawWith (mid U) ((X y.1).serve (guessed T N loads D F n h P d b o y.1 y.2)
      (empty N, fun _ => [], (False, k), false, z, ∅)) (fun _ => none, l)) fun r => let u := r.1.2.2.2.1
        U.wins (if u.1 then { r.1.1 with sig := ⟨[], 0, fun _ => false⟩ } else kept N h.party u.2.fallen r.1.1) r.2.2.2) +
      .ofReal (n * 2 ^ (-200 : ℝ))
/-- Until a fall of h is served, the layer over the code of h answers as the parties' own code does. -/
def Ties : Prop := Setting fun T N loads D _ F _ n h U P d b o l => ∀ s π y x a z (X : Prog (Net.Move T N F) (Net.Move.Ans T N D F) (Forgery types)),
  (mean (lawWith (mid U) (X.serve (guessed T N loads D F n h P d b o s π)
      (empty N, fun _ => [], (False, bare h.party D y x), false, .start a.1 z 0, ∅)) (fun _ => none, l)) fun r => let u := r.1.2.2.2.1
        U.wins (if u.1 then { r.1.1 with sig := ⟨[], 0, fun _ => false⟩ } else kept N h.party u.2.fallen r.1.1) r.2.2.2) ≤
    mean (lawWith (mid U) (X.serve (owned T N loads D F n h P d b o s π)
      (empty N, fun _ => [], false, desk D (update y h.party a) (update x h.party z))) (fun _ => none, l)) fun r =>
        ind (¬ r.1.2.2.2.1) * inCell h.party U r.1.1 r.1.2.2.2.2.fallen r.2.2.2
/-- In the cell of h, the pads may carry the move and the offset. -/
def Carries : Prop := Setting fun T N loads D _ F _ n h U P d b o l => ∀ s π y x (A : Net.Padded.Adversary T N D F),
  (mean (lawWith (mid U) ((Net.Padded.padding T N D F A s).serve (owned T N loads D F n h P d b o s π)
      (empty N, fun _ => [], false, desk D y x)) (fun _ => none, l)) fun r =>
        ind (¬ r.1.2.2.2.1) * inCell h.party U r.1.1 r.1.2.2.2.2.fallen r.2.2.2) ≤
    mean (lawWith (under (low U) (keeps (laws (fun _ => unif _) fun _ => unif _))) ((A s).serve (answer T N loads D F n P d b o s π (· = h))
      ⟨empty N, fun _ => [], .start (Back.carrier N o), 0, 0, desk D y x, false⟩) (fun _ => none, l)) fun r =>
        ind (¬ r.1.2.lost) * inCell h.party U r.1.1 r.1.2.desk.fallen r.2.2.2
/-- The split by the party that never falls, on exact draws of all other parties. -/
def Parts : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Net.Padded.Adversary T N D F), 1 ≤ T → T ≤ N → N ≤ 128 →
  Net.Padded.forge T N loads D F c n A ≤ Real.exp (N * n * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) * ∑ h : Seat N with h.val < T,
    (((Keygen.Program.rest (Net.alone T N F c h) N N (rivals N h) 0).after layout).real (rules N N (rivals N h) 0 n)).chance (cell T N loads D F c n h A)
/-- One cell lies inside the run on dummy secrets that keeps this cell alone. -/
def Gathers : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (h : Seat N) (A : Net.Padded.Adversary T N D F) κ
  (U : Back.Under T N F) u t, n = 1 → T ≤ N → N ≤ 128 → h.val < T → U.fallen u = ∅ →
  U.worth (Back.trueAll T N h.party F c (reduce (Net.alone T N F c h) N N (rivals N h) 0 n (cell T N loads D F c n h A)) κ (t, fun _ => none)) u ≤
    (mean (strings N h) fun y => U.worth (dummy T N loads D F n y.1 y.2 (· = h) (lead N · = h.party) κ A (t, fun _ => none)) u) +
      .ofReal (n * 2 ^ (-200 : ℝ))
/-- On a string with no short kernel, any short reading serves as well as that of h. -/
def Widens : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) n (h : Seat N) (A : Net.Padded.Adversary T N D F) κ
  (U : Back.Under T N F) u t s π, T ≤ N → N ≤ 128 → h.val < T → U.fallen u = ∅ → Kernel s →
  U.worth (dummy T N loads D F n s π (· = h) (lead N · = h.party) κ A (t, fun _ => none)) u ≤
    U.worth (dummy T N loads D F n s π (fun _ => True) (lead N · = h.party) κ A (t, fun _ => none)) u
end Graupel.Adaptive.Keygen.NetBack
