import Graupel.Flat.Proof.Plan.Lower
import Graupel.Flat.Proof.Plan.Upper
import Graupel.Proof.Top.NumRanged
/-! # Flat Graupel: smudging, from sums on shares to the ideal signer -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common
open Graupel.Flat.Sums (draw)
variable {E : Evaluator} (F : Primitives E) (T : ℕ) (C : Finset Party) {Z : Type} {V : Z → Type}

/-! ## The box -/
/-- The cap on the squared norm of the shifts of a request. -/
def Masked.cap : Masked → ℝ
  | .w => (2 ^ (-49.3 : ℝ)) ^ 2 | .key => 42 * (2 ^ (-74 : ℝ)) ^ 2 | .value => (2 ^ (-55.14 : ℝ)) ^ 2
  | .lock => 1408 * (2 ^ (-43.62 : ℝ)) ^ 2 | .response => (2 ^ (-42.1 : ℝ)) ^ 2
/-- A request for the sums of one message over η parties. -/
structure Flood where
  (m : Masked) (η : ℕ) (input : (i : Fin m.size) → Fin η → tableSampler.W (draw m i)) (centre : Fin m.size → ℝ)
namespace Flood
variable (x : Flood)
abbrev Value : Type := Fin x.m.size → (Fin x.η → ℤ) × ℤ
def Fits : Prop := 1 ≤ x.η ∧ x.η ≤ 128 ∧ ∑ i, (∑ j, (x.input i j).1.1 - x.centre i) ^ 2 ≤ x.m.cap
def real : PMF x.Value := each _ fun i => shownSum fun j => tableSampler.distribution _ (x.input i j)
/-- The one draw for a sum at the centre c. At the lock and at z an error of a lattice problem is split off. -/
def one (bits : ℕ) (m : Masked) (s : ℝ) (η : ℕ) (c : ℝ) : PMF ℤ := match m with
  | .lock => wrappedDraw (2 ^ bits) (restDeviation s η) (c / 2 ^ 11)
  | .response => (gauss (216 * (q * 2 ^ bits))).bind fun e =>
      gauss √((s * √η) ^ 2 - (216 * 2 ^ 8 * q / P4) ^ 2) (c + 2 ^ 8 * e / (2 ^ bits * P4))
  | _ => gauss (s * √η) c
def ideal (bits : ℕ) : PMF x.Value := each _ fun i => let d := draw x.m i
  coined (each x.η fun _ => roundCoin d.bits) fun e => one bits x.m d.deviation x.η (x.centre i + ∑ j, (e j : ℝ) / 2 ^ d.bits)
end Flood
abbrev FloodReply (V : Z → Type) : Z ⊕ Flood → Type := Two V fun x => Option x.Value
def floods (ν : (z : Z) → PMF (V z)) (law : (x : Flood) → PMF x.Value) : Game Unit (FloodReply V) Bool :=
  .on ν (pure ((), (0 : Masked → ℕ))) (fun
    | .inl z, s => (·, s) <$> call z
    | .inr x, s => if x.Fits ∧ s x.m < 2 ^ 60 then (fun v => (some v, update s x.m (s x.m + 1))) <$> sample (law x)
      else pure (none, s)) fun b _ => pure b

/-! ## Requests from the sums -/
variable (E) in
/-- The sampler's input for the value x, with the index i. -/
def cut (o : Origin E.Block) (i : ℕ) (d : NoiseDraw) (m : ℕ) (x : ZQ) : tableSampler.W d := let h := E.centre_near o i d.bits m x
  ⟨(m * (x.val / Q + h.choose), E.centre o i d.bits m x), h.choose_spec⟩
section
variable (d : Dealt) (S : Finset Party) (m : Masked) (v : Party → RQ → Fin m.size → ZQ) (r : Fin m.size → ℝ)
def missing : Fin m.size → ZQ := ∑ j ∈ S, v j 0 - ∑ j ∈ S \ C, v j (d.z j)
/-- The honest values and the known amount add up to the plaintext r, within the cap. -/
def Fit : Prop := ∃ e : Fin m.size → ℝ, ∑ i, (m.modulus * e i) ^ 2 ≤ m.cap ∧
  ∀ i, EqModOne (∑ j ∈ S \ C, v j (d.share C j) i + missing C d S m v i) (r i + e i)
variable (E) (b : E.Block) (k : Fin 7)
def inputs (i : Fin m.size) (a : Fin #(S \ C)) : tableSampler.W (draw m i) :=
  cut E (d.origin C b k S (honest C S a)) i _ m.modulus (v (honest C S a) (d.share C (honest C S a)) i)
def Centred (c : Fin m.size → ℝ) : Prop := ∑ i, (∑ a, (inputs E C d S m v b k i a).1.1 - c i) ^ 2 ≤ m.cap ∧ ∀ i, ∃ z : ℤ,
  c i = m.modulus * r i - m.modulus * ((missing C d S m v i).val / realQ) + m.modulus * z
def flood : Flood := ⟨m, _, inputs E C d S m v b k, if h : ∃ c, Centred E C d S m v r b k c then h.choose else 0⟩
end
/-- The keys on which the phases are right: the evaluator's premise, and the facts on the dealer's rows and lock secrets
that the base's proof derives from it. -/
structure Sound (E : Evaluator) (κ : Keys) : Prop where
  right : E.Right κ
  exact : ∀ i β, (setup (E.build i β) 0 0 ∅).Exact κ.below
/-- The sums as requests to the box. The run is lost on keys that are not sound. -/
def asks := summer F T C (R := FloodReply Top.Ans) (Z := Empty) (V := Nothing) (fun e => e.elim)
  (fun z => call (Sum.inl (Sum.inl z)))
  (fun d x b m _ v r => (fun (y : Option (flood E C d x.signers m v r b x.k).Value) i => y.elim 0 fun y => (y i).2) <$>
    call (Sum.inl (Sum.inr (flood E C d x.signers m v r b x.k)))) (Sound E)

/-! ## The hops -/
def Rare : Prop := ∀ (E : Evaluator) ε, 0 ≤ ε → E.Correct ε → chance keyGenDist (¬ Sound E ·) ≤ .ofReal (ε + 2 ^ (-193 : ℝ))
/-- The shifts of all five sums lie under their caps, in the build of each party j. -/
def Fitted : Prop := ∀ (E : Evaluator) T (C : Finset Party) (d : Dealt) S α k j, #C < T → T ≤ #S → Sound E d.κ →
  d.table.toTable = d.κ.table → let b := E.eval j d.table.toTable α; E.passes b →
  Fit C d S .w (nonceValues E d.table b k S) (d.plainW α k) ∧ Fit C d S .key (keyValues E b k S) (d.plainKey α k) ∧
  ∀ c, GoodChallenge c →
    Fit C d S .value (fun i s => valueValues S i s (E.value j d.table.toTable b k c)) (d.plainValue α k c) ∧
    Fit C d S .response (fun i s => responseValues E d.table b k S i s c) (d.plainZ α k c) ∧
    ∀ (B : (Fin 4 → LockMatrix) × LastStream) (r : Report) v', r.Formed →
      Fit C d S .lock (fun i s => lockValues E b k S i s B.1 B.2 (E.products d.table b k j c r v')) (d.plainLock α k #S B c r v')
def Asked : Prop := Rare → Fitted → ∀ (E : Evaluator) (F : Primitives E) T (C : Finset Party) ε B, #C < T → 0 ≤ ε → E.Correct ε →
  (sums F T C).chance B ≤ (floods Top.dist Flood.real).chance ((asks F T C).run B) + (ε + 2 ^ (-193 : ℝ))
/-- The box on its own: the parties' draws against one draw for each sum. -/
def Floods : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) bits B, 10 ≤ bits →
  (floods ν Flood.real).chance B ≤ (1.0045 * (floods ν (Flood.ideal · bits)).chance B) ^ (4095 / 4096 : ℝ)
def Known : Prop := Fitted → ∀ (E : Evaluator) (F : Primitives E) T (C : Finset Party) B, #C < T →
  (floods Top.dist (Flood.ideal · caps.bits)).chance ((asks F T C).run B) ≤
    (Signer.sign caps F.name).chance ((Sums.toSigner E caps T C F.name).run B)
end Graupel.Flat
