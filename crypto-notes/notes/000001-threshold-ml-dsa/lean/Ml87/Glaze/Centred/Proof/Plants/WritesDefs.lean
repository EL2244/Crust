import Ml87.Glaze.Centred.Proof.Plants.WritesTools
-- A copy of `Glaze.Centred.Proof.Plants.WritesDefs` at the constants of ML-DSA-87.
/-! # Writing a deal into the oracles: how the levels 2 and 3 are tied -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β ι σ : Type}

/-! ## Draws that are still to come -/
/-- The coordinate `j` may be drawn anew from `p`. -/
def Anew [DecidableEq ι] (μ : PMF (ι → β)) (p : PMF β) (j : ι) : Prop := ∀ g, mean μ g = mean p fun a => mean μ fun y => g (update y j a)
theorem anew_indep [Fintype ι] [DecidableEq ι] (p : ι → PMF β) (j : ι) : Anew (indep p) (p j) j := fun g => by
  let e := Fintype.equivFin ι
  simp only [indep, mean_map]
  rw [mean_each_update _ (e j)]
  simp only [e, Equiv.symm_apply_apply]
  refine congrArg _ (funext fun a => congrArg _ (funext fun y => congrArg g (funext fun k => ?_)))
  simp [update_apply]
theorem Anew.map [DecidableEq ι] {μ : PMF (ι → β)} {p : PMF β} {j j' : ι} (h : Anew μ p j) (ne : j ≠ j') (b : β) : Anew (μ.map (update · j' b)) p j := fun g => by
  simp only [mean_map]
  rw [h]; simp only [update_comm ne]
abbrev Deals' (Γ : Setting) (R : ℕ) := PMF (Fin R → Drawn Γ.ρ)
abbrev Noises (Γ : Setting) (R : ℕ) := PMF (Fin R × Party Γ.ρ → Pair)
variable (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) (Qr : ℕ)
def build (x : Fin R → Drawn Γ.ρ) (ψ : Fin R × Party Γ.ρ → Pair) (k : Fin R) : Full Γ := let d := (x k).2.1
  (((x k).1, ⟨d.piece, update d.estimate ∅ (if Γ.ρ.α₀ = none then 0 else ∑ U, d.piece U + ∑ l ∈ Cᶜ, ψ (k, l))⟩, (x k).2.2), fun l => ψ (k, l))
def both (μ : Deals' Γ R) (ν : Noises Γ R) (G : (Fin R → Full Γ) → ℝ≥0∞) : ℝ≥0∞ := mean μ fun x => mean ν fun ψ => G (build C x ψ)

/-! ## The tie -/
abbrev Agreed (Γ : Setting) := Dig × Party Γ.ρ × Party Γ.ρ → Option B32
def alt (m : Mach π D R) (sec : Party Γ.ρ × Dig → Secrets Γ.ρ) (ag : Agreed Γ) : Mach π D R := { m with secrets := sec, agreed := ag }
def held (d : Deal Γ.ρ) (i : Party Γ.ρ) : Deal Γ.ρ := ⟨(d.heldBy i).piece, update (d.heldBy i).estimate ∅ 0⟩
def noiseOf (d : Deal Γ.ρ) (G : Finset (Party Γ.ρ)) : Pair := d.estimate G - ∑ V with Disjoint V.1 G, d.piece V
/-- The table of level 2 holds the deal `x` at the points that the runs on `sid` read. -/
structure Laid (x : Drawn Γ.ρ) (sid salt : Dig) (coins : Party Γ.ρ → Dig) (b : Notes π Γ.ρ) (T : Cells π Γ R₀) : Prop where
  toss : T (.pub (.toss sid coins)) = some (x.1.1, salt)
  matrix : T (.pub (.matrix x.1.1)) = some x.1.2
  zero : ∀ G, Γ.ρ.noise G = none → x.2.1.estimate G = 0
  piece : ∀ V : PieceSet Γ.ρ, Disjoint V.1ᶜ C → T (.cell sid (.piece salt V)) = some (x.2.1.piece V)
  noise : ∀ G, G ≠ ∅ → Γ.ρ.noise G ≠ none → Disjoint G C → T (.cell sid (.noise salt G)) = some (noiseOf x.2.1 G)
  mixed : ∀ G, ¬ Disjoint G C → #G ≤ Γ.ρ.m → ∀ i ∈ G, i ∉ C → ∃ l ∈ G, ∃ cm root, (b.sec (l, cm)).sid = some sid ∧
    T (.pub (.root sid G (among (b.sec (l, cm)).seeds G))) = some root ∧ (∀ V : PieceSet Γ.ρ, V.1ᶜ = G → T (.pub (.piece salt V root)) = some (x.2.1.piece V)) ∧
    (Γ.ρ.noise G ≠ none → T (.pub (.noise salt G root)) = some (noiseOf x.2.1 G))
structure Holds (x : Drawn Γ.ρ) (sid salt : Dig) (m : Mach π D R) (b : Notes π Γ.ρ) (T : Cells π Γ R₀) (ag : Agreed Γ) : Prop where
  laid : Laid C x sid salt (m.coins sid) b T
  seed : ∀ s ∈ m.seed sid, s = (salt, x.1)
  key : ∀ i, (sid, i) ∈ m.drawn → ∃ cm, (b.sec (i, cm)).sid = some sid ∧ (m.secrets (i, cm)).key = held x.2.1 i
  agree : ∀ a ∉ C, ∀ c ∉ C, T (.cell sid (.agree salt a c (commonSum x.2.1 {a, c}))) = ag (sid, a, c)
/-- `μ` and `ν` are the laws of the deals and noises at level 3, given the states. The deals of numbered names are `xs`. -/
structure Core (μ : Deals' Γ R) (ν : Noises Γ R) (xs : Fin R → Drawn Γ.ρ) (m : Mach π D R) (b : Notes π Γ.ρ) (T : Cells π Γ R₀) (m' : Mach π D R) (T' : Cells π Γ R₀) : Prop where
  alt : m' = alt m m'.secrets m'.agreed
  op : ∀ p, (m'.secrets p).op = (m.secrets p).op
  tie : Tie T T'
  empty : ∀ sid, m.number sid = none → (∀ y, drop y → T (.cell sid y) = none) ∧ ∀ a c, m'.agreed (sid, a, c) = none
  pin : ∀ x ∈ μ.support, ∀ k : Fin R, k < m.count → x k = xs k
  fits : ∀ sid k, m.number sid = some k → ∃ salt, Holds C (xs k) sid salt m b T m'.agreed
  deals : ∀ k : Fin R, m.count ≤ k → Anew μ (drawing (deal Γ.ρ)) k
  noises : ∀ k i, (∀ sid, m.number sid = some k → m.made (sid, i) = none) → Anew ν (ownNoise Γ.ρ) (k, i)
/-- What the names that are still to be numbered can cost. -/
def left (Q q : ℕ) (m : Mach π D R) : ℝ≥0∞ := (R - m.count : ℕ) * (Q / 2 ^ 256) + q * (2 * Q / 2 ^ 512)
/-- An empty point may be drawn at once. -/
def Fills (W : Cells π Γ R₀ → ℝ≥0∞) : Prop := ∀ y T, Lazy y → T y = none → W T = mean y.law fun a => W (update T y (some a))
variable (π D R R₀) in
abbrev Out (β : Type) := (β × Mach π D R) × Safe π Γ R₀ × Outer D R
/-- The values of the rest of a run at the levels 2 and 3. -/
structure Next (Q q : ℕ) (F : Out π D R R₀ β → ℝ≥0∞) (F' : (Fin R → Full Γ) → Out π D R R₀ β → ℝ≥0∞) : Prop where
  one : ∀ r, F r ≤ 1
  fills : ∀ a m b s, Fills fun T => F ((a, m), (b, T), s)
  le : ∀ a m b T s m' T' μ ν xs, Core C μ ν xs m b T m' T' → F ((a, m), (b, T), s) ≤ both C μ ν (fun X => F' X ((a, m'), (b, T'), s)) + left Q q m
/-- One call that comes in order. -/
def Step (y : Inner π Γ) : Prop := ∀ (R R₀ : ℕ) (z : Stock Γ π R₀) u (X₀ : Fin R → Full Γ) Q q F F' m b T s m' T' μ ν xs,
  Next (D := D) C Q q F F' → Core C μ ν xs m b T m' T' → Tidy C m b → b.Fine C 5 → (names T).encard + cost y ≤ Q → m.Allows C n Qr y →
  val (under test C n Qr 5 z u X₀) early₁ (machine test C U n Qr 2 z X₀ y m) F ((b, T), s) ≤
    both C μ ν (fun X => val (under test C n Qr 5 z u X₀) early₁ (machine test C U n Qr 3 z X y m') (F' X) ((b, T'), s)) + left Q (q + cost y) m

/-! ## Tools -/
variable {test C U n Qr} {μ : Deals' Γ R} {ν : Noises Γ R} {xs : Fin R → Drawn Γ.ρ} {m m₁ m' : Mach π D R} {b b₁ : Notes π Γ.ρ} {T T₁ T' T₁' : Cells π Γ R₀}
theorem left_mono {Q q q' : ℕ} (h : q ≤ q') (e : m₁.count = m.count) : left Q q m₁ ≤ left Q q' m := by unfold left; rw [e]; gcongr
theorem allows_alt (m : Mach π D R) (sec ag y) : (alt m sec ag).Allows C n Qr y ↔ m.Allows C n Qr y := by
  rcases y with _ | _ | _ | ⟨i, run, x⟩ | _ | _ <;> try cases x
  all_goals rfl
theorem after_alt (m : Mach π D R) (sec ag) (y : Inner π Γ) (a) : (alt m sec ag).after C y a = alt (m.after C y a) sec ag := by
  rcases y with _ | y | ⟨_, x⟩ | ⟨i, run, x⟩ | _ | _ <;> (try cases x) <;> (try cases y) <;> first | rfl | skip
  · next y => cases y <;> rfl
  · simp only [Mach.after]; split <;> rfl
theorem machine_of {j z X y} (h : m.Allows C n Qr y) : machine (R₀ := R₀) test C U n Qr j z X y m =
    (fun r => (r.1, r.2.after C y r.1)) <$> answer test C U j z X y m := if_neg fun k => k.2 h
theorem Laid.mono {x sid salt coins} (h : Laid C x sid salt coins b T) (e : ∀ y a, Lazy y → T y = some a → T₁ y = some a) (st : Stable b b₁) :
    Laid C x sid salt coins b₁ T₁ :=
  ⟨e _ _ nofun h.toss, e _ _ nofun h.matrix, h.zero, fun V a => e _ _ nofun (h.piece V a), fun G a c d => e _ _ nofun (h.noise G a c d),
    fun G a c i d f => let ⟨l, g, cm, root, k, r, p, o⟩ := h.mixed G a c i d f
      ⟨l, g, cm, root, (st _ _ k).1, (st _ _ k).2 ▸ e _ _ nofun r, fun V v => e _ _ nofun (p V v), fun v => e _ _ nofun (o v)⟩⟩
/-- The notes that the tie reads. -/
structure Alike (m m₁ : Mach π D R) : Prop where
  (number : m₁.number = m.number) (count : m₁.count = m.count) (coins : m₁.coins = m.coins) (seed : m₁.seed = m.seed) (drawn : m₁.drawn = m.drawn)
  (made : m₁.made = m.made) (secrets : m₁.secrets = m.secrets)
theorem Core.move (h : Core C μ ν xs m b T m' T') (a : Alike m m₁) (t : Tie T₁ T₁') (mv : Moved T T₁) (st : Stable b b₁) :
    Core C μ ν xs m₁ b₁ T₁ (Writing.alt m₁ m'.secrets m'.agreed) T₁' := by
  refine ⟨rfl, a.secrets ▸ h.op, t, fun sid e => ?_, a.count ▸ h.pin, fun sid k e => ?_, a.count ▸ h.deals, a.number ▸ a.made ▸ h.noises⟩
  · obtain ⟨c, d⟩ := h.empty sid (a.number ▸ e); exact ⟨fun y j => (mv.keep (.cell sid y) j).trans (c y j), d⟩
  · obtain ⟨salt, k⟩ := h.fits sid k (a.number ▸ e)
    exact ⟨salt, a.coins ▸ k.laid.mono mv.ext st, a.seed ▸ k.seed, fun i d => let ⟨cm, p, q⟩ := k.key i (a.drawn ▸ d); ⟨cm, (st _ _ p).1, a.secrets ▸ q⟩,
      fun x hx y hy => (mv.keep _ rfl).trans (k.agree x hx y hy)⟩
/-- A program of level 3 that reads only the deals of numbered names. -/
theorem close {Q V : Type} {A : Q → Type} {H : Host A σ} {c' : (Fin R → Full Γ) → Prog Q A V} {c₀ : Prog Q A V} {F' : (Fin R → Full Γ) → V × σ → ℝ≥0∞} {t : σ} {e v : ℝ≥0∞}
    (same : ∀ x ∈ μ.support, ∀ ψ ∈ ν.support, c' (build C x ψ) = c₀) (le : v ≤ val H early₁ c₀ (fun r => both C μ ν (F' · r) + e) t) :
    v ≤ both C μ ν (fun X => val H early₁ (c' X) (F' X) t) + e := by
  refine le.trans ((val_add ..).trans (add_le_add_left (le_of_eq ?_) _))
  simp only [both]
  rw [val_mean]
  refine mean_congr _ fun x hx => ?_
  rw [val_mean]
  exact mean_congr _ fun ψ hψ => by rw [same x hx ψ hψ]

end Glaze.Game.Generated.Plants.Writing
