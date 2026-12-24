-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.RarePlan`.
import MoulinHelped.Adaptive.Static.Proof.Soundness.Plan
open Common MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
open Common (mean)
open Moulin.Base (mean_mono mean_add mean_mul mean_le mean_congr)
open MoulinMajority.Check.Stop (reach)
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem Stop.reach_le_of_draw {σ Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {B C Inv : σ → Prop}
    {ε : ℝ≥0∞} (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (hB : ∀ s, Inv s → ¬ C s → ¬ B s)
    (draw : ∀ x s (K : R x → Prog Q R α), Inv s → ¬ C s →
      mean (h x s) (fun r => if C r.2 then reach h B (K r.1) r.2 else 0) ≤ ε * mean (h x s) (fun r => if C r.2 then 1 else 0))
    (A : Prog Q R α) : ∀ s, Inv s → ¬ C s → reach h B A s ≤ ε := by
  induction A with
  | ret a => intro s hs hc; simp only [reach, if_neg (hB s hs hc)]; exact zero_le
  | draw p k ih => intro s hs hc; exact mean_le p fun b _ => ih b s hs hc
  | ask x k ih =>
    intro s hs hc
    simp only [reach, if_neg (hB s hs hc)]
    calc mean (h x s) (fun r => reach h B (k r.1) r.2)
        = mean (h x s) (fun r => (if C r.2 then reach h B (k r.1) r.2 else 0) +
            (if C r.2 then 0 else reach h B (k r.1) r.2)) := mean_congr _ fun r _ => by split <;> simp
      _ = _ := mean_add _ _ _
      _ ≤ ε * mean (h x s) (fun r => if C r.2 then 1 else 0) + ε * mean (h x s) (fun r => if C r.2 then 0 else 1) := by
          refine add_le_add (draw x s k hs hc) ?_
          rw [← mean_mul]
          refine mean_mono _ fun r hr => ?_
          by_cases c : C r.2
          · simp [c]
          · simpa [c] using ih r.1 r.2 (keep x s hs r hr) c
      _ = ε * mean (h x s) (fun r => (if C r.2 then 1 else 0) + (if C r.2 then 0 else 1)) := by rw [mean_add, mul_add]
      _ = ε := by
          rw [mean_congr _ fun r _ => show (if C r.2 then (1 : ℝ≥0∞) else 0) + (if C r.2 then 0 else 1) = 1 by split <;> simp]
          rw [Moulin.Base.mean_const, mul_one]

variable (ρ : Task G → Plan)
def Stop.ShiftOk (t : Task G) (b : Bool) (shift : Vals →ₗ[Twin] Table G) : Prop :=
  (∀ δ i j u, u ≠ .point b → u ≠ .deal b → shift δ i j u = 0) ∧ ∀ S : SessionView G, S.t = t → S.P.Fits t →
    S.Keyed t.dealers.toFinset (t.dealtTo b).toFinset → ∀ T δ, let T' := T + shift δ
    (∀ j ∉ G.corrupt, S.P.entry t j (S.holds T' j) b = S.P.entry t j (S.holds T j) b ∧ (j ∈ t.dealtTo b →
      S.P.points t j (S.holds T' j) b = S.P.points t j (S.holds T j) b + vanishing (t.land b) j • cut (S.P.count t b) δ)) ∧
    let part (T : Table G) := ∑ j ∈ t.dealers.toFinset \ G.corrupt, S.P.outputs t b [j] fun _ => (S.holds T j).curve t j b 0
    part T' = part T + cut (S.P.count t b) δ
theorem Stop.shiftOk (shifts : Shifts) {t : Task G} (hG : G.Ok) (ht : t.Ok) (b : Bool) :
    ∃ shift, Stop.ShiftOk t b shift := shifts G t b hG ht
def Stop.roots (P : Plan) : ℕ → ℕ | 0 => 2 ^ 22 | 1 => 2 * P.k1 - 2 | 2 => 2 * P.k2 | _ => 2 ^ 18
def Stop.Stays : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (x : Move G) (w : World G) y I v, G.Ok → Fitting ρ → w.Sane ρ →
  Moves ρ w x y → (w.Safe ρ I v → y.2.Safe ρ I v) ∧ ∀ k, w.ridAt k = some I → y.2.ridAt k = some I
abbrev Stop.host (U : Above G) (aim : Aim G) := step ρ (mode' ρ U true aim 0)
def Stop.FamilyP : Prop := ∀ (G : Setup) (α : Type) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (I : SessionId G) (v : ℕ)
  (shift : Vals →ₗ[Twin] Table G), G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → v < 3 → Stop.ShiftOk I.1 false shift →
  ∀ (A : Prog (Move G) Move.Reply α) (w : World G) (s : U.σ),
    (∀ δ : Kp, (w.bump I (shift (Stop.spike (ρ I.1) v (δ, 0)))).Sane ρ) → (w.tables.lookup I).isSome →
    (∀ a, ¬ w.Lister ρ I v a) → ∑ δ : Kp, reach (Stop.host ρ U aim) (fun z => z.1.Hit ρ I v) A
      (w.bump I (shift (Stop.spike (ρ I.1) v (δ, 0))), s) ≤ Stop.roots (ρ I.1) v
def Stop.FamilyQ : Prop := ∀ (G : Setup) (α : Type) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (I : SessionId G)
  (shift : Vals →ₗ[Twin] Table G), G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → Stop.ShiftOk I.1 false shift →
  ∀ (A : Prog (Move G) Move.Reply α) (w : World G) (s : U.σ),
    (∀ δ : Kq, (w.bump I (shift (Stop.spike (ρ I.1) 3 (0, δ)))).Sane ρ) → (w.tables.lookup I).isSome →
    (∀ a, ¬ w.Lister ρ I 3 a) → ∑ δ : Kq, reach (Stop.host ρ U aim) (fun z => z.1.Hit ρ I 3) A
      (w.bump I (shift (Stop.spike (ρ I.1) 3 (0, δ))), s) ≤ Stop.roots (ρ I.1) 3
def Stop.Draws : Prop := ∀ (G : Setup) (α : Type) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (k : ℕ) (x : Move G)
  (z : World G × U.σ) (K : x.Reply → Prog (Move G) Move.Reply α), G.Ok → Fitting ρ → z.1.Sane ρ →
  z.1.ridAt k = none →
  mean (Stop.host ρ U aim x z) (fun r => if ∃ I, r.2.1.ridAt k = some I then
      reach (Stop.host ρ U aim) (fun z => ∃ I ∈ z.1.ridAt k, ∃ v < 4, z.1.Hit ρ I v) (K r.1) r.2 else 0) ≤
    .ofReal (2 ^ (-329.2 : ℝ)) * mean (Stop.host ρ U aim x z) (fun r => if ∃ I, r.2.1.ridAt k = some I then 1 else 0)

theorem Stop.rare_of (keeps : Keeps) (draws : Stop.Draws) : Stop.Rare := by
  intro G α ρ U aim k A s hG hρ
  have hK := keeps G ρ hG hρ
  refine Stop.reach_le_of_draw (Inv := fun z : World G × U.σ => z.1.Sane ρ) (C := fun z => ∃ I, z.1.ridAt k = some I)
    (fun x z hz r hr => hK.2.1 x z.1 (r.1, r.2.1) hz (hK.2.2 U _ x z r hr)) ?_
    (fun x z K hz hc => draws G α ρ U aim k x z K hG hρ hz (by simpa [Option.eq_none_iff_forall_ne_some] using hc)) A _ hK.1 ?_
  · rintro z - hc ⟨I, hI, -⟩
    exact hc ⟨I, hI⟩
  · simp [World.ridAt, World.empty]
end MoulinHelped.Adaptive
