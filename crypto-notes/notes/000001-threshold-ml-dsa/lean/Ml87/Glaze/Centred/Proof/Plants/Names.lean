import Ml87.Glaze.Centred.Proof.Plants.NamesOpen
import Ml87.Glaze.Centred.Proof.Plants.NamesStore
-- A copy of `Glaze.Centred.Proof.Plants.Names` at the constants of ML-DSA-87.
/-! # The name of a key and the pair keys are fixed at the first opening -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)}
variable {σ : Type} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {H : (x : Ext D R) → σ → PMF (x.Ans × σ)} {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n₀ : Numbers}
  {Qr Q n : ℕ} {X : Fin R → Full Γ} {κ : Fin R → PairKeys Γ.ρ} {m m' : Mach π D R} {b b' : Notes π Γ.ρ} {TL TR TL' TR' : Table π Γ R₀}
variable {a aL aR : Extra D R}

theorem step_all (sub : C ⊆ U.1) (y : Inner π Γ) : Step C z u H test U n₀ Qr X y := by
  by_cases h : Plain y
  · exact step_plain h
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _ <;> try exact (h trivial).elim
  · exact step_ora (.inl rfl)
  cases x <;> try exact (h trivial).elim
  exacts [step_ora (.inr ⟨_, _, rfl⟩), step_open sub _ _ _, step_store _ _ _ _ _ _ _, step_session _ _ _ _]
/-- Level 5 makes no move under a key. -/
theorem still (y : Inner π Γ) : Calm R₀ False (machine test C U n₀ Qr 5 z X y m) := by
  refine .ite (.map _ (.call le_rfl)) (.map _ ?_)
  have pub (y : Ora₅ π Γ.ρ) : Calm R₀ False (pub y : Code π D R _) := calm_safe False.elim
  by_cases h : Plain y
  · rw [show answer test C U 5 z X y m = _ from answer_tweak (κ := fun k => (X k).1.2.2) (a := ⟨m.stored, m.keyed, m.asked, m.named⟩) (.inr rfl) h]
    exact .map _ (calm_answer h)
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _ <;> try exact (h trivial).elim
  · exact .map _ (pub y)
  cases x <;> try exact (h trivial).elim
  · exact .map _ (pub _)
  · next r =>
    have fix : Calm R₀ False (fixing C U 5 X r m) := by
      refine .next (calm_safe False.elim) fun _ => ?_
      dsimp only; split
      · simp only [le_refl, if_true, pure_bind]
        refine .next (.across 0 (fun _ => .ite (calm_fetch _ _ _ False.elim) trivial) le_rfl) fun _ => .next (.sample _) fun _ => ?_
        unfold naming; dsimp only; split
        · exact .next (pub (.list ..)) fun _ => .next (calm_stopIf ..) fun _ => .next (pub (.id _)) fun _ => .next (calm_stopIf ..) fun _ =>
            .next (.across 0 (fun _ => .ite (calm_safe (y := .root ..) False.elim) trivial) le_rfl) fun _ => .next (calm_safe (y := .put ..) False.elim) fun _ => trivial
        · trivial
      · trivial
    simp only [answer, acting, show ¬ 5 ≤ 1 by omega, if_false, pure_bind]
    exact .ite (.next fix fun _ => .next (.sample _) fun _ => .map _ (calm_write (.commit ..) _ id)) (.next (.sample _) fun _ => .map _ (calm_write (.commit ..) _ id))
  · simp only [answer, acting, show 1 ≤ 5 by omega, show ¬ 5 ≤ 4 by omega, if_true, if_false]
    exact .next (pub (.list ..)) fun _ => .next (pub (.id _)) fun _ => .next (calm_stopIf ..) fun _ => trivial
  · next kid y =>
    simp only [answer, acting, le_refl, if_true]
    refine .elim trivial fun _ => .map _ (.quiet _ (fun x m => ?_) m)
    rcases x with x | x
    exacts [.map _ (calm_hash x), calm_asking le_rfl _ (.coins kid x)]
variable (test C U n₀ Qr z u X) in
/-- Level 5 with the pair keys `κ`, over the same game as level 4. -/
def upper (κ : Fin R → PairKeys Γ.ρ) : Host (Inner.Ans (π := π) (Γ := Γ)) (State π D R R₀) :=
  atop (under test C n₀ Qr 5 z u X) (machine test C U n₀ Qr 5 z (rekey X κ))
theorem upper_eq : upper (D := D) C z u test U n₀ Qr X κ = joint test C U n₀ Qr 5 5 z u (rekey X κ) :=
  funext fun y => funext fun s => congrArg (PMF.map _) (ends_ext (H := outside test C n₀ Qr X) (H' := outside test C n₀ Qr (rekey X κ)) (still y) (fun _ _ => rfl) s.2)
theorem allows_tweak (y : Inner π Γ) : (tweak m a).Allows C n₀ Qr y ↔ m.Allows C n₀ Qr y := by
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _ <;> rfl
theorem blind_atop {j X'} (p : Prog (Inner π Γ) Inner.Ans α) (F : α → ℝ≥0∞) (m : Mach π D R) :
    Blind fun s => val (atop (world C 5 z u H) (machine test C U n₀ Qr j z X')) early₁ p (F ·.1) (m, s) := by
  simp only [← val_serve (F := fun r => F r.1.1)]
  exact Blind.val (fun _ _ _ _ _ _ => (mean_const ..).symm) _
theorem run_le (sub : C ⊆ U.1) (p : Caller π Γ) {o} (hp : Paid cost p n) (tie : Tie C X Q n κ m aL aR b TL TR) (neat : Tidy C (tweak m aR) b ∧ b.Fine C 5) :
    val (joint test C U n₀ Qr 4 5 z u X) early₁ p (fun r => ind r.1) (tweak m aL, (b, TL), o) ≤ mean (Common.unif _) (fun κ' =>
      val (upper C z u test U n₀ Qr X (mix m κ κ')) early₁ p (fun r => ind r.1) (tweak m aR, (b, TR), o)) + n * (Q / 2 ^ 512) := by
  induction p generalizing n κ m aL aR b TL TR o with
  | ret a => simp only [val_ret, mean_const]; exact le_self_add
  | draw l k ih => simp only [val_draw]; rw [mean_comm, ← mean_add_const]; exact mean_mono _ fun b hb => ih b (hp b hb) tie neat
  | ask y k ih =>
    let FR (κ) (r : (y.Ans × Mach π D R) × Safe π Γ R₀ × Outer D R) : ℝ≥0∞ :=
      if Tidy C r.1.2 r.2.1.1 ∧ r.2.1.1.Fine C 5 then val (upper C z u test U n₀ Qr X κ) early₁ (k r.1.1) (fun r => ind r.1) (r.1.2, r.2) else ⊤
    have right (κ) : mean (upper C z u test U n₀ Qr X κ y (tweak m aR, (b, TR), o)) (Sum.elim early₁ fun r => val (upper C z u test U n₀ Qr X κ) early₁ (k r.1) (fun r => ind r.1) r.2) =
        val (under test C n₀ Qr 5 z u X) early₁ (machine test C U n₀ Qr 5 z (rekey X κ) y (tweak m aR)) (FR κ) ((b, TR), o) := by
      refine .trans (mean_congr _ fun r hr => ?_) (mean_atop _ _ y _ fun r => FR κ ((r.1, r.2.1), r.2.2))
      rcases r with v | r
      exacts [rfl, (if_pos (Neat.step (by omega) (s := (tweak m aR, (b, TR), o)) neat y r (upper_eq (D := D) ▸ hr))).symm]
    simp only [val_ask, right]
    rw [joint, mean_atop]
    by_cases al : m.Allows C n₀ Qr y
    swap
    · rw [machine, if_pos ⟨by omega, mt (allows_tweak y).1 al⟩, stop, val_map, val_call]
      simp [world, early₁, ind]
    simp only [machine, allows_tweak, al, not_true, and_false, if_false]
    refine (step_all sub y Q n κ m aL aR b TL TR o _ FR ((n - cost y : ℕ) * (Q / 2 ^ 512)) hp.1 tie neat.1 neat.2 al.2 ⟨fun _ => val_le _ (fun _ => ind_le_one _) fun _ => ind_le_one _,
      fun r => blind_atop (k r.1) ind r.2, fun κ r y hy b T s => ?_, fun r κ m aL aR b TL TR o t => ?_⟩).trans_eq ?_
    · simp only [FR]; split
      exacts [blind_atop (k r.1) ind r.2 y hy b T s, (mean_const ..).symm]
    · simp only [FR]; split
      exacts [ih r (hp.2 r) t ‹_›, by simp only [mean_const, top_add, le_top]]
    · rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hp.1]; rfl
/-- The pair keys of the deals may be drawn anew. -/
theorem mean_rekey (g : (Fin R → Full Γ) → ℝ≥0∞) :
    mean (each R fun _ => fullDraw C) g = mean (each R fun _ => fullDraw C) fun X => mean (Common.unif (Fin R → PairKeys Γ.ρ)) fun κ => g (rekey X κ) := by
  have one (f : Full Γ → ℝ≥0∞) : mean (fullDraw C) f = mean (fullDraw C) fun x => mean (Common.unif (PairKeys Γ.ρ)) fun K => f ((x.1.1, x.1.2.1, K), x.2) := by
    simp only [fullDraw, drawing, mean_bind', mean_pure']
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
    simp only [mean_const]; exact mean_comm ..
  induction R with
  | zero => exact congrArg _ (funext fun X => (mean_const ..).symm.trans (congrArg _ (funext fun κ => congrArg g (funext fun k => k.elim0))))
  | succ R ih =>
    have cons (g : (Fin (R + 1) → PairKeys Γ.ρ) → ℝ≥0∞) : mean (Common.unif _) g = mean (Common.unif _) fun K => mean (Common.unif _) fun κ => g (Fin.cons K κ) :=
      (mean_unif_congr (Fin.consEquiv fun _ => PairKeys Γ.ρ) g).symm.trans (mean_unif_prod _)
    simp only [each, mean_bind', mean_pure']
    rw [one]
    refine congrArg _ (funext fun x => ?_)
    simp only [ih fun v => g (Fin.cons _ v), cons]
    rw [mean_comm]
    exact congrArg _ (funext fun v => congrArg _ (funext fun K => congrArg _ (funext fun κ => congrArg g (funext fun k => by cases k using Fin.cases <;> rfl))))

end Glaze.Game.Generated.Plants.Naming
namespace Glaze.Game.Generated.Plants
open Common Naming
open scoped ENNReal

theorem names : Names := fun Γ π D test C U n Qr R R₀ z u p Q _ _ _ sub hp => by
  dsimp only [worth]
  rw [mean_rekey fun X => val (joint test C U n Qr (4 + 1) 5 z u X) early₁ p (fun r => ind r.1) (start D R z), ← mean_add_const]
  refine mean_mono _ fun X _ => (run_le (Q := Q) (κ := fun _ => 0) (m := (start D R z).1) (aL := ⟨fun _ _ => none, fun _ => none, ∅, ∅⟩) (aR := ⟨fun _ _ => none, fun _ => none, ∅, ∅⟩)
    (TR := fun _ => none) sub p hp (by constructor <;> simp [start, Twin]) neat_start).trans_eq ?_
  simp only [upper_eq, show ∀ κ', mix (start D R z).1 (fun _ => 0) κ' = κ' from fun _ => funext fun _ => if_neg (by simp [start])]
  rw [sq, mul_div_assoc]; rfl

end Glaze.Game.Generated.Plants
