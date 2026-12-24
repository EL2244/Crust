import Sylvanite.Proof.Math.Passwords.ArgonIdealA
import Sylvanite.Proof.Math.Passwords.RaidIdealC
import Sylvanite.Proof.Math.Passwords.ArgonBase
import Sylvanite.Proof.Math.Passwords.RaidCost
/-! With the tied values added, the envelope cells are private until the input is tested. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Uc Final.Model Sylvanite.Comp
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] [AddCommGroup O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard' : Stretch → Bytes → Bytes → Bytes} {Leak α β γ : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {L : Loss} {a c qH q : ℕ} {b : Bool}
  {A : Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) α}

omit [AddCommGroup O] in
/-- Conditioning on Argon2id and the second function. -/
theorem fixBoth_le {P P' : Type} {RP : P → Type} {RP' : P' → Type} [DecidableEq P] [∀ p, Fintype (RP p)]
    [∀ p, Nonempty (RP p)] [DecidableEq P'] [∀ p, Fintype (RP' p)] [∀ p, Nonempty (RP' p)]
    {c : CA ef blank RP β} {c' : CA ef blank RP' γ} {E E'} {ε : ℝ≥0∞}
    (h : ∀ φA φF, Pr (runP _ (fixBoth φA φF c)) E ≤ Pr (runP _ (fixBoth φA φF c')) E' + ε) :
    Pr (runP _ c) E ≤ Pr (runP _ c') E' + ε := by
  rw [pr_fix c, pr_fix c']
  refine (MeasureTheory.lintegral_mono fun φA => (?_ : _ ≤ Pr (runP _ (via (fixP φA) c')) E' + ε)).trans_eq ?_
  · rw [pr_fix (via (fixP φA) c), pr_fix (via (fixP φA) c')]
    refine (MeasureTheory.lintegral_mono (h φA)).trans_eq ?_
    rw [MeasureTheory.lintegral_add_right _ measurable_const]; simp
  · rw [MeasureTheory.lintegral_add_right _ measurable_const]; simp

theorem marked_bis (φA φF) (c : MA ef blank β) :
    Bis (fun o o' => o.1 = o') (marked ob φA φF c) (c.subst (res ef blank φA φF true)) := by
  have : ∀ l, Bis (fun o o' => o.1 = o') (c.sim (fun q l => (·, noteC ef blank q l) <$> Comp.ask q) l) c := by
    induction c with
    | pure a => exact fun _ => .pure rfl
    | query q k ih => exact fun _ => .query q fun r => ih r _
    | sample p k ih => exact fun _ => .sample p fun r => ih r _
  have := Bis.map (Ψ := fun (o : β × Prop) o' => o.1 = o') (f := fun o => (o.1, Clash ob φF o.2)) (f' := id)
    ((this []).subst (res ef blank φA φF true)) fun _ _ e => e
  rwa [id_map] at this

theorem ideal₃ (h : Setting ef ob blank S X L a c) (hp : Plain ef ob) (hA : ABounded A qH q)
    (E : (α × GS ef ob blank (codedSim ef ob blank X)) × Prop → Prop) :
    let t := top ef ob blank hard' S (codedSim ef ob blank X) ver shape rates π true b (lift A)
    let ε := 2 * L.keys (rtotal (2 * a + 2) (2 * c) qH q) (4 * q) (1 / 2 ^ num(digestBits))
    Pr (runI ef ob blank t) (fun o => E o ∧ o.1.2.aux.Good) ≤
      Pr (run₃ ef ob blank t) (fun o => E o ∧ o.1.2.aux.Good) + ε ∧
    Pr (run₃ ef ob blank t) E ≤ Pr (runI ef ob blank t) (fun o => E o ∨ ¬ o.1.2.aux.Good) + ε := by
  intro t ε
  have key := fun φA φF => by
    have B := marked_bis (ob := ob) φA φF t
    rw [top_res] at B
    have k := fun x y => B.scost (top_cost hard' S ver shape rates π (fixed_cost h.cost φA φF true) (lift_bounded hA) true b x y)
    have tk := B.tk (top_tk (hard := hard') (S := S) (X := fixedSim ef ob blank X φA φF true) (ver := ver)
      (shape := shape) (rates := rates) (π := π) (b := b) (fun _ => hp.empty) (lift A))
    exact ideal_fix φA φF h.laws hp.inj h.reg (c := marked ob φA φF t) (T := rtotal (2 * a + 2) (2 * c) qH q) (N := 4 * q)
      (((k 1 1).mono_weight (by rintro (x | x | x); exacts [by simp [wt], le_rfl, Nat.zero_le _])).mono (fun _ => id)
        (by unfold rtotal; nlinarith [Nat.zero_le (c * q), Nat.zero_le c]))
      (((k 0 1).mono_weight (by rintro (x | x | x); exacts [Nat.zero_le _, le_rfl, Nat.zero_le _])).mono (fun _ => id) (by omega))
      (good := fun o => o.1.2.aux.Good)
      (Tk.mono tk fun o s ⟨_, e₁, e⟩ => by cases e₁; exact e) E
  have r : ∀ φA φF, fixBoth φA φF (flagged ef ob blank (envReal ef ob blank) t) =
      via (envFix ef ob blank φA φF) (marked ob φA φF t) := fun φA φF => by
    rw [fix_flagged]; congr 1; funext z
    rcases z with ⟨u, n, z⟩ | e
    exacts [rfl, rfl]
  have i : ∀ φA φF, runP _ (fixBoth φA φF (flagged ef ob blank (envIdeal ef blank) t)) =
      runIdeal ef blank (marked ob φA φF t) := fun φA φF => by
    rw [fix_flagged, runIdeal]; congr 2; funext z
    rcases z with z | e
    exacts [rfl, rfl]
  exact ⟨fixBoth_le fun φA φF => by rw [r, i]; exact (key φA φF).1, fixBoth_le fun φA φF => by rw [r, i]; exact (key φA φF).2⟩

end Sylvanite.Pw.Raid.Argon
