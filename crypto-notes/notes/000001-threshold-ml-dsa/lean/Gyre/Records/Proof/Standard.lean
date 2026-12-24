import Gyre.Records.Statement.Standard
import Gyre.Records.Proof.Top
import Gyre.Standard.Proof.Bridge
/-! # The count of requests, `t₁` alone and the standard, from the claim on the ideal service -/
noncomputable section
namespace Gyre.Records
open Common Classical Fips204
open Finset hiding image
open Gyre.Engine (Setup Suite gyre)
open Gyre.Reshare (luck toOnline)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {Γ : Suite}

/-- A client that reads a weaker event off the same run wins at least as often. -/
theorem chance_mono {n : ℕ} {α : Type} (C : Finset (Fin n)) (ideal : Prop) (run : Public n π → Prog (Service n π) Service.Reply α)
    {φ ψ : α → Prop} (h : ∀ r, φ r → ψ r) : chance C ideal (fun k => φ <$> run k) ≤ chance C ideal fun k => ψ <$> run k := by
  simp only [chance, pr_closed, dist_bind, mean_bind, serve_map, Functor.map_map, dist_map, mean_map]
  exact ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _)
    (mean_mono _ fun _ _ => mean_mono _ fun _ _ => ind_mono (h _))
theorem onBytes_le {X : Xof} {b : Bound} (hb : b.ball ≤ 256) (ideal : Prop) (enc : Text p π → Bytes) (NG N : ℕ) (𝒜 : Attacker p π) :
    chance p.C ideal (onBytes X b enc Γ NG N 𝒜) ≤ chance p.C ideal (client enc Γ X.out (matrixOf X.G b) NG N (decoded 𝒜)) := by
  let run (k : Public p.N π) := aside In.law ((𝒜 k).serve (answer enc Γ X.out (matrixOf X.G b)) ⟨[], [], [], []⟩)
  let rest (r : (Label p π × Bytes × Bytes) × State p π) : Prop :=
    (∃ i, (r.2.stored i r.1.1).isSome) ∧ r.1.1.bare.Fit ∧ r.2.Protects r.1.1.root ∧ ¬ r.2.Excused r.1.1.root r.1.2.1 ∧
      r.2.born.length ≤ NG ∧ (r.2.first.map (·.2.2)).sum ≤ N
  have e1 : onBytes X b enc Γ NG N 𝒜 = fun k =>
      (fun r => verifyInternal ml65 X b (Standard.publicKey X b r.1.1.bare) r.1.2.1 r.1.2.2 = some true ∧ rest r) <$> run k := by
    funext k; rw [← bind_pure_comp]; rfl
  have e2 : client enc Γ X.out (matrixOf X.G b) NG N (decoded 𝒜) = fun k => (fun r => Fixed.accepted X
      (.of (r.1.1.bare.key.1, matrixOf X.G b r.1.1.bare.key.1) r.1.1.bare.key.2) r.1.2.1 (decodeSig r.1.2.2) ∧ rest r) <$> run k := by
    funext k
    simp only [client, run, decoded, aside, serve_map, _root_.map_bind, Functor.map_map, bind_map_left]
    rw [← bind_pure_comp]
    rfl
  rw [e1, e2]
  exact chance_mono _ _ run fun r w => ⟨(Standard.sound hb _ _ w.1).1, w.2⟩
theorem luck_eq (p : Setup) (Q a : ℕ) : (((Q + p.N * a : ℕ) : ℝ) + p.T * a) * luck p = (Q + (p.N + p.T) * a) * luck p := by
  push_cast; ring

theorem asks : Asks := fun _ _ _ _ _ _ N L _ => Online.asksOnce' _ L N _ (Reshare.starts _ _ _ _ _)
theorem fromHighBits_of (h : Hides gyre) : FromHighBits := by
  intro p π _ enc H E 𝒜 NG N Q a L n pre R ok hL W B F
  refine ⟨?_, fun g => LowBits.Main.asks W pre R n _ N (asks p π enc H E 𝒜 N L g)⟩
  have h₁ := unforgeable_of h Reshare.Main.unforgeable p π enc H E 𝒜 NG N Q a L ok hL
  have hs := sum_le_sum (s := range NG) fun g _ => (LowBits.Main.forTypicalKeys H E Stock.key L pre R n
    (Online.toStock W L (F g)) fun s hs => Stock.key_short hs).1
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  simp only [World.euf65, sum_add_distrib, oracleTerms] at h₁ ⊢
  linarith
theorem toStandard_of (h : Hides gyre) : ToStandard := by
  intro p π _ enc X b 𝒜 NG N Q a n pre R ok hL hb W H E F
  have step g := Standard.toStandard (X := X) hb pre R n N false (Online.toStock W b.tries (F g)) (asks p π enc H E (decoded 𝒜) N b.tries g)
  refine ⟨(onBytes_le hb _ enc NG N 𝒜).trans ?_, fun g => (step g).2⟩
  have h₁ := unforgeable_of h Reshare.Main.unforgeable p π enc H E (decoded 𝒜) NG N Q a b.tries ok hL
  have hs := sum_le_sum (s := range NG) fun g _ => (step g).1
  simp only [Fixed.ideal, Bool.false_eq_true, if_false] at hs
  simp only [sum_add_distrib, oracleTerms, Standard.shortLoss] at h₁ ⊢
  linarith
end Gyre.Records
