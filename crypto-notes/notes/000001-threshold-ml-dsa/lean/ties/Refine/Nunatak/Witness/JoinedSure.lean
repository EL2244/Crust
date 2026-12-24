import Refine.Nunatak.Witness.JoinedWins
import Refine.Nunatak.Witness.Signed
/-!
# The premises of Wins hold together

At constant streams, links' MAC and KEM, with key generation's oracles still uniform, every run gives the key with ρ = 0 and all coefficients -4, and one signature verifies under it. So the
follower with no bound on its work wins both games with chance 1, at a point that meets the premises of Carried. The bounds say
nothing at this point, since the streams under the pair keys are constant. No call follows the hand-over, so nothing here tells
the ordinary game from the strong one.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open Refine.Nunatak.Keygen Refine.Nunatak.Keygen.Witness
open Refine.Nunatak.Keygen.Game (Takes)
open Refine.Nunatak.Code (Output)

/-- **The premises of Wins and of Carried are met at one point**, where the game is won with chance 1. -/
def Sure : Prop := Words64 → ∃ (B : Keygen.Hashes) (C : Game.Outside B), Takes B ∧ Correct B ∧
  (∀ S, ∃ o, Passes ((keyAt B S).a, image (keyAt B S).a.2 (keyAt B S).s) o) ∧ (∃ D e K kg, Reads (B := B) D e e K kg) ∧
  ∀ D c ρ n cs strong, (finder c ρ n cs : Adversary B).Short ∧ chance C D c strong (finder c ρ n cs) = 1

theorem constant_key (S) : (keyAt HH S).a = (0, expandA 0) ∧ (keyAt HH S).s = (fun _ => -4, fun _ => -4) := by
  have rho (k s) : (record HH k s).rho = 0 := by
    show fix 32 (Mldsa.read (fun _ => 0) 0 32) = 0
    decide
  have digit (k s) : (record HH k s).digit = fun _ => 0 := by
    funext e
    show ((digitRule.kept (fun _ => 0) 0 e.val : ℕ) : ZMod 3) = _
    simp [Rule.kept, Rule.masked]
  have r : S.rho HH = 0 := by simp only [Honest.Session.rho, Honest.Session.recAt, rho]; rfl
  refine ⟨congrArg (fun x => (x, expandA x)) r, ?_⟩
  have d : (S.R HH 0).digit + (S.R HH 1).digit + (S.R HH 2).digit = fun _ => 0 := by
    show (record HH _ _).digit + (record HH _ _).digit + (record HH _ _).digit = _
    rw [digit, digit, digit]; rfl
  show Honest.keyOf ((S.R HH 0).digit + (S.R HH 1).digit + (S.R HH 2).digit) = _
  rw [d]
  have one (j : ℕ) (h : j < 2816) : Honest.keyAt (fun _ => 0) j = -4 := by
    simp only [Honest.keyAt, Nunatak.Engine.Keygen.digitAt, dif_pos (show 2 * j < 5632 by omega),
      dif_pos (show 2 * j + 1 < 5632 by omega)]; rfl
  exact Prod.ext (funext fun i => one _ (by omega)) (funext fun i => one _ (by omega))
theorem constant_passes : ∃ o, Passes ((0, expandA 0), image (expandA 0) (fun _ => -4, fun _ => -4)) o := by
  obtain ⟨k, r, s, hA, σ, v⟩ := Refine.Nunatak.Witness.Fixed.signed
  have hA' := Fips204.expandA_keeps _ _ _ Refine.Nunatak.Witness.bnd_used _ hA
  have v' := Fips204.verifyInternal_keeps _ _ _ _ _ Refine.Nunatak.Witness.bnd_used _ v
  have a : k.a = (0, expandA 0) := by rw [Fips204.Derived.Key.a, Mldsa.expandA_total hA', r]; rfl
  have l : σ.length = 3309 := by
    by_contra l
    rw [Fips204.verifyInternal, Fips204.verifyMu, if_pos (.inr l)] at v
    cases v
  let o : Output := ⟨.from (unbytes [0, 0]) (by rw [unbytes_length]; scalar_tac), .from (unbytes σ) (by rw [unbytes_length]; scalar_tac)⟩
  refine ⟨o, fun pk x => ?_⟩
  have e := k.encode_eq
  rw [← k.image_eq, a, s] at e
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Mldsa.verifies .MlDsa65 pk pk o.msg o.sig default).2.2
  rw [eb, hb.2 (by simpa [o, x.trans e, Mldsa.par] using v')]
  simp
theorem sure : Sure := fun W => by
  obtain ⟨_, _, D, e, K, _, R, -⟩ := met
  have k : Correct HH := fun _ _ => rfl
  have p (S) : ∃ o, Passes ((keyAt HH S).a, image (keyAt HH S).a.2 (keyAt HH S).s) o := by
    rw [(constant_key S).1, (constant_key S).2]; exact constant_passes
  exact ⟨HH, outside _ (Keygen.Witness.runs D.sign), takes, k, p, ⟨D, e, K, records HH, takes, expands _ fun _ _ => by simp [HH], R.2.2⟩,
    fun D c ρ n cs strong => ⟨fun _ _ _ => by show Prog.Calls _ (Prog.ret _) _; trivial, wins W _ _ D c ρ n cs strong takes k p⟩⟩

end Refine.Nunatak.Joined.Witness
