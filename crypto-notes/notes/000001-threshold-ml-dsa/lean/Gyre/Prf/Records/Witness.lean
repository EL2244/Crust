import Gyre.Prf.Records.Main
import Gyre.Records.Witness.Toys
/-! # Witnesses: the premises hold together, and the parties are the layers of the bounds with oracles -/
noncomputable section
namespace Gyre.Prf.Records.Witness
open Common Classical Finset Gyre.Records Gyre.Records.Typed.Lifted
open Gyre.Engine (Setup)
open Gyre.Keyed (Key Digest Nil)
open Gyre.Prf.Words (Writes Apart Parts)
open Gyre.Prf.Bytes.Main (pr_mean)
open scoped BigOperators

/-- Toy primitives with `2^30` slots and 25 seats. Keys and ciphertexts are uniform strings of 256 bits, and each signature passes the check. -/
def toy : Primitives := { Gyre.Records.Witness.toy with
  sig := ⟨Key, Unit, Unit, (fun k => (k, ())) <$> sample (unif Key), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
  checks _ _ _ := True
  verify_eq _ _ _ := rfl
  slots := 2 ^ 30
  seats := 25 }
instance : Writes toy.kem.EK := inferInstanceAs (Writes Key)
instance : Writes toy.kem.CT := inferInstanceAs (Writes Key)
instance : Writes toy.sig.PK := inferInstanceAs (Writes Key)
theorem equal : Env.closed.Pr (sample (unif Key) >>= fun a => sample (unif Key) >>= fun b => pure (a = b)) ≤ 1 / 2 ^ 250 := by
  have one (a b : Key) : Env.closed.Pr (pure (a = b)) = if a = b then 1 else 0 := by
    rw [Env.Pr, Env.law_pure, PMF.pure_apply]; by_cases h : a = b <;> simp [h]
  simp only [pr_mean, one, expect_ite_eq, mem_univ, if_true, expect_const univ_nonempty, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num
theorem corner (p : Setup) (h : p.N = 2 ^ 10 ∧ p.T = 25 ∧ p.f = 8 ∧ p.rows = 2 ^ 24 ∧ p.procs = 2 ^ 64) :
    Corner p toy (2 ^ 96) (2 ^ 96) (2 ^ 96) (2 ^ 60) := by
  refine ⟨h.1.le, h.2.1, h.2.2.1, h.2.2.2.1.le, h.2.2.2.2.le, rfl, le_rfl, equal, ?_, le_rfl, le_rfl, le_rfl, le_rfl⟩
  exact (pr_mean (κ := Key) _).trans_le (expect_le univ_nonempty fun a _ =>
    (pr_mean (κ := Key) _).trans_le (expect_le univ_nonempty fun b _ => equal))
/-- The premises on the typed party hold together at the sizes of `Corner`, with `2^24` rows. -/
theorem met : ∃ (p : Setup) (π : Primitives) (_ : Writes π.kem.EK) (_ : Writes π.kem.CT) (_ : Writes π.sig.PK) (enc : Typed.Use × Digest → Bytes),
    Apart π.kem.EK ∧ Apart π.kem.CT ∧ Apart π.sig.PK ∧ Typed.Lifted.Fair p π enc ∧ p.T < 2 ^ 25 ∧ #p.C = 8 ∧ p.rows = 2 ^ 24 ∧
    Corner p π (2 ^ 96) (2 ^ 96) (2 ^ 96) (2 ^ 60) := by
  have k : Apart Key := Parts.apart
  refine ⟨⟨2 ^ 10, 25, 8, 2 ^ 24, 2 ^ 64, Iio 8, fun _ _ => 2 ^ 24⟩, toy, inferInstance, inferInstance, inferInstance,
    fun x => Words.write (x.1.ctorIdx, x.2), k, k, k, ⟨by norm_num, by norm_num, le_rfl, ?_⟩, by norm_num, by rw [Fin.card_Iio]; rfl, rfl,
    corner _ ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  rintro ⟨a, x⟩ ⟨b, y⟩ e
  obtain ⟨u, rfl⟩ := Prod.mk.inj (Words.Apart.injective Parts.apart e)
  cases a <;> cases b <;> first | rfl | cases u
example (p π) [Inhabited π.kem.EK] (enc mat H E NG N) : parties (p := p) (π := π) enc mat H E false NG N = clientLayer enc mat H E NG N ∧
    parties (p := p) (π := π) enc mat H E true NG N = Band.Records.Lifted.clientLayer enc mat H E NG N := ⟨rfl, rfl⟩
end Gyre.Prf.Records.Witness
