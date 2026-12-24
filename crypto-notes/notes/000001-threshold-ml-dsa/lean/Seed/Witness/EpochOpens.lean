import Seed.Proof.EpochPrinted
import Seed.Proof.Timelock
import Seed.Proof.Keys.Pack
/-! # A root that lists the keys opens under the true tail

Seed.epoch_printed bounds the chance that a final root does not list the keys. This file says what a reader gets from
one that does. The offset that it reads for a view with a key, plus the tail at 0, is canonical and passes the reader's
range test against the vector t that it reads, and the verdicts under this candidate are those of the game. That T
passing fields give the tail at 0 is the session's claim on OtherValue, and no claim joins the two in one game. The
reader reads the true list and takes the true matrix seed, since the root is any function and binds no leaf. -/
noncomputable section
namespace Seed.Witness.Printed
open Classical Seed.Keys Seed.Phase Seed.EpochReal Seed.EpochReal.World
variable {v : Seed.EpochReal.World} {n : ℕ} {b : v.NumberedCore n} {a : KeyV (Fin n) → Zp} {τ : Fin n × Fin 205 → Zp}

theorem listed_opens {t : v.Root} (h : Lists b a τ t) (u : Fin n) {x} (hx : x ∈ secret (valsOf a u).1) :
    let y := Function.extend (printedSquares n v.f) (fun q => a (q.1, .inl q.2) ^ 2) 0
    let z := (printed n v.f).get y (cut (trueList (v := v) a τ)) u
    let r := rho (valsOf a u).2; let s : Fin 205 → Zp := fun g => z.2 g + τ (u, g)
    (∀ g, (s g).val ≤ if g = 204 then 624 else 3124) ∧ InRange 2 (z.1 - app (v.keys.kem.Ex r) (unpack s)) ∧
      ∀ (T : Timelock.Tables v.Lb v.C) l c, Timelock.verdict v.keys.kem T ((r, z.1), unpack s) l c =
        Timelock.verdict v.keys.kem T (v.keys.kem.keyOf r x) l c := by
  intro y z r s
  have e : z = _ := h.2 u _ (by rw [trueEntry, Option.mem_def.1 hx]; rfl)
  have hr := packHolds.1 _ x hx
  have es : s = pack (x 0) := funext fun g => by simp only [s, e, sub_add_cancel]
  have e1 : z.1 = app (v.keys.kem.Ex r) (x 0) + x 1 := by rw [e]; rfl
  rw [es, Timelock.unpack_pack (hr 0), e1, add_sub_cancel_left]
  exact ⟨packHolds.2.mapsTo (hr 0), hr 1, fun _ _ _ => rfl⟩
end Seed.Witness.Printed
