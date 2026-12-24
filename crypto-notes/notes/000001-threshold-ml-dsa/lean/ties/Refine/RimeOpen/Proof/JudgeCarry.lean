import Refine.RimeOpen.Proof.JudgeSpared
/-! # An honest signer stays honest from step to step -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Open Rime.OpenForm.Blame
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}
variable {O : Oracles φ κ} {g : Group (G φ κ)} {t : Record φ κ} {a : Held (G φ κ)} {k : Token ℓ (φ.world κ)} {j : Fin ℓ.n}

/-- After Commit, where the coordinator kept j's honest values. -/
theorem Honest.committed (h : Honest O g t a k j) (c : Fin ℓ.n → Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig)
    (hc : (c j).1 = (keptOf (seenBy O a) g a.toShare k).1 ∧ (c j).2.1 = (keptOf (seenBy O a) g a.toShare k).2.1 ∧
      (c j).2.2.1 = (keptOf (seenBy O a) g a.toShare k).2.2) :
    Honest O g { t with step := 1, batch := fun i => { t.batch i with kept := some ((c i).1, (c i).2.1, (c i).2.2.1) } } a k j :=
  { h with
    kept := fun _ => by simp only [hc.1, hc.2.1, hc.2.2]
    sd := fun e => by simp at e }
/-- After the coordinator's Reveal. -/
theorem Honest.asked (h : Honest O g t a k j) (ht : t.step = 1) (c : Asked ℓ) :
    Honest O g { t with step := 2, batch := fun i => { t.batch i with asked := some c } } a k j :=
  { h with
    kept := fun _ => h.kept (by omega)
    sd := fun e => by simp at e }
/-- After the Reveal values, where the coordinator kept j's seed of the pad. -/
theorem Honest.revealed (h : Honest O g t a k j) (ht : t.step = 2) (z : Fin ℓ.n → Seed × List Seed × B 4627)
    (hz : (z j).1 = (vals (seenBy O a) g a.toShare k).sd) :
    Honest O g { t with step := 3, batch := fun i => { t.batch i with sd := some (z i).1 } } a k j :=
  { h with
    kept := fun _ => h.kept (by omega)
    sd := fun _ => by simp only [hz] }
/-- After a signer was named silent. -/
theorem Honest.silent (h : Honest O g t a k j) (q : Finset (Fin ℓ.n)) : Honest O g { t with quiet := q } a k j := { h with }
end Rime.Tie.OpenTie
