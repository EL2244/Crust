import Model.Game
namespace E2E.RO
open Lean.Grind MM Fields Classical Skel E2E

/-- A KEM with shared keys of 32 bytes. ok is the check of FIPS 203 on an encapsulation key. -/
structure Kem where
  EK : Type
  DK : Type
  CT : Type
  gen : Dist (EK × DK)
  ok : EK → Bool
  enc : EK → Dist (CT × (Fin 32 → Fin 256))
  dec : DK → CT → (Fin 32 → Fin 256)

variable (K : Kem)
/-- The KEM keys of the honest parties, made at first use. real = false: a ciphertext made for an honest party carries a fresh
uniform key, which that party reads back from the list made. The game ends beyond nk keys or cm ciphertexts for one key. -/
structure KSt where
  keys : Party → Option (K.EK × K.DK) := fun _ => none
  nk : Nat := 0
  cnt : Party → Nat := fun _ => 0
  made : List (Party × K.CT × (Fin 32 → Fin 256)) := []
inductive KemQ | ek (p : Party) | enc (p : Party) | dec (p : Party) (ct : K.CT)
inductive KemA | ek (e : K.EK) | ct (ct : K.CT) (k : Fin 32 → Fin 256) | key (k : Fin 32 → Fin 256)
noncomputable def withKey {α : Type} (nk : Nat) (s : KSt K) (p : Party) (f : KSt K → K.EK × K.DK → Dist α) : Dist α :=
  match s.keys p with
  | some x => f s x
  | none => if nk ≤ s.nk then .zero else K.gen.bind fun x => f { s with keys := upd s.keys p (some x), nk := s.nk + 1 } x
noncomputable def kemSys (nk cm : Nat) (real : Bool) : Sys (KemQ K) (KemA K) where
  σ := KSt K
  init := .pure {}
  step s q := match q with
    | .ek p => withKey K nk s p fun s x => .pure (.ek x.1, s)
    | .enc p => withKey K nk s p fun s x => if cm ≤ s.cnt p then .zero else (K.enc x.1).bind fun r =>
        let s := { s with cnt := upd s.cnt p (s.cnt p + 1) }
        if real then .pure (.ct r.1 r.2, s)
        else (unifT (Fin 32 → Fin 256)).map fun k => (.ct r.1 k, { s with made := (p, r.1, k) :: s.made })
    | .dec p ct => withKey K nk s p fun s x =>
        .pure (.key (match s.made.find? fun e => e.1 = p ∧ e.2.1 = ct with | some e => e.2.2 | none => K.dec x.2 ct), s)

/-- IND-CCA, real-or-random form with one challenge: the adversary gets ek, ct* and a key, and decapsulates all but ct*. -/
noncomputable def ccaWin (real : Bool) (D : K.EK → K.CT → (Fin 32 → Fin 256) → Prog K.CT (Fin 32 → Fin 256) Bool) : Rat :=
  K.gen.E fun x => (K.enc x.1).E fun r => (unifT (Fin 32 → Fin 256)).E fun k =>
    ((D x.1 r.1 (if real then r.2 else k)).run (fun (_ : Unit) ct => if ct = r.1 then .zero else .pure (K.dec x.2 ct, ())) ()).Pr (·.1)
noncomputable def advCCA (D : K.EK → K.CT → (Fin 32 → Fin 256) → Prog K.CT (Fin 32 → Fin 256) Bool) : Rat :=
  ccaWin K true D - ccaWin K false D
/-- Decapsulation fails with chance at most δ, and no ciphertext has chance above γ under a generated key. -/
structure Kem.Good (δ γ : Rat) : Prop where
  gen_mass : K.gen.mass = 1
  enc_mass : ∀ e, (K.enc e).mass = 1
  gen_ok : ∀ x, K.gen.Supp x → K.ok x.1 = true
  correct : K.gen.E (fun x => (K.enc x.1).Pr fun r => decide (K.dec x.2 r.1 ≠ r.2)) ≤ δ
  spread : ∀ x, K.gen.Supp x → ∀ ct, (K.enc x.1).Pr (fun r => decide (r.1 = ct)) ≤ γ

/-- A KEM whose encapsulation is a function of 32 bytes of coins (Encaps_internal). -/
structure Kem1 extends Kem where
  encI : EK → (Fin 32 → Fin 256) → CT × (Fin 32 → Fin 256)
  enc_eq : ∀ e, enc e = (unifT (Fin 32 → Fin 256)).map (encI e)

end E2E.RO
