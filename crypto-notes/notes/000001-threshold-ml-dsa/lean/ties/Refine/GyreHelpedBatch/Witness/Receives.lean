import Refine.GyreHelpedBatch.Main.Keygen
import Refine.GyreHelped.Witness
/-! # A holder accepts the parts as sent -/
noncomputable section
namespace Refine.GyreHelpedBatch.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-- Both premises of Receives can be met together, for each valid committee, holder and party state: a holder accepts the parts as sent. -/
theorem receives_met (O : Oracles) (w : Member) (y : Party w.c) (i : Fin w.c.N) (W : Fin w.c.M → ℕ → Fq) (st : Fin w.c.M → Fin w.c.N → ℕ → Fq) :
    ∃ (x : Party.Handed w.c i) (z : _), Party.receive O w y i x.bytes = .ok z ∧ ∀ a : Fin w.c.M,
      x.v a = (List.range w.c.handed).map (Deal.masked (Deal.maskSeeds w.c.N w.c.T a) (st a) (W a)) ∧
      x.m a = Deal.maskSent (Deal.maskSeeds w.c.N w.c.T a) (st a) w.c.handed i := by
  obtain ⟨rho, A, hA⟩ := Refine.GyreHelped.Witness.expands
  let v (a : Fin w.c.M) := (List.range w.c.handed).map (Deal.masked (Deal.maskSeeds w.c.N w.c.T a) (st a) (W a))
  let m (a : Fin w.c.M) := Deal.maskSent (Deal.maskSeeds w.c.N w.c.T a) (st a) w.c.handed i
  let tag (a : Fin w.c.M) : Fin 32 → Fin 256 := O.short (label "seal") [y.lasting (if (a : ℕ) = w.me then w.me else a), w.run O, le 4 a, le 4 w.me, le 4 3,
    ofFn (w.kidOf O (ofFn (0 : Dig)) rho 0), keyImage rho 0 ++ ofFn rho ++ three (ofFn (0 : Vec 6 Fq)) ++ three (v a) ++ three (m a)]
  let x : Party.Handed w.c i := ⟨rho, 0, 0, v, m, tag, fun a => ⟨by simp [v], by
    simp only [m, Deal.maskSent]; split_ifs <;> simp⟩⟩
  have e : read (Party.Handed.bytes (i := i)) x.bytes = some x :=
    read_enc fun x' e => (handed_inj (w := w) x x' (rest := []) (by rw [e, List.append_nil])).1
  have ok' : ∃ z, Party.receive O w y i x.bytes = .ok z := by
    unfold Party.receive
    rw [e]
    dsimp only
    split_ifs with c1 c2
    · exact absurd c1 (by show expand rho ≠ none; unfold expand; rw [hA]; exact Option.some_ne_none _)
    · exact ⟨_, rfl⟩
    · exact absurd (fun a => rfl) c2
  obtain ⟨z, hz⟩ := ok'
  exact ⟨x, z, hz, fun a => ⟨rfl, rfl⟩⟩
end Refine.GyreHelpedBatch.Witness
