import Seed.Proof.LazySession
/-! # The session's IND-CCA term is the advantage of a brief lazy reduction -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Lazy
open Classical Common Seed.Lz Seed.Session Seed.Session.Real
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} {Y α : Type}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn]

/-- The term of each link belongs to a brief lazy reduction whose calls and reads are linear in the adversary's. -/
theorem session_term (kem : Kem Sd Cn EK DK Ct K) (real : Bool) (c : Link Pr F) :
    ∃ M : EK → Ct × K → Lazy (kemCells w Dg Y) (KCall w Dg) (KCall.Reply Y) Ct (fun _ => K) α Bool,
      (∀ ek y, (M ek y).Brief (cost (· matches .game (.round ..)) (roundReads V F) 5)
        (Fintype.card (Pr ⊕ P) + Fintype.card P + 1)) ∧
      ∀ 𝒜, (∀ b, kem.cca (toCca real kem c 𝒜) b = kem.cca (fun ek y => (M ek y).run 𝒜) b) ∧
        ∀ n q ek y, 𝒜.Calls (· matches .game (.round ..)) n → 𝒜.Calls (fun _ => true) q →
          ((M ek y).reader 𝒜).Calls (fun _ => true)
            (roundReads V F * n + 5 * q + 2 * (Fintype.card (Pr ⊕ P) + Fintype.card P + 1)) := by
  choose M hM e using fun ek y => lazily (session (w := w) (Dg := Dg) (Y := Y) kem α real c ek y).2.1
  refine ⟨M, hM, fun 𝒜 => ⟨fun b => ?_, fun n q ek y hn hq => reader_calls _ (hM ek y) hn hq⟩⟩
  simp only [Seed.Kem.cca, odds, fun ek y => same_run (.refl _) (e ek y 𝒜) Unit]
/-- At 3,329 points, 1,960 rows, 2^43 rounds, 2^64 calls and 2^39 processes and parties the count is below 2^75. -/
theorem session_count (hF : Fintype.card F = 3329) (hV : Fintype.card V = 1960) :
    roundReads V F * 2 ^ 43 + 5 * 2 ^ 64 + 2 * (2 ^ 40 + 2 ^ 39 + 1) < 2 ^ 75 := by
  rw [roundReads, hF, hV]
  norm_num
end Seed.Witness.Lazy
