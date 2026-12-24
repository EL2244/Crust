import MoulinCores.Witness.Engine.Supply.Rows
import MoulinCores.Statement.Engine.KeyedSecond

/-! # The keys after the message on a supply in the form with Keccak -/
noncomputable section
namespace MoulinCores.Run.Bytewise
open Common Finset Function Classical SeedEngine SeedEngine.Setting Run.Frame Keyed Run.Witness
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (h : Narrow F) (R : Readers F C C') (I n H F₀)

/-- A layer key is the answer of 32 bytes under the label for layer keys. A seed gives its pieces from the pages under one key. -/
def later (read : Long 1 → F.rings.Secrets) (pad : Word → (z : Pad p (F.Dg × p.Crew)) → z.Val F.rings) (digest name : Title F.Dg → F.Dg) :
    Later (supply h R I n H F₀) where
  Key := Word
  label := .layer
  cut t := t.2
  release := ⟨.release, fun _ _ e => by cases e; rfl⟩
  pieces _ t := read t.1
  pad := pad
  digest := digest
  name := name
theorem Met.fewer {K : F.Supply C C'} {X z u m m'} (h : Met K X z u m) (z₀ : 0 ≤ z.δ) (e : m' ≤ m) : Met K X z u m' :=
  { h with
    refused := le_trans (by gcongr) h.refused
    capped := ⟨le_trans (by unfold Counts.calls; dsimp only; gcongr) h.capped.1, e.trans h.capped.2.1, h.capped.2.2⟩ }

set_option exponentiation.threshold 400 in
/-- **The premises on the keys after the message are met.** On the supply of `Witness/Engine/Supply/Met`, some reading takes each piece of a Release from spare
strings, and with it each function for pads and each pair of digests meet `Later.Ok` at `2^-261`. So `2^70` calls of Release cost at most `2^-191`. With
at most `2^23` seeds, these calls, 32 derivations of layer keys and `2^112` other moves count as at most `2^113` moves. -/
theorem later_met : (∃ (c : Code F.rings.Secrets) (read : Long 1 → F.rings.Secrets), Spares c 0 read ∧
      ∀ I n H F₀ pad digest name, (later h R I n H F₀ read pad digest name).Ok (1 / 2 ^ 261)) ∧
    ((2 ^ 70 : ℕ) : ℝ) * (1 / 2 ^ 261) = 1 / 2 ^ 191 ∧ (p.N.choose p.f ≤ 2 ^ 23 → 2 ^ 112 + reads p 32 (2 ^ 70) ≤ 2 ^ 113) := by
  have few := h.parties
  have f : p.f ≤ 31 := C'.2.ge.trans ((card_le_univ _).trans ((Fintype.card_fin _).trans_le few))
  refine ⟨?_, by norm_num, fun s => ?_⟩
  · obtain ⟨c, hc⟩ := h.secrets f
    obtain ⟨read, a, b⟩ := exists_spares c (n := 2 ^ 40) (k := 1) hc (by norm_num) 0
    refine ⟨c, read, a, fun I n H F₀ pad digest name => ⟨?_, fun d => ?_⟩⟩
    · exact statDist_eq_zero.1 (le_antisymm (Readers.near_any (statDist_eq_zero.2 ((Readers.second_even (A := Long 0) id).trans (PMF.map_id _))).le)
        (statDist_nonneg _ _))
    · exact Readers.near_any ((Readers.first_even (B := Unit) read).symm ▸ b.trans (by norm_num))
  · have := Nat.mul_le_mul_left (2 ^ 70) s
    unfold reads; omega

/-- **The second kind on keys, at size.** On the row 17 of 25 beside 8 the premises of `OnKeys` and `ErrorsAtSize` hold together, for `2^127` calls of `H'`, `2^112`
moves, 32 derivations of layer keys and `2^70` calls of Release. The function for pads and both digests are any, so their terms may be large. -/
theorem second_keyed : chains.Serve chained ⟨2 ^ 67, 2 ^ 65⟩ ∧ second.most = 128 ∧ ∃ h : Narrow second, second.rings.Ok (bits 252) ∧ ∀ read, ∃ D : second.Deployment, D.read = read ∧ ∀ C C', C ⊆ C'.1 →
    ∃ (R : Readers second C C') (pieces : Long 1 → second.rings.Secrets), ∀ I n H F₀ pad digest name, n ≤ 2 ^ 64 →
      Met (supply h R I n H F₀) (D.rules C C') sizes (2 ^ 127) (2 ^ 112 + reads chained 32 (2 ^ 70)) ∧
        (later h R I n H F₀ pieces pad digest name).Ok (1 / 2 ^ 261) := by
  obtain ⟨serve, most, rings, h, all⟩ := second_supplied
  refine ⟨serve, most, h, rings, fun read => ?_⟩
  obtain ⟨D, e, all⟩ := all read
  refine ⟨D, e, fun C C' within => ?_⟩
  obtain ⟨-, R, -, met⟩ := all C C' within
  obtain ⟨⟨_, pieces, -, ok⟩, -, few⟩ := later_met h R
  exact ⟨R, pieces, fun I n H F₀ pad digest name hn => ⟨(met I n H F₀ hn).fewer (by norm_num [sizes])
    (few (by show Nat.choose 25 8 ≤ _; norm_num [Nat.choose])), ok ..⟩⟩

end MoulinCores.Run.Bytewise
