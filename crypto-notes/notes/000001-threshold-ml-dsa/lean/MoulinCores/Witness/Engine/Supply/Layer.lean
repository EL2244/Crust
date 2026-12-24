import MoulinCores.Witness.Engine.Keyed.Later
import MoulinCores.Statement.Engine.KeyedFirst

/-! # The keys of the first kind on a supply in the form with Keccak -/
noncomputable section
namespace MoulinCores.Run.Bytewise
open Common Finset Function Classical SeedEngine Run.Frame Run.Witness
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (h : Narrow F) (R : Readers F C C') (I n H F₀)

/-- A layer key is the answer of 32 bytes under the label for layer keys. -/
@[reducible] def layer : (supply h R I n H F₀).Layer := { Key := Word, label := Step.layer, cut := fun t : Long 0 × Word => t.2 }
theorem layer_even (L : First.Keyed.Later (supply h R I n H F₀)) (e : L.toLayer = layer h R I n H F₀) :
    Fintype.card L.Key = 2 ^ 256 ∧ (unif _).map L.cut = unif L.Key := by
  obtain ⟨_, _, _⟩ := L
  cases e
  exact ⟨(Fintype.card_fun (α := Fin 32) (β := Fin 256)).trans (by rw [Fintype.card_fin, Fintype.card_fin]; norm_num), statDist_eq_zero.1 (le_antisymm
    (Readers.near_any (statDist_eq_zero.2 ((Readers.second_even (A := Long 0) id).trans (PMF.map_id _))).le) (statDist_nonneg _ _))⟩

/-- **The first kind on keys, at size.** On the row 13 of 25 beside 12 the premises of `First.OnKeys` and `ErrorsAtSize` hold together, for `2^127` calls of `H'`,
`2^112` moves and 32 derivations of keys. The function under these keys of 32 bytes and the digest are any, so their terms may be large. -/
theorem first_keyed : Tagged.chains.Serve (Tagged.row Tagged.chains.dev) ⟨2 ^ 67, 2 ^ 65⟩ ∧ first.most = 128 ∧
    ∃ h : Narrow first, Wire.First.Ok first.rings (fun _ => univ) (bits 252) ∧ ∀ read, ∃ D : first.Deployment, D.read = read ∧
    ∀ C C', C ⊆ C'.1 → First.Tagged (fun _ => univ) (D.rules C C') sizes.k ∧ ∃ R : Readers first C C', ∀ I n H F₀, n ≤ 2 ^ 64 →
      Met (supply h R I n H F₀) (D.rules C C') sizes (2 ^ 127) (2 ^ 112 + 32 * 25) ∧
      (∃ L : First.Keyed.Later (supply h R I n H F₀), L.toLayer = layer h R I n H F₀) ∧ ∀ L : First.Keyed.Later (supply h R I n H F₀),
        L.toLayer = layer h R I n H F₀ → Fintype.card L.Key = 2 ^ 256 ∧ (unif _).map L.cut = unif L.Key := by
  obtain ⟨serve, most, tags, panel, rings, h, all⟩ := first_supplied
  refine ⟨serve, most, h, rings, fun read => ?_⟩
  obtain ⟨D, e, all⟩ := all read
  refine ⟨D, e, fun C C' within => ?_⟩
  obtain ⟨-, R, -, met⟩ := all C C' within
  exact ⟨⟨(met ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩ 0 (0, 0, 0) (fun _ _ => Classical.arbitrary _) (Nat.zero_le _)).joined, tags, panel⟩, R,
    fun I n H F₀ hn => ⟨(met I n H F₀ hn).fewer (by norm_num [sizes]) (by norm_num),
      ⟨⟨layer h R I n H F₀, fun _ _ => Classical.arbitrary _, fun _ => Classical.arbitrary _⟩, rfl⟩, layer_even h R I n H F₀⟩⟩

end MoulinCores.Run.Bytewise
