import Gyre.Party.Many.Statement.Claim
import Gyre.Party.Witness.HonestGame
import Gyre.Records.Witness.Toys
/-! # The premises of the bounds on bytes with many records can hold together -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (suiteOf Sizes parsed)
open Gyre.Party.Witness (toy decoder)

/-- Eight honest parties, committees of up to 25 members with 25 places for other keys, and the rows of the code for masks of the given width. -/
abbrev setup (wide : Bool) : Setup := ⟨33, 25, 12, 2 ^ 24, 2 ^ 40, {j | 8 ≤ j.val}, fun o m => o.elim 0 fun n =>
  let s := n.unpair.1.unpair.1; let T := s.unpair.1.unpair.1; let f := s.unpair.1.unpair.2; let c := s.unpair.2
  if c = 0 then (2944 + 11544) ⌈/⌉ (T - f) else if c % 2 = 1 then (2944 + c / 2 * (suiteOf wide).len) ⌈/⌉ (m - f) else ((c / 2 - 1) * 1280) ⌈/⌉ (T - f)⟩
theorem coded (wide : Bool) : Coded wide (setup wide) :=
  ⟨(by decide : 25 ≤ 128), by
    have : (setup wide).C = Ici (8 : Fin 33) := by ext j; simp [Fin.le_def]
    rw [this, Fin.card_Ici]; exact le_rfl, by cases wide <;> decide, fun T f c n x m => by simp only [Option.elim_some, Nat.unpair_pair]⟩
/-- The decoder that picks a largest fitting sublist meets the specification. -/
theorem good : Decoder.Good decoder := fun f l nd h _ => Party.Witness.decodes f 1280 l (points_of_le nd fun a ha => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact (h x hx).1)
theorem encodes (p : Setup) (κ : Fixed) (K : ℕ) : ∃ enc₀ : Records.Text p (primitives p κ K).bare → Bytes, enc₀.Injective :=
  have : Countable (primitives p κ K).bare.kem.CT := inferInstanceAs (Countable Bytes)
  have : Countable (primitives p κ K).bare.kem.EK := inferInstanceAs (Countable Bytes)
  Records.Witness.encodes
/-- With primitives of the sizes of the code and up to `2 ^ 40` link seeds, each adversary within these counts meets the premises. -/
theorem premises (wide : Bool) {κ : Fixed} (hκ : Sizes κ) {K : ℕ} (hK : K ≤ 2 ^ 40) {𝒜 : Adversary (setup wide)} {Q a F G : ℕ} (h : Bounded 𝒜 Q a F G)
    (hQ : Q ≤ 2 ^ 249) (ha : a < 2 ^ 64) (hF : F ≤ 2 ^ 200) (hG : G ≤ 2 ^ 200) : ∃ enc₀, Premises wide (setup wide) κ K decoder enc₀ 𝒜 Q a F G 6 := by
  obtain ⟨e, he⟩ := encodes (setup wide) κ K
  refine ⟨e, he, coded wide, (by decide : 33 ≤ 2 ^ 20), le_rfl, hK, hκ, good, h, ha, ?_, ?_, le_rfl⟩
  · show Q + (2 ^ 23 + 32 * 33) * (F + a) ≤ 2 ^ 250
    omega
  · show 300 * (G + a) ≤ 2 ^ 250
    omega
/-- An adversary within such counts: it asks for a link key, delivers a message and gives up. -/
def idle (p : Setup) (j : Fin p.N) (c : Committee) : Adversary p := fun _ =>
  .ask (.link j c none) fun _ => .ask (.deliver 0 [1]) fun _ => .ret ([], [], ⟨[], 0, fun _ => false⟩)
theorem bounded (p j c) : Bounded (idle p j c) (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) := fun _ => by simp [idle, Prog.Calls, Frames, parsed]
/-- For both widths, the premises hold together at `2 ^ 128` calls of the hash, `2 ^ 40` other moves and `2 ^ 30` link seeds. -/
theorem met (wide : Bool) : ∃ (p : Setup) (κ : Fixed) (dec : Decoder) (enc₀ : _) (𝒜 : Adversary p), #p.Cᶜ = 8 ∧
    Premises wide p κ (2 ^ 30) dec enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) 6 := by
  obtain ⟨e, he⟩ := premises wide Party.Witness.sizes (K := 2 ^ 30) (by norm_num) (bounded (setup wide) 0 Party.Witness.committee)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_, _, _, e, _, ?_, he⟩
  have : (setup wide).Cᶜ = Iio (8 : Fin 33) := by ext j; simp [Fin.lt_def]
  rw [this, Fin.card_Iio]; rfl
end Gyre.Party.Many.Witness
