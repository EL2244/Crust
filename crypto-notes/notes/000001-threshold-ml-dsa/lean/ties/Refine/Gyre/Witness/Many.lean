import Refine.Gyre.Proof.ManyDecoder
import Refine.Gyre.Witness.Run
/-! # Witness: the premises of the bounds with many records can be met together -/
noncomputable section
namespace Refine.Gyre.Witness.Many
open Common Classical Finset
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Many
open Gyre.Party.Bridge (suiteOf)

/-- 25 honest parties, records of up to 128 members with 128 places for other keys, and the rows of the code. -/
def setup (wide : Bool) : Engine.Setup := ⟨153, 128, 63, 2 ^ 24, 2 ^ 40, univ.map (Fin.castLEEmb (by decide : 128 ≤ 153)), fun o m => o.elim 0 fun n =>
  let s := n.unpair.1.unpair.1; let T := s.unpair.1.unpair.1; let f := s.unpair.1.unpair.2; let c := s.unpair.2
  if c = 0 then (2944 + 11544) ⌈/⌉ (T - f) else if c % 2 = 1 then (2944 + c / 2 * (suiteOf wide).len) ⌈/⌉ (m - f) else ((c / 2 - 1) * 1280) ⌈/⌉ (T - f)⟩
theorem coded (wide : Bool) : Coded wide (setup wide) :=
  ⟨le_rfl, by simp [setup], by cases wide <;> decide, fun T f c n x m => by simp only [setup, Option.elim_some, Nat.unpair_pair]⟩
/-- ML-DSA-87 and a KEM with one fixed secret meet the premise of the tie on the primitives, a family of calls answers by all tables, and the premises of the
bounds hold at the decoder of the code, for each one-to-one encoding of texts and each adversary within the caps. -/
theorem joint (wide : Bool) (enc₀) (he : Function.Injective enc₀) (𝒜 : Many.Adversary (setup wide)) (h : Bounded 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44)) :
    Stock stock ∧ (∃ X : Party.Table → gyre.Ext, ∀ g, Answers (X := X g) (oracles stock g)) ∧
    Premises wide (setup wide) stock (2 ^ 30) Many.decoder enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) 6 :=
  ⟨stock_ok, ⟨_, answers stock_ok⟩, he, coded wide, (by decide : 153 ≤ 2 ^ 20), le_rfl, by norm_num,
    ⟨fun _ => ⟨key_length _, trivial⟩, fun _ _ _ _ => ⟨_, rfl, List.length_replicate, List.length_replicate⟩,
      fun _ _ _ _ => ⟨_, rfl, List.length_replicate⟩, fun _ => (stock_ok.sizes _).1, fun _ _ _ _ => signed_length ..⟩,
    Many.decodes, h, by norm_num, by norm_num [callsOf, setup], by norm_num [movesOf], le_rfl⟩
end Refine.Gyre.Witness.Many
