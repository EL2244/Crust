-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.StopAlgFly`.
import MoulinHelped.Adaptive.Static.Proof.Packed.StopAlgBlind
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Halt
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {i : Party G} {o o' : PartyState G}

theorem listSent_congr {s echo : Finset (Party G)} {x : PartyState G → Vals} (h : x o' = x o) :
    (listSent i s echo x).body o' = (listSent i s echo x).body o := by simp only [listSent, h]
theorem sumSent_congr {n len : ℕ} {x : PartyState G → ℕ → Check.Kp} (h : x o' = x o)
    (hp : ∀ m, padOver i t.parties o'.streams (.opening m) = padOver i t.parties o.streams (.opening m)) :
    (sumSent t i n len x).body o' = (sumSent t i n len x).body o := by simp only [sumSent, h, hp]
theorem test_some (t : Task G) : Test t (fun _ => { audited := range t.audits }) 3 := by
  simp only [Test, if_true, card_range, true_and]
  exact range_mono (Nat.le_add_left _ _)

theorem blindFly (F : StopFacts) : BlindFly := by
  intro G t ok γ i v e o o' n he hb hg hn
  have hZ := F.sizes G t ok
  have C := coinless he hb
  have pad (m) := pads hb t.parties (u := .opening m) (fun b h => by cases h)
  have S (h : 4 ≤ n) : Shaped t γ := F.shapes G t ok γ (hg 3 (by omega))
  have L (h : 4 ≤ n) : Lists t (course t γ) := lists_of (S h) rfl rfl
  have K (h : i ∉ t.holders) : points t i o' true = points t i o true := by rw [hb.kept, if_neg h, add_zero]
  have ch' (m : ℕ) (hm : 11 + 2 * (m / 8 - 1) < n) (h4 : m % 8 = 0) : ch t (vals t i o') true m = ch t (vals t i o) true m := by
    by_cases hi : i ∈ t.holders
    · refine ch_same hb fun c hc => by_contra fun h => ?_
      have a := he.1 _ h
      have b := hn hi
      simp only [Stop.place] at b
      split_ifs at a b <;> omega
    · simp only [ch, vals, K hi]
  by_cases h1 : n ≤ 1
  · simp only [sentAt, if_pos h1]
  by_cases h2 : n = 2
  · simp only [sentAt, if_neg h1, if_pos h2, hb.entry, hb.told]
  by_cases h3 : n = 3
  · have s := showing_same he hb (F.shapes G t ok _ (test_some t)) (n := 3) (by decide)
    have s' : covered t i {} 3 (showsAt t {} 3) o' = covered t i {} 3 (showsAt t {} 3) o := s
    simp only [sentAt, if_neg h1, if_neg h2, if_pos h3, s', field_same he hb ok.packed hZ]
  by_cases h4 : n < 11
  · have T : (γ 3).audited ⊆ range t.candidates := by
      have := hg 3 (by omega)
      simp only [Test, if_true] at this
      exact this.2
    simp only [sentAt, if_neg h1, if_neg h2, if_neg h3, if_pos h4, audit_same he hb ok.packed hZ _ T,
      showing_same he hb (S (by omega)) (n := n) (mem_Icc.2 (by omega)), us_same he hb (S (by omega))]
  by_cases h5 : n = 11
  · simp only [sentAt, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5,
      showing_same he hb (S (by omega)) (n := 11) (by decide)]
  simp only [sentAt, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  split_ifs with h6 h7 h8 h9 h10 h11
  · have q : (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (points t i o' true))).2 = (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (points t i o true))).2 := by
      by_cases hi : i ∈ t.holders
      · refine congrArg coordsq.symm (funext fun c => kept_snd hb (by_contra fun h => ?_))
        have a := he.2 _ h
        have b := hn hi
        simp only [Stop.place] at b
        split_ifs at b <;> omega
      · rw [K hi]
    refine listSent_congr ?_
    rw [ch' 0 (by omega) (by omega), ch' 8 (by omega) (by omega), q]
  · exact sumSent_congr (C.fields (L (by omega)) i).1 pad
  · exact listSent_congr (by rw [ch' 16 (by omega) (by omega)])
  · exact sumSent_congr (C.fields (L (by omega)) i).2 pad
  · exact listSent_congr (by rw [ch' 24 (by omega) (by omega)])
  · have hi : i ∉ t.holders := fun hi => by
      have b := hn hi
      simp only [Stop.place] at b
      split_ifs at b <;> omega
    refine listSent_congr ?_
    simp only [gate, if_neg hi, C.c₅ (L (by omega)), fitOf_eq, hb.plain]
  · rfl
end MoulinHelped.Adaptive.Packed.Halt
