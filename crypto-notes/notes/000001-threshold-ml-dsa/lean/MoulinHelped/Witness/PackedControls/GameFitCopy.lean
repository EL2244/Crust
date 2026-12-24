import MoulinHelped.Proof.Packed.FlowAll
import MoulinHelped.Witness.PackedControls.GameFitStages
import MoulinHelped.Witness.PackedControls.WalkPlan
open Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Fit
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

def Z (v : Vals) : Vals := fun n => if 16 ≤ n ∧ n < 24 then (0, (v n).2) else v n

theorem cat_Z (a b c : Check.Kp) (y : Vals) :
    cat (24, 0) (ofP (flatten (nth ![a, b, 0]))) y = Z (cat (24, 0) (ofP (flatten (nth ![a, b, c]))) y) := by
  funext n
  unfold Z
  split_ifs with h
  · have e : flatten (nth ![a, b, 0]) n = 0 := by
      simp only [flatten, nth, show n / 8 = 2 by omega]; simp
    simp only [cat, ofP, if_pos h.2, e]
  · by_cases h12 : n < 24
    · have e : flatten (nth ![a, b, 0]) n = flatten (nth ![a, b, c]) n := by
        have : n / 8 < 2 := by omega
        interval_cases hq : n / 8 <;> simp [flatten, nth, hq]
      simp only [cat, ofP, if_pos h12, e]
    · simp only [cat, ofP, if_neg h12]

theorem gateG_eq (t : Task G) (y : Course) (i : Party G) (o : PartyState G) : gateG t y i o = Z (gate t y i o) := by
  simp only [gateG, gate]
  exact cat_Z _ _ _ _

theorem sentAtG_shape (t : Task G) (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) :
    (sentAtG t γ i n).echo = (sentAt t γ i n).echo ∧ (sentAtG t γ i n).lists = (sentAt t γ i n).lists ∧
      (sentAtG t γ i n).spread = (sentAt t γ i n).spread ∧ (sentAtG t γ i n).step = (sentAt t γ i n).step := by
  by_cases h : n = 17
  · subst h; simp only [sentAtG, if_true, sentAt_seventeen, listSent, and_self]
  · rw [sentAtG_ne t γ i h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem sentAtG_entry (t : Task G) (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) (o : PartyState G) (j j' : Party G) :
    ((sentAtG t γ i n).body o).entry j = ((sentAtG t γ i n).body o).entry j' := by
  by_cases h : n = 17
  · subst h; simp only [sentAtG, if_true, listSent]
  · rw [sentAtG_ne t γ i h]
    obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
    · rw [sentAt_one l]; rfl
    · rfl
    · rfl
    · rw [sentAt_show l l']; dsimp only; split_ifs <;> rfl
    all_goals first | rfl | (rw [sentAt_lock l]; rfl)

theorem sentAtG_congr (t : Task G) (γ γ' : ℕ → Broadcast G) (i : Party G) (n : ℕ) (h : ∀ e < n, γ e = γ' e) :
    sentAtG t γ i n = sentAtG t γ' i n := by
  by_cases h17 : n = 17
  · subst h17; simp only [sentAtG, if_true, course_congr (t := t) fun e he => h e (by omega)]
  · rw [sentAtG_ne t γ i h17, sentAtG_ne t γ' i h17, sentAt_congr i h]

theorem sentAtG_causal : ∀ (G : Setup) (t : Task G), Ok t → ∀ γ i n (o o' : PartyState G), Goes t γ (n - 1) → o.streams = o'.streams →
    (3 ≤ n → o.dither = o'.dither) → (∀ b x, x < place t b n → o.received b i x = o'.received b i x) →
    (sentAtG t γ i n).body o = (sentAtG t γ i n).body o' := by
  intro G t ok γ i n o o' hg hk hd hh
  have hc := causal G t ok γ i n o o' hg hk hd hh
  by_cases h17 : n = 17
  · subst h17
    rw [sentAt_seventeen] at hc
    have he : (if i ∈ t.parties then gate t (course t γ) i o else 0) = if i ∈ t.parties then gate t (course t γ) i o' else 0 :=
      congrFun (congrArg Message.entry hc) i
    show (listSent i t.parties (echo t i) (gateG t (course t γ) i)).body o = (listSent i t.parties (echo t i) (gateG t (course t γ) i)).body o'
    by_cases hi : i ∈ t.parties
    · rw [if_pos hi, if_pos hi] at he
      simp only [listSent, if_pos hi, gateG_eq, he]
    · simp only [listSent, if_neg hi]
  · rw [sentAtG_ne t γ i h17]; exact hc

def fitCopy : Walk.Copy where
  mem := noPlain
  sent := fun t γ i n => sentAtG t γ i n
  stages := stagesG_of shapes
  shape := fun t γ i n => sentAtG_shape t γ i n
  one := fun t γ i => by rw [sentAtG_ne t γ i (by omega), sentAt_one le_rfl]
  entry := fun t γ i n o j j' => sentAtG_entry t γ i n o j j'
  congr := fun t γ γ' i n h => sentAtG_congr t γ γ' i n h
  causal := sentAtG_causal
end MoulinHelped.Packed.Ablation.Game.Fit
