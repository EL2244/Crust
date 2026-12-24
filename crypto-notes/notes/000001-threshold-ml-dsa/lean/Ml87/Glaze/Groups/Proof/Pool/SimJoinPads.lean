import Ml87.Glaze.Groups.Proof.Pool.SimFrameLow
import Ml87.Glaze.Centred.Game.Proof.Pool.SimJoinPads
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimJoinPads` for keys on small groups.
/-! # The pads that a member reads when it joins -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
export Glaze.Game.Hybrid (coupled_of_eq Along Along.each)
variable {Γ : Setting} {ν : PMF (Option Trial)} (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) {i : Party Γ.ρ} (id : Sid)

theorem joined_pads (a : KeySt Γ) (b : SecSt Γ × TossSt Γ) (key x y n v) :
    update (joined (a, b)) (.pads key id x y n) v = joined ({ a with pub := update a.pub (.pads key id x y n) v }, b) := by
  funext z
  by_cases e : z = .pads key id x y n
  · subst e; simp [joined]
  · rw [update_of_ne e]; cases z <;> simp [joined, update_of_ne e]
/-- The keys stay, and the private table grows. -/
def KeySt.Le (a b : KeySt Γ) : Prop := b.K = a.K ∧ b.ora = a.ora ∧ b.own = a.own ∧ Grows a.hidden b.hidden
/-- What the two sides hold of one pad. -/
def Padded (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (n : ℕ) (l : Party Γ.ρ) (a b : Quartet) (y : KeySt Γ) : Prop :=
  l ∈ S.erase i → if l ∈ C then a = b else a = 0 ∧ y.hidden (.pads 0 id (min i l) (max i l) n) = some b
def padsL (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (N : ℕ) : Low Γ (Fin N → Party Γ.ρ → Quartet) :=
  each N fun n => forMembers (S.erase i) 0 fun l => if l ∈ C then keyed (.known id i l n) else (fun _ => 0) <$> coin (.touch i id l n)
def padsR (i : Party Γ.ρ) (pair : Party Γ.ρ → B32) (S : Finset (Party Γ.ρ)) (N : ℕ) : Calls₂ Γ (Fin N → Party Γ.ρ → Quartet) :=
  each N fun n => forMembers (S.erase i) 0 fun l => ora₂ (.pads (pair l) id (min i l) (max i l) n)
theorem pads_along (hi : i ∉ C) (S N) (K : Party Γ.ρ → Party Γ.ρ → B32) (c : CoinSt Γ) (b : SecSt Γ × TossSt Γ) (g : Stand Γ) (G : Game₁ Γ) :
    Along (lowL C) (lowR ν C Qa Qs (some i)) (fun y : {y : KeySt Γ // y.K = K} => (c, y.1, b))
      (fun y => ({ g with table := joined (y.1, b), hidden := y.1.hidden }, G)) (fun x y => x.1.Le y.1)
      (padsL C id i S N) (padsR id i (fun l => if l ∈ C then K (min i l) (max i l) else 0) S N)
      fun a a' y => ∀ (n : Fin N) l, Padded C id i S n l (a n l) (a' n l) y.1 := by
  have refl (x : {y : KeySt Γ // y.K = K}) : x.1.Le x.1 := ⟨rfl, rfl, rfl, Grows.refl _⟩
  have trans (x y z : {y : KeySt Γ // y.K = K}) (a : x.1.Le y.1) (b : y.1.Le z.1) : x.1.Le z.1 :=
    ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, fun _ _ e => b.2.2.2 _ _ (a.2.2.2 _ _ e)⟩
  have mono (n l a a') (x y : {y : KeySt Γ // y.K = K}) (p : Padded C id i S n l a a' x.1) (le : x.1.Le y.1) : Padded C id i S n l a a' y.1 :=
    fun m => by
      have := p m
      split_ifs at this ⊢
      exacts [this, ⟨this.1, le.2.2.2 _ _ this.2⟩]
  refine Along.each refl trans (P := fun (n : Fin N) (a a' : Party Γ.ρ → Quartet) y => ∀ l, Padded C id i S n l (a l) (a' l) y.1)
    (fun n a a' x y p le l => mono _ _ _ _ x y (p l) le) fun n =>
    Along.each refl trans (P := fun l a a' y => Padded C id i S n l a a' y.1) (mono n) fun l x => ?_
  by_cases m : l ∈ S.erase i
  swap
  · simp only [if_neg m]; exact Coupled.pure ⟨x, rfl, rfl, refl x, fun a => absurd a m⟩
  have ne : i ≠ l := (ne_of_mem_erase m).symm
  obtain ⟨x, rfl⟩ := x
  simp only [if_pos m]
  by_cases hl : l ∈ C
  · have e : ¬ ((∃ j ∈ some i, j ∉ C) ∧ min i l ∉ C ∧ max i l ∉ C) := by rcases le_total i l with e | e <;> simp [e, hl]
    let z := Ora₂.pads (x.pair i l) id (min i l) (max i l) n
    rw [if_pos hl, if_pos hl]
    refine coupled_of_eq (μ := peek (x.pub z) z.law) (f := fun v => (v, c, { x with pub := update x.pub z (some v) }, b))
      (g := fun v => (v, { g with table := update (joined (x, b)) z (some v), hidden := x.hidden }, G))
      ((lowL_keyed ..).trans ?_) ((lowR_ora₂ ..).trans ?_)
      fun v _ => ⟨⟨{ x with pub := update x.pub z (some v) }, rfl⟩, rfl, by simp only [z, joined_pads], ⟨rfl, rfl, rfl, Grows.refl _⟩,
        fun _ => by rw [if_pos hl]⟩
    · simp only [keyHost, padHost, hl, or_true, if_true, ne, ne_eq, not_false_eq_true, and_self, not_true, and_false, if_false, KeySt.readPub, ro_peek, PMF.map_comp]; rfl
    · rw [below_pub e, law_read, PMF.map_comp]; rfl
  · have e : (∃ j ∈ some i, j ∉ C) ∧ min i l ∉ C ∧ max i l ∉ C := by rcases le_total i l with e | e <;> simp [e, hl, hi]
    let z := Ora₂.pads 0 id (min i l) (max i l) n
    rw [if_neg hl, if_neg hl]
    refine coupled_of_eq (μ := peek (x.hidden z) z.law) (f := fun v => (0, c, { x with hidden := update x.hidden z (some v) }, b))
      (g := fun v => (v, { g with table := joined (x, b), hidden := update x.hidden z (some v) }, G))
      ((lawWith_map ..).trans ((congrArg _ (lowL_coin ..)).trans ?_)) ((lowR_ora₂ ..).trans ?_)
      fun v hv => ⟨⟨{ x with hidden := update x.hidden z (some v) }, rfl⟩, rfl, rfl, ⟨rfl, rfl, rfl, Grows.put (mem_peek hv)⟩,
        fun _ => by rw [if_neg hl]; exact ⟨rfl, update_self z (some v) x.hidden⟩⟩
    · simp only [coinLayer, padCall]
      rw [lawWith_map, lawWith_call]
      simp only [base, padHost, if_neg ne, hl, hi, not_false_eq_true, and_self, if_true, KeySt.readHidden, ro_peek, PMF.map_comp]; rfl
    · rw [below_hidden e, law_readHidden, PMF.map_comp]; rfl
/-- The signed pads of the simulator are those shared with cheaters and the private ones. -/
theorem signed_split {S n} {a a' : Party Γ.ρ → Quartet} {y : KeySt Γ} (h : ∀ l, Padded C id i S n l (a l) (a' l) y) :
    signed S i a' = signed S i a + signed (S \ C) i fun l => (y.hidden (.pads 0 id (min i l) (max i l) n)).getD (0 : Quartet) := by
  have e : (S \ C).erase i = (S.erase i).filter (· ∉ C) := by ext l; simp; tauto
  rw [signed, signed, signed, e, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun l m => ?_
  have := h l m
  by_cases hl : l ∈ C
  · rw [if_pos hl] at this; simp [hl, this]
  · rw [if_neg hl] at this; simp [hl, this.1, this.2]

end Glaze.Game.Joined.Hybrid
