import MoulinTables.Statement.Wire.Game
import MoulinTables.Witness.Play
import MoulinCores.Witness.Wire.Wins

/-! # The game on messages can be won

A forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It wins the game on messages exactly as often
as the key passes its test. So the claims on messages are no statements about a game that cannot be won. -/
noncomputable section
namespace MoulinTables.Wire.Witness
open Common Common.KeyOnly Function Classical
open MoulinCores.Wire.Witness.Wins (rob one_call)
open MoulinCores.Witness (found zero_valid pr_one)
open MoulinCores (commitment Valid)
open MoulinTables.Witness (shownKey keysPass pr_zero)
variable {p : Profile}

/-- The forger on messages. -/
def thief (R : Rings p) : Player R (Bytes × Sig) :=
  call (R := Two (fun _ => Out) Move.Reply) (.inr (.call .key fun _ => {})) >>= fun r =>
    (rob r.1).via fun z => call (R := Two (fun _ => Out) Move.Reply) (.inl z)
/-- The last test, on a book that holds the reply of key generation and no signed message. -/
def ends (key : Key) : P Prop :=
  rob (shownKey key) >>= fun a => (fun b => b ∧ shownKey key ≠ none ∧ a.1 ∉ ([] : List Bytes)) <$> accepts call 55 key.pub.pk a.1 a.2

theorem pr_ends {key : Key} (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) : ENNReal.ofReal (Pr (ends key)) = ind (KeyTest key.2) := by
  by_cases hk : KeyTest key.2
  · rw [ind_pos hk, pr_one fun H a ha => ?_, ENNReal.ofReal_one]
    have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2) ⟨key.2, h1, h2, rfl⟩
    have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
    have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
    simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
    rw [ends, MoulinTables.Witness.shownKey, if_pos hk, Threshold.Witness.mem_support_fixed_bind] at ha
    obtain ⟨r, hr, ha⟩ := ha
    obtain rfl : r = ([], ⟨commitment H key.pub.pk [] 0, modq (scale (sampleInBall (H (commitment H key.pub.pk [] 0))) (found key.pub).1),
      fun _ => false⟩) := (PMF.mem_support_pure_iff _ _).1 hr
    rw [Threshold.Witness.fixed_map, PMF.mem_support_map_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    refine ⟨?_, Option.some_ne_none _, List.not_mem_nil⟩
    rw [(PMF.mem_support_pure_iff _ _).1 hb]
    exact of_eq_true (Prog.ret.inj v)
  · rw [ind_neg hk, pr_zero fun H a ha x => ?_, ENNReal.ofReal_zero]
    rw [ends, Threshold.Witness.mem_support_fixed_bind] at ha
    obtain ⟨r, -, ha⟩ := ha
    rw [Threshold.Witness.fixed_map, PMF.mem_support_map_iff] at ha
    obtain ⟨b, -, rfl⟩ := ha
    exact x.2.1 (if_neg hk)

/-- **The game on messages can be won,** exactly as often as a stock key passes the key test. -/
theorem winnable (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) :
    Pr (game C C' Q (thief R)) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ Pr (game C C' Q (thief R)) := by
  have same : (game C C' Q (thief R)).Same (sample (ideal Stock.key) >>= ends) := by
    refine Prog.Same.right _ fun key => ?_
    have e : (move (R := R) C C' Q key (.call .key fun _ => {}) ({}, {})).Same
        (pure ((shownKey key, none), { book := { key := shownKey key, keyed := True } }, {})) := by
      rw [move, if_pos (by trivial), booked, Book.step, if_neg not_false, serve_map, vault, serve_call]
      simp only [Stays, if_true, map_eq_pure_bind]
      exact (Prog.Same.sample_pure _ _).trans (.refl _)
    refine ((one_call (A := Move.Reply (R := R)) (σ := Desk R × Vault p) Table.law (h := fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Q key x s)
      (fun _ _ => rfl) e fun r => rob r.1).left _).trans (.of_eq ?_)
    rw [bind_map_left]; rfl
  have e : Pr (game C C' Q (thief R)) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
    rw [MoulinCores.Hash.pr_same same, MoulinCores.Hash.pr_sample, ← mean_ind, mean_congr (g' := fun key => ind (KeyTest key.2)) _ fun key hkey => ?_]
    · simp only [ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      exact pr_ends (Stock.key_short s).1 (Stock.key_short s).2
  refine ⟨e, e ▸ (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass⟩
  rw [← mean_ind]; exact mean_ind_ne_top _ _

end MoulinTables.Wire.Witness
