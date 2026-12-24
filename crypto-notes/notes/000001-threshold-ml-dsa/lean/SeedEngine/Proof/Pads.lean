import SeedEngine.Statement.Pads
import SeedEngine.Proof.PadsTable
/-! Pads cancel over all senders of a place under one label, and an unread pad makes a message uniform. -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common

namespace Pad
variable {H : Type} [LinearOrder H] {S : Padding H}

theorem signed_add {A : Type} [AddCommGroup A] (j l : H) (x y : A) : signed j l (x + y) = signed j l x + signed j l y := by
  unfold signed; split_ifs <;> abel
theorem signed_zero {A : Type} [AddCommGroup A] (j l : H) : signed j l (0 : A) = 0 := by simp [signed]
theorem signed_signed {A : Type} [AddCommGroup A] (j l : H) (x : A) : signed j l (signed j l x) = x := by
  unfold signed; split_ifs <;> simp
theorem signed_swap {A : Type} [AddCommGroup A] {j l : H} (h : j ≠ l) (x : A) : signed j l x + signed l j x = 0 := by
  rcases lt_or_gt_of_ne h with c | c <;> simp [signed, c, c.not_gt]

/-- Signed pads of unordered pairs cancel over a set. -/
theorem sum_signed {A : Type} [AddCommGroup A] (T : Finset H) (w : Sym2 H → A) :
    ∑ j ∈ T, ∑ l ∈ T.erase j, signed j l (w s(j, l)) = 0 := by
  rw [← sum_finset_product' T.offDiag T (T.erase ·) fun p => by simp only [mem_offDiag, mem_erase]; tauto]
  refine sum_involution (fun p _ => p.swap) (fun p hp => ?_) (fun p hp _ e => ?_) (fun p hp => ?_) fun _ _ => rfl
  · rw [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap (a := p.2)]
    exact signed_swap (mem_offDiag.1 hp).2.2 _
  · exact (mem_offDiag.1 hp).2.2 (congrArg Prod.snd e)
  · simp only [mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢; tauto

/-- The signed pads of `j` with the other senders. -/
def pad (w : S.Table) (p : S.Place) (g : S.Label) (j : H) : S.V p := ∑ l ∈ (S.senders p).erase j, signed j l (w p g s(j, l))

theorem pad_add (w d : S.Table) (p g j) : pad (w + d) p g j = pad w p g j + pad d p g j := by
  simp only [pad, Pi.add_apply, signed_add, sum_add_distrib]

theorem sum_pad (w : S.Table) (p g) : ∑ j ∈ S.senders p, pad w p g j = 0 := sum_signed _ _

/-- The table with one pad that adds `δ` to the message of `j`. -/
def one (p : S.Place) (g : S.Label) (j l : H) (δ : S.V p) : S.Table :=
  Pi.single p (Pi.single g (Pi.single s(j, l) (signed j l δ)))

theorem pad_one {p g j l} (hl : l ∈ (S.senders p).erase j) (δ : S.V p) : pad (one p g j l δ) p g j = δ := by
  rw [pad, sum_eq_single_of_mem l hl fun l' _ ne => ?_] <;> simp only [one, Pi.single_eq_same]
  · exact signed_signed ..
  · rw [Pi.single_eq_of_ne (by simp [ne, (mem_erase.1 hl).1.symm]), signed_zero]

theorem pad_one_other {p g j l} (δ : S.V p) {g' j'} (h : g' ≠ g ∨ (j' ≠ j ∧ j' ≠ l)) : pad (one p g j l δ) p g' j' = 0 :=
  sum_eq_zero fun l' _ => by
    simp only [one, Pi.single_eq_same]
    rcases h with h | h
    · rw [Pi.single_eq_of_ne h]; exact signed_zero ..
    · by_cases e : g' = g
      · subst e
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (by simp; tauto), signed_zero]
      · rw [Pi.single_eq_of_ne e]; exact signed_zero ..

theorem pad_one_place {p g j l} (δ : S.V p) {p' g' j'} (h : p' ≠ p) : pad (one p g j l δ) p' g' j' = 0 :=
  sum_eq_zero fun l' _ => by rw [one, Pi.single_eq_of_ne h]; exact signed_zero ..

/-- The answer of the protocol and the next log. -/
def ans (c : S.Send) (w : S.Table) (s : S.Log) : S.Ans c × S.Log :=
  if s.Open c then (some (c.t + pad w c.p c.g c.j), s.note c (c.t + pad w c.p c.g c.j)) else (none, s)

/-- The table gives each message of the log. -/
def Fits (s : S.Log) (w : S.Table) : Prop := ∀ p j g t m, s p j = some (g, t, m) → m = t + pad w p g j

theorem real_answer [Fintype H] (c : S.Send) (w : S.Table) (s : S.Log) : S.real.answer c (w, s) = .pure ((ans c w s).1, w, (ans c w s).2) := by
  unfold ans; dsimp only [Padding.real]; split_ifs <;> rfl

theorem fits_note {s : S.Log} {c : S.Send} (h : s.Open c) (m : S.V c.p) (w : S.Table) :
    Fits (s.note c m) w ↔ Fits s w ∧ c.t + pad w c.p c.g c.j = m := by
  obtain ⟨p, j, g, t⟩ := c
  have z : s p j = none := h.2
  constructor
  · refine fun k => ⟨fun p' j' g' t' m' e => k p' j' g' t' m' ?_, (k p j g t m (by simp [Padding.Log.note])).symm⟩
    by_cases a : p' = p
    · subst a
      have b : j' ≠ j := by rintro rfl; simp [z] at e
      simpa [Padding.Log.note, b] using e
    · simpa [Padding.Log.note, a] using e
  · rintro ⟨k, rfl⟩ p' j' g' t' m' e
    by_cases a : p' = p
    · subst a
      by_cases b : j' = j
      · subst b
        simp only [Padding.Log.note, update_self, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        rfl
      · exact k _ _ _ _ _ (by simpa [Padding.Log.note, b] using e)
    · exact k _ _ _ _ _ (by simpa [Padding.Log.note, a] using e)

theorem next (c : S.Send) (s : S.Log) (w w' : S.Table) : Fits (ans c w s).2 w' ↔ Fits s w' ∧ ans c w' s = ans c w s := by
  unfold ans
  split_ifs with h
  · rw [fits_note h]
    exact and_congr_right fun _ => ⟨fun e => by rw [e], fun e => Option.some.inj (congrArg Prod.fst e)⟩
  · simp

/-- The completing message is fixed by the log. -/
theorem last {s : S.Log} {c : S.Send} (h : s.Open c) (hl : s.Last c) {w : S.Table} (k : Fits s w) :
    pad w c.p c.g c.j = ∑ l ∈ (S.senders c.p).erase c.j, ((s c.p l).map fun y => y.2.1 - y.2.2).getD 0 := by
  rw [eq_neg_of_add_eq_zero_left ((add_sum_erase _ _ h.1).trans (sum_pad w c.p c.g)), ← sum_neg_distrib]
  refine sum_congr rfl fun l hl' => ?_
  obtain ⟨t, m, e⟩ := hl l hl'
  simp [e, k _ _ _ _ _ e]

/-- Any other message is uniform on the tables that fit the log. -/
theorem fresh [Fintype H] {s : S.Log} {c : S.Send} (h : s.Open c) (hl : ¬ s.Last c) :
    Hidden.Shows (unif S.Table) (Fits s) (fun w => c.t + pad w c.p c.g c.j) (unif (S.V c.p)) := by
  obtain ⟨l, hl, no⟩ : ∃ l ∈ (S.senders c.p).erase c.j, ∀ t m, s c.p l ≠ some (c.g, t, m) := by
    simpa only [Padding.Log.Last, not_forall, not_exists, exists_prop] using hl
  refine Hidden.shows_shift (one c.p c.g c.j l) (fun δ w => ?_) fun δ w => by rw [pad_add, pad_one hl, add_assoc]
  refine forall₅_congr fun p j g t m => imp_congr_right fun e => ?_
  rw [pad_add, show pad (one c.p c.g c.j l δ) p g j = 0 from ?_, add_zero]
  by_cases a : p = c.p
  · subst a
    refine pad_one_other δ (or_iff_not_imp_left.2 fun b => ⟨?_, ?_⟩) <;> rintro rfl
    · simp [h.2] at e
    · exact no t m (not_not.1 b ▸ e)
  · exact pad_one_place δ a

theorem step [Fintype H] (c : S.Send) (s : S.Log) : Hidden.Shows (unif S.Table) (Fits s) (ans c · s) (S.ideal.answer c s) := by
  unfold ans; dsimp only [Padding.ideal]
  split_ifs with h hl
  · exact Hidden.shows_const fun w k => by rw [last h hl k]
  · exact (fresh h hl).map fun m => (some m, s.note c m)
  · exact Hidden.shows_const fun _ _ => rfl

end Pad

theorem pads : Pads := fun _ _ _ _ _ A =>
  Hidden.law_eq Pad.real_answer (fun c s w w' _ => Pad.next c s w w') Pad.step (fun _ _ _ _ _ _ e => by cases e) A

theorem joinGuess : JoinGuess := fun H M _ _ _ T j hj mac y => by
  have e (z : M) : ∑ l ∈ T, update mac j z l = ∑ l ∈ T \ {j}, mac l + z := by rw [sum_update_of_mem hj, add_comm]
  simp only [e]
  rw [unif_map_add, unif_apply, one_div]

end SeedEngine.Proof
