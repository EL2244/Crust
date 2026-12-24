import SeedEngine.Proof.CoversWords
import SeedEngine.Proof.PadsTable
/-! The hidden covers under one label are uniform on the words that vanish at corrupt preparers. -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common

namespace Cover
variable {H R σ : Type} [CommRing R] [Fintype σ] {S : Covering H R σ} (P : S.Place → S.Label → H → R)

/-- The values of the keys, by place, label and set. -/
abbrev Table (S : Covering H R σ) : Type := S.Place → S.Label → Finset H → R

/-- The sets whose keys are hidden. -/
abbrev hidden (S : Covering H R σ) : Finset (Finset H) := {B ∈ S.family | Disjoint B S.corrupt}

omit [Fintype σ] in
theorem note_eq {s : S.Log} {c : S.Send} {m : R} {p j} (h : ¬ (p = c.p ∧ j = c.j)) : s.note c m p j = s p j := by
  by_cases a : p = c.p
  · subst a; simp [Covering.Log.note, not_and.1 h rfl]
  · simp [Covering.Log.note, a]

variable [Fintype H]

/-- The message of `j`: its point plus the hidden part of its cover. -/
def msg (w : Table S) (p : S.Place) (g : S.Label) (j : H) : R := P p g j + S.slots.cover univ (hidden S) (w p g) j

/-- The answer of the protocol and the next log. -/
def ans (c : S.Send) (w : Table S) (s : S.Log) : Option R × S.Log :=
  if s.Open c then (some (msg P w c.p c.g c.j), s.note c (msg P w c.p c.g c.j)) else (none, s)

/-- The log holds honest preparers only, and the table gives each of its messages. -/
def Fits (s : S.Log) (w : Table S) : Prop := ∀ p j g m, s p j = some (g, m) → j ∉ S.corrupt ∧ m = msg P w p g j

theorem real_answer [Fintype R] (c : S.Send) (w : Table S) (s : S.Log) :
    (S.real P).answer c (w, s) = .pure ((ans P c w s).1, w, (ans P c w s).2) := by
  unfold ans; dsimp only [Covering.real]; split_ifs <;> rfl

theorem fits_note {s : S.Log} {c : S.Send} (h : s.Open c) (m : R) (w : Table S) :
    Fits P (s.note c m) w ↔ Fits P s w ∧ msg P w c.p c.g c.j = m := by
  constructor
  · refine fun k => ⟨fun p j g m' e => k p j g m' ?_, (k c.p c.j c.g m (by simp [Covering.Log.note])).2.symm⟩
    rw [note_eq, e]
    rintro ⟨rfl, rfl⟩
    simp [h.2] at e
  · rintro ⟨k, rfl⟩ p j g m e
    by_cases a : p = c.p ∧ j = c.j
    · obtain ⟨rfl, rfl⟩ := a
      simp only [Covering.Log.note, update_self, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨h.1, rfl⟩
    · exact k _ _ _ _ ((note_eq a).symm.trans e)

theorem next (c : S.Send) (s : S.Log) (w w' : Table S) :
    Fits P (ans P c w s).2 w' ↔ Fits P s w' ∧ ans P c w' s = ans P c w s := by
  unfold ans
  split_ifs with h
  · rw [fits_note P h]
    exact and_congr_right fun _ => ⟨fun e => by rw [e], fun e => Option.some.inj (congrArg Prod.fst e)⟩
  · simp

variable {f : ℕ}

theorem hidden_card (ok : S.Ok f) : ∀ B ∈ hidden S, B ⊆ univ ∧ #B = Fintype.card σ + 1 := fun B hB =>
  ⟨subset_univ _, ok.2.2.2.2.1 B (mem_filter.1 hB).1⟩

/-- Hidden covers take each word that is zero at the corrupt preparers. -/
theorem hidden_span (ok : S.Ok f) {u : H → R} (hu : S.slots.decode univ u = 0) (hz : ∀ j ∈ S.corrupt, u j = 0) :
    ∃ d : Finset H → R, ∀ j, S.slots.cover univ (hidden S) d j = u j := by
  obtain ⟨O, hO, dis, key⟩ := ok.2.2.2.2.2
  refine (covers_span S.slots (hidden_card ok) hO (T := (O ∪ S.corrupt)ᶜ) (fun j hj => ?_) hu fun j _ a b =>
    hz j (by simpa [a] using b)).imp fun d hd j => hd j (mem_univ j)
  simp only [mem_compl, mem_union, not_or] at hj
  exact ⟨hj.1, mem_filter.2 ⟨key j hj.1, disjoint_insert_left.2 ⟨hj.2, dis⟩⟩⟩

theorem msg_corrupt (w : Table S) (p g) {j : H} (hj : j ∈ S.corrupt) : msg P w p g j = P p g j := by
  rw [msg, Slots.cover, sum_eq_zero fun B hB => ?_, add_zero]
  obtain ⟨a, b⟩ := mem_filter.1 hB
  exact absurd hj (disjoint_left.1 (mem_filter.1 a).2 b)

theorem decode_msg (ok : S.Ok f) (w : Table S) (p g) : S.slots.decode univ (msg P w p g) = S.slots.decode univ (P p g) := by
  unfold msg; rw [decode_add, decode_cover _ (hidden_card ok), add_zero]

/-- A message after the first `n_h - κ` under a label is fixed by slots, corrupt points and the log. -/
theorem last [Fintype R] (ok : S.Ok f) {s : S.Log} {c : S.Send} (hl : ¬ #(s.earlier c) < #S.corruptᶜ - Fintype.card σ) {w : Table S}
    (k : Fits P s w) {m : H → R} (h1 : S.slots.decode univ m = S.slots.decode univ (P c.p c.g))
    (h2 : ∀ l : S.corrupt, m l = P c.p c.g l) (h3 : ∀ l z, s c.p l = some (c.g, z) → m l = z) (j : H) :
    msg P w c.p c.g j = m j := by
  have sub : s.earlier c ⊆ S.corruptᶜ := fun l hl => by
    obtain ⟨z, e⟩ := (mem_filter.1 hl).2
    exact mem_compl.2 (k _ _ _ _ e).1
  refine sub_eq_zero.1 (word_eq_zero S.slots (u := fun j => msg P w c.p c.g j - m j) (O := S.corruptᶜ \ s.earlier c)
    (by rw [decode_sub, decode_msg P ok, h1, sub_self]) ?_ (fun l _ no => sub_eq_zero.2 ?_) (mem_univ j))
  · have := card_sdiff_add_card_eq_card sub
    omega
  · by_cases a : l ∈ S.corrupt
    · rw [msg_corrupt P w _ _ a, h2 ⟨l, a⟩]
    · obtain ⟨z, e⟩ := (mem_filter.1 (show l ∈ s.earlier c by simpa [a] using no)).2
      rw [h3 l z e, (k _ _ _ _ e).2]

/-- One of the first `n_h - κ` messages under a label is uniform on the tables that fit the log. -/
theorem fresh [Fintype R] (ok : S.Ok f) {s : S.Log} {c : S.Send} (h : s.Open c)
    (hl : #(s.earlier c) < #S.corruptᶜ - Fintype.card σ) :
    Hidden.Shows (unif (Table S)) (Fits P s) (msg P · c.p c.g c.j) (unif R) := by
  obtain ⟨B, hj, hB, hc⟩ := exists_subsuperset_card_eq (s := {c.j}) (t := S.corruptᶜ \ s.earlier c) (n := Fintype.card σ + 1)
    (by simp [Covering.Log.earlier, h.1, h.2]) (by simp) (by have := le_card_sdiff (s.earlier c) S.corruptᶜ; omega)
  have off (l : H) (hl : l ∈ S.corrupt ∨ l ∈ s.earlier c) : S.slots.word univ B l = 0 :=
    word_zero _ (mem_univ l) fun b => by have := hB b; simp only [mem_sdiff, mem_compl] at this; tauto
  obtain ⟨d, hd⟩ := hidden_span ok (decode_word S.slots (subset_univ B) hc) fun l hl => off l (.inl hl)
  let e (δ : R) (B' : Finset H) : R := δ * Ring.inverse (S.slots.word univ B c.j) * d B'
  have he (δ l) : S.slots.cover univ (hidden S) (e δ) l = δ * Ring.inverse (S.slots.word univ B c.j) * S.slots.word univ B l := by
    rw [← hd l]; simp only [Slots.cover, e, mul_sum, mul_assoc]
  refine Hidden.shows_shift (fun δ => Pi.single c.p (Pi.single c.g (e δ))) (fun δ w => ?_) fun δ w => ?_
  · refine forall₄_congr fun p j g m => imp_congr_right fun k => and_congr_right fun _ => ?_
    rw [msg, msg, Pi.add_apply, Pi.add_apply, cover_add, ← add_assoc]
    refine iff_of_eq (congrArg _ (add_eq_left.2 ?_))
    by_cases a : p = c.p
    · subst a
      rw [Pi.single_eq_same]
      by_cases b : g = c.g
      · subst b
        rw [Pi.single_eq_same, he, off j (.inr (mem_filter.2 ⟨mem_univ _, m, k⟩)), mul_zero]
      · rw [Pi.single_eq_of_ne b, cover_zero]
    · rw [Pi.single_eq_of_ne a, Pi.zero_apply, cover_zero]
  · rw [msg, msg, Pi.add_apply, Pi.add_apply, cover_add, Pi.single_eq_same, Pi.single_eq_same, he, mul_assoc,
      Ring.inverse_mul_cancel _ (word_unit _ (hj (mem_singleton_self _))), mul_one, add_assoc]

theorem step [Fintype R] (ok : S.Ok f) (c : S.Send) (s : S.Log) : Hidden.Shows (unif (Table S)) (Fits P s) (ans P c · s)
    ((S.ideal (fun p g => S.slots.decode univ (P p g)) fun p g l => P p g l).answer c s) := by
  unfold ans; dsimp only [Covering.ideal]
  split_ifs with h hl
  · exact (fresh P ok h hl).map fun m => (some m, s.note c m)
  · refine Hidden.shows_const fun w k => ?_
    have := Classical.epsilon_spec (p := fun m : H → R => S.slots.decode univ m = S.slots.decode univ (P c.p c.g) ∧
      (∀ l : S.corrupt, m l = P c.p c.g l) ∧ ∀ l z, s c.p l = some (c.g, z) → m l = z)
      ⟨msg P w c.p c.g, decode_msg P ok .., fun l => msg_corrupt P w _ _ l.2, fun l z e => (k _ _ _ _ e).2.symm⟩
    rw [last P ok hl k this.1 this.2.1 this.2.2]
  · exact Hidden.shows_const fun _ _ => rfl

end Cover

theorem covers : Covers := fun _ _ _ _ _ _ _ _ _ ok P _ A =>
  Hidden.law_eq (Cover.real_answer P) (fun c s w w' _ => Cover.next P c s w w') (Cover.step P ok)
    (fun _ _ _ _ _ e => by cases e) A

theorem oneLabel : OneLabel := fun H _ _ _ _ _ S f ok A B hAB hA hB => by
  have a := card_le_card (show A ∪ B ⊆ S.corruptᶜ from subset_compl_iff_disjoint_right.2 (disjoint_union_left.2 ⟨hA, hB⟩))
  rw [card_union_of_disjoint hAB] at a
  have b := card_add_card_compl S.corrupt
  obtain ⟨h1, h2, h3, h4, -⟩ := ok
  omega

end SeedEngine.Proof
