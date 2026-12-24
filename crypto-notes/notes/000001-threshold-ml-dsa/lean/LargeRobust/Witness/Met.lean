import LargeRobust.Witness.Controls
import LargeRobust.Witness.Rows
import LargeRobust.Proof.Shown
import MoulinTables.Witness.Steady
import MoulinTables.Proof.Shifts

/-! # The premises of plays and controls hold together, and the claims fall with the rules -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open LargeTables (Profile)
open LargeFew.Witness (card_first)

theorem easy_met : ∃ (H : Bytes → Out) (key : Key) (msg : Bytes) (c : Chal), key.2 ∈ Stock.key.support ∧ Easy H key msg c 1 := by
  obtain ⟨H, key, m, -, -, c, a, b, s₁, s₂, -, d, -⟩ := MoulinTables.Witness.steady_met
  have fit : MoulinTables.Fit c := d.2 0 ▸ MoulinTables.fit_sampleInBall _ ((d.2 0).symm ▸ d.1)
  exact ⟨H, key, m, c, a, b, d, fit, MoulinTables.shifts _ _ s₁ s₂ b fit, le_rfl⟩
/-- **The premises hold together** at each size of the rows: f corrupt holders that all sign, an honest signer h and an honest holder k outside S, beside a stock key and a
fixed hash. -/
theorem met : ∀ s ∈ sizes, ∃ (W : Wires (row s)) (C S : Finset (row s).Party) (h k : (row s).Party) (H : Bytes → Out) (key : Key) (msg : Bytes) (c : Chal),
    key.2 ∈ Stock.key.support ∧ Easy H key msg c 1 ∧ Bounded W C C ∧ #S = s.T ∧ C ⊆ S ∧ h ∈ S \ C ∧ k ∈ Cᶜ \ S ∧ 1 ≤ s.f := by
  intro s hs
  obtain ⟨W, -, -, -, b⟩ := rows s hs
  obtain ⟨H, key, msg, c, a, e⟩ := easy_met
  have z : 1 ≤ s.f ∧ s.f < s.T ∧ s.T < s.N := by
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨W, ({t | t.val < s.f} : Finset (Fin s.N)), ({t | t.val < s.T} : Finset (Fin s.N)), ⟨s.f, show s.f < s.N by omega⟩, ⟨s.T, z.2.2⟩, H, key, msg, c, a, e,
    b _ _ Subset.rfl (card_first (show s.f ≤ s.N by omega)), card_first z.2.2.le, fun t => by simp only [mem_filter, mem_univ, true_and]; omega,
    by simp [z.2.1], by simp [z.2.1.le], z.1⟩
/-- **With all rules kept, (D2) shows no kit for two challenges.** -/
theorem oneValue : AlwaysBy none fun _ _ _ B _ => ¬ TwoValues B := fun _ _ C C' Q _ A H key ok e he ⟨v, a, v', a', l, c, hc, c', hc', ne⟩ => by
  rw [aroundBy_none] at he
  have s := sound_end ok A H key e he
  obtain rfl := (oneBurn _ _ C C' Q _ A H key ok e he v (s.opened v a).1).1 v' (s.opened v' a').1
    ⟨.coin v.list.coin, List.mem_cons_self, l ▸ List.mem_cons_self⟩
  exact ne (Option.some.inj (hc.symm.trans hc'))
theorem falls {r} {Φ : Claim} {p : Profile} {W : Wires p} {C C' H key Q} {l : Steps W} (b : Bounded W C C') (h : Ends H key r C C' Q l fun B V => ¬ Φ C C' key B V) :
    ¬ AlwaysBy r Φ := fun g => let ⟨e, he, z⟩ := h; z (g p W C C' Q _ _ H key b e he)
/-- **Each claim falls with its rule.** -/
theorem rules_needed : ¬ AlwaysBy (some .quorum) (fun _ _ _ B _ => ¬ TwoValues B) ∧ ¬ AlwaysBy (some .once) PartA ∧ ¬ AlwaysBy (some .burnt) PartB ∧
    ¬ AlwaysBy (some .members) PartC ∧ ¬ AlwaysBy (some .point) PartC ∧ ¬ AlwaysBy (some .value) PartD ∧ ¬ AlwaysBy (some .bit) PartD ∧
    ¬ AlwaysBy (some .helpers) PartD := by
  obtain ⟨W, C, S, h, k, H, key, msg, c, -, e, b, hS, sub, hh, hk, pos⟩ := met ⟨100, 33, 67, 50, 67⟩ (by simp [sizes])
  have s := setting b hS hh
  have ne : c + 1 ≠ c := by simp
  have q := quorum_needed (t := default) s e b.card (mem_compl.1 (mem_sdiff.1 hk).1) (by rintro rfl; exact (mem_sdiff.1 hk).2 (mem_sdiff.1 hh).1) ne
  refine ⟨falls b (q.imp fun _ z => ⟨z.1, not_not.2 z.2⟩), falls b (once_needed (t := default) s e ne), falls b (burnt_needed s e), falls b (members_needed s e (fun κ : ZMod (2 ^ 256) => κ + 1) fun κ => ?_),
    falls b (point_needed s e b.card sub pos), falls b (value_needed s e (big b)), falls b (bit_needed s e (big b)), falls b (helpers_needed (t := default) s e c)⟩
  · haveI : Fact (1 < 2 ^ 256) := ⟨by norm_num⟩
    exact fun z => one_ne_zero (add_eq_left.1 z)
/-- At 67 of 99 with f = 33, the bounds N > 3f and T ≤ N - f fail, the other premises on profile and rings hold, and Lemma 3 (a) of
proofs/tables-large-robust.md fails on the true code. The first bound
cannot fail alone, since 2f < T ≤ N - f gives it. -/
theorem third_falls : ∃ (p : Profile) (W : Wires p) (C : Finset p.Party) (H : Bytes → Out) (key : Key) (l : Steps W), p.N = 99 ∧ p.f = 33 ∧ p.T = 67 ∧ p.Ok ∧
    p.chain = false ∧ (W.pts.Slot W.slot ∧ W.ptsE.Slot W.slotE) ∧ W.tr W.one = 1 ∧ #C = p.f ∧ Plays C C H key 1 l fun B V => ¬ PartA C C key B V := by
  obtain ⟨W, slot, one, -⟩ := exists_wires (row ⟨99, 33, 67, 50, 66⟩) (by decide)
  obtain ⟨H, key, msg, c, -, e⟩ := easy_met
  let I (a b : ℕ) : Finset (Fin 99) := {t | a ≤ t.val ∧ t.val < b}
  have apart {a b a' b'} (z : b ≤ a') : Disjoint (I a b) (I a' b') := disjoint_left.2 fun t => by simp only [I, mem_filter, mem_univ, true_and]; omega
  have c₀ : #(I 0 33) = 33 := by decide +kernel
  have c₁ : #(I 33 66) = 33 := by decide +kernel
  have c₂ : #(I 66 99) = 33 := by decide +kernel
  exact ⟨_, W, I 0 33, H, key, _, rfl, rfl, rfl, row_ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), rfl, slot, one, c₀,
    thirds_needed (S := I 0 67) (h := (33 : Fin 99)) (A := I 33 66) (A' := I 66 99) (t := default) (c' := c + 1) ⟨slot, one, c₀.le, by decide +kernel, by simp [I]⟩ e
      (apart le_rfl).symm (apart (by norm_num)).symm (apart le_rfl) (by rw [c₀, c₁]; decide) (by rw [c₀, c₂]; decide) (by simp)⟩

end LargeRobust.Witness
