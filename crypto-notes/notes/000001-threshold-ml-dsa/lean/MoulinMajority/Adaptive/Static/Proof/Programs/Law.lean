-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.Law`.
import Moulin.Proof.Links.Name.RedrawCount
import MoulinMajority.Adaptive.Static.Proof.Programs.Plan
open Common Moulin.Base
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

theorem lawSolved : LawSolved := by
  intro α Fr base M fill Φ F hM hd ho hΦ hne
  let mg := mergeWith Fr base
  let Off (a b : Fresh) : Prop := ∀ c (i : Fin (2 ^ 22)), (c, i.val) ∉ M → a c i = b c i
  have hmerge : ∀ a b : Fresh, Off a b → ∀ c k, (c, k) ∉ M → mg a c k = mg b c k := by
    intro a b h c k hk
    simp only [mg, mergeWith]
    split_ifs
    · simp only [nth]; split_ifs with hk'
      · exact h c ⟨k, hk'⟩ hk
      · rfl
    · rfl
  have hfill : ∀ a b : Fresh, Off a b → fill (mg a) = fill (mg b) := fun a b h => hd _ _ (hmerge a b h)
  have hself : ∀ v, Φ v → fill v = v := fun v hv => funext fun c => funext fun k => by
    by_cases hk : (c, k) ∈ M
    · exact ((hΦ v).1 hv).1 (c, k) hk |>.symm
    · exact ho v c k hk
  let put (b : Fresh) : Fresh := fun c i => if (c, i.val) ∈ M then fill (mg b) c i else b c i
  have hput_off : ∀ b, Off (put b) b := fun b c i hi => by simp [put, hi]
  have hput : ∀ b, Φ (fill (mg b)) → Φ (mg (put b)) := by
    intro b hb
    rw [hΦ, hfill _ _ (hput_off b)]
    refine ⟨fun z hz => ?_, hb⟩
    have hz' := (hM z hz)
    show mg (put b) z.1 z.2 = _
    simp only [mg, mergeWith, if_pos hz'.1, nth, dif_pos hz'.2, put]
    simp [hz]
  have hne' : ∃ x, Φ (fill (mg x)) := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by rw [hself _ hx]; exact hx⟩
  have : Nonempty {a : Fresh // Φ (mg a)} := let ⟨x, hx⟩ := hne; ⟨⟨x, hx⟩⟩
  have : Nonempty {b : Fresh // Φ (fill (mg b))} := let ⟨x, hx⟩ := hne'; ⟨⟨x, hx⟩⟩
  show (given (unif Fresh) fun x => Φ (mg x)).map (fun x => F (mg x)) =
    (given (unif Fresh) fun x => Φ (fill (mg x))).map fun x => F (fill (mg x))
  have e1 : ∀ p : Fresh → Prop, given (unif Fresh) p = given (unif Fresh) p :=
    fun p => rfl
  rw [e1, e1, Names.given_flat, Names.given_flat]
  let m := #{b : Fresh | Off b 0}
  have hcount : ∀ a : Fresh, #{b : Fresh | Off b a} = m := fun a => by
    refine Finset.card_nbij' (fun b => b - a) (fun b => b + a) ?_ ?_ ?_ ?_
    · intro b hb; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
      intro c i hi; simp [hb c i hi]
    · intro b hb; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
      intro c i hi; simp [hb c i hi]
    · intro b _; simp
    · intro b _; simp
  have hm : m ≠ 0 := Finset.card_ne_zero.2 ⟨0, by simp [Off]⟩
  refine Names.law_of_joint (fun a b => Φ (mg a) ∧ Φ (fill (mg b)) ∧ Off b a) (m := m) (n := 1)
    (fun a b h => ⟨h.1, h.2.1, ?_⟩) hm (fun a ha => ?_) (fun b hb => ?_)
  · show F (mg a) = F (fill (mg b))
    rw [hfill b a h.2.2, hself _ h.1]
  · rw [← hcount a]
    refine Finset.card_nbij' id id (fun b hb => ?_) (fun b hb => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, id] at hb ⊢; exact hb.2.2
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, id] at hb ⊢
      exact ⟨ha, by rw [hfill b a hb, hself _ ha]; exact ha, hb⟩
  · rw [Finset.card_eq_one]
    refine ⟨put b, Finset.ext fun a => ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨ha, -, hoff⟩
      funext c i
      by_cases hi : (c, i.val) ∈ M
      · have e := ((hΦ _).1 ha).1 (c, i.val) hi
        have hz := hM _ hi
        simp only [mg, mergeWith, if_pos hz.1, nth, dif_pos i.isLt] at e
        simp only [put, if_pos hi]
        rw [e, hfill a b fun c i hi => (hoff c i hi).symm]
      · simp only [put, if_neg hi]; exact (hoff c i hi).symm
    · rintro rfl
      exact ⟨hput b hb, hb, fun c i hi => (hput_off b c i hi).symm⟩
end MoulinMajority.Adaptive
