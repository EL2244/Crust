import Refine.SeedEngine.Proof.Honest.Shares
import Refine.SeedEngine.Proof.Draw.Pointed
/-! # The terms of a place add up to its value -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit

theorem toF_inverse (y : Fq) : toF (Ring.inverse y) = Ring.inverse (toF y) := Draw.inF_inverse y
/-- The weights in F are the images of those modulo q. -/
theorem inF_weight (a : Fq) (S j : ℕ) : inF (weight pointQ a S j) = weight (fun l => inF (pointQ l)) (inF a) S j := by
  simp only [weight, ← toF_eq, map_prod, map_mul, map_sub, toF_inverse]
theorem lane_lies {m planes c : ℕ} (hm : Degree m) {v : Vec} (h : v.Fills m planes .Bit c) (i : ℕ) : Lies m (v.ks.getD i 0) := by
  by_cases hi : i < v.ks.length
  · rw [List.getD_eq_getElem _ _ hi]
    obtain ⟨a, -, e⟩ := h.lanes _ (List.getElem_mem hi)
    exact e ▸ Terms.lies_inE hm a
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
    exact .zero
theorem lane_bit {m c : ℕ} {v : Vec} (h : v.Fills m 1 .Bit c) (i : ℕ) : ∃ b, v.ks.getD i 0 = bitK b := by
  by_cases hi : i < v.ks.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact plane_one.1 (h.lanes _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
    exact ⟨false, by simp⟩
theorem sum_listed {M : Type} [AddCommMonoid M] (U : ℕ) (g : ℕ → M) : ((listed U).map g).sum = ∑ j ∈ members U, g j := by
  rw [← listed_toFinset, List.sum_toFinset _ (listed_nodup U)]
theorem sender_lt {P : Plan} (h : OnFields P) {p j : ℕ} (hp : p < P.steps.val.length) (hj : j ∈ members (step P p).senders.val) :
    j < P.terms.n.val := by
  simp only [members, Finset.mem_filter] at hj
  exact lt_of_member h.preparers_lt (by simp only [members, Finset.mem_filter]; exact ⟨hj.1, h.sender_prepares hp hj.2⟩)
/-- The term of a sender has the shape of a public vector. -/
theorem term_fills {P : Plan} {x : ℕ → Vec} {s : Step} {handed : Vec} (j : ℕ)
    (h : (masked x s handed).Fills (deg P) (deg P) s.ring s.count.val) : (term P x s handed j).Fills (deg P) 1 s.ring s.count.val := by
  unfold term
  split
  · rename_i e
    obtain ⟨a, b⟩ := e ▸ (h.has.2.scale (weightsAt P.terms s.senders.val j s.slot.val))
    refine ⟨by rw [List.length_map]; exact b, .inr ⟨e, fun y hy => ?_⟩⟩
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact plane_one.2 ⟨_, rfl⟩
  · rename_i e
    rw [Terms.first_plain h.has.1]
    exact .of_has h.has.1 (h.has.2.scale _) fun c => (e c).elim

theorem termsAdd_holds : TermsAdd := by
  intro P x e d h p hp s hk hx hd ⟨he, hy, hc⟩
  have hm := h.degree
  have part : ∀ j ∈ members s.senders.val, (x j).part p = term P (x j).mem.points s ((x j).mem.handed p) j := fun j hj => by
    unfold Party.part
    rw [(hx j hj).1, (hx j hj).2]
    rcases hk with k | k | ⟨t, k⟩ <;> simp only [s] at k <;> simp only [k, s, (h.bare hp).2.2.1, List.foldl_nil]
  have mem : ∀ {j}, j ∈ listed s.senders.val → j ∈ members s.senders.val := fun hj => listed_toFinset _ ▸ List.mem_toFinset.2 hj
  obtain ⟨f, lanes⟩ := Vec.Fills.foldl hm (.inl rfl) (listed s.senders.val) (g := fun j => (x j).part p)
    (fun j hj => part j (mem hj) ▸ term_fills j (hy j (mem hj))) (.zero (deg P) 1 he.has.1 s.count.val)
  have lt : ∀ j ∈ members s.senders.val, j < P.terms.n.val := fun j hj => sender_lt h hp hj
  have iK := fun i => (hc i).1.interp (fun a ha b hb => apartE h.terms (lt a ha) (lt b hb)) hd
  have iF := fun i => (hc i).2.1.interp (fun a ha b hb => apartF h.terms (lt a ha) (lt b hb)) hd
  have iQ := fun i => (hc i).2.2.interp (fun a ha b hb => apartQ h.terms (lt a ha) (lt b hb)) hd
  refine f.ext he (fun i _ => ?_) (fun i _ => ?_) fun i _ => ?_
  · rw [(lanes i).1, (Vec.zero_at ..).1, zero_add, sum_listed, Finset.sum_congr rfl fun j hj => by rw [part j hj]]
    by_cases b : s.ring = .Bit
    · obtain ⟨z, ez⟩ := lane_bit (b ▸ he) i
      rw [ez, ← pr_bit hm z, ← ez, ← iK i]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (pr_sum hm fun j hj =>
        Lies.mul hm (Terms.lies_weight (t := P.terms) hm s.senders.val j s.slot.val) (lane_lies hm (b ▸ hy j hj) i)).symm
      rw [term, if_pos b, Vec.low, Vec.ks, getD_map0 (fun y => bitK (pr (deg P) y)) (by simp [pr_zero hm]), (Vec.scale_at ..).1]; rfl
    · rw [← iK i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [term, if_neg b, Terms.first_plain he.has.1, (Vec.scale_at ..).1]
      rfl
  · rw [(lanes i).2.1, (Vec.zero_at ..).2.1, zero_add, sum_listed, Finset.sum_congr rfl fun j hj => by rw [part j hj]]
    by_cases b : s.ring = .Bit
    · obtain ⟨l, rfl, -⟩ := (b ▸ he).bit
      exact Finset.sum_eq_zero fun j _ => by rw [term, if_pos b]; rfl
    · rw [← iF i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [term, if_neg b, Terms.first_plain he.has.1, (Vec.scale_at ..).2.1]
      exact congrArg (· * _) (inF_weight ..)
  · rw [(lanes i).2.2, (Vec.zero_at ..).2.2, zero_add, sum_listed, Finset.sum_congr rfl fun j hj => by rw [part j hj]]
    by_cases b : s.ring = .Bit
    · obtain ⟨l, rfl, -⟩ := (b ▸ he).bit
      exact Finset.sum_eq_zero fun j _ => by rw [term, if_pos b]; rfl
    · rw [← iQ i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [term, if_neg b, Terms.first_plain he.has.1, (Vec.scale_at ..).2.2]
      rfl

end Refine.SeedEngine.Batch.Proof
