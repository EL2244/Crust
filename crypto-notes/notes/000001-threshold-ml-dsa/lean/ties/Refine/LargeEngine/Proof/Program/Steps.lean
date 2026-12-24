import Refine.LargeEngine.Proof.Program.Shape
import Refine.LargeEngine.Proof.Program.Code
/-! # Places keep the rules -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {P Q : Plan}

theorem form_ring (hs : Shaped P) {f ρ k r e} (h : FormOk P f ρ k r e) : ρ ≠ .Huge := by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ h.some
  obtain ⟨-, s, a, b⟩ := h.wires w hw
  exact not_huge (fits_has hs b) (Or.inl (a.elim Or.inr fun x => Or.inl x.1))
theorem gives_pos {t : To} {slots ρ k} (h : 0 < (gives t slots ρ k).2) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | c
  · cases t <;> simp [gives] at h
  · exact c
theorem gives_fits {t : To} {ρ k} (h : Takes t ρ k) (hρ : ρ ≠ .Huge) : Fits P (heldIn t ρ) (gives t P.terms.slots.val ρ k).1 ∧
    CodeOk P.terms.slots.val (.Source (heldIn t ρ) (gives t P.terms.slots.val ρ k).1) ∧ (Widens t → (heldIn t ρ = .Wide ∨ heldIn t ρ = .Huge) ∧
      ((gives t P.terms.slots.val ρ k).1 = .Whole ∨ (gives t P.terms.slots.val ρ k).1 = .Level) ∧
      (if heldIn t ρ = .Huge then Ring.Wide else .Small) = ρ) := by
  cases t <;> simp only [Takes] at h
  case Same s => rcases h with rfl | rfl <;> simp [Fits, CodeOk, Admits, heldIn, Widens, gives, hρ]
  all_goals cases ρ <;> simp_all [Fits, CodeOk, Admits, heldIn, Widens, gives, wider]

variable [W : Fact Words64] 
theorem kept_node (h : mass P < 2 ^ 47) {ρ k s r} {st : Step} {R : Plan} (hk : k < 2 ^ 48) (h0 : 0 < k) (hf : Fits P ρ s) (hr : r < 2 ^ 48)
    (g : Grows (withNode P ⟨ρ, word k, s, .Kept (word P.steps.val.length), word r⟩) R) (hm : mass R < 2 ^ 48) (e : R.steps = P.steps)
    (ho : st.out = word P.nodes.val.length) (hl : ¬ IsLift st) (hw : st.round = word r) :
    NodeOk (withStep R st r) P.nodes.val.length ∧ Has (withStep R st r) st.out ρ k s ∧ Made (withStep R st r) st.out .Kept P.steps.val.length ∧
      stepAt (withStep R st r) P.steps.val.length = st := by
  have l := nodes_node (P := P) (by omega) ⟨ρ, word k, s, .Kept (word P.steps.val.length), word r⟩
  have n : nodeAt (withStep R st r) P.nodes.val.length = ⟨ρ, word k, s, .Kept (word P.steps.val.length), word r⟩ := by
    rw [withStep_nodeAt, g.node (by omega), withNode_new _ (by omega)]
  have v := len_val (P := P) (by omega)
  have v' := word_val (n := P.steps.val.length) (by have := steps_le P; omega)
  have z : stepAt (withStep R st r) P.steps.val.length = st := by rw [← e]; exact withStep_new r st (by omega)
  have := g.nodes.length_le
  refine ⟨?_, ⟨by rw [ho, v]; show _ < R.nodes.val.length; omega, by rw [ho, v, n], by rw [countAt, ho, v, n]; exact word_val (by omega), by rw [ho, v, n]⟩,
    ⟨⟨_, v', by rw [ho, v, n]⟩, by rw [ho, v, n, z, hw]⟩, z⟩
  unfold NodeOk
  rw [n]
  refine ⟨by rw [word_val (by omega)]; omega, by rw [word_val (by omega), withStep_last r st (by omega) (by omega)]; omega,
    by rw [withStep_terms, g.terms]; exact hf, ?_⟩
  dsimp only
  rw [v', z, steps_step hm, e, ho, v]
  exact ⟨by omega, rfl, hl⟩

theorem shaped_keep (h : mass P < 2 ^ 40) (hs : Shaped P) {f : Form} {ρ k r code} (hc : code = if P.values then Code.Source ρ .Lanes else .Gate ρ) (hk : k < 2 ^ 41)
    (h0 : 0 < k) (h2 : 2 ≤ r) (hr : r < 2 ^ 41) (hf : FormOk P f ρ k r False ∧ f.star = none) :
    Shaped (withStep (withNode (withWords P code k) ⟨ρ, word k, .Lanes, .Kept (word P.steps.val.length), word r⟩)
      ⟨word r, .Gate (wordsOf P code), ρ, word k, f, word P.nodes.val.length⟩ r) := by
  have hρ := form_ring hs hf.1
  have m1 := mass_withWords (P := P) code k (by omega) (by omega)
  have m2 := mass_withNode (P := withWords P code k) ⟨ρ, word k, .Lanes, .Kept (word P.steps.val.length), word r⟩ (by omega)
  simp only [word_val (show k < 2 ^ 64 by omega), named] at m2
  have g1 := grows_words (P := P) (by omega) code k (by omega)
  have g2 := grows_node (P := withWords P code k) (by omega) ⟨ρ, word k, .Lanes, .Kept (word P.steps.val.length), word r⟩ (by simp)
  have g3 := grows_step (P := withNode (withWords P code k) ⟨ρ, word k, .Lanes, .Kept (word P.steps.val.length), word r⟩) (by omega)
    ⟨word r, .Gate (wordsOf P code), ρ, word k, f, word P.nodes.val.length⟩ r (by omega)
  have p1 := pooled_words (P := P) (by omega) (pooled_of hs) code k (by omega) h0 (by rw [hc]; split <;> simp [CodeOk, Admits, hρ])
    (by rw [hc]; split <;> simp)
  obtain ⟨a, b, d, e⟩ := kept_node (P := withWords P code k) (st := ⟨word r, .Gate (wordsOf P code), ρ, word k, f, word P.nodes.val.length⟩)
    (s := .Lanes) (r := r) (R := withNode (withWords P code k) ⟨ρ, word k, .Lanes, .Kept (word P.steps.val.length), word r⟩) (by omega) (by omega) h0 (fits_laned hρ (Or.inl rfl)) (by omega) (.refl _) (by omega) rfl rfl (by simp [IsLift]) rfl
  simp only [withWords_steps, withWords_nodes] at a d e
  refine shaped_of hs (g1.trans (g2.trans g3)) rfl (pooled_step _ _ (pooled_node (by omega) _ (by simp) p1)) (fun i i1 i2 => ?_) fun i i1 i2 => ?_
  · rw [withStep_nodes, nodes_node (by omega), withWords_nodes] at i2
    obtain rfl : i = P.nodes.val.length := by omega
    exact a
  · rw [steps_step (by omega), withNode_steps, withWords_steps] at i2
    obtain rfl : i = P.steps.val.length := by omega
    unfold StepOk
    rw [e]
    simp only [word_val (show k < 2 ^ 64 by omega), word_val (show r < 2 ^ 64 by omega)]
    refine ⟨h2, by rw [withStep_last _ _ (by omega) (by omega)]; omega, h0, hρ, (g1.trans (g2.trans g3)).formOk hf.1, hf.2, b, d, ?_⟩
    exact hc ▸ (g2.trans g3).spare (spare_words (by omega) (pooled_of hs) code k (by omega))

/-- The plan after the vector of a place by values, with its cast if it is wide. -/
def withKept (P : Plan) (t : To) (ρ : Ring) (y : Shape × ℕ) (r : ℕ) : Plan :=
  let R := withNode (withWords P (.Source (heldIn t ρ) y.1) y.2) ⟨heldIn t ρ, word y.2, y.1, .Kept (word P.steps.val.length), word r⟩
  if Widens t then withNode R (castOf R (word P.nodes.val.length)) else R
theorem shaped_values (h : mass P < 2 ^ 40) (hs : Shaped P) {f : Form} {t ρ k r y} (hy : y = gives t P.terms.slots.val ρ k) (hk : k < 2 ^ 41)
    (hy2 : y.2 < 2 ^ 41) (h0 : 0 < y.2) (h2 : 2 ≤ r) (hr : r < 2 ^ 41) (ht : Takes t ρ k)
    (hf : if t = .Load ∨ t = .Level then f.products.val = [] ∧ f.star = none ∧ ∃ w, f.linear = some w ∧ (nodeAt P w.val).ready.val < r ∧
      Has P w ρ k (if ρ = .Q ∨ t = .Level then .OnePlain else .OneLanes) else FormOk P f ρ k r (∃ a, t = .Same a)) :
    Shaped (withStep (withKept P t ρ y r) ⟨word r, .Values t (wordsOf P (.Source (heldIn t ρ) y.1)), ρ, word k, f, word P.nodes.val.length⟩ r) := by
  have hρ : ρ ≠ .Huge := by
    split at hf
    · obtain ⟨-, -, w, -, -, a⟩ := hf
      exact not_huge (fits_has hs a) (Or.inr (by split <;> simp [Single]))
    · exact form_ring hs hf
  obtain ⟨f1, f2, f3⟩ := gives_fits (P := P) ht hρ
  rw [← hy] at f1 f2 f3
  generalize hc : Code.Source (heldIn t ρ) y.1 = code at *
  have m1 := mass_withWords (P := P) code y.2 (by omega) (by omega)
  obtain ⟨n, hn⟩ : ∃ n : Node, n = ⟨heldIn t ρ, word y.2, y.1, .Kept (word P.steps.val.length), word r⟩ := ⟨_, rfl⟩
  have m2 := mass_withNode (P := withWords P code y.2) n (by omega)
  have v1 := word_val (show y.2 < 2 ^ 64 by omega); have v2 := word_val (show r < 2 ^ 64 by omega); have v3 := len_val (P := P) (by omega)
  have nd : ∀ x, n.op ≠ .Drawn x := by simp [hn]
  rw [show n.count.val + named n.op = y.2 by simp [hn, v1, named]] at m2
  have g1 := grows_words (P := P) (by omega) code y.2 (by omega)
  have g2 := grows_node (P := withWords P code y.2) (by omega) n nd
  have p2 := pooled_node (P := withWords P code y.2) (by omega) n nd
    (pooled_words (P := P) (by omega) (pooled_of hs) code y.2 (by omega) h0 f2 (by simp [← hc]))
  have l2 := nodes_node (P := withWords P code y.2) (by omega) n
  have e2 := withNode_new (P := withWords P code y.2) n (by omega)
  rw [withWords_nodes] at l2 e2
  obtain ⟨R, hR⟩ : ∃ R, R = withNode (withWords P code y.2) n := ⟨_, rfl⟩
  have eK : withKept P t ρ y r = if Widens t then withNode R (castOf R (word P.nodes.val.length)) else R := by rw [hR, hn, ← hc]; rfl
  have tR : R.steps = P.steps ∧ R.values = P.values := by rw [hR]; exact ⟨rfl, rfl⟩
  rw [← hR] at m2 g2 p2 l2 e2
  have := count_le R P.nodes.val.length
  have cd : ∀ x, (castOf R (word P.nodes.val.length)).op ≠ .Drawn x := by simp [castOf]
  obtain ⟨g3, p3, m3, t3, l3⟩ : Grows R (withKept P t ρ y r) ∧ Pooled (withKept P t ρ y r) ∧ mass (withKept P t ρ y r) < 2 ^ 46 ∧
      ((withKept P t ρ y r).steps = P.steps ∧ (withKept P t ρ y r).values = P.values) ∧
      (withKept P t ρ y r).nodes.val.length = P.nodes.val.length + if Widens t then 2 else 1 := by
    rw [eK]; split
    · refine ⟨grows_node (by omega) _ cd, pooled_node (by omega) _ cd p2, ?_, tR, by rw [nodes_node (by omega), l2]⟩
      rw [mass_withNode _ (by omega)]; simp only [castOf, word_of_val, named, v3]; omega
    · exact ⟨.refl _, p2, by omega, tR, l2⟩
  obtain ⟨st, hst⟩ : ∃ st : Step, st = ⟨word r, .Values t (wordsOf P code), ρ, word k, f, word P.nodes.val.length⟩ := ⟨_, rfl⟩
  rw [← hst]
  have g4 := grows_step (P := withKept P t ρ y r) (by omega) st r (by omega)
  obtain ⟨a, b, d, e⟩ := kept_node (P := withWords P code y.2) (st := st) (r := r) (R := withKept P t ρ y r) (by omega) (by omega) h0 f1 (by omega)
    (by rw [withWords_steps, ← hn, ← hR]; exact g3) (by omega) t3.1 (by rw [hst]; rfl) (by simp [IsLift, hst]) (by rw [hst])
  simp only [withWords_steps, withWords_nodes] at a d e
  have la : r ≤ (withStep (withKept P t ρ y r) st r).last.val := by rw [withStep_last _ _ (by omega) (by omega)]; omega
  have g := g1.trans (g2.trans (g3.trans g4))
  have cast (w : Widens t) : nodeAt (withStep (withKept P t ρ y r) st r) (P.nodes.val.length + 1) = castOf R (word P.nodes.val.length) := by
    rw [withStep_nodeAt, eK, if_pos w, ← l2, withNode_new _ (by omega)]
  refine shaped_of hs g t3.2 (pooled_step _ _ p3) (fun i i1 i2 => ?_) fun i i1 i2 => ?_
  · rw [withStep_nodes, l3] at i2
    by_cases c : i = P.nodes.val.length
    · exact c ▸ a
    · have w : Widens t := by by_contra w; rw [if_neg w] at i2; omega
      rw [if_pos w] at i2
      obtain rfl : i = R.nodes.val.length := by omega
      refine cast_ok (w := word P.nodes.val.length) (by omega) (by rw [v3, e2, hn, v1]; exact h0) ⟨by unfold Known; omega, ?_⟩
        (by rw [eK, if_pos w] at g4 ⊢; exact g4) (by rw [v3, e2, hn, v2]; exact la)
      rw [v3, e2, hn]; exact ⟨(f3 w).1, (f3 w).2.1⟩
  · rw [steps_step (by omega), t3.1] at i2
    obtain rfl : i = P.steps.val.length := by omega
    unfold StepOk
    rw [e, g.terms]
    subst hst
    simp only [word_val (show k < 2 ^ 64 by omega), v2, ← hy, hc]
    refine ⟨h2, la, gives_pos (hy ▸ h0), hρ, ht, b, d, (g2.trans (g3.trans g4)).spare (spare_words (by omega) (pooled_of hs) code _ (by omega)),
      fun w => ?_, ?_⟩
    · rw [v3, cast w, withStep_nodes, l3, if_pos w]
      simp only [castOf, v3, e2, hn]
      exact ⟨by omega, trivial, (f3 w).2.2⟩
    · split at hf <;> rename_i c
      · obtain ⟨a1, a2, w, a3, a4, a5⟩ := hf
        rw [if_pos c]; exact ⟨a1, a2, w, a3, g.node a5.1 ▸ a4, g.has a5⟩
      · rw [if_neg c]; exact g.formOk hf

end Refine.LargeEngine.Build
