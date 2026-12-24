import Refine.LargeEngine.Proof.Program.Steps
/-! # Lifts keep the rules -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {P : Plan} [W : Fact Words64]

/-- The plan after the words of a zero, if the program is not by values. -/
def withZero (v : Bool) (R : Plan) (ρ : Ring) (k : ℕ) : Plan := if v then R else withWords R (.Zero ρ false) k
def zeroOf (v : Bool) (R : Plan) (ρ : Ring) : Option Words := if v then none else some (wordsOf R (.Zero ρ false))

theorem shaped_lifted (h : mass P < 2 ^ 40) (hs : Shaped P) {f : Option Form} {ρ k r code} {m : Usize} {R1 R2 R3 R4 : Plan} {st : Step}
    (hc : code = if f.isSome ∧ ¬ P.values then Code.Lift ρ else .Source ρ .Lanes) (hk : k < 2 ^ 40) (h0 : 0 < k) (h2 : 2 ≤ r) (hr : r < 2 ^ 41)
    (hρ : ρ = .Small ∨ ρ = .Wide) (hm : 1 ≤ m.val ∧ m.val ≤ bitsOf ρ) (hf : ∀ g ∈ f, FormOk P g .Bit k r False ∧ g.star = none)
    (e1 : R1 = withDrawn P code ρ k .Lanes) (e2 : R2 = withZero P.values R1 ρ k)
    (e3 : R3 = withNode R2 ⟨ρ, word k, .Lanes, .Root (word P.steps.val.length), word r⟩)
    (e4 : R4 = withNode R3 ⟨ρ, word k, .Lanes, .Iota (word P.steps.val.length), word r⟩)
    (e5 : st = ⟨word r, .Lift m (word P.nodes.val.length) f.isSome (wordsOf P code) (zeroOf P.values R1 ρ) (word R3.nodes.val.length), ρ, word k,
      f.getD noForm, word R2.nodes.val.length⟩) :
    Shaped (withStep R4 st r) ∧ Has (withStep R4 st r) (word P.nodes.val.length) ρ k .Lanes ∧ Has (withStep R4 st r) (word R2.nodes.val.length) ρ k .Lanes ∧
      (nodeAt (withStep R4 st r) (word P.nodes.val.length).val).ready.val = 1 ∧
      (nodeAt (withStep R4 st r) (word R2.nodes.val.length).val).ready.val = r ∧ r ≤ (withStep R4 st r).last.val := by
  have hH : ρ ≠ .Huge := by rcases hρ with rfl | rfl <;> simp
  have vk := word_val (show k < 2 ^ 64 by omega); have vr := word_val (show r < 2 ^ 64 by omega)
  have vs := word_val (n := P.steps.val.length) (by have := steps_le P; omega)
  have m0 := mass_withWords (P := P) code k (by omega) (by omega)
  have m1 : mass R1 < 2 ^ 42 := by rw [e1, withDrawn, mass_withNode _ (by omega)]; simp only [vk, named]; omega
  have g1 : Grows P R1 := e1 ▸ grows_drawn (by omega) _ _ _ _ (by omega) (by omega)
  have p1 : Pooled R1 := e1 ▸ pooled_drawn (by omega) (pooled_of hs) _ _ _ _ (by omega) (by omega) h0 (by
    rw [hc]; split
    · exact hρ
    · exact Or.inl (by simp [Admits, hH]))
  have l1 : R1.nodes.val.length = P.nodes.val.length + 1 := by rw [e1, withDrawn, nodes_node (by omega)]; rfl
  have t1 : R1.steps = P.steps ∧ R1.values = P.values := by rw [e1]; exact ⟨rfl, rfl⟩
  have m1' := mass_withWords (P := R1) (.Zero ρ false) k (by omega) (by omega)
  obtain ⟨g2, p2, m2, l2, t2, z2⟩ : Grows R1 R2 ∧ Pooled R2 ∧ mass R2 < 2 ^ 43 ∧ R2.nodes = R1.nodes ∧ (R2.steps = P.steps ∧ R2.values = P.values) ∧
      ∀ z ∈ zeroOf P.values R1 ρ, Spare R2 z (.Zero ρ false) k := by
    rw [e2, withZero, zeroOf]; split
    · exact ⟨.refl _, p1, by omega, rfl, t1, by simp⟩
    · exact ⟨grows_words (by omega) _ _ (by omega), pooled_words (by omega) p1 _ _ (by omega) h0 hρ (by simp), by omega, rfl, t1,
        fun z hz => by obtain rfl := Option.some.inj hz; exact spare_words (by omega) p1 _ _ (by omega)⟩
  have m3 : mass R3 < 2 ^ 44 := by rw [e3, mass_withNode _ (by omega)]; simp only [vk, named]; omega
  have g3 : Grows R2 R3 := e3 ▸ grows_node (by omega) _ (by simp)
  have l3 : R3.nodes.val.length = R2.nodes.val.length + 1 := e3 ▸ nodes_node (by omega) _
  have m4 : mass R4 < 2 ^ 45 := by rw [e4, mass_withNode _ (by omega)]; simp only [vk, named]; omega
  have g4 : Grows R3 R4 := e4 ▸ grows_node (by omega) _ (by simp)
  have l4 : R4.nodes.val.length = R3.nodes.val.length + 1 := e4 ▸ nodes_node (by omega) _
  have p4 : Pooled R4 := e4 ▸ pooled_node (by omega) _ (by simp) (e3 ▸ pooled_node (by omega) _ (by simp) p2)
  have t4 : R4.steps = P.steps ∧ R4.values = P.values := by rw [e4, e3]; exact t2
  have g5 := grows_step (P := R4) (by omega) st r (by omega)
  have la : r ≤ (withStep R4 st r).last.val := by rw [withStep_last _ _ (by omega) (by omega)]; omega
  have z : stepAt (withStep R4 st r) P.steps.val.length = st := by rw [← t4.1]; exact withStep_new r st (by omega)
  have ls : (withStep R4 st r).steps.val.length = P.steps.val.length + 1 := by rw [steps_step (by omega), t4.1]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = withStep R4 st r := ⟨_, rfl⟩
  have lQ : Q.nodes = R4.nodes ∧ Q.values = P.values := by rw [hQ]; exact ⟨rfl, t4.2⟩
  have pQ : Pooled Q := hQ ▸ pooled_step _ _ p4
  rw [← hQ] at g5 la z ls ⊢
  obtain ⟨-, n1, li⟩ := drawn_new (P := P) (Q := Q) (by omega) code ρ k .Lanes (by omega) (e1 ▸ g2.trans (g3.trans (g4.trans g5)))
  have n2 : nodeAt Q R2.nodes.val.length = ⟨ρ, word k, .Lanes, .Root (word P.steps.val.length), word r⟩ := by
    rw [(g4.trans g5).node (by omega), e3, withNode_new _ (by omega)]
  have n3 : nodeAt Q R3.nodes.val.length = ⟨ρ, word k, .Lanes, .Iota (word P.steps.val.length), word r⟩ := by
    rw [g5.node (by omega), e4, withNode_new _ (by omega)]
  have v0 := len_val (P := P) (by omega); have v2 := len_val (P := R2) (by omega); have v3 := len_val (P := R3) (by omega)
  have l2' : R2.nodes.val.length = P.nodes.val.length + 1 := by rw [l2, l1]
  have lQ' : Q.nodes.val.length = P.nodes.val.length + 3 := by rw [lQ.1]; omega
  have a1 : Has Q (word P.nodes.val.length) ρ k .Lanes := ⟨by omega, by rw [v0, n1], by rw [countAt, v0, n1, vk], by rw [v0, n1]⟩
  have a2 : Has Q (word R2.nodes.val.length) ρ k .Lanes := ⟨by omega, by rw [v2, n2], by rw [countAt, v2, n2, vk], by rw [v2, n2]⟩
  have a3 : Has Q (word R3.nodes.val.length) ρ k .Lanes := ⟨by omega, by rw [v3, n3], by rw [countAt, v3, n3, vk], by rw [v3, n3]⟩
  have g := g1.trans (g2.trans (g3.trans (g4.trans g5)))
  have fit : Fits Q ρ .Lanes := fits_laned hH (Or.inl rfl)
  refine ⟨shaped_of hs g lQ.2 pQ (fun i i1 i2 => ?_) fun i i1 i2 => ?_, a1, a2, by rw [v0, n1]; simp, by rw [v2, n2, vr], la⟩
  · unfold NodeOk
    rcases (by omega : i = P.nodes.val.length ∨ i = R2.nodes.val.length ∨ i = R3.nodes.val.length) with rfl | rfl | rfl
    · rw [n1]
      refine ⟨by rw [vk]; omega, by simp; omega, fit, by simp, by simp, ?_⟩
      rw [vk]; rw [hc] at li ⊢
      split at li
      · rename_i c; simp only [if_pos c]; exact Or.inr ⟨trivial, li⟩
      · rename_i c; simp only [if_neg c]; exact Or.inl li
    · rw [n2]
      refine ⟨by rw [vk]; omega, by rw [vr]; exact la, fit, ?_⟩
      dsimp only
      rw [vs, z, e5]
      exact ⟨by omega, v2, _, _, _, _, _, _, rfl⟩
    · rw [n3]
      refine ⟨by rw [vk]; omega, by rw [vr]; exact la, fit, ?_⟩
      dsimp only
      rw [vs, z, e5]
      exact ⟨by omega, _, _, _, _, _, _, rfl, v3⟩
  · obtain rfl : i = P.steps.val.length := by omega
    have mk (w : ℕ) (op : Usize → Op) (hw : (word w).val = w) (e : nodeAt Q w = ⟨ρ, word k, .Lanes, op (word P.steps.val.length), word r⟩) :
        Made Q (word w) op P.steps.val.length := ⟨⟨_, vs, by rw [hw, e]⟩, by rw [hw, e, z, e5]⟩
    unfold StepOk
    rw [z, lQ.2, e5]
    simp only [vk, vr]
    refine ⟨h2, la, h0, hH, hρ, hm.1, hm.2, ?_, a1, by rw [v0, n1], hc ▸ li, by unfold zeroOf; split <;> simp [*],
      fun x hx => (g3.trans (g4.trans g5)).spare (z2 x hx), a2, mk _ .Root v2 n2, a3, mk _ .Iota v3 n3⟩
    cases f with
    | none => simp
    | some g' => simpa using ⟨g.formOk (hf g' rfl).1, (hf g' rfl).2⟩

theorem shaped_less (h : mass P < 2 ^ 48) (hs : Shaped P) {a b : Wire} {ρ k r} (hρ : ρ = .Small ∨ ρ = .Wide) (ha : Has P a ρ k .Lanes)
    (hb : Has P b ρ k .Lanes) (hr : (nodeAt P a.val).ready.val ≤ r ∧ (nodeAt P b.val).ready.val ≤ r) (hl : r ≤ P.last.val) :
    Shaped (withNode P ⟨ρ, word k, .Lanes, .Sum (vec [(a, 1#u64), (b, core.num.U64.MAX)]) 0#u64, word r⟩) := by
  refine shaped_node h hs _ (by simp) ?_
  have := count_le P a.val; have := last_le P; have := count_pos hs ha.1
  have e : (nodeAt P a.val).count.val = k := ha.2.2.1
  have vk := word_val (show k < 2 ^ 64 by omega); have vr := word_val (show r < 2 ^ 64 by omega)
  have f (x : U64) : Factor ρ x := fun q => by rcases hρ with rfl | rfl <;> cases q
  have one {w : Wire} (x : U64) (hw : Has P w ρ k .Lanes) (hr : (nodeAt P w.val).ready.val ≤ r) {n : Node} (hn : n.ready = word r) (ho : ∀ y, n.op ≠ .Drawn y) :
      Before (withNode P n) w P.nodes.val.length ∧ Factor ρ x ∧ ∃ s, Laned' s ∧ (Shape.Lanes = .Equal → s = .Equal) ∧ Has (withNode P n) w ρ k s :=
    ⟨before_new h _ ho hw.1 (by rw [hn, vr]; exact hr), f x, .Lanes, .inl rfl, id, (grows_node (by omega) _ ho).has hw⟩
  unfold NodeOk
  rw [withNode_new _ (by omega)]
  refine ⟨by rw [vk, ← ha.2.2.1]; omega, vr.le.trans hl, fits_laned (by rcases hρ with rfl | rfl <;> simp) (.inl rfl), ?_⟩
  dsimp only
  rw [vec_val (by simp), vk]
  exact ⟨by simp, .inl rfl, f _, List.forall_mem_cons.2 ⟨one _ ha hr.1 rfl (by simp), List.forall_mem_singleton.2 (one _ hb hr.2 rfl (by simp))⟩⟩
theorem shaped_parity (h : mass P < 2 ^ 48) (hs : Shaped P) {w : Wire} {ρ k r} (hρ : ρ = .Small ∨ ρ = .Wide) (hw : Has P w ρ k .Lanes)
    (hr : (nodeAt P w.val).ready.val ≤ r) (hl : r ≤ P.last.val) : Shaped (withNode P ⟨.Bit, word k, .Lanes, .Parity w, word r⟩) := by
  refine shaped_node h hs _ (by simp) ?_
  have := count_le P w.val; have := last_le P; have := count_pos hs hw.1
  have e : (nodeAt P w.val).count.val = k := hw.2.2.1
  have vk := word_val (show k < 2 ^ 64 by omega); have vr := word_val (show r < 2 ^ 64 by omega)
  unfold NodeOk
  rw [withNode_new _ (by omega)]
  refine ⟨by rw [vk, ← hw.2.2.1]; omega, vr.le.trans hl, Or.inl (by simp [Admits]), before_new h _ (by simp) hw.1 (hr.trans vr.ge), rfl, rfl, ρ, hρ, ?_⟩
  rw [vk]; exact (grows_node (by omega) _ (by simp)).has hw

end Refine.LargeEngine.Build
