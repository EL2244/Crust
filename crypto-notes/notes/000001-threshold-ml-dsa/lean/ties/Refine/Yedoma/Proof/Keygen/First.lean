import Refine.Yedoma.Proof.Keygen.Lasting
/-! # Step 1 of key generation returns -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Rust yedoma Deal Builder
open _root_.seed_engine.program (Wire Public Ring)

/-- What step 1 in slot s gives. -/
structure Firsts (p : Profile) (s : ℕ) (D : Dealing) (a : First × Dealing) (n : Net) : Prop where
  count : a.1.count = Pieces.size 2816 p.slots s
  laid : a.1.Laid a.2 n
  dealt : Dealt a.2 n ∧ Shut a.2 false ∧ Shut a.2 true ∧ Extends D a.2
  size : a.2.entries.length ≤ D.entries.length + 600 ∧ a.2.load ≤ D.load + 16000 ∧ 3 ≤ n.last ∧ a.1.long.count ≤ 640
  late : ∀ i < a.2.entries.length, D.entries.length ≤ i → a.2.entries[i]!.late → i ∈ a.1.long.words[D.code.leadersOf]!.map (·.1)

theorem kept_of {n : Net} {a b : Wire} {x y : Node} (ha : n.node a = some x) (hb : n.node b = some y) :
    n.kept [(a, b)] none = ⟨x.ring, x.count, max x.ready y.ready + 1, .kept, .form [(a, b)] none, 0#u32, false⟩ := by
  simp [Net.kept, Net.wires, Net.ring, Net.count, Net.ready, ha, hb]
theorem names_of {n : Net} {a b : Wire} {x y : Node} (ha : n.node a = some x) (hb : n.node b = some y) : n.Names [(a, b)] none :=
  ⟨by simp [Net.wires], by simp, by simpa [Net.wires] using ⟨Net.has_of ha, Net.has_of hb⟩⟩

variable [X : Engine] {E : Sight} {V : Values} {u : Built} {p : Profile} {D : Dealing}
theorem first_gives (L : Laws E) (C : Clear gates (reading E V)) (hB : DealBuilt) (hP : Pieces.PiecesReturn) (hp : p.Valid)
    (hf : p.Fits u.net.terms) {s : ℕ} (hs : s < p.slots) (hD : Dealt D u.net) (h0 : Shut D false) (h1 : Shut D true)
    (hl : D.load < 2 ^ 20) : (reading E V).Gives 150000 u (first p s D) fun a u' => Firsts p s D a u'.net := by
  have B := L.builds
  have hk := hD.sets.1
  obtain ⟨k1, k2, k3⟩ := known_sizes hk
  have hc := share_le 2816 _ _ hs
  have hg := groups_le hc
  have hs' : s < u.net.terms.slots.val := by rw [hf.2.2.2]; exact hs
  have lan : lanes = 2 ^ 24 := rfl
  unfold first
  refine reads C gives_get ?_
  rintro _ rfl
  refine seq C 120000 (((hB E V B u).2 D hD).1 s true [⟨_, s, none⟩] .First h0 h1 hs' (by simpa using hs') (by simp; omega)) (by simp; omega) ?_
  rintro ⟨long, D1⟩ u1 l1 ⟨d1, s10, s11, -, e1, c1, t1⟩
  dsimp only at d1 s10 s11 e1 c1 t1 ⊢
  have g1 : long.count ≤ 640 := by
    have := upto_mul_le (groups (Pieces.size 2816 p.slots s)) D.code.lines
    have e := t1.spans.2.1
    have e' := c1.1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at e
    rw [e1.1] at e'
    simp only [Lines.count, e, e']; omega
  have w1 := within_of l1
  have z1 := t1.size
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at z1
  refine needs C (by omega) ?_
  refine seq C 60000 (((hB E V B u1).2 D1 d1).1 s false [⟨_, s, none⟩] .No s10 s11 (w1.terms ▸ hs') (by simpa [w1.terms] using hs')
    (by simp; omega)) (by simp; omega) ?_
  rintro ⟨short, D2⟩ u2 l2 ⟨d2, s20, s21, -, e2, c2, t2⟩
  dsimp only at d2 s20 s21 e2 c2 t2 ⊢
  have w2 := within_of l2
  have z2 := t2.size
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at z2
  have g2 : short.count = 5 * long.count := by
    have e := t2.spans.2.1
    have e' := c2.1
    have e'' := c1.1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at e
    rw [e2.1] at e'
    rw [Lines.count, e, e', Lines.count, e'', ← mul_assoc, upto_mul (e1.1 ▸ k1)]
  refine seq C 59900 (gives_turnTo B (w2.terms ▸ w1.terms ▸ hs')) (by omega) ?_
  rintro _ u3 l3 -
  refine seq C 53000 (gives_source B (by omega) (.inr (.inl rfl))) (by simp [span]; omega) ?_
  rintro a u4 l4 ⟨a4, -⟩
  refine seq C 33000 (gives_keep B (names_of a4.node a4.node) (by rw [kept_of a4.node a4.node]; simp))
    (by rw [kept_of a4.node a4.node]; simp [Node.price, span]; omega) ?_
  rintro sq u5 l5 ⟨a5, -⟩
  rw [kept_of a4.node a4.node] at a5
  obtain ⟨o5, n5, -⟩ := (within_of l5).node a4.node
  dsimp only at a5 n5
  refine seq C 7000 (gives_open B (names_of n5 a5.node) (by rw [kept_of n5 a5.node]; simp))
    (by rw [kept_of n5 a5.node]; simp [Node.price, span]; omega) ?_
  rintro cu u6 l6 ⟨a6, -⟩
  rw [kept_of n5 a5.node] at a6
  dsimp only at a6
  refine gives_sound fun S6 _ => reads C gives_get ?_
  rintro _ rfl
  have pn := hp.sizes
  have pp : 0 < (if 1 < p.slots then 1 else p.n) ∧ (if 1 < p.slots then 1 else p.n) ≤ 31 := by split <;> omega
  refine seq C 0 ((hP E V L.builds L.serves).2.1 u6 _ _ long.count 2 pp.1 (by omega) S6.sets.2.2.1 (by omega) (by omega)) (by omega) ?_
  rintro op u7 l7 ⟨-, c7, z7⟩
  have w6 := within_of l6
  have w7 := within_of l7
  have w27 := (within_of l3).trans ((within_of l4).trans ((within_of l5).trans (w6.trans w7)))
  have k27 := (calls_of l3).trans ((calls_of l4).trans ((calls_of l5).trans ((calls_of l6).trans (calls_of l7))))
  have lt1 : ∀ y ∈ long.words[D.code.leadersOf]!, y.1 < D1.entries.length := fun y hy =>
    ((c1.2.2.2 _ (e1.1 ▸ lead_mem (e1.1 ▸ hk) c1)).2.2 y hy).1
  refine C.pure ⟨rfl, ⟨⟨c1.extends e2, c2, t1.spans.1, by simp [t2.spans.1], g2⟩, fun y hy => ?_,
    ⟨IsNode.within ⟨by dsimp only; omega, _, n5, rfl, rfl, rfl, rfl, rfl⟩ (w6.trans w7), IsNode.within ⟨by dsimp only; omega, _, a5.node, rfl, rfl, rfl, rfl, rfl⟩
      (w6.trans w7), w7.shown a6.shown⟩, c7, fun w m y m' => ?_⟩, ⟨d2.within w27 k27, s20, s21, e1.trans e2⟩, ⟨by simp; omega, by simp; omega, z7, g1⟩, ?_⟩
  · simp only [e2.1, e1.1] at hy
    obtain ⟨-, h2, h3, h4⟩ := t1.whole _ k3 y hy
    dsimp only
    rw [e2.2.2.2 _ (lt1 y hy)]
    exact ⟨h3.2 (.inr ⟨rfl, rfl⟩), by rw [h2], fun h => by simpa using h4.1 h⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    have := (t2.whole i (e2.1 ▸ c2.2.1 ▸ hi) y (by rw [getElem!_pos short.words i hi]; exact m')).2.2.1
    simpa using this
  · intro i hi hi' hl
    by_cases c : i < D1.entries.length
    · obtain ⟨w, hw, y, hy, rfl⟩ := t1.all i c hi'
      dsimp only at hl
      rw [e2.2.2.2 _ c] at hl
      have := (t1.whole w hw y hy).2.2.1.1 hl
      simp only [reduceCtorEq, true_and, false_or] at this
      exact List.mem_map.2 ⟨y, this ▸ hy, rfl⟩
    · obtain ⟨w, hw, y, hy, rfl⟩ := t2.all i hi (by omega)
      simpa using (t2.whole w hw y hy).2.2.1.1 hl

end Refine.Yedoma.Keygen
