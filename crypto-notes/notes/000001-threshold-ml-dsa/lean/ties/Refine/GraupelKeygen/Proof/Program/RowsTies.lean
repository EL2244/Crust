import Refine.GraupelKeygen.Proof.Program.RowsSites
/-! # The ties of the long row -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
variable {R : Prog.Run} {p p' : program.Program} {ls ms : List Line} {l : Line} {h c d : ℕ} {v : program.Wires} {S : mac.Placed}
namespace Rows
theorem carrier_some {k i : ℕ} (e : carrier k = some (l, i)) : l ∈ order ∧ ∃ f c, l = .tie f c ∧ f ≤ k ∧ k < f + c ∧ i = k - f := by
  obtain ⟨x, hx, e⟩ := List.exists_of_findSome?_eq_some e
  cases x with
  | tie f c =>
    dsimp only at e
    split_ifs at e with b
    cases e
    exact ⟨hx, f, c, rfl, b.1, b.2, rfl⟩
  | _ => cases e
theorem carrier_of {k f c : ℕ} (hl : Line.tie f c ∈ order) (h1 : f ≤ k) (h2 : k < f + c) : carrier k = some (.tie f c, k - f) := by
  rcases e : carrier k with _ | ⟨l, i⟩
  · have := List.findSome?_eq_none_iff.1 e _ hl
    simp [h1, h2] at this
  · obtain ⟨m, f', c', rfl, a, b, rfl⟩ := carrier_some e
    have := (once _ hl (k - f) (show k - f < c by omega) (longMask k) (by
      show some (longMask (f + (k - f))) = _
      rw [show f + (k - f) = k by omega])).2.2 _ m (k - f') (show k - f' < c' by omega) (by
      show some (longMask (f' + (k - f'))) = _
      rw [show f' + (k - f') = k by omega])
    rw [this.1, this.2]
def inRow : Line → Bool | .tie f c => decide (f + c ≤ 256974) | _ => true
theorem tie_in_row {f c : ℕ} (hl : Line.tie f c ∈ order) : f + c ≤ 256974 := by
  have : order.all inRow = true := by decide
  simpa [inRow] using List.all_eq_true.1 this _ hl
theorem line_small (g : Go R p p' ls [l] h c d) (hp : ls ++ [l] <+: order) : l.start + l.len < 2 ^ 31 := by
  have := g.st.count; have := g.st.good.small.2.2; have := start_eq hp
  simp only [Prog.size, total, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at *; omega
theorem new_line (hp : ls ++ [l] <+: order) : l ∉ ls := fun z =>
  (List.nodup_append.1 (order_nodup.sublist hp.sublist)).2.2 _ z _ (List.mem_singleton_self _) rfl
theorem first0 {p'' d'} (g : Go R p p' ls [] h c d) (g' : Go R p' p'' ls ms h (c + d) d') : Go R p p'' ls ms h c (d + d') := by
  simpa using g.trans (by simpa using g')
end Rows
open Rows
theorem Carried.frame (a : Carried S ls) (hm : ∀ l ∈ ms, l ≠ .links ∧ ∀ f c, l ≠ .tie f c) : Carried S (ls ++ ms) := by
  refine ⟨a.toSited, fun k hk => ?_, fun z => a.link ((List.mem_append.1 z).resolve_right fun y => (hm _ y).1 rfl)⟩
  rw [a.tie k hk]
  rcases e : carrier k with _ | ⟨l, i⟩
  · rfl
  · obtain ⟨-, f, c, rfl, -⟩ := carrier_some e
    have : Line.tie f c ∉ ms := fun y => (hm _ y).2 f c rfl
    simp only [Option.elim, List.mem_append, this, or_false]
theorem SetsAre.frame {v} (a : SetsAre v ls) (hm : ∀ l ∈ ms, l ≠ .links ∧ ∀ f c, l ≠ .tie f c) : SetsAre v (ls ++ ms) :=
  let ⟨A, B, e, x, y⟩ := a; ⟨A, B, e, x.frame hm, y⟩
variable [graupel_keygen.Ext]
namespace Rows
theorem note_spec (a : Sited S 1 256974 0) {i x : Usize} (hi : i.val < 256974) (hx : x.val < 2 ^ 32) :
    S.note 0#usize i x ⦃ y => Sited y 1 256974 0 ∧ y.links = S.links ∧
      ∀ k, y.carried.val[k]!.val = if k = i.val then x.val else S.carried.val[k]!.val ⦄ := by
  unfold mac.Placed.note
  refine carried_cell a (r := 0#usize) (by decide) hi fun y hy lt => ?_
  have hy : y.val = i.val := by simpa using hy
  refine spec_bind (vec_cell _ lt) ?_
  rintro ⟨z, back⟩ ⟨-, hb⟩
  simp only [Std.uncurry_apply_pair, Std.lift, bind_tc_ok]
  refine spec.ret ⟨⟨a.stacked, a.rows, a.masks, a.starts, a.places, a.links, by simp [hb, a.carried]⟩, rfl, fun k => ?_⟩
  dsimp only at hb ⊢
  rw [hb, Pl.bang_set lt, hy]
  split
  · exact cast32 hx
  · rfl
theorem carry_spec (s : St R p ls h c) (a : Carried S ls) {f m : ℕ} (hp : ls ++ [.tie f m] <+: order) {first : Usize}
    (hf : first.val = f) (hv : Has R p v m fun i => secret R.vals (f + i)) (rdy : Rdys p v) (hc : c + (3 * m + 5) < 2 ^ 31) :
    S.carry_in_row p first v ⦃ y => Go R p y.2 ls [.tie f m] h c (3 * m + 5) ∧ Carried y.1 (ls ++ [.tie f m]) ⦄ := by
  have len := hv.len
  have mem : Line.tie f m ∈ order := hp.subset (by simp)
  have fit := tie_in_row mem
  unfold mac.Placed.carry_in_row mac.Placed.carry_in_row_loop0 mac.Placed.carry_in_row_loop1
  refine spec_bind (len_spec _) fun _ _ => spec_bind (len_spec _) fun i1 h1 => ?_
  refine spec_bind (index_loop _ (fun t (l : alloc.vec.Vec U32) => nats l.val = (List.range t).map fun i => longMask (f + i))
    (fun l => nats l.val = (List.range m).map fun i => longMask (f + i)) _ _ _ (by simp) (by simp [nats]) ?_ ?_) fun l hl => ?_
  · intro t it it' l ht e h0
    have := Prog.nats_len h0
    simp only [mac.Placed.carry_in_row_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pl.add_is (n := f + t.val) (by omega) (by omega)) fun i hi => ?_
    refine spec_bind (mask_spec fit_long a.toSited (r := 0#usize) (by decide) (by omega)) fun x hx => ?_
    exact spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' h' => spec.ret ⟨l', rfl, nats_snoc h0 h' (by
      rw [hx, hi]; simp [longMask])⟩
  · intro it it' l e h0
    simp only [mac.Placed.carry_in_row_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by rwa [h1, len] at h0⟩
  have wire (i) (hi : i < m) : longMask (f + i) < p.wires.val := by
    have := stack_lt (v := (f + i) / 3) (j := 3 + (f + i) % 3) (by omega) (by omega)
    have := (s.good.toFormed.den_base (w := oneAt p) le_rfl).2.2
    have := s.one
    unfold longMask; unfold Layout.one at this; omega
  refine spec_bind (list_at s.good (n := m) (a := fun i => longMask (f + i)) (by simpa using Prog.nats_len hl)
    (fun i hi => by simpa using nats_get hl hi) wire (s.room (by omega))) ?_
  rintro ⟨masks, p1⟩ ⟨l1, n1⟩
  have g1 := s.quiet l1.quiet
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (masked_line (l := .tie f m) g1.st0 hp (hv.mono l1.later) (rdy.mono hv.valid l1.later) n1 (fun _ _ => rfl)
    (by show _ + (2 * m + 4) < _; omega)) ?_
  rintro ⟨o, p2⟩ ⟨g2, e1, -⟩
  have small : (Line.tie f m).start + m < 2 ^ 31 := line_small g2 hp
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (len_spec _) fun i2 h2 => ?_
  let I (t : ℕ) (S' : mac.Placed) := Sited S' 1 256974 0 ∧ S'.links = S.links ∧ ∀ k, S'.carried.val[k]!.val =
    if f ≤ k ∧ k < f + t then (Line.tie f m).start + (k - f) else S.carried.val[k]!.val
  refine spec_bind (index_loop _ I (I m) _ _ _ (by simp) ⟨a.toSited, rfl, fun k => by rw [if_neg (by simp)]⟩ ?_ ?_)
    fun S' hS => spec.ret ⟨(first0 g1 g2).weaken (by show _ + (2 * m + 4) ≤ _; omega), hS.1, fun k hk => ?_, fun z => ?_⟩
  · rintro t it it' S' ht e ⟨b1, b2, b3⟩
    dsimp only at e1
    simp only [mac.Placed.carry_in_row_loop1.body, e, bind_tc_ok]
    refine spec_bind (Pl.add_is (n := f + t.val) (by omega) (by omega)) fun i hi => ?_
    refine spec_bind (Pl.add_is (n := (Line.tie f m).start + t.val) (by omega) (by omega)) fun x hx => ?_
    refine spec_bind (note_spec b1 (by omega) (by omega)) fun S'' ⟨c1, c2, c3⟩ => spec.ret ⟨_, rfl, c1, c2.trans b2, fun k => ?_⟩
    rw [c3, b3, hi, hx]
    split_ifs <;> first | rfl | omega
  · intro it it' S' e b
    simp only [mac.Placed.carry_in_row_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by rwa [h2, len] at b⟩
  · rw [hS.2.2]
    split_ifs with b
    · rw [carrier_of mem b.1 b.2]; simp
    · rw [a.tie k hk]
      rcases e : carrier k with _ | ⟨l', i⟩
      · rfl
      · obtain ⟨-, f', c', rfl, x, y, -⟩ := carrier_some e
        have : Line.tie f' c' ≠ .tie f m := fun z => by cases z; exact b ⟨x, y⟩
        simp only [Option.elim, List.mem_append, List.mem_singleton, this, or_false]
  · rw [hS.2.1]; exact a.link (by simpa using z)
end Rows
/-- The masks of the long row from f on carry their values. Only the sets of the state change. -/
theorem tie_spec (s : St R p ls h c) {x : graupel_keygen.program.Secrets} (a : SetsAre x.sets.val ls) {f m : ℕ}
    (hp : ls ++ [.tie f m] <+: order) {first : Usize} (hf : first.val = f) (hv : Has R p v m fun i => secret R.vals (f + i))
    (rdy : Rdys p v) (hc : c + (3 * m + 5) < 2 ^ 31) :
    graupel_keygen.program.Secrets.tie x p first v ⦃ y => Go R p y.2 ls [.tie f m] h c (3 * m + 5) ∧
      ∃ z, y.1 = { x with sets := z } ∧ SetsAre z.val (ls ++ [.tie f m]) ⦄ := by
  obtain ⟨A, B, e, hA, hB⟩ := a
  have long : graupel_keygen.layout.LONG.val = 0 := by unfold graupel_keygen.layout.LONG; rfl
  unfold graupel_keygen.program.Secrets.tie
  refine spec_bind (vec_cell _ (by rw [long, e]; simp)) ?_
  rintro ⟨z, back⟩ ⟨hz, hb⟩
  dsimp only at hz hb
  rw [long, e] at hz hb
  obtain rfl : z = A := hz
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (carry_spec s hA hp hf hv rdy hc) ?_
  rintro ⟨A', p'⟩ ⟨g, b⟩
  exact spec.ret ⟨g, _, rfl, A', B, by rw [hb]; rfl, b, hB⟩
end Refine.GraupelKeygen.Program
