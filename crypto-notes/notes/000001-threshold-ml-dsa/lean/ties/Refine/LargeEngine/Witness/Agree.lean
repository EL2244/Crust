import Refine.LargeEngine.Witness.Rounds
import Refine.LargeEngine.Witness.Late
import Refine.LargeEngine.Proof.CanCheck
/-! # A party takes the reply of a coordinator -/
noncomputable section
namespace Refine.LargeEngine.Reached
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open Proof

/-- The premises of Agree can be met, at Notes, on the plan of the witness. -/
theorem agree_met (W : Words64) : ∃ (s x : Party) (d : Desk) (k : _) (m : List Common.Bytes) (y : _), s.Ready ∧ d.Ready ∧ s.plan = d.plan ∧
    s.round = d.round + 1 ∧ s.view = d.view ∧ m.length = d.plan.terms.n.val ∧ Desk.answer { d with round := d.round + 1 } m = .ok y ∧
    (s.take k (y.1.getD s.me [])).run = some (.ok x) ∧ stage s.plan s.round = .Notes := by
  have := Fact.mk W
  obtain ⟨k, P, q, salt, given, chosen, G, C, fresh, r, s, m, hk, hP, ⟨bits, low, n, -⟩, hb, hq, hG, hC, nG, nC, e, -, h, hs, hp, own, rfl, hr, keys, full⟩ :=
    Reached.started
  have := Fact.mk full
  obtain ⟨o, eo, ho⟩ := spec_imp_exists ((relays_holds W).1 _ q hP hb)
  rw [if_pos hq] at ho
  rcases o with a | _
  swap
  · exact ho.elim
  have l2 := hP.last
  have all : rounds s.plan = s.plan.last.val + 1 + levels s.plan + 4 := rfl
  obtain ⟨x, -, hx, x1, x2⟩ := Reached.goes_on ⟨⟨r, h⟩, hs, hp, own, keys⟩ bits fresh s.plan.last.val (by omega)
  obtain ⟨d, -, -, hd, d1, d2⟩ := Reached.answers_on ho.1 ho.2 bits low rfl s.plan.last.val (by show _ ≤ rounds s.plan; omega)
  dsimp only at d1
  have rx := hx.2.1
  have σ : stage s.plan (s.plan.last.val + 1) = .Notes := by unfold stage; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have xr : x.round = s.plan.last.val + 1 := by omega
  have nl := rx.bytes.2
  have me := rx.plan.2.1
  rw [x1] at me
  let b : Common.Bytes := (List.replicate s.plan.terms.n.val x.note).flatten
  have lb : b.length = 32 * s.plan.terms.n.val := by simp [b, nl, Nat.mul_comm]
  have mine : (b.drop (32 * x.me)).take 32 = x.note := by
    obtain ⟨j, hj⟩ : ∃ j, s.plan.terms.n.val = x.me + (j + 1) := ⟨s.plan.terms.n.val - x.me - 1, by omega⟩
    simp only [b, hj, List.replicate_add, List.flatten_append, List.replicate_succ, List.flatten_cons]
    rw [List.drop_left' (by simp [nl, Nat.mul_comm]), List.take_left' nl]
  obtain ⟨p, ep⟩ := Option.isSome_iff_exists.1 (((Sides.canCheck_holds W _ hP).2 x.points x.me (x.moved b).view).1
      fun T hT => by simp [tests_bit hP bits T hT]).1
  have sh : shown s.plan .Notes = [] := by simp [shown]
  have tb : textBytes [] = [] := by simp [textBytes, Rust.le]
  have tk : (x.take k b).run = some (.ok { x.moved b with prover := some p }) := by
    unfold Party.take
    dsimp only
    rw [x1, xr, σ, if_neg (by simp; omega), need_true lb, need_true mine, ep]
    rfl
  have an : ∃ z, Desk.answer { { d with view := x.view } with round := d.round + 1 } (List.replicate s.plan.terms.n.val x.note) =
      .ok (List.replicate s.plan.terms.n.val b, z) := by
    unfold Desk.answer Desk.heads Desk.read Desk.shownBy
    dsimp only
    rw [d1, d2, σ, sh, if_neg (by simp; omega), if_neg (by simp)]
    simp [Bind.bind, Except.bind, nl, pure, Except.pure, Functor.map, Except.map, textOf, toBits, Spent, tb, b, List.drop_of_length_le nl.le]
  obtain ⟨z, an⟩ := an
  exact ⟨x, _, { d with view := x.view }, k, _, _, rx, ⟨⟨hd.plan.1, hd.plan.2.1, rx.bytes.1⟩, hd.held⟩, x1.trans d1.symm, by dsimp only; omega, rfl,
    by simp [d1], an, by simpa [List.getD_eq_getElem?_getD, me] using tk, by rw [x1, xr, σ]⟩

end Refine.LargeEngine.Reached
