import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeWait
import Refine.MoulinMajorityFull.Proof.ProgramVecGrow
import Refine.MoulinMajorityFull.Proof.Slots
open moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Node
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem and_top (x : ℕ) (hx : x < 2 ^ 32) : (x &&& 2 ^ 31 = 0) ↔ x < 2 ^ 31 := by
  rw [Nat.and_two_pow]
  constructor
  · intro e
    by_contra hge
    have : x.testBit 31 = true := by
      have := Nat.testBit_two_pow_add_eq (x - 2 ^ 31) 31
      rw [show 2 ^ 31 + (x - 2 ^ 31) = x by omega] at this
      rw [this, Nat.testBit_lt_two_pow (by omega)]; rfl
    rw [this] at e; simp at e
  · intro h; rw [Nat.testBit_lt_two_pow h]; simp
theorem reads_shown_spec (b : program.By) (mb : By) (hb : IsBy b mb) (len : Usize) (hw : System.Platform.numBits = 64)
    (hlen : len.val < 2 ^ 32) :
    b.reads_revealed len ⦃ r => r.map (·.val) = mb.reads len.val ⦄ := by
  unfold program.By.reads_revealed
  step with Vec.kept_const as ⟨k, ek⟩
  simp only [Std.lift, bind_tc_ok]
  have hfb : b.first.val < 2 ^ 32 := by scalar_tac
  have hand : (b.first &&& k).val = 0 ↔ b.first.val < 2 ^ 31 := by rw [UScalar.val_and, ek]; exact and_top _ hfb
  cases mb with
  | num s =>
    obtain ⟨h1, -, -⟩ := hb
    rw [if_neg (fun e => by have := hand.1 (by rw [e]; rfl); omega), spec_ok]; rfl
  | kept s f =>
    obtain ⟨h1, -, -, -⟩ := hb
    rw [if_neg (fun e => by have := hand.1 (by rw [e]; rfl); omega), spec_ok]; rfl
  | shown f =>
    obtain ⟨h1, h2, -⟩ := hb
    rw [if_pos (UScalar.eq_of_val_eq (by rw [hand.2 (by omega)]; rfl))]
    split
    · next hl =>
      have hl : 0 < len.val := hl
      have ea : (UScalar.cast UScalarTy.Usize b.first).val = f := by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac), h1]
      have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]
      have : (UScalar.cast UScalarTy.Usize b.first).val + len.val ≤ Usize.max := by rw [ea, hmax]; omega
      step as ⟨d, ed⟩
      have hd1 : (1#usize).val ≤ d.val := by rw [ed, ea]; simp; omega
      step as ⟨r, er⟩
      simp [By.reads, hl, er, ed, ea]
    · next hl =>
      have hl : len.val = 0 := by have : ¬ (0 : ℕ) < len.val := hl; omega
      rw [spec_ok]; simp [By.reads, hl]

def waitsIn (m : Prog) (n : ℕ) (z : Wv × By) : Bool := (∃ e ∈ z.2.reads n, m.values.length ≤ e) ∨ decide (m.Waits z.1)
theorem lanes_loop_spec (h : Is c m) (inputs : Slice (program.Wires × program.By)) (l : List (Wv × By))
    (hl : List.Forall₂ (fun z y => IsW c z.1 y.1 ∧ IsBy z.2 y.2) inputs.val l) (pre : m.PreLanes l) (len : Usize)
    (hlen : len.val = (l.headD (⟨0, 0, 0, 0⟩, .one)).1.len) (hl32 : len.val < 2 ^ 32) (n : Usize) (hn : n.val = inputs.val.length) :
    Program.lanes_loop ⟨0#usize, n⟩ c inputs len false none ⦃ r => r.1 = c ∧ r.2.1 = l.any (waitsIn m len.val) ∧
      ∀ x, r.2.2 = some x → x.val < m.count ⦄ := by
  have hw := h.wide
  have hll := hl.length_eq
  unfold Program.lanes_loop
  refine Loop.range_loop _ n.val (fun j (s : program.Program × Bool × Option Usize) => s.1 = c ∧
      s.2.1 = (l.take j).any (waitsIn m len.val) ∧ ∀ x, s.2.2 = some x → x.val < m.count)
    _ _ _ rfl (Nat.zero_le _) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, w, mo⟩ hi e ⟨rfl, h2, h3⟩
    unfold Program.lanes_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < l.length := by omega
    have hz := pre.2.2 (l.get ⟨i.val, hi'⟩) (List.get_mem _ _)
    step as ⟨wires, bb, ep⟩
    step as ⟨wires', bb', ep'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ep.trans ep'.symm)
    have hpair := (List.forall₂_iff_get.1 hl).2 i.val (by omega) hi'
    rw [List.get_eq_getElem, ← ep] at hpair
    obtain ⟨hw1, hb1⟩ := hpair
    have hzlen : (l.get ⟨i.val, hi'⟩).1.len = len.val := by rw [hz.1, ← hlen]
    have hwl : wires.len.val = len.val := by rw [← hzlen, hw1.1]; rfl
    have htake : l.take (i.val + 1) = l.take i.val ++ [l.get ⟨i.val, hi'⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi']; rfl
    have hvl : (alloc.vec.Vec.len s.values).val = m.values.length := by simp [← h.values.1]
    generalize l.get ⟨i.val, hi'⟩ = z at hz hw1 hb1 htake hzlen
    step as ⟨i1, ei1⟩
    rw [massert, if_pos (UScalar.eq_of_val_eq (by rw [ei1, hwl])), bind_tc_ok]
    step with reads_shown_spec bb z.2 hb1 len hw hl32 as ⟨o1, eo1⟩
    have hany : (l.take (i.val + 1)).any (waitsIn m len.val) = ((l.take i.val).any (waitsIn m len.val) || waitsIn m len.val z) := by
      rw [htake, List.any_append]; simp
    have h2' : w = (l.take i.val).any (waitsIn m len.val) := h2
    have key : ∀ (w2 : Bool) (mo2 : Option Usize), (∀ x, mo2 = some x → x.val < m.count) →
        (w2 = true ↔ (w = true ∨ ∃ e ∈ z.2.reads len.val, m.values.length ≤ e)) →
        (if w2 = true then ok (ControlFlow.cont (it', s, true, mo2)) else do
            let waits2 ← s.waits wires
            ok (ControlFlow.cont (it', s, waits2, mo2)) :
          Result (ControlFlow (core.ops.range.Range Usize × program.Program × Bool × Option Usize) (program.Program × Bool × Option Usize)))
          ⦃ r => ∃ s', r = ControlFlow.cont (it', s') ∧ s'.1 = s ∧ s'.2.1 = (List.take (i.val + 1) l).any (waitsIn m len.val) ∧
            ∀ (x : Usize), s'.2.2 = some x → x.val < m.count ⦄ := by
      intro w2 mo2 hmo hw2
      split
      · next e2 =>
        refine ⟨(s, true, mo2), rfl, rfl, ?_, hmo⟩
        show true = _
        rw [hany, ← h2']
        rcases hw2.1 e2 with e3 | ⟨e, he, hle⟩
        · rw [e3, Bool.true_or]
        · have : waitsIn m len.val z = true := by simp only [waitsIn, decide_eq_true_eq]; exact .inl ⟨e, he, hle⟩
          rw [this, Bool.or_true]
      · next e2 =>
        have hw3 : w = false := by
          cases hww : w
          · rfl
          · exact absurd (hw2.2 (.inl hww)) e2
        have hr3 : ¬ ∃ e ∈ z.2.reads len.val, m.values.length ≤ e := fun x => e2 (hw2.2 (.inr x))
        step with waits_spec h hw1 hz.2.1 as ⟨b2, eb2⟩
        refine ⟨(s, b2, mo2), rfl, rfl, ?_, hmo⟩
        rw [hany, ← h2', hw3, eb2]
        simp only [waitsIn, Bool.false_or]; simp
        exact fun x hx hle => absurd ⟨x, hx, hle⟩ hr3
    rcases o1 with _ | last
    · have hr : z.2.reads len.val = none := by simpa using eo1.symm
      dsimp only; simp only [bind_tc_ok]
      exact key w mo h3 (by simp [hr])
    · have hr : z.2.reads len.val = some last.val := by simpa using eo1.symm
      have hlc : last.val < m.count := hz.2.2 _ (by rw [hzlen]; exact hr)
      dsimp only
      have hwv : (if last ≥ alloc.vec.Vec.len s.values then ok true else ok w : Result Bool) =
          ok (w || decide (m.values.length ≤ last.val)) := by
        split
        · next hge => have : m.values.length ≤ last.val := by have : (alloc.vec.Vec.len s.values).val ≤ last.val := hge; omega
                      simp [this]
        · next hge => have : ¬ m.values.length ≤ last.val := by have : ¬ (alloc.vec.Vec.len s.values).val ≤ last.val := hge; omega
                      simp [this]
      rw [hwv]; simp only [bind_tc_ok]
      have hw2 : (w || decide (m.values.length ≤ last.val)) = true ↔ (w = true ∨ ∃ e ∈ z.2.reads len.val, m.values.length ≤ e) := by
        simp [hr]
      rcases mo with _ | most2
      · dsimp only; simp only [bind_tc_ok]
        exact key _ (some last) (fun x hx => by cases hx; exact hlc) hw2
      · dsimp only
        by_cases hm2 : most2 ≥ last
        · rw [if_pos hm2]; simp only [bind_tc_ok]
          exact key _ (some most2) (fun x hx => by cases hx; exact h3 _ rfl) hw2
        · rw [if_neg hm2]; simp only [bind_tc_ok]
          exact key _ (some last) (fun x hx => by cases hx; exact hlc) hw2
  · rintro it ⟨s, w, mo⟩ e ⟨h1, h2, h3⟩
    unfold Program.lanes_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨(s, w, mo), rfl, h1, by rw [h2, List.take_of_length_le (by omega)], h3⟩

end Refine.MoulinMajorityFull.Prog.Node
