import Refine.GraupelKeygen.Proof.Program.LateTests
import Refine.MoulinUnaided.Proof.Program.Placed
/-! # The two tests: the masked values -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program.Late
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
variable {R : Prog.Run} {p p' : program.Program} {ls ms : List Line} {h c c' d n k : ℕ} {u : program.Wires} {X : ℕ → Val}
  {kt : graupel_keygen.program.Tests}
variable [graupel_keygen.Ext] (s : St R p ls h c)
include s
theorem test_masked (a : Each R p kt.candidates.val 6 44 (bitOf R.vals)) (ra : ∀ j < 6, Rdys p kt.candidates.val[j]!) {x : program.Wires}
    (hx : Has R p x 2 (tested R.vals)) (rx : Rdys p x) (at' : kt.in_range.first.val = Line.good.start)
    (back : Line.good.start + 6 ≤ shown.length + h) (hp : ls ++ [.masked] <+: order) (hc : c + 2 ^ 16 < 2 ^ 31) :
    kt.open_masked p x ⦃ y => if (∀ c < 6, told R.vals .good c = 0 ∨ told R.vals .good c = 1) ∧ 2 ≤ (goods R.vals).length then
      y.1 = .Ok () ∧ Go R p y.2.2 ls [.masked] h c (2 ^ 16) ∧ ∃ ch o, y.2.1 = { kt with chosen := ch, masked := o } ∧
        nats ch.val = [chosen R.vals 0, chosen R.vals 1] ∧ chosen R.vals 0 < 6 ∧ chosen R.vals 1 < 6 ∧ o.first.val = Line.masked.start
      else y.1 = .Err (if ∀ c < 6, told R.vals .good c = 0 ∨ told R.vals .good c = 1 then .FewCandidates else .OpenedValue) ⦄ := by
  unfold graupel_keygen.program.Tests.open_masked
  refine spec_bind (opened_run_spec s.good.toFormed (by rw [six, at', s.heard]; exact back)) fun r0 hr0 => ?_
  refine spec_bind (Wire.to_vec_spec' _ (fun _ => rfl) r0) fun r e => ?_
  have hr : Fps r.deref.val 6 (told R.vals .good) := by
    rw [six, at'] at hr0
    rw [show r.deref.val = r0.val by simpa using e]; exact hr0
  refine spec_bind (first_one_spec hr _ _) ?_
  rintro ⟨f, b⟩ ⟨b1, f1, f2, f3⟩
  dsimp only at b1 f1 f2 f3
  step as ⟨i, hi⟩
  refine spec_bind (first_one_spec hr _ _) ?_
  rintro ⟨t, b'⟩ ⟨b2, t1, t2, t3⟩
  dsimp only at b2 t1 t2 t3
  have bits : b' = true ↔ ∀ c < 6, told R.vals .good c = 0 ∨ told R.vals .good c = 1 := by
    rw [b2, b1]; exact ⟨fun z => z.2, fun z => ⟨⟨rfl, z⟩, z⟩⟩
  have two := two_first (fun c => decide (told R.vals .good c.val = 1)) ⟨f, by omega⟩ ⟨t, by omega⟩
    (fun j e => by have := (f2 (by simp at e; omega)).2; rw [← show j.val = f.val from e] at this; simpa using this)
    (fun j e => by simpa using f3 j (by simp) e)
    (fun j e => by
      have := t2 (by simp at e; omega); rw [← show j.val = t.val from e] at this
      exact ⟨by show f.val < t.val; simp at e; omega, by simpa using this.2⟩)
    (fun j e e' => by simpa using t3 j (by simp at e; omega) e')
  rw [← goods_eq] at two
  refine spec_bind (show gadgets.formed b' ⦃ r => r = if b' then .Ok () else .Err .OpenedValue ⦄ by
    rw [formed_spec]; exact spec.ret rfl) ?_
  rintro _ rfl
  cases b'
  · have no := mt bits.2 (by simp)
    simp only [if_neg (fun z : _ ∧ _ => no z.1), if_neg no]
    refine spec_bind (branch_err error.Abort.OpenedValue) ?_
    rintro _ rfl
    exact spec_bind (residual_err _) fun _ e => spec.ret e
  have all := bits.1 rfl
  refine spec_bind (branch_ok ()) ?_
  rintro _ rfl
  have k6 := six
  by_cases few : t ≥ graupel_keygen.program.CANDIDATES
  · rw [if_pos (Fin.ext (show t.val = 6 by scalar_tac))] at two
    simp only [if_pos few, if_neg (fun z : _ ∧ _ => absurd z.2 (not_le.2 two)), if_pos all]
    exact spec.ret rfl
  have t6 : t.val < 6 := by scalar_tac
  rw [if_neg fun z => absurd (congrArg Fin.val z) t6.ne] at two
  have f6 : f.val < 6 := by have := (t2 t6).1; omega
  have e0 : chosen R.vals 0 = f.val := two.2.1
  have e1 : chosen R.vals 1 = t.val := two.2.2
  simp only [if_neg few, if_pos (And.intro all two.1)]
  have num {p1 c1} (s1 : St R p1 ls h c1) (l : Later R p p1) {j : Usize} (hj : j.val < 6) (hc : c1 + 2 ^ 8 < 2 ^ 31) :
      gadgets.numbers p1 kt.candidates.val[j.val]! graupel_keygen.program.CANDIDATE_BITS ⦃ y => Go R p1 y.2 ls [] h c1 (2 ^ 8) ∧
        Rdys y.2 y.1 ∧ Has R y.2 y.1 1 fun _ => ∑ b ∈ range 44, (2 : Fp) ^ b • bitOf R.vals j b ⦄ :=
    spec_mono (numbers_spec s1.good ((a.2 j hj).mono l) ((ra j hj).mono (a.2 j hj).valid l) cand_bits (s1.room hc))
      fun z ⟨q, r, m⟩ => ⟨s1.quiet q, r, m⟩
  refine spec_bind (vec_read _ (by rw [a.1]; exact f6)) ?_
  rintro _ rfl
  refine spec_bind (num s (.refl R p) f6 (by omega)) ?_
  rintro ⟨r0, p1⟩ ⟨g1, q0, h0⟩
  refine spec_bind (vec_read _ (by rw [a.1]; exact t6)) ?_
  rintro _ rfl
  refine spec_bind (num g1.st0 g1.later t6 (by omega)) ?_
  rintro ⟨r1, p2⟩ ⟨g2, q1, h1⟩
  step as ⟨sl, hsl⟩
  have es : sl.val = [r0, r1] := by simp [hsl]
  refine spec_bind (concat_each g2.st0.good (n := 2) (len := 1)
    (Z := fun k _ => ∑ b ∈ range 44, (2 : Fp) ^ b • bitOf R.vals (chosen R.vals k) b) ⟨by rw [es]; rfl, fun j hj => ?_⟩
    (g2.st0.room (by omega))) ?_
  · rw [es]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · beta_reduce; rw [e0]; exact h0.mono g2.later
    · beta_reduce; rw [e1]; exact h1
  rintro ⟨r2, p3⟩ ⟨q3, h2, q2⟩
  have g3 := g2.st0.quiet q3
  have l3 := (g1.later.trans g2.later).trans g3.later
  refine spec_bind (combine_spec g3.st0.good (hx.mono l3) h2 fp_one fp_one (g3.st0.room (by omega))) ?_
  rintro ⟨mk, p4⟩ ⟨q4, h4, r4⟩
  have g4 := g3.st0.quiet q4
  refine spec_bind (show_line g4.st0 hp (fun _ => rfl) (h4.congr fun i _ => by simp only [value, one_smul, Nat.div_one])
    (r4 (rx.mono hx.valid l3) (q2 fun z hz => ?_)) (by simp only [Line.len]; omega)) ?_
  · rw [es] at hz
    rcases List.mem_pair.1 hz with rfl | rfl
    exacts [q0.mono h0.valid g2.later, q1]
  rintro ⟨o, p5⟩ ⟨g5, o1, -⟩
  exact spec.ret ⟨rfl, go ((l3.trans g4.later).trans g5.later) g5.st (by simp only [Line.len]; omega), _, o, rfl,
    by rw [e0, e1]; rfl, e0 ▸ f6, e1 ▸ t6, o1⟩
omit s in
theorem caps_spec {i : Usize} (hi : i.val < 2) {β : Type} {f : U64 → Result β} {Q : β → Prop}
    (k : ∀ x : U64, x.val = cap i.val → f x ⦃ Q ⦄) :
    (do let a ← graupel_keygen.program.CAPS; let x ← Array.index_usize a i; f x) ⦃ Q ⦄ := by
  unfold graupel_keygen.program.CAPS
  simp only [bind_assoc, bind_tc_ok]
  step as ⟨y, hy⟩
  step as ⟨x, hx⟩
  refine k x ?_
  rw [hx]
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with e | e <;> simp [e, cap, hy]
end Refine.GraupelKeygen.Program.Late
