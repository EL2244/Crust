import Selection.Proof.Single.ToyWins
/-! The simulators of the small scheme. -/
namespace Selection.Single
open Faest Scheme Toy
open Faest.Prog hiding pure bind

theorem expect_vec_congr {α} {p q : P0 α} (H : ∀ f, p.expect f = q.expect f) (m : Nat) (f) :
    (vec p m).expect f = (vec q m).expect f := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [vec, expect_bind, H, ih]

theorem ev_vec' {S : Scheme} {α} (f : S.Others) (p : Prog S.O α) (m : Nat) : ev f (vec p m) = vec (ev f p) m :=
  lift_vec ..

variable {lam h k d γ : Nat}
local notation "𝓢" => scheme lam h k d γ

theorem isUnif_element : IsUnif (element lam) := fun f => by
  rw [element, bind_eq, expect_bind, expect_bits]
  exact avg_bij GF.mk (fun _ _ e => by cases e; rfl) (fun b => ⟨b.val, rfl⟩) f

theorem expect_draw {α} (f : (𝓢).Others) (g : GF lam → Vector (GF lam) k → Prog (𝓢).O α) (F : α → Rat) :
    (ev f ((element lam).bind fun r => (vec (element lam) k).bind (g r))).expect F =
      avg fun r => avg fun a => (ev f (g r a)).expect F := by
  rw [ev_bind, expect_bind]
  refine (isUnif_element _).trans (avg_congr fun r => ?_)
  rw [ev_bind, expect_bind, ev_vec']
  exact isUnif_element.vec k _

theorem expect_real (f : (𝓢).Others) (w : Vector (GF lam) 1) (ch : BitVec h) (F : (𝓢).Triple → Rat) :
    (ev f ((𝓢).realTriple () w (some ch))).expect F =
      avg fun r => avg fun a => F (f (.mk 0 r), a, [r + embed lam ch * w[0]]) := by
  rw [realTriple, bind_eq, ev_bind, expect_bind]
  refine (expect_draw ..).trans (avg_congr fun r => avg_congr fun a => ?_)
  rw [← phi_some (k := k) (d := d) (γ := γ)]; rfl

theorem expect_sim (f : (𝓢).Others) (ch) (F : (𝓢).Triple → Rat) : (ev f (sim () ch)).expect F =
    avg fun z => avg fun a => F (f (.mk (ch.getD 0) z), a, ch.elim [] fun _ => [z]) := expect_draw ..

theorem expect_farSim (f : (𝓢).Others) (ch) (F : (𝓢).Triple → Rat) : (ev f (farSim () ch)).expect F =
    avg fun pub => avg fun a => F (pub, a, [0]) := expect_draw ..

theorem real_eq_sim (w : GF lam) (E : GF lam → GF lam) (ch : BitVec h) (F : (𝓢).Triple → Rat) :
    (ev (world w E) ((𝓢).realTriple () #v[w] (some ch))).expect F = (ev (world w E) (sim () (some ch))).expect F := by
  rw [expect_real, expect_sim]
  refine .trans ?_ (avg_inj (· + embed lam ch * w) (fun a b e => by
    simpa only [GF.add_assoc, GF.add_self, GF.add_zero] using congrArg (· + embed lam ch * w) e) _)
  exact avg_congr fun r => avg_congr fun a =>
    congrArg (fun p => F (p, a, [r + embed lam ch * w])) (world_mk ..).symm

theorem unpredictable {f : (𝓢).Others} {sim : (𝓢).Simulator}
    (H : ∀ ch, ∃ (pub : GF lam → GF lam) (z : GF lam → List (GF lam)), ∀ F : (𝓢).Triple → Rat,
      (ev f (sim () ch)).expect F = avg fun r => avg fun a => F (pub r, a, z r)) :
    (𝓢).Unpredictable f sim (1 / 2 ^ (k * lam)) := by
  intro pk ch pub a
  obtain ⟨p, z, H⟩ := H ch
  simp only [probOthers_eq, bind_eq, ev_bind, expect_bind, H]
  rw [← avg_mul_left]
  refine avg_mono fun r => Rat.le_iff_lt_or_eq.2 (.inr ?_)
  simp only [ev, pure_eq, lift_pure, expect_pure, decide_eq_true_eq, ind_and]
  rw [avg_mul_left, avg_ind_eq, avg_const, card_vector, card_gf, ← Nat.pow_mul, Nat.mul_comm lam, Rat.mul_comm]
  simp

/-- One session with a uniform row. -/
def toySession (t : Option (BitVec h) → Prog (𝓢).O (𝓢).Triple) : Prog (𝓢).O (𝓢).Session :=
  (vec (bits h) 1).bind fun R => (t (some R[0])).bind fun x => .pure (R, x)

theorem prob_zkGame (w : GF lam) (E : GF lam → GF lam) (t n) (D : (𝓢).Distinguisher) :
    (𝓢).probOthers (world w E) ((𝓢).zkGame t n D) =
      (vec (ev (world w E) (toySession (t () #v[w]))) n).expect fun l =>
        (ev (world w E) (D () l.toList)).expect fun b => ind (b = true) := by
  rw [probOthers_eq, ← expect_bind, ← ev_vec', ← ev_bind]; rfl

theorem expect_session (f : (𝓢).Others) (t) (F : (𝓢).Session → Rat) : (ev f (toySession t)).expect F =
    avg fun R : Vector (BitVec h) 1 => (ev f (t (some R[0]))).expect fun x => F (R, x) := by
  simp only [toySession, ev_bind, expect_bind, ev_vec']
  exact (isUnif_bits h).vec 1 _

theorem toyHypotheses : ToyHypotheses := by
  intro lam h k d γ w E
  refine ⟨unpredictable fun ch => ⟨_, _, expect_sim _ ch⟩, fun n D => ?_, fun _ _ _ _ => rfl⟩
  rw [advZk, prob_zkGame, prob_zkGame, expect_vec_congr (q := ev _ (toySession (sim ()))), Rat.sub_self]
  intro F
  rw [expect_session, expect_session]
  exact avg_congr fun R => real_eq_sim ..

theorem toyFarSimulator : ToyFarSimulator := by
  intro lam h k d γ w E
  refine ⟨unpredictable fun ch => ⟨id, _, expect_farSim _ ch⟩, ?_⟩
  rw [advZk, prob_zkGame, prob_zkGame]
  simp only [vec, pure_bind', expect_bind, expect_pure, expect_session, expect_farSim]
  congr 1
  · refine (avg_congr fun R => (expect_real ..).trans ?_).trans (avg_const 1)
    refine (avg_congr fun r => ?_).trans (avg_const 1)
    refine (avg_congr fun a => ?_).trans (avg_const 1)
    exact ind_true (decide_eq_true (world_mk ..))
  · refine (avg_congr fun R => ?_).trans (avg_const _)
    refine (avg_congr fun pub => ?_).trans ((avg_ind_eq (E ((0 : GF lam) + embed lam R[0] * w))).trans (by simp))
    refine (avg_congr fun a => ?_).trans (avg_const _)
    exact ind_congr (decide_eq_true_iff.trans eq_comm)

end Selection.Single
