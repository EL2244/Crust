import Refine.GyreHelped.Proof.Clauses
/-! # The public test decides the four clauses -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open Refine.Mldsa (Poly SignedPoly Red AllRed AllUnder Under rq ri si r2 vq vi v2 centre1 norm1 IsMatrix)
open Fips204.Ntt (ntt intt elt)

theorem fin_forall {n : ℕ} {p : ℕ → Prop} {r : Fin n → Prop} (h : ∀ k : Fin n, p k ↔ r k) : (∀ j < n, p j) ↔ ∀ k, r k :=
  ⟨fun g k => (h k).1 (g k k.isLt), fun g j hj => (h ⟨j, hj⟩).2 (g _)⟩
theorem fin_card {n : ℕ} {p : ℕ → Prop} {r : Fin n → Prop} (h : ∀ k : Fin n, p k ↔ r k) : #{j ∈ range n | p j} = #{k | r k} := by
  rw [card_filter, card_filter, ← Fin.sum_univ_eq_sum_range fun j => if p j then 1 else 0]
  exact sum_congr rfl fun k _ => if_congr (h k) rfl rfl

theorem test_spec (d w1 psi psi' : Slice U32) (e : Slice I32) : public_test.test d w1 psi psi' e ⦃ b => b = true ↔
    ((d.val.length = 1536 ∧ w1.val.length = 1536 ∧ psi.val.length = 1280 ∧ psi'.val.length = 1536 ∧ e.val.length = 1536) ∧
    (∀ j < 1536, d.val[j]!.val < 1024 ∧ w1.val[j]!.val < 16 ∧ psi'.val[j]!.val < q ∧ |e.val[j]!.val| < 261888) ∧
    ∀ j < 1280, psi.val[j]!.val < q) ∧
    (∀ j < 1536, T1 d.val[j]!.val psi'.val[j]!.val) ∧ (∀ j < 1536, T2 psi'.val[j]!.val w1.val[j]!.val) ∧
    #{j ∈ range 1536 | T3 psi'.val[j]!.val w1.val[j]!.val e.val[j]!.val} ≤ 55 ∧
    ∀ j < 1280, 8 * 196 ≤ psi.val[j]!.val ∧ psi.val[j]!.val < q - 8 * 196 ⦄ := by
  unfold public_test.test
  refine spec_bind (well_formed_spec d w1 psi psi' e) fun b hb => ?_
  refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨nofun, fun h => absurd (hb.2 h.1) c⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := (hb.1 c).1
  refine spec_bind (clauses_spec d w1 psi psi' e l1 l2 l3 l4 l5) fun x ⟨t1, t2, t3, t4, hx, g1, g2, g3, g4⟩ => ?_
  rw [and_iff_right (hb.1 c), ← g1, ← g2, ← g3, ← g4]
  refine spec_bind (Mldsa.read_spec x 0#usize (by simp)) fun b1 e1 => ?_
  obtain rfl : b1 = t1 := by rw [e1, hx]; rfl
  refine ite_spec (fun c1 => spec_bind (Mldsa.read_spec x 1#usize (by simp)) fun b2 e2 => ?_) fun c1 =>
    (spec_ok _).2 ⟨nofun, fun h => absurd h.1 c1⟩
  obtain rfl : b2 = t2 := by rw [e2, hx]; rfl
  refine ite_spec (fun c2 => spec_bind (Mldsa.read_spec x 2#usize (by simp)) fun b3 e3 => ?_) fun c2 =>
    (spec_ok _).2 ⟨nofun, fun h => absurd h.2.1 c2⟩
  obtain rfl : b3 = t3 := by rw [e3, hx]; rfl
  refine ite_spec (fun c3 => spec_mono (Mldsa.read_spec x 3#usize (by simp)) fun b4 e4 => ?_) fun c3 =>
    (spec_ok _).2 ⟨nofun, fun h => absurd h.2.2.1 c3⟩
  obtain rfl : b4 = t4 := by rw [e4, hx]; rfl
  exact ⟨fun h => ⟨c1, c2, c3, h⟩, fun h => h.2.2.2⟩

theorem clauses_iff {dLow w1 psi psi' : List U32} {ct0 : List I32} {d : Vec 6 Fq} {v : Gyre.Online.View} {e : Vec 6 ℤ}
    (hd : Holds dLow (ofFn d)) (h : ∀ k, (d k).val < 1024) (hw : nats w1 = ofFn fun k => (v.1 k).val) (hp : Holds psi (ofFn v.2.1))
    (hp' : Holds psi' (ofFn v.2.2)) (he : IntsAre ct0 e) :
    ((∀ j < 1536, T1 dLow[j]!.val psi'[j]!.val) ∧ (∀ j < 1536, T2 psi'[j]!.val w1[j]!.val) ∧
      #{j ∈ range 1536 | T3 psi'[j]!.val w1[j]!.val ct0[j]!.val} ≤ 55 ∧
      ∀ j < 1280, 8 * 196 ≤ psi[j]!.val ∧ psi[j]!.val < q - 8 * 196) ↔ Clauses d e v := by
  refine and_congr (fin_forall (n := 6 * 256) fun k => ?_) (and_congr (fin_forall (n := 6 * 256) fun k => ?_)
    (and_congr ?_ (fin_forall (n := 5 * 256) fun k => ?_)))
  · rw [T1, hd.ofFn_get k, hp'.ofFn_get k, offset_eq, Nat.mod_eq_of_lt (h k)]
  · rw [T2, hp'.ofFn_get k, (nats_get hw).2 k]
  · rw [fin_card (n := 6 * 256) fun k => by rw [T3, hp'.ofFn_get k, (nats_get hw).2 k, (ints_get he).2 k]]
    exact Iff.of_eq (by congr!)
  · rw [hp.ofFn_get k]

theorem test_iff (dLow w1 psi psi' : Slice U32) (ct0 : Slice I32) :
    public_test.test dLow w1 psi psi' ct0 ⦃ b => b = true ↔ ∃ (d : Vec 6 Fq) (v : Gyre.Online.View) (e : Vec 6 ℤ),
      Holds dLow.val (ofFn d) ∧ (∀ k, (d k).val < 1024) ∧ nats w1.val = ofFn (fun k => (v.1 k).val) ∧ Holds psi.val (ofFn v.2.1) ∧
      Holds psi'.val (ofFn v.2.2) ∧ IntsAre ct0.val e ∧ (∀ k, |e k| < 261888) ∧ Clauses d e v ⦄ := by
  refine spec_mono (test_spec dLow w1 psi psi' ct0) fun b hb => hb.trans ⟨fun ⟨⟨⟨l1, l2, l3, l4, l5⟩, g1, g2⟩, g3⟩ => ?_, ?_⟩
  · have a1 : Holds dLow.val (ofFn fun k : Fin (6 * 256) => (dLow.val[k.val]!.val : Fq)) :=
      holds_ofFn l1 fun k => is_of_lt ((g1 k k.isLt).1.trans (by decide))
    have a2 (k : Fin (6 * 256)) : (dLow.val[k.val]!.val : Fq).val < 1024 := by
      rw [← a1.ofFn_get k]; exact (g1 k k.isLt).1
    have a3 : nats w1.val = ofFn fun k : Fin (6 * 256) => (w1.val[k.val]!.val : ZMod 16).val :=
      nats_ofFn l2 fun k => (ZMod.val_cast_of_lt (g1 k k.isLt).2.1).symm
    have a4 : Holds psi.val (ofFn fun k : Fin (5 * 256) => (psi.val[k.val]!.val : Fq)) :=
      holds_ofFn l3 fun k => is_of_lt (g2 k k.isLt)
    have a5 : Holds psi'.val (ofFn fun k : Fin (6 * 256) => (psi'.val[k.val]!.val : Fq)) :=
      holds_ofFn l4 fun k => is_of_lt (g1 k k.isLt).2.2.1
    have a6 : IntsAre ct0.val fun k : Fin (6 * 256) => ct0.val[k.val]!.val := ints_ofFn l5 fun _ => rfl
    exact ⟨_, (_, _, _), _, a1, a2, a3, a4, a5, a6, fun k => (g1 k k.isLt).2.2.2, (clauses_iff (v := (_, _, _)) a1 a2 a3 a4 a5 a6).1 g3⟩
  · rintro ⟨d, v, e, a1, a2, a3, a4, a5, a6, a7, a8⟩
    refine ⟨⟨⟨a1.len, (nats_get a3).1, a4.len, a5.len, a6.length⟩, fun j hj => ?_, fun j hj => (a4.ofFn_get ⟨j, hj⟩).lt⟩,
      (clauses_iff a1 a2 a3 a4 a5 a6).2 a8⟩
    refine ⟨?_, ?_, (a5.ofFn_get ⟨j, hj⟩).lt, ?_⟩
    · rw [a1.ofFn_get ⟨j, hj⟩]; exact a2 _
    · rw [(nats_get a3).2 ⟨j, hj⟩]; exact ZMod.val_lt _
    · rw [(ints_get a6).2 ⟨j, hj⟩]; exact a7 _

theorem tests : Tests := by
  refine fun dLow w1 psi psi' ct0 => ⟨fun d v t o a1 a2 a3 a4 a5 a6 => ?_, test_iff _ _ _ _ _⟩
  refine spec_mono (test_spec dLow w1 psi psi' ct0) fun b hb => ?_
  have small (k) : |scale (sampleInBall o) (low t) k| < 261888 := by
    have := size_le_iff.1 (size_ball o (low_size t)) k
    rw [Int.abs_eq_natAbs]; omega
  rw [clauses_iff a1 a2 a3 a4 a5 a6, and_iff_right ⟨⟨a1.len, (nats_get a3).1, a4.len, a5.len, a6.length⟩, fun j hj =>
    ⟨by rw [a1.ofFn_get ⟨j, hj⟩]; exact a2 _, by rw [(nats_get a3).2 ⟨j, hj⟩]; exact ZMod.val_lt _, (a5.ofFn_get ⟨j, hj⟩).lt,
      by rw [(ints_get a6).2 ⟨j, hj⟩]; exact small _⟩, fun j hj => (a4.ofFn_get ⟨j, hj⟩).lt⟩] at hb
  exact Bool.eq_iff_iff.2 (hb.trans decide_eq_true_iff.symm)
end Refine.GyreHelped
