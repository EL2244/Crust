import Refine.SeedEngine.Statement.ShortParts
import Refine.SeedEngine.Proof.Run.Tells
import Refine.SeedEngine.Proof.Short
/-! # A run: tested wires times blinds, modulo p -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof

theorem Verdict.blinds_spec (f : Folds) (s : Usize) (hs : s.val < 1 + f.further.val.length) :
    run.blinds f s ⦃ w => w ∈ f.blinds :: f.further.val ∧ w.val = (nats (f.blinds :: f.further.val))[s.val]! ⦄ := by
  unfold run.blinds
  split <;> rename_i e
  · simp [e, nats]
  · have : s.val ≠ 0 := fun c => e (UScalar.eq_of_val_eq c)
    step as ⟨i, hi⟩
    step as ⟨w, hw⟩
    obtain ⟨n, e⟩ : ∃ n, s.val = n + 1 := ⟨i.val, by omega⟩
    obtain rfl : i.val = n := by omega
    have : i.val < f.further.val.length := by omega
    simp [hw, e, nats, this]

theorem After.blindsShort_holds : BlindsShort := by
  intro W r f t a w b c v n me hn hf hv ha rt lt B
  have um := umax W
  unfold run.Run.blinded_p
  step as ⟨m, hm⟩
  have hm : m.val = 1 + f.further.val.length := by simpa using hm
  rw [← hm]
  let g (s : ℕ) : P26 := dot (((elsP (b s).val).drop (n * v)).take n) (((elsP t.val).drop (n * s)).take n) *
    inP (weight pointS (-s) w.panel.val r.me.val)
  apply spec_bind (Pₘ := fun z => IsP26 z (∑ s ∈ Finset.range m.val, g s))
  · unfold run.Run.blinded_p_loop
    refine index_loop _ (fun j z => IsP26 z (∑ s ∈ Finset.range j, g s)) _ _ _ _ (by simp) (by simpa using isP26_zero) ?_ ?_
    · intro s it it' z hs e I
      simp only [run.Run.blinded_p_loop.body, e, bind_tc_ok]
      refine spec_bind (Verdict.blinds_spec f s (by omega)) fun u ⟨_, u2⟩ => ?_
      obtain ⟨b1, b2, b3⟩ := B s.val (by omega)
      rw [← u2] at b1
      obtain ⟨lu, eu⟩ := List.getElem?_eq_some_iff.1 b1
      step as ⟨d, hd⟩
      have ed : d = .P (b s.val) := by rw [hd, ← eu]
      subst ed
      simp only [store.Data.p, bind_tc_ok]
      have := Nat.mul_le_mul_left n (show v + 1 ≤ c from hv)
      have := Nat.mul_le_mul_left n (show s.val + 1 ≤ 1 + f.further.val.length by omega)
      have := Nat.mul_le_mul hn (show s.val + 1 ≤ 16 by omega)
      have := (b s.val).property
      have dv := deref_val (b s.val)
      rw [Nat.mul_succ] at *
      step as ⟨i1, h1⟩
      step as ⟨p, hp⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      have e3 : n * i3.val = n * s.val + n := by rw [h3]; rfl
      step as ⟨i4, h4⟩
      step as ⟨q, hq⟩
      have ep : p.val = ((b s.val).val.drop (n * v)).take n := by rw [hp, List.slice, dv, h1, ha, Nat.add_sub_cancel_left]
      have eq : q.val = (t.val.drop (n * s.val)).take n := by rw [hq, List.slice, h2, h4, e3, Nat.add_sub_cancel_left]
      step with fp.P.dot_spec p q (fun z hz => b2 z (List.mem_of_mem_drop (List.mem_of_mem_take (ep ▸ hz))))
        (fun z hz => rt z (List.mem_of_mem_drop (List.mem_of_mem_take (eq ▸ hz)))) (by simp [ep, eq]; omega) as ⟨y1, k1⟩
      step with fp.lagrange_at_spec w.panel r.me s me (by omega) as ⟨y, hy⟩
      step with fp.P.scale_spec y1 y k1.1 hy.1 as ⟨y2, k2⟩
      step with fp.P.plus_spec z y2 I.1 k2.1 as ⟨y3, k3⟩
      refine ⟨_, rfl, k3.1, ?_⟩
      rw [Finset.sum_range_succ, k3.2, I.2, k2.2, k1.2, hy.2, ep, eq]
      simp only [g, elsP, List.map_drop, List.map_take]
    · intro it it' z e I
      simp only [run.Run.blinded_p_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  intro z hz
  simp only [lift, bind_tc_ok]
  step with toVec_spec core.clone.CloneU32 (fun _ => rfl) as ⟨o, ho⟩
  refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => (spec_ok _).2 ⟨o, rfl, ?_⟩
  · show fp.P.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄
    simp [fp.P.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]
  · rw [← hz.2, faithfulP_holds z hz.1, ho]; simp

theorem Verdict.isPart_one {y : alloc.vec.Vec U32} {z : P26} (e : nats y.val = pCoeffs z) : IsPart .P26 1 (.Short y) (.p26 [z]) := by
  obtain ⟨a, b, c⟩ := pCoeffs_spec z
  refine ⟨by rw [← nats_length, e, a], fun u hu => b _ (e ▸ List.mem_map_of_mem hu), ?_⟩
  simp [pList, e, List.take_of_length_le a.le, c]
theorem Verdict.dot_take {R : Type} [CommRing R] (a b : List R) (n : ℕ) : dot (a.take n) (b.take n) = dot a (b.take n) := by
  induction a generalizing b n with
  | nil => simp [dot]
  | cons u a ih => cases b <;> cases n <;> simp_all [dot]
/-- blinded_p on a memory in which the blinds stand, for c targets. -/
theorem Verdict.blinded_p_at (W : Words64) {P : Plan} {m : Mem} (r : run.Run) (S : Stands P r.store m) (f : Folds) (t : Slice fp.P) (a : Usize)
    (w : terms.Weight) {c v : ℕ} (me : r.me.val < 32) (hn : f.tested.val ≤ 3) (hf : f.further.val.length < 16) (hv : v < c)
    (ha : a.val = f.tested.val * v) (rt : RedPs t.val) (hl : t.val.length = f.tested.val * (1 + f.further.val.length))
    (B : ∀ b ∈ f.blinds :: f.further.val, IsWire P b.val .P26 (f.tested.val * c) ∧ (m.points b.val).There) :
    run.Run.blinded_p r f t a w ⦃ p => IsPart .P26 1 p (.p26 [∑ s ∈ Finset.range (1 + f.further.val.length),
      dot ((m.points (nats (f.blinds :: f.further.val))[s]!).ts.drop (f.tested.val * v)) (((elsP t.val).drop (f.tested.val * s)).take f.tested.val) *
        inP (weight pointS (-s) w.panel.val r.me.val)]) ⦄ := by
  have each : ∀ s, ∃ b : alloc.vec.Vec fp.P, s ≤ f.further.val.length →
      (r.store.points.val[(nats (f.blinds :: f.further.val))[s]!]? = some (.P b) ∧ RedPs b.val ∧ b.val.length = f.tested.val * c) ∧
        (m.points (nats (f.blinds :: f.further.val))[s]!).ts = elsP b.val := fun s => by
    by_cases hs : s ≤ f.further.val.length
    swap
    · exact ⟨.new _, fun k => (hs k).elim⟩
    have ls : s < (f.blinds :: f.further.val).length := by simpa using Nat.lt_succ_of_le hs
    rw [show (nats (f.blinds :: f.further.val))[s]! = ((f.blinds :: f.further.val)[s]).val by rw [Residue.nats_get, getElem!_pos (f.blinds :: f.further.val) s ls]]
    obtain ⟨⟨i1, i2, i3⟩, t⟩ := B _ (List.getElem_mem ls)
    have lt := S.points.1 ▸ i1
    have hd := S.points.2 _ lt
    rw [i2, i3] at hd
    obtain ⟨b, e1, e2, e3, e4⟩ := hd.p26 t
    exact ⟨b, fun _ => ⟨⟨by rw [List.getElem?_eq_getElem lt, e1], e4, e3⟩, by rw [e2]; rfl⟩⟩
  choose b hb using each
  refine spec_mono (After.blindsShort_holds W r f t a w b c v me hn hf hv ha rt hl fun s hs => (hb s hs).1) ?_
  rintro _ ⟨y, rfl, e⟩
  refine Verdict.isPart_one (e.trans (congrArg _ (Finset.sum_congr rfl fun s hs => ?_)))
  rw [(hb s (by have := Finset.mem_range.1 hs; omega)).2, Verdict.dot_take]

end Refine.SeedEngine.Batch.Proof
