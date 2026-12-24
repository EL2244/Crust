import Refine.SeedEngineFirm.Proof.Mirror.Base
import Refine.SeedEngineFirm.Proof.Tally
import Refine.SeedEngine.Proof.After.InRange
/-! # What a caller gives and reads -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.mirror (Mirror)
namespace Mirror
variable {M : Mirror} {g : Glass}

theorem given_eq (h : IsMirror M g) {w : Usize} (hw : w.val < g.plan.nodes.val.length) (e : (node g.plan w.val).op = .Given) (ring : Ring) :
    firm.mirror.Mirror.given M w ring = ok (decide ((node g.plan w.val).ring = ring)) := by
  simp only [firm.mirror.Mirror.given, node_read h hw, bind_tc_ok, ringEq_eq, bent_ring, (bent_given ..).2 e]
  split <;> simp_all
theorem publics_lt (h : IsMirror M g) {p} (hp : p < (bent g.plan g.shadow).publics.val.length) : p < M.store.publics.val.length :=
  (stands h).publics.1 ▸ hp
theorem shown_of (hP : Mirrored g.plan) (h : IsMirror M g) {p : Usize} (hp : p.val < g.plan.publics.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Shown) M.plan.publics p = ok (shown g.plan p.val) := by
  obtain ⟨l, e⟩ := bent_shownLow (b := g.shadow) hP hp
  obtain ⟨u, e', rfl⟩ := spec_imp_exists (shown_at p l)
  rw [plan_eq h, ← e, ← e']; simp [Batch.Proof.cell]

end Mirror
open Mirror

theorem givenInRange_holds : GivenInRange := fun _ _ _ _ e => by
  refine After.past (After.returns e) fun _ h => After.past h fun _ h => After.past h fun _ h => After.past h fun _ h => After.past h fun _ h => ?_
  obtain ⟨n, e, h⟩ := After.first_step h
  exact After.node_of e ▸ After.in_range h

theorem given_holds : Given := by
  intro W M g hP h
  have := umax W
  have m8 := hP.framed.deg_bounds
  have clear := (wholes_holds W).2.2.2
  obtain ⟨e, he, -, em, -⟩ := small_read hP h
  refine ⟨fun w hw => ?_, fun p hp => ⟨fun x hr hx => ?_, fun x hu hx => ?_⟩⟩
  · have hc := (hP.framed.nodes _ hw).2.2.1
    have lp : w.val < M.store.points.val.length := points_len h ▸ hw
    rw [cap_eq] at hc
    refine ⟨fun x ho hr hx => ?_, fun x v ho hv => ?_, fun x k l ho hv hk => ?_, fun x U ho hx => ?_⟩
    · simp only [firm.mirror.Mirror.give_bits, he, count_read h hw, given_eq h hw ho, hr, bind_tc_ok]
      step as ⟨i, hi⟩
      have hi : i.val = ((node g.plan w.val).count.val + 63) / 64 := hi
      have := Nat.mul_le_mul (show e.m.val ≤ 8 by omega) (show i.val ≤ 2 ^ 32 by omega)
      step as ⟨n, hn⟩
      rw [massert, if_pos (by simp), bind_tc_ok, massert, if_pos (by rw [UScalar.eq_equiv, hn, hi, em, ← hx]; simp), bind_tc_ok]
      step with clear (deg g.plan) _ x _ hx as ⟨d, hd⟩
      exact write_at _ w lp fun back hb => (spec_ok _).2 ⟨set_point h (hr ▸ hd) (hb _) (by simp), rfl, rfl⟩
    · have hr : ((node g.plan w.val).ring = .Residue ∨ (node g.plan w.val).ring = .Short) ∧ x.val.length = (node g.plan w.val).count.val ∧
          ∀ k l, v ≠ .two k l := by cases v <;> first | exact hv.elim | exact ⟨by simp [hv.1], hv.2.1, by simp⟩
      have : (if decide ((node g.plan w.val).ring = .Residue) = true then ok true else ok (decide ((node g.plan w.val).ring = .Short)) :
          Result Bool) = ok true := by rcases hr.1 with c | c <;> simp [c]
      have ir : InRange (node g.plan w.val).ring (.Residues x) := by
        cases v <;> first | exact hv.elim | simpa [InRange, hv.1] using hv.2.2.1
      simp only [firm.mirror.Mirror.give_residues, count_read h hw, given_eq h hw ho, this, node_read h hw, bent_ring, Range.reduced_ok ir,
        bind_tc_ok]
      rw [massert, if_pos (by simp), bind_tc_ok, massert, if_pos (by rw [UScalar.eq_equiv, ← hr.2.1]; simp), bind_tc_ok]
      exact write_in _ w lp fun back hb => (spec_ok _).2 ⟨set_point h hv (hb _) fun k l c => absurd c (hr.2.2 k l), rfl, rfl⟩
    · obtain ⟨⟨n, hr, -⟩, hx, -⟩ := id hv
      simp only [firm.mirror.Mirror.give_wide, he, node_read h hw, bent_ring, bent_count, hr, (bent_given ..).2 ho, bind_tc_ok]
      have := Nat.mul_le_mul (show e.m.val ≤ 8 by omega) hc.le
      rw [massert, if_pos (by simp), bind_tc_ok]
      step as ⟨n, hn⟩
      rw [massert, if_pos (by rw [UScalar.eq_equiv, hn, em, ← hx]; simp), bind_tc_ok]
      exact write_at _ w lp fun back hb => (spec_ok _).2 ⟨set_point h hv (hb _) fun _ _ c => by cases c; exact hk, rfl, rfl⟩
    · have hr := (hP.framed.nodes _ hw).2.2.2.2
      rw [ho] at hr
      simp only [firm.mirror.Mirror.enter_bits, node_read h hw, count_read h hw, (bent_ofSet ..).2 ho, bind_tc_ok]
      rw [massert, if_pos (by simp), bind_tc_ok]
      step as ⟨i, hi⟩
      rw [massert, if_pos (by rw [UScalar.eq_equiv, hi]; simpa using hx), bind_tc_ok]
      step with clear (deg g.plan) 1 x _ (by simpa using hx) as ⟨d, hd⟩
      exact write_at _ w (values_len h ▸ hw) fun back hb => (spec_ok _).2 ⟨set_value h (hr.1 ▸ hd) (hb _), rfl, rfl⟩
  · have two := twice hP
    have apart : firm.mirror.Mirror.apart M ⦃ a => a.val = if g.shadow then 0 else g.plan.publics.val.length ⦄ := by
      unfold firm.mirror.Mirror.apart
      rw [h.plan.2, plan_eq h]
      cases g.shadow
      · have := congrArg List.length (bent_publics (b := false) hP)
        simp only [Bool.false_eq_true, if_false]
        step as ⟨a, ha⟩
        simp at this ha; omega
      · simp
    simp only [firm.mirror.Mirror.give_public, shown_of hP h hp, ringEq_eq, hr, bind_tc_ok]
    rw [massert, if_pos (by simp), bind_tc_ok]
    step as ⟨i, hi⟩
    rw [massert, if_pos (by rw [UScalar.eq_equiv, hi]; simpa using hx), bind_tc_ok]
    step with apart as ⟨a, ha⟩
    have : a.val ≤ g.plan.publics.val.length := by split at ha <;> omega
    step as ⟨n, hn⟩
    step with clear (deg g.plan) 1 x _ (by simpa using hx) as ⟨d, hd⟩
    have at' : n.val < (bent g.plan g.shadow).publics.val.length ∧ (shown (bent g.plan g.shadow) n.val).ring = .Bit ∧
        (shown (bent g.plan g.shadow) n.val).count = (shown g.plan p.val).count := by
      rw [hn, ha]
      cases g.shadow
      · obtain ⟨l, e⟩ := bent_shownHigh hP hp
        simpa [add_comm _ p.val, e] using ⟨l, hr⟩
      · obtain ⟨l, e⟩ := bent_shownLow (b := true) hP hp
        simpa [e] using ⟨l, hr⟩
    rw [← ha, add_comm p.val, ← hn]
    exact write_at _ n (publics_lt h at'.1) fun back hb => (spec_ok _).2
      ⟨set_public h (IsVec.isPublic (by rw [at'.2.1, at'.2.2]; exact hd) (not_picks (by simp [at'.2.1]))) (hb _), rfl, rfl⟩
  · obtain ⟨l, e⟩ := bent_shownLow (b := g.shadow) hP hp
    simp only [firm.mirror.Mirror.give_picks, shown_of hP h hp, bind_tc_ok]
    rw [massert, if_pos (by rw [UScalar.eq_equiv, ← hx]; simp), bind_tc_ok]
    exact write_in _ p (publics_lt h l) fun back hb => (spec_ok _).2 ⟨set_public h (e ▸ isPublic_picks hu hx) (hb _), rfl, rfl⟩

theorem readers_holds : Readers := by
  have read {v : alloc.vec.Vec store.Data} {i : Usize} {d} (e : v.val[i.val]? = some d) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i = ok d := by
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e
    obtain ⟨d, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i l)
    simpa using e
  refine fun M => ⟨rfl, fun w d e => ?_, fun w d e => ?_, fun p d e => ?_⟩ <;>
    simp only [firm.mirror.Mirror.point, firm.mirror.Mirror.bits, firm.mirror.Mirror.residues, firm.mirror.Mirror.wide,
      firm.mirror.Mirror.known_bits, firm.mirror.Mirror.known_residues, firm.mirror.Mirror.public_bits, firm.mirror.Mirror.public_residues,
      firm.mirror.Mirror.public_wide, store.Store.point, store.Store.value, store.Store.public, read e, bind_tc_ok, and_self]

end Refine.SeedEngineFirm.Proof
