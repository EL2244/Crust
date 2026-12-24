import Refine.Yedoma.Statement.Script
import Refine.Yedoma.Proof.Basics
import Refine.Mldsa.Proof.Exact
import Fips204.Proof.Model
/-! # The challenge -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire Public)
open Refine.SeedEngine (Words64 bit)
open Common (Bytes Vec Fq q)
open Refine.Mldsa (Poly Red rq centre1 norm1 ballLoop used)

theorem commit_length (mu : Bytes) (w1 : List ℕ) : (commit mu w1).length = 48 := by
  rw [commit, Common.take, List.length_take, List.length_ofFn]; rfl
theorem poly_length (c : Poly) : c.val.length = 256 := c.property
theorem nats_of_rq {c : Poly} (h : Red c) : (rq c).toList.map ZMod.val = nats c.val := by
  have := poly_length c
  refine List.ext_getElem (by simp [nats, this]) fun j h1 h2 => ?_
  have hj : j < 256 := by simpa using h1
  have := h j hj
  simp only [rq, nats, List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn, ZMod.val_natCast]
  rw [Nat.mod_eq_of_lt this, getElem!_pos c.val j (by omega)]
theorem minAbs_modpm (x : Fq) : x.valMinAbs = Common.modpm x.val q := by
  have := x.val_lt
  rw [ZMod.valMinAbs_def_pos, Common.modpm]
  simp only [q] at this ⊢
  split_ifs <;> omega
theorem chal_nats (c : Poly) (k : Fin 256) : chal (nats c.val) k = (centre1 (rq c))[k] := by
  have := poly_length c
  simp only [chal, centre1, rq, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn, minAbs_modpm]
  rw [getElem!_pos c.val k.val (by omega), List.getD_eq_getElem _ _ (by simp [nats])]
  simp [nats]
theorem red_of_residues {c : Poly} (h : ∀ x ∈ nats c.val, x < q) : Red c := fun j hj => by
  have := poly_length c
  rw [getElem!_pos c.val j (by omega)]
  exact h _ (List.mem_map_of_mem (List.getElem_mem _))
theorem residues_of_red {c : Poly} (h : Red c) : Residues q 256 (nats c.val) := by
  refine ⟨by simp [nats], fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have := h j (poly_length c ▸ hj)
  rwa [getElem!_pos c.val j hj] at this
/-- The premises of challenge_times, from a ball. -/
theorem Ball.poly {c : Poly} (h : Ball (nats c.val)) :
    Red c ∧ norm1 (centre1 (rq c)) ≤ 1 ∧ ∑ j : Fin 256, (centre1 (rq c))[j].natAbs ≤ 49 := by
  refine ⟨red_of_residues h.1.2, (Mldsa.norm1_le _ _).2 fun j => ?_, ?_⟩
  · rw [← chal_nats]; exact h.2.1 j
  · simpa only [chal_nats] using h.2.2
theorem ball_of_poly {c : Poly} (h : Red c) (h1 : norm1 (centre1 (rq c)) ≤ 1) (h2 : ∑ j : Fin 256, (centre1 (rq c))[j].natAbs ≤ 49) :
    Ball (nats c.val) :=
  ⟨residues_of_red h, fun k => by rw [chal_nats]; exact (Mldsa.norm1_le _ _).1 h1 k, by simpa only [chal_nats] using h2⟩
theorem ball_ball (ct : Bytes) (h : ct.length = 48) : Ball (ball ct) := by
  have hl : (unbytes ct).length ≤ Usize.max := by simp [h]; scalar_tac
  obtain ⟨⟨c, b⟩, e, h1, h2, h3, -⟩ := spec_imp_exists (Mldsa.try_sample_in_ball_spec Fips204.ml65 (slice (unbytes ct)) 49#usize rfl (by decide))
  obtain ⟨⟨c', b'⟩, e', -, h4, -⟩ := spec_imp_exists (Mldsa.try_sample_in_ball_exact (slice (unbytes ct)) 49#usize (by decide))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (e.symm.trans e'))
  rw [slice_val hl, bytes_unbytes] at h4
  have : ball ct = nats c.val := by rw [ball, ← nats_of_rq h1, h4]; rfl
  rw [this]
  exact ball_of_poly h1 h2 h3
theorem chal_ball {ct : Bytes} (h : Whole ct) : chal (ball ct) = Common.sampleInBall (Fips204.real.out ct) := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 h
  rw [Fips204.ball_out (by decide) e]
  have w := Fips204.sampleInBall_weight (by decide) e
  have e' := e
  rw [Mldsa.sampleInBall_total] at e'
  split_ifs at e'
  have e2 : (ballLoop Fips204.real used 49 ct).1 = c := Option.some.inj e'
  funext k
  simp only [chal, ball, e2]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, Vector.getElem_toList, Fips204.toRq, Vector.getElem_map, ZMod.natCast_val, ZMod.cast_id', id]
  have := w.1 k
  simp only [Fin.getElem_fin] at this
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  simp only [Vector.get_eq_getElem, q, Set.mem_Ioc]
  omega

end Refine.Yedoma.Sign
