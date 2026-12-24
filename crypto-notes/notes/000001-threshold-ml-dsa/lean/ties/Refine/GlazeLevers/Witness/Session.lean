import Refine.GlazeLevers.Statement.Session
import Refine.GlazeLasting.Witness.Pool
/-! # The reading of a session is met at each stage -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting (AreZ Arith.Laws Quad.Laws isZ_zero)
open GlazeLasting.Session (many many_val)
open GlazeSamples (Macs)
open MoulinUnaided.Wire (Holding)

/-- For each plan that fits and each stage, some value is read as a session of two members. -/
theorem session_at [Arith.Laws] [Q : Quad.Laws] (p : session.Plan) (fits : (planOf p).Fits) (k : U8) :
    ∃ s σ, SessionIs s σ ∧ σ.plan = planOf p ∧ σ.pairs.set = [0, 1] ∧ σ.pairs.place = 0 ∧ σ.load = 0 ∧ σ.stage = k.val := by
  have zs (n h) : AreZ (many glaze_lasting.zq.Zq.ZERO n h).val (.replicate n 0) := by rw [many_val]; exact .replicate isZ_zero n
  obtain ⟨-, cp, -, g64, -, pl, -⟩ := id fits
  have cp' : cap (planOf p).cls ≤ 65536 := by unfold cap; cases (planOf p).cls <;> decide
  obtain ⟨r, er⟩ : ∃ r, (planOf p).rows = r := ⟨_, rfl⟩
  have r99 : r ≤ 99 := by rw [← er, Plan.rows]; cases (planOf p).cls <;> decide
  have hm : 256 * p.samples.val = (planOf p).n := rfl
  obtain ⟨h, eh⟩ : ∃ h, r + (planOf p).handed = h := ⟨_, rfl⟩
  have h1 : h ≤ 1000 := by rw [← eh, Plan.handed]; omega
  let u : session.Macs := ⟨some ⟨(many 0#u8 h (by omega)).len, many glaze_lasting.zq.Zq.ZERO (20 * h) (by omega)⟩, many glaze_lasting.zq.Zq.ZERO h (by omega)⟩
  have hu : MacsIs h u ⟨some fun _ => 0, .replicate h 0⟩ := ⟨.some ⟨by simp, by simp, fun i _ => by simpa using isZ_zero⟩, zs h (by omega)⟩
  have hV : Ring.IsVectors ⟨p.samples, 32#usize, many glaze_lasting.zq.four.Four.ZERO (64 * p.samples.val * 32) (by omega)⟩ 32 (.replicate p.samples.val []) :=
    ⟨by simp, rfl, by simp; omega, by omega, by simp, fun a ha j hj b hb => by
      rw [List.length_replicate] at hj ⊢
      have : a * p.samples.val + j + 1 ≤ 64 * p.samples.val := by nlinarith
      rw [many_val, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
      exact (Q.zero.mono (by norm_num)).congr fun l _ => by simp [GlazeLasting.entry, hj]; rfl⟩
  let z64 := Array.repeat 64#usize 0#u8
  let late (n a : ℕ) := if k.val ≤ a then 0 else n
  have few (n a) (h : n ≤ 2 ^ 20) : late n a ≤ 2 ^ 20 := by simp only [late]; split <;> omega
  have pads : 2 * (planOf p).pads ≤ 2 ^ 20 := by unfold Plan.pads; omega
  obtain ⟨n, en⟩ : ∃ n, (planOf p).n = n := ⟨_, rfl⟩
  obtain ⟨m, em⟩ : ∃ m, 256 * (planOf p).products.length = m := ⟨_, rfl⟩
  have n16 : n ≤ 65536 := by omega
  have m18 : m ≤ 2 ^ 18 := by have : (planOf p).samples = p.samples.val := rfl; omega
  refine ⟨⟨⟨.from [0#usize, 1#usize] (by simp; scalar_tac), 0#usize, ⟨many (Array.repeat 32#usize 0#u8) 2⟩⟩, p, ⟨0⟩, z64, z64, k, none, _,
      many glaze_lasting.zq.Zq.ZERO 2, many glaze_lasting.zq.Zq.ZERO n (by omega), many glaze_lasting.zq.Zq.ZERO n (by omega),
      many glaze_lasting.zq.Zq.ZERO (late n 1) (few _ _ (by omega)), many 0#i64 n (by omega), many 0#u64 n (by omega), many 0#u64 m (by omega),
      many moulin_mpc.ring.int192.I192.ZERO r (by omega), many 0#i128 (late r 2) (few _ _ (by omega)), none, none, many glaze_lasting.zq.Zq.ZERO _ pads,
      many (many glaze_lasting.zq.Zq.ZERO h (by omega)) 1, many u 1, many u (late 1 1) (few _ _ (by omega)), Array.repeat 2#usize 0#u64, 0#u64⟩,
    { pairs := _, plan := planOf p, sid := _, weighed := _, load := 0, stage := k.val, spent := 0, draws := none, a := _, weights := _, keyed := _, rest := _
      ct := _, pads := _, phase := .replicate n 0, y := .replicate r 0, z := .replicate (late r 2) 0, slots := .replicate n 0
      products := .replicate m 0, matrix := none, early := none, held := [.replicate h 0], tags := [⟨some fun _ => 0, .replicate h 0⟩]
      keys := .replicate (late 1 1) ⟨some fun _ => 0, .replicate h 0⟩, off := false, failed := false },
    ⟨⟨rfl, by simp [-List.reduceReplicate, nats, Glaze.strs]⟩, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, .none, hV,
      ⟨zs 2 (by omega), zs n (by omega), zs n (by omega), zs _ (few n 1 (by omega)), zs _ pads⟩,
      ⟨by simp, by simp [-List.reduceReplicate, MoulinUnaided.Ring.big_zero], by simp⟩, ⟨by simp [Holding, nats], by simp [Holding, nats]⟩, .none, .none,
      by rw [many_val]; exact .cons (zs h (by omega)) .nil, ⟨by simpa [er, eh] using hu, ?_⟩, by simp [-List.reduceReplicate], ?_⟩, rfl, by simp [nats], rfl, rfl, rfl⟩
  · rw [many_val]; simp only [late]; split
    · exact .nil
    · exact .cons (by simpa only [er, eh] using hu) .nil
  · refine ⟨fits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩ <;> simp [-List.reduceReplicate, Sess.size, nats, er, eh, late, en, em] <;>
      first | rfl | omega | (split <;> simp_all)

end Refine.GlazeLevers.Session
