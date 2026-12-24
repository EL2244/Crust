import Refine.GlazeLasting.Statement.Plan
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.MoulinUnaided.Proof.Engine.Loops
import Refine.MoulinUnaided.Proof.Engine.Reply
import Refine.MoulinUnaided.Proof.ToolsToss
import Refine.GlazeProof.Proof.Runs
import Refine.Glaze.Statement.Calls
/-! # Facts on plans, refusals, replies and lists -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Glaze (Runs Words64)
open MoulinUnaided.Wire (Landed LandedIs Came Fits Form Field formOf Wide unpack)

theorem wide_of (w : Words64) : Wide := by
  unfold Wide; simp [Usize.max, Usize.numBits, show System.Platform.numBits = 64 from w]
theorem Plan.Fits.small {p : Plan} (h : p.Fits) : p.lanes ≤ 5 ∧ p.lanes * p.groups ≤ 320 ∧ p.rows ≤ 58 ∧ 4 ≤ p.rows ∧ p.places ≤ 187 ∧
    p.rows < p.places ∧ p.pads = 1 + 2 * (p.lanes * p.groups) ∧ p.first p.groups = 48 + 2 * (p.lanes * p.groups) := by
  obtain ⟨-, -, -, g, l⟩ := h
  unfold Plan.places Plan.cover Plan.rows Plan.pads Plan.first
  rcases l with l | l <;> rw [l] <;> omega
theorem bits_eq {s : ℕ} (h : 2 ≤ s) : productBits s = 41 + Nat.log2 (15 * s) + if s = 2 ∨ s = 4 then 1 else 0 := by
  have : Nat.clog 2 (15 * s + 1) = Nat.log2 (15 * s) + 1 := by
    rw [Nat.log2_eq_log_two]
    refine MoulinUnaided.Wire.clog_of (Nat.lt_pow_succ_log_self one_lt_two _) ?_ (by omega)
    exact Nat.lt_succ_of_le (Nat.pow_log_le_self 2 (by omega))
  unfold productBits; omega
theorem bits_small {s : ℕ} (h : 2 ≤ s) (h' : s ≤ 32) : 41 ≤ productBits s ∧ productBits s ≤ 50 := by
  rw [bits_eq h]
  have : Nat.log2 (15 * s) < 9 := (Nat.log2_lt (by omega)).2 (by omega)
  split <;> omega
theorem clog_small {s : ℕ} (h : s ≤ 32) : Nat.clog 2 s ≤ 5 := Nat.clog_le_of_le_pow (by omega)

/-! ## Refusals -/
theorem need_pos {p : Prop} {e} (h : p) : need p e = .ok () := if_pos h
theorem need_neg {p : Prop} {e} (h : ¬ p) : need p e = .error e := if_neg h
theorem branch_ok {α : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α error.Abort) = ok (.Continue a) := rfl
theorem branch_err {α : Type} (e) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α error.Abort) = ok (.Break (.Err e)) := rfl
theorem residual_err {α : Type} (e : error.Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame error.Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
theorem outcome_ok {r : core.result.Result Unit error.Abort} (h : outcome id r = .ok ()) : r = .Ok () := by cases r <;> simp_all [outcome]
theorem outcome_err {r : core.result.Result Unit error.Abort} {e} (h : outcome id r = .error e) : r = .Err e := by cases r <;> simp_all [outcome]

/-! ## Replies -/
/-- A summed field of integers in a reply. -/
theorem came_sums [moulin_unaided.Ext] {L l s fs n b} {i : Usize} (h : Came L l s i.val fs) (w : Wide) (hf : fs[0]? = some (Plan.field .summed ⟨n, b, 0⟩))
    (hn : n ≤ 2 ^ 20) (hb : 64 < b ∧ b ≤ 100) (hs : s ≤ 32) {β} {g : _ → Result β} {post}
    (next : ∀ x : alloc.vec.Vec U128, nats x.val = unpack (b + Nat.clog 2 s) n (l.common.getD i []) → g x ⦃ post ⦄) :
    (do let v ← moulin_mpc.channel.Landed.forms L i
        let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v 0#usize
        let y ← moulin_mpc.channel.Landed.impl.common L i
        let x ← moulin_core.pack.Vector.read_wide v1 y
        g x) ⦃ post ⦄ := by
  obtain ⟨e, fit⟩ := h.fits 0 _ hf
  have same : (Plan.field .summed ⟨n, b, 0⟩).common l.parties = [⟨n, b + Nat.clog 2 s, 0⟩] := by
    simp [Plan.field, Field.common, Form.summed, MoulinUnaided.Wire.Parties.places, h.signers]
  rw [same] at fit
  refine spec_bind (MoulinUnaided.Engine.forms_spec h.landed e) fun v hv => ?_
  rw [same] at hv
  have len : v.val.length = 1 := by simpa [MoulinUnaided.Wire.formsOf] using congrArg List.length hv
  step as ⟨u, hu⟩
  have fu : formOf u = ⟨n, b + Nat.clog 2 s, 0⟩ := by
    simpa [MoulinUnaided.Wire.formsOf, hu] using List.getElem_of_eq hv (i := 0) (by simp [MoulinUnaided.Wire.formsOf, len])
  refine spec_bind (MoulinUnaided.Wire.common_spec w h.landed (List.getElem?_eq_some_iff.1 e).1) fun y hy => ?_
  have c := clog_small hs
  have bits : u.bits.val = b + Nat.clog 2 s := congrArg Form.bits fu
  refine spec_bind (MoulinUnaided.Wire.read_wide (v := u) ?_ (by omega) ?_) fun x hx => next x (by rw [hx, fu, hy]; rfl)
  · rw [fu]; refine ⟨?_, by dsimp only; omega, by simp⟩
    have : n * (b + Nat.clog 2 s) ≤ 2 ^ 20 * 105 := Nat.mul_le_mul hn (by omega)
    unfold Wide at w; dsimp only; omega
  · have := fit.1; rw [fu, ← bytes_length, hy]; simpa [MoulinUnaided.Wire.len] using this
theorem unpack_length (b n y) : (unpack b n y).length = n := by simp [unpack]
theorem unpack_lt (b n y) : ∀ x ∈ unpack b n y, x < 2 ^ b := by
  intro x hx; obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact Nat.mod_lt _ (by positivity)
theorem pack_length (b l) : (MoulinUnaided.Wire.pack b l).length = (l.length * b + 7) / 8 := by simp [MoulinUnaided.Wire.pack]

/-! ## Lists -/
theorem get_of_map {α β : Type} [Inhabited α] [Inhabited β] {l : List α} {f : α → β} {m : List β} (h : l.map f = m) {i} (hi : i < l.length) :
    f l[i] = m[i]! := by subst h; simp [hi]
theorem map_of_get {α β : Type} [Inhabited α] {l : List α} {f : α → β} {n} {g : ℕ → β} (e : l.length = n) (h : ∀ i < n, f l[i]! = g i) :
    l.map f = (List.range n).map g :=
  List.ext_getElem (by simp [e]) fun i h1 h2 => by
    have := h i (by simpa using h2); rw [getElem!_pos l i (by simpa using h1)] at this; simpa using this
theorem others_mem {s p j : ℕ} : j ∈ (List.range s).erase p ↔ j < s ∧ j ≠ p := by
  rw [List.nodup_range.mem_erase_iff, List.mem_range, and_comm]
theorem others_length {s p : ℕ} (h : p < s) : ((List.range s).erase p).length + 1 = s := by
  rw [List.length_erase_of_mem (List.mem_range.2 h), List.length_range]; omega

end Refine.GlazeLasting
