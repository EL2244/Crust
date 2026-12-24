import Refine.GlazeJoined.Proof.Pool
import Refine.GlazeJoined.Statement.PoolMet
import Refine.MoulinUnaided.Proof.HonestNet
import Glaze.Joined.Proof.Check.Rows
import Glaze.Joined.Proof.Engine.Room
/-! # The request of the model, and two members that start a pool -/
noncomputable section
namespace Refine.GlazeJoined.Pooled.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open _root_.Moulin (Fp)
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request Abort Left le cut
open Refine.MoulinUnaided.Wire.Run (ok_bind' pure_ok)
open Refine.Glaze (cshake units)
open _root_.Glaze.Game.Joined (lines)

theorem columns_at : ∀ L ∈ lines, ∀ x ∈ allRows, x.1[0]! = L.number → x.1[6]! = L.T' ∧ x.1[16]! = L.chain ∧ x.1[17]! = L.K ∧ x.1[18]! = L.comb ∧
    ((((units (x.1[15]! * 2 ^ 64 / 1000) + window / 2).toNat + Moulin.P / 2) % Moulin.P : ℕ) : ℤ) = L.follow.far := by decide +kernel
theorem inGame [glaze_joined.Ext] : InGame := fun w Γ B g A Φ set blocks hL made ⟨hr, hn, _⟩ hb => by
  refine spec_mono ((requests w).1 g A Φ set blocks made) fun q ⟨_, hq⟩ => ?_
  obtain ⟨u, v, e⟩ : ∃ u v, ints g.row.core.widths.val = [u, v] := List.length_eq_two.1 (by simp)
  have := columns_at _ hL _ hr.1 (by simp [columns, hn])
  simp only [columns, e, List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.cast_inj] at this
  obtain ⟨a, b, c, d, f⟩ := this
  rw [← Glaze.Game.Joined.Check.far_eq hL] at f
  rw [hq]
  refine ⟨?_, a⟩
  simp only [Ask.model, Ask.quartets, setting, Glaze.Game.Joined.OnEngine.request, Glaze.Game.Joined.Order.quartets, b, c, d, hb, ← f,
    Int.cast_natCast, far, level]

/-- One block of one attempt on a chain of three bits, for the parties 0 and 1. -/
def request (l : form.Layout) : pool.Request :=
  ⟨⟨.from [0#usize, 1#usize] (by scalar_tac), .repeat _ 0#u8, .repeat _ 0#u8, 1#usize, 1#usize, 2#usize, l, 32#usize, false⟩, 3#usize, 0#u64, 64#usize,
    2#usize, 2#usize, ⟨1#u8, 192#u8⟩, .Kinds⟩
/-- A key of party i with the entries a and b. -/
def keyAt (i : Usize) (a b : U8) : keys.Key :=
  ⟨i, .new _, 1#i64, ⟨⟨.new _, 1#i64⟩, .repeat _ 0#i64, .repeat _ 0#i128, .repeat _ 0#i128, .repeat _ (0#i64, 0#i64), (0#i64, 0#i64), 0#u8,
    (0#i64, 0#i64), 0#usize⟩, 0#u8, ⟨1#u8, 192#u8⟩, .from [.repeat _ a, .repeat _ b] (by scalar_tac), .from [0#usize, 1#usize] (by scalar_tac), .repeat _ 0#u8⟩
theorem request_set (l) : (askOf (request l)).set = [0, 1] := by simp [askOf, request, nats]
theorem request_placed (l) : (askOf (request l)).Placed :=
  ⟨by simp [request_set], by rw [request_set]; rfl, by simp [askOf, request], by simp [askOf, request], by simp [askOf, request],
    by rw [request_set]; simp [askOf, request], by simp [request_set], by rw [request_set]; simp [askOf, request],
    Glaze.Game.Joined.OnEngine.Request.accepted (by simp [askOf, request, Ask.model, Ask.quartets]) (by simp [askOf, request, Ask.model, Ask.quartets])
      (by simp [askOf, request, Ask.model]) (by simp [askOf, request, Ask.model]), .inl rfl⟩
theorem pairs_at (i a b ν) : (keyWith (keyAt i a b) ν).pairs = [.replicate 32 (byte a), .replicate 32 (byte b)] := by
  simp [keyWith, keyAt, Glaze.strs, bytes, Std.Array.repeat_val]
theorem returned {α β} {x : Result (core.result.Result α Abort)} {R : α → β → Prop} {y : Except Abort β} (h : x ⦃ r => Ends R r y ⦄) {z}
    (e : y = .ok z) : ∃ a, x = ok (.Ok a) ∧ R a z := by
  obtain ⟨a | _, ea, h⟩ := spec_imp_exists h <;> rw [e] at h
  exacts [⟨a, ea, h⟩, h.elim]

theorem opens [glaze_joined.Ext] : Opens := fun w => by
  obtain ⟨_, -, hl⟩ := spec_imp_exists (forms ⟨1#u8, 192#u8⟩)
  rw [if_pos (.inl (by simp))] at hl
  obtain ⟨l, -, hl⟩ := hl
  let a := askOf (request l)
  have built : Built (request l) := ⟨hl, by simp [request], by simp [request, Moulin.P], rfl, rfl, by simp [request]⟩
  have asked := (requests w).2.2 (request l) rfl
  rw [if_pos (request_placed l)] at asked
  obtain ⟨p, -, ep, -⟩ := asked
  obtain ⟨c₀, -, h₀⟩ := spec_imp_exists (Engine.strings calls rfl).1
  have h₁ : Engine.Expanded calls { c₀ with keys := .new _ } := (spec_ok _).1 ((Engine.strings calls rfl).2 c₀ h₀).2.1
  obtain ⟨⟨_, c⟩, -, -, string, fit, -⟩ := spec_imp_exists (expands w (request l) p _ ep h₁ (by simp))
  have ind : a.indices = [1, 2] := by rw [Ask.indices, request_set]; rfl
  have seat j (hj : j < 2) := let s := seats a.model ⟨a.indices, j, some (a.seed cshake)⟩ (by simp [ind]) (by simp [ind]) (by simpa [ind] using hj)
    let B := boxed w (request l) p ep built _ _ _ _ s.choose_spec.choose_spec.choose_spec
    pools w _ _ _ _ _ _ (request l) p B.choose _ built ep B.choose_spec.2 rfl rfl
  obtain ⟨_, -, -, lead⟩ := seat 0 (by decide)
  obtain ⟨x, ex, -, task⟩ := returned (lead rfl) (by rw [Pooling.coordinator, demand, Wire.check, if_pos (request_placed l)]; rfl)
  refine ⟨request l, p, c, built, ep, string, fit, x, ex, fun i hi => ?_⟩
  obtain ⟨K, rfl, lt, small, serves⟩ : ∃ K : keys.Key, K.id.val = i ∧ i < 2 ∧ Glaze.Small 31 (Glaze.ip K.tested.kappa) ∧ K.form.kind.val = 1 ∧
      Sn.Serves a (keyWith K fun _ _ _ => none) := by
    have zero : Glaze.Small 31 (Glaze.ip (Std.Array.repeat 256#usize 0#i64)) := by unfold Glaze.Small; decide +kernel
    rw [request_set] at hi
    rcases List.mem_pair.1 hi with rfl | rfl
    all_goals first | refine ⟨keyAt 0#usize 2#u8 1#u8, rfl, by decide, zero, rfl, ?_⟩ | refine ⟨keyAt 1#usize 1#u8 3#u8, rfl, by decide, zero, rfl, ?_⟩
    all_goals
      rw [Sn.Serves, pairs_at, request_set]
      refine ⟨by decide, by decide, rfl, by simp [keyWith, keyAt, nats], by simp [keyWith, keyAt, a, askOf, request, le, bytes]; rfl, rfl, ?_⟩
      rw [show (keyWith _ _).set = [0, 1] by simp [keyWith, keyAt, nats]]
      unfold Apart; decide
  obtain ⟨_, -, start, -⟩ := seat _ lt
  obtain ⟨j, id⟩ : ∃ j, K.id.val = j := ⟨_, rfl⟩
  replace lt : j < 2 := id ▸ lt
  have place : a.set.idxOf j = j := by rw [request_set]; interval_cases j <;> rfl
  have fresh : ∃ y ∈ bytes (Std.Array.repeat 64#usize 1#u8).val, y ≠ 0 := by decide +kernel
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := serves.2
  have text {ε ω : Type} : ∃ z : Party (Pooling ε ω) × Bytes, Pooling.party cshake a calls (Stocks c p.layout (some (a.seed cshake)) a.indices)
      (keyWith K fun _ _ _ => none) (bytes x.2.deref.val) 0 (bytes (Std.Array.repeat 64#usize 1#u8).val) = .ok z := by
    rw [Pooling.party, demand, Wire.check, if_pos ⟨serves.1, request_placed l, by rw [deref_val]; exact task, s1, s2, s3, s4, s5, s6, s7, fit⟩, Wire.check, if_pos fresh]
    simp only [Coins.nonce, due, Wire.begin, Wire.check, ok_bind', pure_ok]
    rw [if_pos]
    · exact ⟨_, rfl⟩
    · rw [show (keyWith K _).id = j from id, place]
      simpa [Ask.channel, ind, senders, nonces, plain, Parties.places] using lt
  obtain ⟨z, ez⟩ := text
  obtain ⟨r, er, -⟩ := returned (start c K _ x.2.deref 0#u64 _ small fun _ => by rw [id]; exact place.symm) ez
  exact ⟨K, _, _, r, rfl, small, er⟩
end Refine.GlazeJoined.Pooled.Witness
