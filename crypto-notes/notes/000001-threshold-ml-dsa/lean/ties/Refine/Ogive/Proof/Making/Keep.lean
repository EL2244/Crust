import Refine.Ogive.Proof.Making.Late
/-! # Keep -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
attribute [local irreducible] Row.program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable [X : ogive.Ext] {φ : Fns} {x : making.Making} {m : Making} {y : signer.Signer} {s : Signer} {u : making.Run} {r : Run}
variable (hX : Computes φ) (h : IsHead x m) (f : m.τ.form = .three) (hd : m.digests.length = 384)
include hX h f hd
theorem making_keep_spec (hy : IsSigner y s) (hτ : s.g.τ = m.τ) (hi : s.i = m.i) (k : IsRun m.τ.row m.order.kits (m.τ.row.program.layers + 1) u r)
    (b : Slice U8) : making.Making.keep x y u b ⦃ v => Gave (IsMade IsMaking m.τ) v (m.keep φ s r (bytes b.val)) ⦄ := by
  have := usize_big; have er := h.round; have e32 := mac_eq; have e48 := seed_eq
  obtain ⟨l1, l2, l3⟩ := k.layers
  unfold making.Making.keep Making.keep
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  split
  · rw [need_neg (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  have l : b.length = 208 := by scalar_tac
  rw [need_pos (by rw [bytes_length]; exact l), step_ok]
  step as ⟨i4, e4⟩
  refine spec_bind (from_bytes b i4 (n := 64) (by omega) (by omega)) fun st es => ?_
  rw [← es.1]
  set p : ℕ → Prop := fun side => r.mac φ side m.round (m.party side) (part (bytes st.val) (48 * m.beside side) 48) [] =
    part (bytes b.val) (32 * (1 - side)) 32
  refine spec_bind (Pₘ := fun z => z.1 = x ∧ (z.2 = true ↔ ∀ side < 2, p side)) ?_ ?_
  · unfold making.Making.keep_loop
    refine range_loop _ 2 (fun n (z : Bool) => z = true ↔ ∀ side < n, p side) _ _ _ rfl (by simp) (by simp) ?_ ?_
    · intro i it it' z hi e hz
      unfold making.Making.keep_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair, lift, full_index]
      refine spec_bind (beside_spec h i hi) fun a ea => ?_
      have : m.beside i.val < 3 := Nat.mod_lt _ (by decide)
      step as ⟨a1, d1⟩
      step as ⟨a2, d2⟩
      step as ⟨a3, d3⟩
      rw [e48] at d1
      rw [e32] at d3
      refine spec_bind (party_spec h i hi) fun j ej => ?_
      step as ⟨a4, d4⟩
      refine spec_bind (range_bytes st a1 a4 (a := 48 * m.beside i.val) (n := 48) (by omega) (by omega) (by omega)) fun t et =>
        spec_bind (mac_spec hX k i _ j hi (by omega) t _) fun w ew => ?_
      step as ⟨a5, d5⟩
      refine spec_bind (range_bytes b a3 a5 (a := 32 * (1 - i.val)) (n := 32) (by omega) (by omega) (by omega)) fun t' et' =>
        spec_bind (same_spec _ _) fun c ec => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [to_slice_val, ew, et, et', empty_bytes, ej, er.1] at ec
      rw [Bool.and_eq_true, hz, ec, decide_eq_true_eq, Nat.forall_lt_succ_right]
    · intro it z e hz
      unfold making.Making.keep_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hz⟩
  rintro ⟨x', fine⟩ ⟨e0, hf⟩
  obtain rfl : x = x' := e0.symm
  simp only [uncurry_apply_pair]
  split
  swap
  · rename_i c; rw [need_neg fun g => c (hf.2 g)]; exact (spec_ok _).2 rfl
  rename_i c
  rw [need_pos (hf.1 c), step_ok]
  refine opens_spec hX h f hd 1#u8 (by decide) st (by omega) ?_
  simp only [lift, bind_tc_ok, step_pure, pure_eq]
  have eS := h.order.1.set
  have own : has m.order.set s.i := by rw [hi, ← h.own]; exact (h.member h.p_lt).2
  have tri (side : Usize) (h2 : side.val < 2) (j : U16) (ej : j.val = m.party side.val) :
      signer.Signer.triple y x.order.set j ⦃ v => IsVec 512 v (s.triple m.order.set (m.party side.val)) ⦄ :=
    spec_mono (triple_spec hy.holds (hτ ▸ f) _ j (by rw [hτ, eS]; exact h.serves) (eS ▸ own) (by rw [eS, ej]; exact (h.party _).2)
      (by rw [ej, hi]; exact h.other f h2)) fun v hv => by rw [eS, ej] at hv; exact hv.mono (by decide)
  have pass (side : ℕ) (h2 : side < 2) : m.τ.row.Passes (s.triple m.order.set (m.party side)) := by
    have := hy.checked
    rw [Signer.Checked, if_pos (hτ ▸ f), hτ] at this
    exact this _ _ h.serves own (h.party _).2 (hi ▸ h.other f h2)
  refine spec_bind (h_lit hX _ "coins") fun _ g => spec_bind (part_spec hX g _) fun _ g => spec_bind (part_spec hX g _) fun _ g =>
    spec_bind (public_spec hX g _) fun toss et => spec_bind (pool_spec h _ toss _) fun z hz => spec_bind (party_spec h _ (by decide)) fun j1 q1 =>
    spec_bind (tri _ (by decide) j1 q1) fun v1 g1 => ?_
  step as ⟨sh, esh⟩
  refine spec_bind (party_spec h _ (by decide)) fun j0 q0 => spec_bind (tri _ (by decide) j0 q0) fun v0 g0 => ?_
  step as ⟨sh', esh'⟩
  refine spec_bind (common_spec hX hy (hτ ▸ f) _ _ (eS ▸ own)) fun cm ecm => spec_bind (kits_spec k.wires.1 (by omega)) fun ks hks =>
    (spec_ok _).2 ?_
  rw [to_slice_val, k.pid] at et
  rw [k.pid, eS] at ecm
  have := hz.2.2.2 sh' cm ks r.links [s.triple m.order.set (m.party 1), s.triple m.order.set (m.party 0)] _ _ k.links.1 (by rw [k.links.2.1, if_pos f])
    (f ▸ k.links.2.2) (by rw [esh', esh, hz.1]; exact .cons g1 (.cons g0 .nil)) k.links.2.1.symm
    (fun _ => by simp [pass 0 (by decide), pass 1 (by decide)]) ecm hks
    (by rw [(wires_lengths r.wires k.wires.1.count.2.1 0 0 0).2.2.2.2.1]; exact k.wires.1.count.2.2.2)
  rw [k.pid, et] at this
  exact this
end Refine.Ogive.Pooling
