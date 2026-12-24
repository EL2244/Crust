import Refine.Yedoma.Proof.Sorting.FollowTreeOffsets
import Refine.Yedoma.Proof.Sorting.FollowTreeFolds
import Refine.Yedoma.Proof.Sorting.Shapes
/-! # The code of the sorting follows Algorithm 4 -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Sorting
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop}

theorem shape_sizes (k : profile.Kind) : (shape k).blocks ≤ 192 ∧ 7 ≤ (shape k).caps[0]! ∧ (shape k).caps[0]! ≤ 8 ∧ 10 ≤ payloadSize k ∧
    payloadSize k ≤ 11 := by
  cases k <;> simp [shape, Shape.blocks, payloadSize]

theorem sort_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (kind : profile.Kind) (n : Usize) (flags : W) (payload : Slice W)
    (hn : n.val ≤ 64) (hp : payload.val.length = payloadSize kind) {r : Sorted W}
    (run : G.sort kind n.val flags payload.val s = some (r, t)) :
    sort.sort I c kind n flags payload ⦃ x c' => r = ⟨x.place.val, x.payload.val, x.live, x.lambda⟩ ∧ R c' t ⦄ := by
  simp only [Gates.sort, run_bind, run_pure] at run
  obtain ⟨counts, t1, r1, j, t2, r2, ⟨total, before, steps⟩, t3, r3, totals, t4, r4, cutSteps, t5, r5, filled, t6, r6, sums, t7, r7,
    ok', t8, r8, nu, t9, r9, chosen, t10, r10, ⟨ρ, zeros⟩, t11, r11, got, t12, r12, f, t13, r13, one, t14, r14, place, t15, r15,
    picked, t16, r16, all, t17, r17, full, t18, r18, ⟨live, lone⟩, t19, r19, lam, t20, r20, pay, t21, r21, live', t22, r22,
    lam', t23, r23, e⟩ := run
  cases e
  have := usize_big
  obtain ⟨k1, k2, k3, k4, k5⟩ := shape_sizes kind
  have hs := fine_shape kind
  unfold sort.sort
  step with shape_spec kind as ⟨sh, es⟩
  have eslots : sh.slots.val = (shape kind).slots := by rw [← es]; rfl
  have hsl := hs.slots
  step as ⟨cap, hcap⟩
  have ecap : cap.val = (shape kind).caps[0]! := by rw [hcap, ← es]; exact (nats_get (by simp)).symm
  have eb : sort.BLOCK.val = 8 := by simp [sort.BLOCK]
  step as ⟨i, hi⟩
  have ei : i.val = (shape kind).blocks := by rw [hi, eb, ← es]; rfl
  have b1 : (shape kind).blocks * n.val ≤ 192 * 64 := Nat.mul_le_mul k1 hn
  have b2 : (shape kind).slots * n.val ≤ 32 * 64 := Nat.mul_le_mul hsl.2 hn
  have b3 : n.val ≤ (shape kind).slots * n.val := Nat.le_mul_of_pos_left _ hsl.1
  step as ⟨lanes, hlanes⟩
  step as ⟨each, heach⟩
  rw [ei] at hlanes
  rw [eslots] at heach
  step with blocks_f hT hR r1 hlanes ecap k3 as ⟨v1, c1, e1, g1, l1⟩
  step with join_f hT g1 r2 (l := alloc.vec.Vec.deref v1) (by simpa using e1) hlanes as ⟨w2, c2, e2, g2⟩
  step as ⟨i1, hi1⟩
  step as ⟨joined, hj⟩
  rw [e2, hlanes, hi1, ecap] at hj
  step with offsets_spec hT g2 sh (es ▸ hs) joined (hj ▸ small_whole _ le_rfl (by omega) (by omega) (by omega))
    (by rw [es, hj]; exact r3) as ⟨tot, bef, gap, c3, e3, e3', g3⟩
  cases e3'
  step as ⟨i2, hi2⟩
  step with cuts_f hT g3 (w := tot.wire) (i := i2) (len := n) (by rw [← e3] at r4; exact r4) (by rw [hi2, eslots]) rfl as ⟨v4, c4, e4, g4, l4⟩
  step with cuts_f hT g4 r5 eslots hlanes as ⟨v5, c5, e5, g5, l5⟩
  step with more_f hT g5 r6 (l := alloc.vec.Vec.deref v4) (by simpa using e4) (by omega) as ⟨v6, c6, e6, g6, l6⟩
  step with sums_f hT g6 r7 (l := alloc.vec.Vec.deref v5) (by simpa using e5) as ⟨v7, c7, e7, g7, l7⟩
  subst e4 e6
  step as ⟨x1, hx1⟩
  step as ⟨x2, hx2⟩
  step as ⟨s3, hs3⟩
  step with xor_f hT g7 r8 (l := s3) (by simp [hs3, hx1, hx2, show 0 < v4.val.length by omega, show 0 < v6.val.length by omega]) (by simp)
    as ⟨a8, c8, e8, g8⟩
  step with join_f hT g8 r9 (l := alloc.vec.Vec.deref v6) (by simp) rfl as ⟨w9, c9, e9, g9⟩
  step with join_f hT g9 r10 (l := alloc.vec.Vec.deref v7) (by simpa using e7) hlanes as ⟨w10, c10, e10, g10⟩
  subst e8 e9 e10
  step with ranks_f hT g10 r11 es rfl (l := alloc.vec.Vec.deref v1) (by simpa using e1) hn (by omega) as ⟨v11, z11, c11, e11, e11', g11, l11⟩
  have l11 : ρ.length = (shape kind).caps[0]! := l11
  subst e11'
  step with gather_f hT g11 r12 es rfl rfl hn (by omega) as ⟨w12, c12, e12, g12⟩
  subst e12
  step with cuts_f hT g12 r13 eb heach as ⟨v13, c13, e13, g13, l13⟩
  step with within_f hT g13 r14 (f := alloc.vec.Vec.deref v13) (ρ := alloc.vec.Vec.deref v11) (by simpa using e13) (P := ρ) (by simpa using e11) l13
    (by omega) as ⟨v14, c14, e14, g14, l14⟩
  step with place_bits_spec hT g14 sh (es ▸ hs) each (alloc.vec.Vec.deref v14) w10 (by simp [e14, l14])
    (by rw [es, heach, deref_val, e14]; exact r15) as ⟨v15, c15, e15, g15⟩
  step with payloads_f hT g15 r16 heach (one := alloc.vec.Vec.deref v14) (by simpa using e14) (size := Slice.len payload) (by simp)
    as ⟨v16, c16, e16, g16, l16⟩
  step with alloc.vec.from_elem_spec _ a8 sh.slots (clone_ok hT a8) as ⟨v, hv⟩
  step with join_f hT g16 r17 (l := alloc.vec.Vec.deref v) (by simp [hv, eslots]) rfl as ⟨w17, c17, e17, g17⟩
  step with no_f hT g17 r18 as ⟨a18, c18, e18, g18⟩
  subst e17 e18
  step with trim_f hT g18 r19 (l := alloc.vec.Vec.deref v16) (by simpa using e16) (by omega) as ⟨a19, b19, c19, e19, g19⟩
  cases e19
  step with marked_f hT g19 r20 rfl heach b3 as ⟨a20, c20, e20, g20⟩
  step with wires_f hT g20 r21 (l := alloc.vec.Vec.deref v16) (by simpa using e16) heach (by omega) as ⟨v21, c21, e21, g21, l21⟩
  step with wire_f hT g21 r22 rfl heach as ⟨w22, c22, e22, g22⟩
  step with wire_f hT g22 r23 e20 heach as ⟨w23, c23, e23, g23⟩
  exact ⟨by rw [e15, e21, e22, e23], g23⟩

theorem sortFollows : SortFollows := fun _ _ _ _ _ _ _ hT _ _ hR =>
  ⟨fun kind n flags payload _ hn hp _ _ run => sort_spec hT hR kind n flags payload hn hp run,
    fun digits live hl => tables_f hT hR digits live hl⟩
end Refine.Yedoma.Proof
