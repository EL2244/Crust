import Refine.MoulinMajorityFull.Proof.BatchCrossSpec
import Refine.MoulinMajorityFull.Proof.BatchLoadParts
import Refine.MoulinMajorityFull.Proof.PackedDealBlocks
import Refine.MoulinMajorityFull.Proof.PackedRunBlockFive
import MoulinMajority.Proof.Simulation.ShapeDigest
open Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full.dist moulin_majority_full.ntt moulin_majority_full.packed.prepare moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {G : Setup} {t : MoulinMajority.Task G} {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem slot_congr {x x' : ℕ → Fp} (h : ∀ g < 2816, x g = x' g) (k : ℕ) {b : ℕ} (hb : b < 11) : slot x b k = slot x' b k := by
  unfold slot
  congr 1
  funext i
  exact h _ (by have := i.isLt; omega)
theorem pre_any {α β : Type} {m : Result α} {Q : α → Prop} (h : m ⦃ Q ⦄) {f : α → Result β} {P : Result β → Prop}
    (k : ∀ x, Q x → P (f x)) : P (m >>= f) := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists h
  rw [e, bind_tc_ok]; exact k x hx
theorem mirrored_spec (h : Is c m) (f : m.Fine pts) {w : program.Wires} {g : ℕ → Fp} (hw : Circ.Holds m w 2816 fun _ => g)
    (sp : Space m 5632) {β : Type} {P : Result β → Prop} {F : program.Wires × program.Program → Result β}
    (k : ∀ z m', Did pts c m z.2 m' 5632 [] 0 0 → m'.kept = m.kept → ((∀ x, m.wait x = false) → ∀ x, m'.wait x = false) →
      Wired z.2 m' z.1 2816 (fun j => slot g (j % 11) (255 - j / 11)) → P (F z)) :
    P (do
        let (slots1, p) ← program.Program.map c w program.Mapping.Slots
        let i ← N * POLYNOMIALS
        let mirrored1 ← attempt_round_loop0 { start := 0#usize, «end» := N } p slots1
          (alloc.vec.Vec.with_capacity program.Wire i)
        let z ← program.Program.list p (alloc.vec.Vec.deref mirrored1)
        F z) := by
  have s1 := sp.1.1; have s2 := sp.1.2
  refine pre_any (map_spec h (hw.isW c) .Slots ⟨by show m.wires + (wv w).len < _; rw [hw.has.len]; omega, hw.has.made⟩) ?_
  rintro ⟨sl, c1⟩ ⟨i1, w1, e1⟩
  simp only [Std.uncurry]
  have a1 := map_adds f hw.has.len (mapOf .Slots)
  have v1 := map_has hw.has (mapOf .Slots)
  have r1 := map_ready hw.ready (mapOf .Slots)
  have mo : (m.map (wv w) (mapOf .Slots)).1 = Wv.run m.wires 2816 := by simp [Prog.map, Prog.node, hw.has.len]
  rw [mo] at w1 v1 r1
  rw [show N = 256#usize by unfold N; rfl, show POLYNOMIALS = 11#usize by unfold POLYNOMIALS; rfl]
  refine pre_any (show (256#usize * 11#usize : Result Usize) ⦃ r => r.val = 2816 ⦄ by step*) fun i _ => ?_
  refine pre_any (Batch.mirror_spec i1 w1 v1.made _ (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun mir hm => ?_
  set L := (alloc.vec.Vec.deref mir).val.map (·.val) with hL
  have eL : L = (List.range 256).flatMap fun k => (List.range 11).map fun b => m.wires + 256 * b + (255 - k) := by
    rw [hL, Audit.deref_val, hm]; rfl
  have ll : L.length = 2816 := by
    rw [eL, List.length_flatMap]; simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  have lg (j : ℕ) (hj : j < 2816) : L.getD j 0 = m.wires + (256 * (j % 11) + (255 - j / 11)) := by
    have := Batch.flatMap_range_get (fun k b => m.wires + 256 * b + (255 - k)) 11 256 (j / 11) (j % 11) (by omega) (by omega)
    rw [show 11 * (j / 11) + j % 11 = j by omega] at this
    rw [List.getD_eq_getElem?_getD, eL, this, Nat.add_assoc]; rfl
  refine pre_any (list_spec i1 _ (by show _ + L.length < _; have := a1.grows.lists.2; omega)) ?_
  rintro ⟨w2, c2⟩ ⟨i2, hw2, e2⟩
  have a2 := (list_adds a1.fine L).mono ll.le
  refine k _ _ (.of_adds f ⟨i2, e1.trans e2, a1.trans a2⟩) rfl (fun hm x => ?_)
    ⟨hw2.1 ▸ hw2, hw2.1 ▸ list_has ll fun j hj => ?_, hw2.1 ▸ list_ready fun x hx => ?_⟩
  · simp [Prog.list, Prog.map, Prog.node, hm, hw.ready]
  · rw [lg j hj]
    have := v1.val (256 * (j % 11) + (255 - j / 11)) (by omega)
    rw [get_run] at this
    refine this.congr fun _ => ?_
    rw [show mapOf .Slots = .slots from rfl, Batch.slots_apply _ _ (by omega), show (256 * (j % 11) + (255 - j / 11)) / 256 = j % 11 by omega,
      show (256 * (j % 11) + (255 - j / 11)) % 256 = 255 - j / 11 by omega]
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have e := lg j (ll ▸ hj)
    rw [List.getD_eq_getElem _ _ hj] at e
    exact Bool.eq_false_iff.2 fun hh => r1 ⟨256 * (j % 11) + (255 - j / 11), (by show _ < 2816; have := ll ▸ hj; omega), by rw [get_run, ← e]; exact hh⟩

def uLow (r : Row) (x : ℕ → ℕ → Fp) (g : ℕ → Fp) (n : ℕ) (M : Fp) : Low :=
  ((List.range 11).map fun b => (scaleOf r b • slot (x (n / 256)) b (n % 256), slot g b (255 - n % 256)), 0 - M)

theorem crossing_spec (h : Is c m) (f : m.Fine pts) {cls : Params} {k : Proof.Class} (hk : ClassReads cls k) {made : Slice packed.prepare.Made}
    {x : ℕ → ℕ → Fp} (K : Usize) (hK : K.val ≤ 4 * made.val.length) (h32 : K.val ≤ 32)
    (hm : ∀ b (hb : b < made.val.length), Wired c m made.val[b].nx 11264 fun g => x (4 * b + g / 2816) (g % 2816))
    {mir : program.Wires} {g : ℕ → Fp} (hw : Wired c m mir 2816 fun j => slot g (j % 11) (255 - j / 11))
    (tk : m.PreTake true (256 * K.val)) (sp : Space m (16384 * K.val)) {u : alloc.vec.Vec program.Masked} (hu : u.val = []) :
    attempt_round_loop1 ⟨0#usize, K⟩ c cls made mir u ⦃ z => ∃ m', Did pts c m z.1 m' (16384 * K.val)
      ((List.range (256 * K.val)).map fun n => uLow k.row x g n (pts true (m.taken true + n))) 0 (256 * K.val) ∧ m'.kept = m.kept ∧
      m'.products = m.products + 2816 * K.val ∧ z.2.val.length = K.val ∧ ∀ τ (hτ : τ < z.2.val.length), (wv z.2.val[τ].values).listed = 0 ∧
        m'.Has (wv z.2.val[τ].values) 256 fun ys j => pts true (m.taken true + 256 * τ + j) + ys (m.count + 256 * τ + j) ⦄ := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hco : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
  have tk' : m.taken true + 256 * K.val ≤ m.dealt true := tk
  unfold attempt_round_loop1
  refine span_loop _ (fun q (z : program.Program × alloc.vec.Vec program.Masked) => ∃ m', Did pts c m z.1 m' (16384 * q)
      ((List.range (256 * q)).map fun n => uLow k.row x g n (pts true (m.taken true + n))) 0 (256 * q) ∧ m'.kept = m.kept ∧
      m'.products = m.products + 2816 * q ∧ z.2.val.length = q ∧ ∀ τ (hτ : τ < z.2.val.length), (wv z.2.val[τ].values).listed = 0 ∧
        m'.Has (wv z.2.val[τ].values) 256 fun ys j => pts true (m.taken true + 256 * τ + j) + ys (m.count + 256 * τ + j))
    _ _ _ _ (by simp) ⟨m, .refl h f _, rfl, rfl, by simp [hu], by simp [hu]⟩ ?_ ?_
  · rintro i it it' ⟨c1, v⟩ _ hi e ⟨m1, d1, k1, p1, l1, w1⟩
    have hi : i.val < K.val := hi
    dsimp only at d1 l1 w1
    have sp1 : Space m1 16384 := sp.rest d1 (by omega)
    have T := d1.taken.2
    have Cn : m1.count = m.count + 256 * i.val := by rw [d1.count.1, List.length_map, List.length_range]
    simp only [attempt_round_loop1.body, e, bind_tc_ok]
    step with dist_attempts_spec as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨a, ha⟩
    step with dist_attempts_spec as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    rw [h1] at h2; rw [h3] at h4; rw [hco, h2] at ha
    have hb : i4.val < made.val.length := by omega
    step as ⟨md, hmd⟩
    step as ⟨i5, h5⟩
    rw [hco] at h5
    have W := hmd ▸ (hm _ hb).went d1.went
    have top : (if (wv md.nx).listed ≠ 0 then (wv md.nx).base + a.val else (wv md.nx).base + (wv md.nx).step * a.val) < 2 ^ 32 := by
      split
      · next hl => have := W.has.listed hl; have := sp1.1.2; omega
      · next hl =>
        have := lt_missing d1.went.is (W.has.val a.val (by omega)).1
        simp only [Wv.get, not_not.1 hl, if_true] at this; omega
    refine spec_bind (Wires.slice_spec W.isW ⟨a, i5⟩ (by simp; omega) (by rw [W.len]; simp; omega) top) fun w hw' => ?_
    have hx := W.has.slice (a := a.val) (b := i5.val) (by omega) (by omega)
    rw [show i5.val - a.val = 2816 by omega] at hx
    have M := hw.went d1.went
    have t1 : m1.PreTake true 256 := by show _ ≤ _; rw [T, d1.went.grows.same.2.2.1]; omega
    refine spec_bind (Batch.cross_spec d1.went.is d1.went.fine hw' hx (ready_slice W.ready (by rw [W.len]; show i5.val ≤ _; omega)) M.isW M.has M.ready cls hk t1
      (fun j hj => by rw [add_assoc]; exact d1.went.fine.unused true _ (by omega) (by have : _ ≤ _ := t1; omega)) sp1.1
      ⟨by have := sp1.2.1; omega, by have := sp1.2.2; omega⟩) ?_
    rintro ⟨mk, c2⟩ ⟨m2, g2, t2, f2, n2, p2, -, h2', s2, k2, pl⟩
    dsimp only at g2 h2' pl ⊢
    step as ⟨v2, hv2⟩
    have D2 : Did pts c1 m1 c2 m2 16384 ((List.range 256).map fun q => uLow k.row x g (256 * i.val + q)
        (pts true (m.taken true + (256 * i.val + q)))) 0 256 := by
      refine ⟨g2, fun ys => ?_, ⟨f2, t2⟩, ⟨by rw [n2, List.length_map, List.length_range], by simp⟩, by omega⟩
      have b := (steps_one.1 (s2 ys)).2.1.1
      rw [show (maskedOpen true 256 ((List.range 11).map fun b => (fun k' => scaleOf k.row b • slot (after a.val
        fun g => x (4 * i4.val + g / 2816) (g % 2816)) b k', fun k' => slot g ((11 * k' + b) % 11) (255 - (11 * k' + b) / 11))) (0 : ℕ → Fp) :
        Program Fp (ℕ → Fp)).first = (List.range 256).map fun i => ⟨((List.range 11).map fun b => (fun k' => scaleOf k.row b • slot (after a.val
        fun g => x (4 * i4.val + g / 2816) (g % 2816)) b k', fun k' => slot g ((11 * k' + b) % 11) (255 - (11 * k' + b) / 11))).map
        fun z => (z.1 i, z.2 i), 0, some true⟩ from rfl, masks_same (o := some true) (by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; rfl),
        List.length_map, List.length_range, List.zipWith_map, List.zipWith_self] at b
      rw [b]
      refine congrArg _ (List.map_congr_left fun q hq => ?_)
      have hq := List.mem_range.1 hq
      rw [uLow, (pair_at hq).1, (pair_at hq).2, List.map_map]
      refine congrArg₂ Prod.mk (List.map_congr_left fun b hb => ?_) (by dsimp only [Option.elim]; rw [T, Nat.add_assoc])
      have hb := List.mem_range.1 hb
      simp only [Function.comp, (pair_at hb).1, (pair_at hb).2]
      rw [slot_congr (x' := x i.val) (fun y hy => by rw [after]; congr 1 <;> omega) _ hb]
    refine ⟨_, rfl, m2, (d1.trans D2).cast (by omega) (range_block 256 i.val _).symm rfl (Nat.mul_succ ..).symm, k2.trans k1,
      by rw [p2, p1, Nat.mul_succ, Nat.add_assoc], by simp [hv2, l1],
      fun τ hτ => ?_⟩
    simp only [hv2] at hτ ⊢
    by_cases hl : τ < v.val.length
    · simp only [List.getElem_append_left hl]
      exact ⟨(w1 τ hl).1, (w1 τ hl).2.grows g2.grows⟩
    · obtain rfl : τ = i.val := by simp at hτ; omega
      simp only [List.getElem_append_right (show v.val.length ≤ i.val by omega), l1, Nat.sub_self, List.getElem_cons_zero]
      exact ⟨pl, h2'.congr fun ys j hj => by rw [below, if_pos hj, T, Cn]⟩
  · rintro it it' ⟨c1, v⟩ e I
    simp only [attempt_round_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem read_smul (V : Dealt) (a : Fp) (x : Affine) : MoulinMajority.read V (a • x) = a • MoulinMajority.read V x := rfl
theorem read_slot (V : Dealt) (x : ℕ → Affine) (b k : ℕ) : MoulinMajority.read V (slot x b k) = slot (fun i => MoulinMajority.read V (x i)) b k :=
  map_slot' (readAt V) x b k
theorem us_read (V : Dealt) (r : Broadcast G) : (crossRelations t r).map (fun x => (x.1.map fun p => (MoulinMajority.read V p.1, MoulinMajority.read V p.2), MoulinMajority.read V x.2)) =
    (List.range (256 * t.attempts)).map fun n => uLow t.row (fun τ g => MoulinMajority.read V (nonceCoeffs t r τ g)) (fun g => MoulinMajority.read V (keptValue t g)) n
      (MoulinMajority.read V (keptValue t (2816 + n))) := by
  rw [crossRelations, List.map_map]
  refine List.map_congr_left fun n _ => congrArg₂ Prod.mk ((List.map_map ..).trans (List.map_congr_left fun b _ => ?_)) (zero_sub _).symm
  simp only [Function.comp, read_smul, read_slot]
end Refine.MoulinMajorityFull.PackedRun
