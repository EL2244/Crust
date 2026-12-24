import Refine.Serac.Proof.Turns.Reads
import Refine.SeedEngine.Proof.Run.Gifts
import Refine.SeedEngine.Proof.Program.Kit
import Refine.SeedEngine.Proof.Bundle.Read
/-! # The calls of the run that give values -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (Ring node shown step lanesOf)
open Refine.SeedEngine.Batch.Build (vec)
open Turn
variable {r : run.Run} {w : Wire} {u : Public} {p : Place} {z : Except Abort Unit × run.Run}

/-- r with the points d at the wire w. -/
def setPoint (r : run.Run) (w : Wire) (d : store.Data) : run.Run := { r with store.points := vec (r.store.points.val.set w.val d) }
theorem give_some {ring c d} (h : give w ring c d r = some z) : z = (.ok (), setPoint r w d) ∧ w.val < r.plan.nodes.val.length ∧
    w.val < r.store.points.val.length ∧ (node r.plan w.val).ring = ring ∧ (node r.plan w.val).count.val = c ∧ c < 2 ^ 32 ∧
    (node r.plan w.val).op = .Given ∧ Until r (node r.plan w.val).ready.val := by
  unfold give at h; dsimp only at h; split at h
  · exact ⟨(Option.some.inj h).symm, ‹_›⟩
  · cases h
theorem calm_give (w ring c d) : Calm (give w ring c d) := fun _ _ h => ⟨_, _, (give_some h).1⟩
theorem calm_giveRing (m h w n x) : Calm (giveRing m h w n x) :=
  (reads_look _).calm.then fun _ => (reads_need _).calm.then fun _ => calm_give _ _ _ _
theorem calm_giveBits (m w x) : Calm (giveBits m w x) := (reads_look _).calm.then fun _ => (reads_need _).calm.then fun _ => calm_give _ _ _ _
theorem calm_givePrimes (w x) : Calm (givePrimes w x) := calm_give _ _ _ _
theorem calm_giveResidues (w x) : Calm (giveResidues w x) := calm_give _ _ _ _
theorem calm_giveF (w x) : Calm (giveF w x) := calm_give _ _ _ _
theorem calm_reveal (u x) : Calm (reveal u x) := fun r z h => by unfold reveal at h; dsimp only at h; split at h <;> cases h; exact ⟨_, _, rfl⟩
theorem calm_enter (u x) : Calm (enter u x) := fun r z h => by unfold enter at h; dsimp only at h; split at h <;> cases h; exact ⟨_, _, rfl⟩
theorem calm_hand (p ring c d) : Calm (hand p ring c d) := fun r z h => by unfold hand at h; dsimp only at h; split at h <;> cases h; exact ⟨_, _, rfl⟩
theorem set_val {T : Type} (v : alloc.vec.Vec T) (i : Usize) (x : T) : (vec (v.val.set i.val x)).val = v.val.set i.val x := by
  rw [← Batch.Build.Code.set_vec]; simp
/-- A gift at one wire leaves the points of another as they are. -/
theorem point_setPoint {w' : Wire} (d) (h : w' ≠ w) : point w' (setPoint r w d) = (point w' r).map fun a => (a.1, setPoint r w d) := by
  have : w.val ≠ w'.val := fun e => h (UScalar.eq_of_val_eq e.symm)
  simp only [point, look, setPoint, set_val, List.getElem?_set_ne this, Option.map_map]
  rfl
theorem point_setPoint_same {d ring c} (h : give w ring c d r = some z) : point w z.2 = some (.ok (d, c), z.2) := by
  obtain ⟨rfl, a, b, -, rfl, -⟩ := give_some h
  simp [point, look, setPoint, set_val, a, b, node]

/-! ## Words -/
theorem u32_val (x : U32) : u32 x.val = x := by
  cases x; simp only [u32, UScalar.val, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem u64_val (x : U64) : u64 x.val = x := by
  cases x; simp only [u64, UScalar.val, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem val_u64 (n : ℕ) : (u64 n).val = n % 2 ^ 64 := BitVec.toNat_ofNat ..
theorem dataQ_eq {v : alloc.vec.Vec U32} (h : Red v.val) : dataQ (v.val.map res) = .Residues v := by
  unfold dataQ
  congr 1
  refine (Batch.Build.vec_eq ?_).symm
  rw [List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun y hy => ?_)
  have : (res y).val = y.val := ZMod.val_cast_of_lt (h y hy)
  simp [this, u32_val]
theorem dataF_eq {v : alloc.vec.Vec seed_engine.fq.F} (h : RedF v.val) : dataF (elsF v.val) = .F v := by
  unfold dataF
  congr 1
  refine (Batch.Build.vec_eq ?_).symm
  rw [elsF, List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun y hy => ?_)
  have e : fCoeffs (elF y) = nats y.val := SeedEngine.Proof.Rings.fCoeffs_fOf (by simp [nats]) fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact h y hy b hb
  apply Aeneas.Std.Array.ext
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have h1 : i < y.val.length := h1
  simp [-List.ofFn_succ, e, nats, h1, u32_val]
theorem word_of_wide (l : List U64) (i : ℕ) (h : i < l.length) : u64 (wide l / 2 ^ (64 * i)) = l[i] := by
  refine UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun j => ?_)
  rw [val_u64, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 64
  · have := SeedEngine.Proof.bit_eq l (j + 64 * i)
    rw [show (j + 64 * i) / 64 = i by omega, show (j + 64 * i) % 64 = j by omega, getElem!_pos l i h] at this
    simpa [hj, bit] using this
  · have : l[i].val < 2 ^ 64 := l[i].hBounds
    simp [hj, Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))]
theorem dataK_eq (v : alloc.vec.Vec seed_engine.k.K) : dataK (elsK v.val) = .K v := by
  unfold dataK
  congr 1
  refine (Batch.Build.vec_eq ?_).symm
  rw [elsK, List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun y hy => ?_)
  have b := SeedEngine.Proof.Rings.wide_lt_K y
  have e : number (kBytes (elK y)) = wide y.val := by
    rw [elK, SeedEngine.Proof.Rings.kBytes_digits b, number_le, Nat.mod_eq_of_lt (by simpa using b)]
  apply Aeneas.Std.Array.ext
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have h1 : i < y.val.length := h1
  simp [-List.ofFn_succ, e, word_of_wide _ _ h1]
theorem packed_length (x : List Bool) : (packed x).length = (x.length + 63) / 64 := by simp [packed]
theorem bit_packed (x : List Bool) (i : ℕ) : bit (packed x) i = x.getD i false := by
  rw [SeedEngine.Proof.bit_eq]
  by_cases h : i / 64 < (x.length + 63) / 64
  · rw [getElem!_pos _ _ (by rwa [packed_length])]
    simp only [packed, List.getElem_map, List.getElem_range]
    rw [val_u64, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show i % 64 + 64 * (i / 64) = i by omega]
    simpa [Nat.mod_lt] using Batch.Proof.ofDigits_bit x i
  · rw [getElem!_neg _ _ (by rwa [packed_length]), List.getD_eq_default _ _ (by omega)]
    simp
theorem bit_flatMap {w : ℕ} (f : ℕ → List U64) (hf : ∀ c, (f c).length = w) (m c i : ℕ) (hc : c < m) (hi : i < 64 * w) :
    bit ((List.range m).flatMap f) (64 * (c * w) + i) = bit (f c) i := by
  rw [SeedEngine.Proof.bit_eq, SeedEngine.Proof.bit_eq, show (64 * (c * w) + i) / 64 = c * w + i / 64 by omega,
    show (64 * (c * w) + i) % 64 = i % 64 by omega]
  congr 2
  obtain ⟨k, rfl⟩ : ∃ k, m = c + (k + 1) := ⟨m - c - 1, by omega⟩
  have l1 : ((List.range c).flatMap f).length = c * w := by simp [List.length_flatMap, hf]
  rw [List.range_add, List.flatMap_append, List.range_succ_eq_map, List.map_cons, List.flatMap_cons]
  simp only [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), l1, Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [hf]; omega), Nat.add_zero]
theorem planes_packed {m n c} {l : List U64} (f : ℕ → List Bool) (hf : ∀ a, (f a).length = c)
    (e : ∀ a < n, ∀ i < c, bit l (64 * (a * ((c + 63) / 64)) + i) = (f a).getD i false) :
    Batch.Planes m n c ((List.range n).flatMap fun a => packed (f a)) (lanesOf m n c l) := by
  have hw (a) : (packed (f a)).length = (c + 63) / 64 := by rw [packed_length, hf]
  refine ⟨by simp [List.length_flatMap, hw], fun a ha i h1 h2 => ?_, List.map_congr_left fun i hi => Finset.sum_congr rfl fun a ha => ?_⟩
  · rw [bit_flatMap _ hw _ _ _ ha h2, bit_packed, List.getD_eq_default _ _ (by rw [hf]; exact h1)]
  · have hi := List.mem_range.1 hi
    rw [bit_flatMap _ hw _ _ _ (Finset.mem_range.1 ha) (by omega), bit_packed, e a (Finset.mem_range.1 ha) i hi]

/-! ## The calls -/
theorem until_eq {n : Usize} (g : Until r n.val) : run.Run.open_until r n = ok true := by
  have e : r.done ≤ n := by have := g.2; scalar_tac
  unfold run.Run.open_until
  simp only [Batch.Proof.stageEq_eq, bind_tc_ok]
  rcases g.1 with c | c <;> simp [c, e]
theorem node_eq (h : w.val < r.plan.nodes.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) r.plan.nodes w = ok (node r.plan w.val) := cell_eq (by simp [node, h])
theorem given_eq {ring c d} (h : give w ring c d r = some z) : run.Run.impl.given r w ring = ok true := by
  obtain ⟨-, a, -, b, -, -, o, g⟩ := give_some h
  simp [run.Run.impl.given, node_eq a, Batch.Proof.ringEq_eq, b, o, until_eq g]
theorem put_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    ∃ y, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (y, fun x => vec (v.val.set i.val x)) := by
  obtain ⟨⟨y, back⟩, e, -, hb⟩ := spec_imp_exists (show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i
    ⦃ y back => True ∧ back = v.set i ⦄ by step*)
  exact ⟨y, by rw [e, hb]; congr 2; funext x; exact Batch.Build.Code.set_vec ..⟩
theorem len_count {T : Type} {v : alloc.vec.Vec T} {n : Usize} (h : v.val.length = n.val) : v.len = n := UScalar.eq_of_val_eq (by simpa using h)
theorem reduced_q {v : alloc.vec.Vec U32} (h : Red v.val) : store.Data.reduced (.Residues v) .Residue = ok (.Residues v) :=
  Batch.Proof.Range.reduced_ok (by simpa [Batch.InRange] using h)
theorem reduced_f {v : alloc.vec.Vec seed_engine.fq.F} (h : RedF v.val) : store.Data.reduced (.F v) .F = ok (.F v) := Batch.Proof.Range.reduced_ok h
theorem give_residues_eq {x} (h : giveResidues w x r = some z) (v : alloc.vec.Vec U32) (hr : Red v.val) (e : v.val.map res = x) :
    run.Run.give_residues r w v = ok z.2 := by
  subst e
  have g := given_eq h
  obtain ⟨rfl, a, b, ring, c, -⟩ := give_some h
  obtain ⟨y, p⟩ := put_eq r.store.points w b
  simp [run.Run.give_residues, g, node_eq a, len_count (c.trans (List.length_map _)).symm, p, massert, dataQ_eq hr, setPoint, ring, reduced_q hr]
theorem give_f_eq {x} (h : giveF w x r = some z) (v : alloc.vec.Vec seed_engine.fq.F) (hr : RedF v.val) (e : elsF v.val = x) :
    run.Run.give_f r w v = ok z.2 := by
  subst e
  have g := given_eq h
  obtain ⟨rfl, a, b, -, c, -⟩ := give_some h
  obtain ⟨y, p⟩ := put_eq r.store.points w b
  simp [run.Run.give_f, g, node_eq a, len_count (c.trans (List.length_map _)).symm, p, massert, dataF_eq hr, setPoint, reduced_f hr]
theorem ceil_eq (n : Usize) : ∃ k, core.num.Usize.div_ceil n 64#usize = ok k ∧ k.val = (n.val + 63) / 64 :=
  spec_imp_exists (show core.num.Usize.div_ceil n 64#usize ⦃ k => k.val = (n.val + 63) / 64 ⦄ by step as ⟨k, hk⟩; exact hk)
theorem cleared {m n} (hm : Degree m) (hn : n ≤ m) (v : alloc.vec.Vec U64) (c : Usize) (hl : v.val.length = n * ((c.val + 63) / 64)) {l}
    (hp : Batch.Planes m n c.val l (lanesOf m n c.val v.val)) : ∃ s back t, lift (alloc.vec.Vec.deref_mut v) = ok (s, back) ∧
      seed_engine.run.clear_fill s c = ok t ∧ back t = vec l := by
  obtain ⟨⟨s, back⟩, e, e1, e2⟩ := spec_imp_exists (Batch.Proof.Gifts.open_words v)
  obtain ⟨t, f, ht⟩ := spec_imp_exists (Batch.Proof.Parts.clear_fill_spec m n s c (e1 ▸ hl))
  exact ⟨s, back, t, e, f, Batch.Build.vec_eq ((e2 t).trans (ht.inj hm hn (e1 ▸ hp)))⟩
theorem give_bits_eq {m x} (h : giveBits m w x r = some z) (v : alloc.vec.Vec U64) (hl : v.val.length = m * ((x.length + 63) / 64))
    (e : lanesOf m m x.length v.val = x) : run.Run.give_bits r w v = ok z.2 := by
  obtain ⟨_, h0, h⟩ := (reads_look _).bind h
  cases look_some h0
  obtain ⟨sm, h⟩ := need_bind h
  have g := given_eq h
  obtain ⟨rfl, a, b, -, c, big, -⟩ := give_some h
  obtain ⟨y, p⟩ := put_eq r.store.points w b
  obtain ⟨k, ek, hk⟩ := ceil_eq (node r.plan w.val).count
  have hm := sm.1
  have em := sm.2.1
  obtain ⟨s, back, t, e1, e2, e3⟩ := cleared hm le_rfl v (node r.plan w.val).count (c ▸ hl)
    (l := (List.range m).flatMap fun a => packed (x.map fun y => (coords m y).testBit a)) (by
      rw [c]
      refine planes_packed _ (by simp) fun a ha i hi => ?_
      have : x[i] = lane m ((x.length + 63) / 64) v.val i := by
        conv_lhs => rw [List.getElem_of_eq e.symm]
        simp [lanesOf, lane, Batch.bitK]
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, this, Batch.Proof.coords_lane hm _ _ _ ha])
  obtain ⟨words, ew, hw⟩ := spec_imp_exists (show r.small.m * k ⦃ y => y.val = v.val.length ⦄ by
    have := v.property
    have : r.small.m.val * k.val = v.val.length := by rw [em, hk, c, hl]
    step*)
  simp [run.Run.give_bits, g, node_eq a, ek, ew, len_count hw.symm, e1, e2, e3, p, massert, setPoint]
theorem one_plane {x : List Bool} (v : alloc.vec.Vec U64) (c : Usize) (hc : c.val = x.length) (hl : v.val.length = (x.length + 63) / 64)
    (e : ∀ i (hi : i < x.length), bit v.val i = x[i]) : ∃ s back t, lift (alloc.vec.Vec.deref_mut v) = ok (s, back) ∧
      seed_engine.run.clear_fill s c = ok t ∧ back t = vec (packed x) := by
  refine cleared (m := 2) (by simp [Degree]) (n := 1) (by omega) v c (by rw [hl, hc, one_mul]) ?_
  have := planes_packed (m := 2) (n := 1) (l := v.val) (fun _ => x) (fun _ => hc.symm) fun a ha i hi => by
    obtain rfl : a = 0 := by omega
    rw [List.getD_eq_getElem _ _ (hc ▸ hi), ← e i (hc ▸ hi)]; simp
  simpa using this
theorem give_public_eq {x} (h : reveal u x r = some z) (v : alloc.vec.Vec U64) (hl : v.val.length = (x.length + 63) / 64)
    (e : ∀ i (hi : i < x.length), bit v.val i = x[i]) : run.Run.give_public r u v = ok z.2 := by
  unfold reveal at h; dsimp only at h; split at h
  swap; · cases h
  rename_i g
  obtain ⟨a, b, c, -, d, g⟩ := g
  cases h
  obtain ⟨y, p⟩ := put_eq r.store.publics u b
  obtain ⟨k, ek, hk⟩ := ceil_eq (shown r.plan u.val).count
  obtain ⟨s, back, t, e1, e2, e3⟩ := one_plane v _ c hl e
  have at' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) r.plan.publics u = ok (shown r.plan u.val) := cell_eq (by simp [shown, a])
  simp [run.Run.give_public, at', until_eq g, d, ek, len_count (show v.val.length = k.val by rw [hl, hk, c]), e1, e2, e3, p, massert]
theorem pred_eq {n : Usize} (h : 1 ≤ n.val) : ∃ k, n - 1#usize = ok k ∧ k.val = n.val - 1 :=
  spec_imp_exists (show n - 1#usize ⦃ k => k.val = n.val - 1 ⦄ by step*)
theorem enter_bits_eq {x} (h : enter w x r = some z) (v : alloc.vec.Vec U64) (hl : v.val.length = (x.length + 63) / 64)
    (e : ∀ i (hi : i < x.length), bit v.val i = x[i]) : run.Run.enter_bits r w v = ok z.2 := by
  unfold enter at h; dsimp only at h; split at h
  swap; · cases h
  rename_i g
  obtain ⟨a, b, ring, c, -, me, known, g⟩ := g
  cases h
  obtain ⟨y, p⟩ := put_eq r.store.values w b
  obtain ⟨k, ek, hk⟩ := ceil_eq (node r.plan w.val).count
  obtain ⟨s, back, t, e1, e2, e3⟩ := one_plane v _ c hl e
  have en : run.Run.entered r w .Bit = ok true := by
    obtain ⟨y, ey, hy⟩ := spec_imp_exists (show run.Run.entered r w .Bit ⦃ b => b = true ⦄ by
      unfold run.Run.entered
      rw [node_eq a, bind_tc_ok]
      apply spec_bind (Pₘ := fun b => b = true)
      · rcases g with ⟨o, g1, g⟩ | ⟨⟨U, o⟩, g⟩
        · obtain ⟨k, ek, hk⟩ := pred_eq g1
          simp [o, ek, until_eq (hk ▸ g)]
        · simp [o, until_eq g]
      rintro _ rfl
      simp only [Batch.Proof.ringEq_eq, ring, bind_tc_ok, decide_true, if_true]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have c := Batch.Proof.bit_one ha hb
      rw [known] at c
      rw [if_pos (UScalar.eq_of_val_eq c)]
      exact (spec_ok _).2 rfl)
    rw [ey, hy]
  simp [run.Run.enter_bits, en, node_eq a, ek, len_count (show v.val.length = k.val by rw [hl, hk, c]), e1, e2, e3, p, massert]
theorem hand_some {ring c d} (h : hand p ring c d r = some z) (n : Usize) (hn : n.val = c) : run.Run.handed r p ring n = ok true ∧
    p.val < r.store.handed.val.length ∧ z.2 = { r with store.handed := vec (r.store.handed.val.set p.val d) } := by
  unfold hand at h; dsimp only at h; split at h
  swap; · cases h
  rename_i g
  obtain ⟨a, b, ring, c, -, kind, g1, g⟩ := g
  cases h
  refine ⟨?_, b, rfl⟩
  obtain ⟨k, ek, hk⟩ := pred_eq g1
  have at' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) r.plan.steps p = ok (step r.plan p.val) := cell_eq (by simp [step, a])
  have ec : (step r.plan p.val).count = n := UScalar.eq_of_val_eq (c.trans hn.symm)
  rcases kind with ⟨y, o⟩ | ⟨y, o⟩ <;> simp [run.Run.handed, at', o, Batch.Proof.ringEq_eq, ring, ec, ek, until_eq (hk ▸ g)]
theorem hand_residues_eq {c x} (h : hand p .Residue c (dataQ x) r = some z) (v : alloc.vec.Vec U32) (hl : v.val.length = c) (hr : Red v.val)
    (e : v.val.map res = x) : run.Run.hand_residues r p v = ok z.2 := by
  subst e
  obtain ⟨a, b, c⟩ := hand_some h v.len (by simpa using hl)
  obtain ⟨y, p⟩ := put_eq r.store.handed p b
  simp [run.Run.hand_residues, a, c, p, massert, dataQ_eq hr, reduced_q hr]
theorem hand_f_eq {c x} (h : hand p .F c (dataF x) r = some z) (v : alloc.vec.Vec seed_engine.fq.F) (hl : v.val.length = c) (hr : RedF v.val)
    (e : elsF v.val = x) : run.Run.hand_f r p v = ok z.2 := by
  subst e
  obtain ⟨a, b, c⟩ := hand_some h v.len (by simpa using hl)
  obtain ⟨y, p⟩ := put_eq r.store.handed p b
  simp [run.Run.hand_f, a, c, p, massert, dataF_eq hr, reduced_f hr]
theorem hand_k_eq {c x} (h : hand p .K c (dataK x) r = some z) (v : alloc.vec.Vec seed_engine.k.K) (hl : v.val.length = c)
    (e : elsK v.val = x) : run.Run.hand_k r p v = ok z.2 := by
  subst e
  obtain ⟨a, b, c⟩ := hand_some h v.len (by simpa using hl)
  obtain ⟨y, p⟩ := put_eq r.store.handed p b
  simp [run.Run.hand_k, a, c, p, massert, dataK_eq]
theorem settle_eq (h : settle r = some z) : run.Run.settle r = ok (match z.1 with | .ok _ => .Ok () | .error e => .Err e, z.2) := by
  unfold settle at h; split at h
  swap; · cases h
  rename_i g
  rw [g.choose_spec]
  generalize g.choose = a at h
  obtain ⟨_ | _, s⟩ := a <;> cases h <;> rfl

end Refine.Serac.Proof
