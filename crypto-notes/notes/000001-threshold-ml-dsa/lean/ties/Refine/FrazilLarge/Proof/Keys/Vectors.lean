import Refine.FrazilLarge.Proof.Keys.Group
import Refine.FrazilLarge.Proof.Keys.Seen
import Refine.LargeEngine.Proof.Calls.Planes
import Refine.LargeEngine.Proof.Laws
/-! The vectors of a share, their bytes, and vectors from bytes. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA)
open Refine.Mldsa (vq AllRed IsMatrix Gives used matrixOf read)
open Refine.SeedEngine.Proof Calls
open Refine.Frazil (publicKey)
open Refine.Frazil.Proof.Keys (publicKey_length publicKey_take matrix_eq reds t_length nats_flat pack_length pack_inj unpackQ_some
  unpackQ_pack flat_inj flat_length flattened flattened_mut nats_inj nats_lt full_slice split_length split_lt pack_split grown)
namespace Proof
open Refine.LargeEngine.Proof Refine.LargeEngine.Calls
open Refine.Frazil.Proof.Keys (flat_chunks split_pack)

theorem blocks_inj {α : Type} {f g : ℕ → List α} {a : ℕ} (hl : ∀ c < a, (f c).length = (g c).length)
    (e : (List.range a).flatMap f = (List.range a).flatMap g) : ∀ c < a, f c = g c := by
  induction a with
  | zero => nofun
  | succ a ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e (hl a (by omega))
    intro c hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with d | rfl
    exacts [ih (fun c hc => hl c (by omega)) e1 c d, e2]
theorem mapM_some {α β : Type} {f : α → Option β} {g : α → β} {l : List α} (h : ∀ x ∈ l, f x = some (g x)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.mapM_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]; rfl
theorem low_of_lt {ρ : Ring} {bits y : ℕ} (h : y < size ρ) (h' : y < 2 ^ bits) : low ρ bits y = y := by
  rw [low, ← Int.natCast_mod, Int.toNat_natCast, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h']
section
variable {ρ : Ring} {Self : Type} {ty : UScalarTy} {x x' : Planes Self (UScalar ty)} {a n bits : ℕ}
theorem shown_lt (g : Grid) (c : ℕ) : ∀ y ∈ g.shown ρ bits c, y < 2 ^ bits := fun y hy => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem low_seen (h : Shaped ρ x a n) (e : ρ ≠ .Bit) (lt : ∀ y ∈ x.data.val, y.val < 2 ^ bits) {c i : ℕ} (hc : c < a) (hi : i < n) :
    low ρ bits ((seen ρ x).val c i) = (x.data.val[c * n + i]!).val := by
  have l : c * n + i < x.data.val.length := h.length_of_ne e ▸ index_lt hc hi
  rw [h.word e c hi, getElem!_pos x.data.val _ l, low_of_lt (h.below e _ (List.getElem_mem _)) (lt _ (List.getElem_mem _))]
/-- Planes with narrow words are fixed by their bytes. -/
theorem shaped_inj (k : ty = wordOf ρ) (e : ρ ≠ .Bit) (h : Shaped ρ x a n) (h' : Shaped ρ x' a n) (lt : ∀ y ∈ x.data.val, y.val < 2 ^ bits)
    (lt' : ∀ y ∈ x'.data.val, y.val < 2 ^ bits) (eq : (seen ρ x).bytes ρ bits = (seen ρ x').bytes ρ bits) : x = x' := by
  refine h.ext k h' fun c hc i hi => ?_
  rw [Grid.bytes, Grid.bytes, seen_planes, seen_planes, h.planes, h'.planes] at eq
  have l : ∀ c, ((seen ρ x).shown ρ bits c).length = ((seen ρ x').shown ρ bits c).length := fun c => by simp [h.count, h'.count]
  have := pack_inj (shown_lt _ c) (shown_lt _ c) (l c) (blocks_inj (fun c _ => by rw [pack_length, pack_length, l]) eq c hc)
  rw [Grid.shown, Grid.shown, seen_count, seen_count, h.count, h'.count] at this
  have := List.map_inj_left.1 this i (List.mem_range.2 hi)
  rw [low_seen h e lt hc hi, low_seen h' e lt' hc hi] at this
  rw [h.word e c hi, h'.word e c hi, this]
theorem one_plane (h : Shaped ρ x 1 n) (e : ρ ≠ .Bit) (lt : ∀ y ∈ x.data.val, y.val < 2 ^ bits) :
    (seen ρ x).bytes ρ bits = pack bits (nats x.data.val) := by
  have l := h.length_of_ne e
  rw [Grid.bytes, seen_planes, h.planes, List.range_one, List.flatMap_singleton, Grid.shown, seen_count, h.count]
  congr 1
  refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, low_seen h e lt Nat.one_pos (by simpa using h1), Nat.zero_mul, Nat.zero_add,
    getElem!_pos x.data.val i (by simpa using h2)]
  simp [nats]
/-- Bytes of the right length with no fill bits are planes. -/
theorem gridOf_full (e : ρ ≠ .Q) (hs : 2 ^ bits ≤ size ρ) {len : ℕ} (hl : 8 * len = n * bits) {b : Bytes} (hb : b.length = a * len) :
    ∃ g, gridOf ρ bits a n b = some g ∧ g.planes = a ∧ g.count = n ∧ g.bytes ρ bits = b ∧ ∀ c < a, ∀ i < n, ∃ y < 2 ^ bits, g.val c i = (y : ℕ) := by
  have el : (n * bits + 7) / 8 = len := by omega
  have lc : ∀ c < a, ((b.drop (c * len)).take len).length = len := fun c hc => by
    have := succ_mul_le (n := len) hc
    simp; omega
  let L := (List.range a).map fun c => split bits n (number ((b.drop (c * len)).take len))
  have at' : ∀ c < a, L.getD c [] = split bits n (number ((b.drop (c * len)).take len)) := fun c hc => by
    rw [List.getD_eq_getElem _ _ (by simpa [L] using hc)]; simp [L]
  have lt : ∀ c < a, ∀ i < n, (L.getD c []).getD i 0 < 2 ^ bits := fun c hc i hi => by
    rw [at' c hc, List.getD_eq_getElem _ _ (by rwa [split_length])]
    exact split_lt _ _ _ _ (List.getElem_mem _)
  refine ⟨.ofLists n L, ?_, by simp [L], rfl, ?_, fun c hc i hi => ⟨_, lt c hc i hi, rfl⟩⟩
  · simp only [gridOf, el]
    rw [if_pos hb, mapM_some (g := fun c => split bits n (number ((b.drop (c * len)).take len))) fun c hc => ?_]
    · rfl
    · have l := lc c (List.mem_range.1 hc)
      have := number_lt ((b.drop (c * len)).take len)
      rw [show planeOf ρ bits n = unpack bits n by cases ρ <;> first | rfl | exact absurd rfl e, unpack,
        if_pos ⟨l.trans el.symm, this.trans_eq (by rw [l, Nat.mul_comm bits, ← hl, pow_mul]; rfl)⟩]
  · rw [Grid.bytes, ofLists_planes, List.length_map, List.length_range, List.flatMap_def]
    refine flat_chunks len _ _ (by simp [hb, Nat.mul_comm]) fun c hc => ?_
    have hc : c < a := by simpa using hc
    rw [List.getElem_map, List.getElem_range, Nat.mul_comm len]
    refine Eq.trans ?_ (pack_split (w := bits) (c := n) (by rw [lc c hc, hl]))
    congr 1
    refine List.ext_getElem (by simp [split_length]) fun i h1 h2 => ?_
    have hi : i < n := by simpa using h1
    simp only [Grid.shown, List.getElem_map, List.getElem_range, ofLists_val]
    rw [low_of_lt ((lt c hc i hi).trans_le hs) (lt c hc i hi), at' c hc, List.getD_eq_getElem _ _ h2]
theorem decoded {B : large_engine.base.Base Self (UScalar ty)} [Laws B ρ] (e : ρ ≠ .Q) (e' : ρ ≠ .Bit) (s : Slice U8) (planes count bits : Usize)
    (hp : planes.val < 2 ^ 16) (hc : count.val < 2 ^ 40) (hw : Width ρ bits.val) (hs : 2 ^ bits.val ≤ size ρ) {len : ℕ}
    (hl : 8 * len = count.val * bits.val) (hb : s.val.length = planes.val * len) : Planes.decode B s planes count bits ⦃ r => ∃ x, r = .Ok x ∧
      Shaped ρ x planes.val count.val ∧ (∀ y ∈ x.data.val, y.val < 2 ^ bits.val) ∧ (seen ρ x).bytes ρ bits.val = bytes s.val ⦄ := by
  obtain ⟨g, eg, g1, g2, g3, g4⟩ := gridOf_full (ρ := ρ) (a := planes.val) e hs hl (b := bytes s.val) (by simpa using hb)
  refine spec_mono (LargeEngine.Calls.Planes.decode_spec B s planes count bits hp hc hw) fun r hr => ?_
  rw [eg] at hr
  rcases r with x | _
  swap; · exact hr.elim
  have hx : Holds ρ x g := hr
  have sh := shaped_of_eq hx g1 g2
  refine ⟨x, rfl, sh, fun y hy => ?_, by rw [seen_bytes hx, g3]⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  obtain ⟨c, hc, i, hi, rfl⟩ := split_index (sh.length_of_ne e' ▸ hj)
  obtain ⟨y, lt, ey⟩ := g4 c hc i hi
  have := sh.word e' c hi
  rw [seen_of_holds hx (g1 ▸ hc) (g2 ▸ hi), ey, ← Int.natCast_mod, Nat.mod_eq_of_lt (lt.trans_le hs), getElem!_pos x.data.val _ hj] at this
  omega
end

/-- The wires of the stored key. -/
def storedOf (p : Profile) : ℕ := if p.absent then 704 else 2816
theorem vectorBytes_length {p : Profile} {v : Vectors} (h : FitVectors p v) : (vectorBytes v).length = 17 * storedOf p + 11872 := by
  rw [vectorBytes, List.length_append, List.length_append, h.ring.1.bytes_length, h.gamma.bytes_length, h.turns.bytes_length, storedOf]
  split <;> rfl
theorem wide_lt (l : List U64) : ∀ y ∈ l, y.val < 2 ^ 64 := fun y _ => by scalar_tac
theorem turns_lt {x : Planes large_engine.base.Q U32} {a n} (h : Shaped .Q x a n) : ∀ y ∈ x.data.val, y.val < 2 ^ 23 :=
  fun y hy => (h.below nofun y hy).trans (by decide)
theorem vectors_inj {p : Profile} {v v' : Vectors} (h : FitVectors p v) (h' : FitVectors p v') (e : vectorBytes v = vectorBytes v') : v = v' := by
  obtain ⟨e, e3⟩ := List.append_inj' e (by rw [h.turns.bytes_length, h'.turns.bytes_length])
  obtain ⟨e1, e2⟩ := List.append_inj' e (by rw [h.gamma.bytes_length, h'.gamma.bytes_length])
  have a := shaped_inj (ρ := .Small) rfl nofun h.ring.1 h'.ring.1 h.ring.2 h'.ring.2 e1
  have b := shaped_inj (ρ := .Wide) rfl nofun h.gamma h'.gamma (wide_lt _) (wide_lt _) e2
  have c := shaped_inj (ρ := .Q) rfl nofun h.turns h'.turns (turns_lt h.turns) (turns_lt h'.turns) e3
  cases v; cases v'; simp_all

theorem moved_zero (n x : ℕ) : moved (2 ^ 64) true (List.replicate n 0) (split 23 n x) = split 23 n x := by
  refine List.ext_getElem (by simp [moved, split_length]) fun j h h' => ?_
  have := (split_lt _ _ _ _ (List.getElem_mem h')).trans_le (Nat.pow_le_pow_right (by norm_num) (by norm_num : 23 ≤ 64))
  simp only [moved, List.getElem_zipWith, List.getElem_replicate, if_true, Nat.zero_add]
  exact Nat.mod_eq_of_lt this
theorem take_loop_spec (turns : Planes large_engine.base.Q U32) (wide : zeroize.Zeroizing (alloc.vec.Vec U64)) (n : Usize)
    (h : turns.data.val.length = n.val) (h' : wide.val.val.length = n.val) (lt : ∀ x ∈ wide.val.val, x.val < 2 ^ 23) :
    Vectors.take_loop ⟨0#usize, n⟩ turns 0#u64 wide ⦃ r o => r.planes = turns.planes ∧ r.count = turns.count ∧
      nats r.data.val = nats wide.val.val ∧ (o.val = 0 ↔ ∀ x ∈ wide.val.val, x.val < q) ⦄ := by
  have hq : (UScalar.cast .U64 mldsa.ring.Q).val = 8380417 := by unfold mldsa.ring.Q; rfl
  unfold Vectors.take_loop
  refine index_loop _ (fun k (s : Planes large_engine.base.Q U32 × U64) => s.1.planes = turns.planes ∧ s.1.count = turns.count ∧
    s.1.data.val.length = n.val ∧ nats (s.1.data.val.take k) = nats (wide.val.val.take k) ∧ (s.2.val = 0 ↔ ∀ x ∈ wide.val.val.take k, x.val < q))
    _ _ _ _ (by simp) ⟨rfl, rfl, h, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, o⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [Vectors.take_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨y, hy⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨a, ha⟩
    step as ⟨z, hz⟩
    step as ⟨c, hc⟩
    have l := lt y (hy ▸ List.getElem_mem _)
    have ez : z = y := hz.trans hy.symm
    have : c.val = 0 ↔ y.val < q := by
      rw [hc, core.num.U64.wrapping_sub_val_eq, Nat.shiftRight_eq_div_pow, show UScalar.size .U64 = 2 ^ 64 by simp [U64.size, U64.numBits], ha, hq,
        ez, show q = 8380417 from rfl]
      omega
    refine ⟨_, rfl, h1, h2, by simp [hb, h3], ?_, ?_⟩
    · rw [hb, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, List.getElem_set_self,
        List.take_succ_eq_append_getElem (by omega), nats_append, nats_append, h4, ← hy]
      simp only [nats, List.map_cons, List.map_nil, UScalar.cast_val_eq]
      rw [Nat.mod_eq_of_lt (show y.val < 2 ^ UScalarTy.U32.numBits from l.trans (by decide))]
    · rw [UScalar.val_or, Nat.or_eq_zero_iff, h5, this, List.take_succ_eq_append_getElem (by omega), ← hy]
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
  · rintro it it' ⟨x, o⟩ e ⟨h1, h2, h3, h4, h5⟩
    simp only [Vectors.take_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le h'.le] at h4 h5
    rw [List.take_of_length_le h3.le] at h4
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h4, h5⟩

variable [W : Fact Words64]
theorem put_spec (p : Profile) (v : Vectors) (out : alloc.vec.Vec U8) (h : FitVectors p v) (ho : out.val.length < 2 ^ 50) :
    Vectors.put v out ⦃ r => bytes r.val = bytes out.val ++ vectorBytes v ⦄ := by
  have a : v.ring.count.val ≤ 2816 := by rw [h.ring.1.count]; split <;> omega
  unfold Vectors.put
  step with LargeEngine.Calls.Planes.encode_spec onSmall.BaseInst v.ring _ h.ring.1.holds out 17#usize (by simp [Width]) (by simp; omega) (by omega)
    (by rw [seen_planes, seen_count, h.ring.1.planes]; omega) as ⟨x, hx⟩
  have l1 := grown hx
  rw [grid_bytes_length, seen_planes, seen_count, h.ring.1.planes] at l1
  step with LargeEngine.Calls.Planes.encode_spec onWide.BaseInst v.gamma _ h.gamma.holds x 64#usize (by simp [Width]) (by simp [h.gamma.count]) (by omega)
    (by simp [h.gamma.planes, h.gamma.count]) as ⟨y, hy⟩
  have l2 := grown hy
  rw [h.gamma.bytes_length] at l2
  step with LargeEngine.Calls.Planes.encode_spec onQ.BaseInst v.turns _ h.turns.holds y 23#usize (by simp [Width, bitsOf]) (by simp [h.turns.count]) (by omega)
    (by simp [h.turns.planes, h.turns.count]) as ⟨z, hz⟩
  rw [hz, hy, hx, vectorBytes]
  simp
theorem take_spec (p : Profile) (b : Slice U8) : Vectors.take p b ⦃ r => match r with
    | .Ok v => FitVectors p v ∧ vectorBytes v = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ v, FitVectors p v ∧ vectorBytes v = bytes b.val ⦄ := by
  have := usize_big
  have := BOTH_val
  have := GAMMA_val
  have st : key.stored p ⦃ r => r.val = storedOf p ⦄ := by
    unfold key.stored storedOf
    split
    · step*
    · simp
  have cases : storedOf p = 704 ∨ storedOf p = 2816 := by unfold storedOf; split <;> simp
  unfold Vectors.take
  step with st as ⟨w, hw⟩
  step with LargeEngine.Calls.Ring.bytes_spec 8#usize w 17#usize (by simp) (by omega) (by simp) as ⟨first, h1⟩
  have h1 : first.val = 17 * storedOf p := by omega
  step with LargeEngine.Calls.Ring.bytes_spec 8#usize profile.GAMMA 64#usize (by simp) (by omega) (by simp) as ⟨second, h2⟩
  have h2 : second.val = 8192 := by simp [h2]
  have : first.val ≤ 47872 := by omega
  step as ⟨i1, h3⟩
  step as ⟨i2, h4⟩
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨v, hv, e⟩ => ?_⟩
    have := congrArg List.length e
    rw [vectorBytes_length hv, bytes_length] at this
    scalar_tac
  have l : b.val.length = 17 * storedOf p + 11872 := by scalar_tac
  step as ⟨s, hs, ls⟩
  step with decoded (B := onSmall.BaseInst) (ρ := .Small) nofun nofun s 8#usize w 17#usize (by simp) (by omega) (by simp [Width]) (by simp [LargeEngine.size])
    (len := 17 * storedOf p / 8) (by simp; omega) (by simp only [Slice.length] at ls; simp; omega) as ⟨r, x, er, x1, x2, x3⟩
  simp only [er, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨i3, h5⟩
  step as ⟨s1, hs1, ls1⟩
  step with decoded (B := onWide.BaseInst) (ρ := .Wide) nofun nofun s1 8#usize profile.GAMMA 64#usize (by simp) (by omega) (by simp [Width]) (by simp [LargeEngine.size])
    (len := 1024) (by simp) (by simp only [Slice.length] at ls1; simp; omega) as ⟨r1, y, er1, y1, y2, y3⟩
  simp only [er1, bind_tc_ok, PLACES_zero, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift,
    alloc.vec.Vec.deref_mut, uncurry_apply_pair, ct.open]
  step as ⟨t, ht⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 1280#usize rfl as ⟨z, hz⟩
  step as ⟨i6, h6⟩
  step as ⟨s3, hs3, ls3⟩
  have lz : z.slice.val.length = 1280 := by show z.val.length = _; rw [hz, List.length_replicate]
  have l3 : s3.val.length = 3680 := by simp only [Slice.length] at ls3; omega
  step with Pads.wide_run W.out z.slice s3 23#usize true (by simp) (by rw [l3, lz]; rfl) as ⟨u, hu⟩
  have hu : nats u.val = split 23 1280 (number (bytes s3.val)) := by
    rw [hu, lz, show nats z.slice.val = List.replicate 1280 0 by show nats z.val = _; rw [hz, nats, List.map_replicate]; rfl]
    exact moved_zero _ _
  have lu : u.val.length = 1280 := by rw [← nats_length, hu, split_length]
  have lt : ∀ x ∈ u.val, x.val < 2 ^ 23 := fun x hx => split_lt _ 1280 _ x.val (by rw [← hu]; exact List.mem_map_of_mem hx)
  step with take_loop_spec t ⟨⟨u⟩⟩ 1280#usize (by simpa [wordsFor, per] using ht.length) lu lt as ⟨t1, o, k1, k2, k3, k4⟩
  have k3 : nats t1.data.val = nats u.val := k3
  have k4 : o.val = 0 ↔ ∀ x ∈ u.val, x.val < q := k4
  have cut : bytes b.val = bytes s.val ++ bytes s1.val ++ bytes s3.val := by
    rw [← bytes_append, ← bytes_append, hs, hs1, hs3, List.slice, List.slice, List.drop_zero, Nat.sub_zero, ← List.take_add,
      show first.val + (i3.val - first.val) = i6.val by omega, List.take_append_drop]
  split
  · rename_i c
    refine (spec_ok _).2 ⟨rfl, fun ⟨v, hv, e⟩ => ?_⟩
    rw [cut] at e
    obtain ⟨-, e3⟩ := List.append_inj' e (by rw [hv.turns.bytes_length, bytes_length, l3])
    rw [one_plane hv.turns nofun (turns_lt hv.turns)] at e3
    have := split_pack (nats_lt (turns_lt hv.turns))
    rw [e3, nats_length, hv.turns.length_of_ne nofun, ← hu] at this
    refine absurd (k4.2 fun x hx => nats_lt (hv.turns.below nofun) _ ?_) (by simpa [UScalar.eq_equiv] using c)
    rw [← this]; exact List.mem_map_of_mem hx
  · rename_i c
    have z : o.val = 0 := by simpa [UScalar.eq_equiv] using c
    have sh : Shaped .Q t1 1 1280 := shaped_of_words nofun (k1 ▸ ht.planes) (k2 ▸ ht.count) (by simp)
      (by rw [← nats_length, k3, nats_length, lu]) fun x hx => nats_lt (k4.1 z) _ (by rw [← k3]; exact List.mem_map_of_mem hx)
    refine (spec_ok _).2 ⟨⟨⟨by rwa [hw] at x1, x2⟩, by rwa [GAMMA_val] at y1, sh⟩, ?_⟩
    rw [cut, vectorBytes, one_plane sh nofun (turns_lt sh), k3, hu, pack_split (by rw [bytes_length, l3]), ← x3, ← y3]

end Proof
end Refine.FrazilLarge
