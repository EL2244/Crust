import Refine.NunatakCores.Statement.Import
import Refine.NunatakCores.Proof.Import.Draws
/-! # The points of a split -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

open Keys Points
namespace Points
theorem horner_spec (row next : Slice U32) (x : U32) (a c : ℕ → Fq) (y : Fq) (hl : next.val.length = row.val.length) (hx : IsQ x y)
    (ha : ∀ i < row.val.length, IsQ row.val[i]! (a i)) (hc : ∀ i < row.val.length, IsQ next.val[i]! (c i)) :
    nunatak_cores.import.horner row x next ⦃ r => r.val.length = row.val.length ∧ ∀ i < row.val.length, IsQ r.val[i]! (a i * y + c i) ⦄ := by
  unfold nunatak_cores.import.horner nunatak_cores.import.horner_loop
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = row.val.length ∧
    ∀ i < row.val.length, IsQ r.val[i]! (if i < k then a i * y + c i else a i)) _ _ _ _ (by simp) ⟨rfl, by simpa using ha⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    have hk : k.val < row.val.length := by simpa using hk
    simp only [nunatak_cores.import.horner_loop.body, e, bind_tc_ok]
    step with Residue.slice_at_spec r k (by omega) as ⟨u, hu⟩
    have hu' := h2 _ hk
    rw [if_neg (lt_irrefl _), ← hu] at hu'
    step with mulQ_spec u x hu' hx as ⟨m, hm⟩
    step with Residue.slice_at_spec next k (by omega) as ⟨v, hv⟩
    step with addQ_spec m v hm (hv ▸ hc _ hk) as ⟨z, hz⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', h1], fun i hi => ?_⟩
    rw [hr', Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i q; rw [q, if_pos (by omega)]; exact hz
    · have := h2 i hi
      split <;> [rwa [if_pos (by omega)] at this; rwa [if_neg (by omega)] at this]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [nunatak_cores.import.horner_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun i hi => ?_⟩
    have := h2 i hi
    rwa [if_pos (by simpa using hi)] at this

/-- n rows of length L hold these residues. -/
def Lines (out : alloc.vec.Vec (alloc.vec.Vec U32)) (n L : ℕ) (a : ℕ → ℕ → Fq) : Prop :=
  out.val.length = n ∧ ∀ k < n, (out.val[k]!).val.length = L ∧ ∀ i < L, IsQ (out.val[k]!).val[i]! (a k i)
theorem rows_step (out : alloc.vec.Vec (alloc.vec.Vec U32)) (next : alloc.vec.Vec U32) (n : Usize) {L a} (c : ℕ → Fq) (hn : n.val ≤ 31)
    (h : Lines out n.val L a) (hl : next.val.length = L) (hc : ∀ i < L, IsQ next.val[i]! (c i)) :
    nunatak_cores.import.share_residues_loop0_loop0 ⟨0#usize, n⟩ out next ⦃ r => Lines r n.val L fun k i => a k i * pointQ k + c i ⦄ := by
  unfold nunatak_cores.import.share_residues_loop0_loop0
  refine index_loop _ (fun j r => Lines r n.val L fun k i => if k < j then a k i * pointQ k + c i else a k i) _ _ _ _ (by simp)
    (by simpa using h) ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    simp only [nunatak_cores.import.share_residues_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨v, back, hv, hb⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
    have e1 : (UScalar.cast .U32 j).val = j.val := by rw [UScalar.cast_val_eq]; simp; omega
    step as ⟨x, hx⟩
    have hv' : v = r.val[j.val]! := by rw [hv, getElem!_pos]
    obtain ⟨a1, a2⟩ := h2 _ hj
    rw [← hv'] at a1 a2
    simp only [lt_irrefl, if_false] at a2
    have a1' : v.slice.val.length = L := a1
    step with horner_spec v.slice next.deref x (a j.val) c (pointQ j.val) (by rw [deref_val, hl, a1'])
      (Residue.isQ_of_val (by omega) (by show _ < 8380417; omega)) (by rw [a1']; exact a2) (by rw [a1', deref_val]; exact hc) as ⟨s, hs, hs'⟩
    refine ⟨_, rfl, by simp [hb, h1], fun k hk => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i q
      rw [a1'] at hs hs'
      simp only [q, Nat.lt_succ_self, if_true]
      exact ⟨hs, hs'⟩
    · have := h2 k hk
      simp only [show k < j.val + 1 ↔ k < j.val by omega]
      exact this
  · rintro it it' r e ⟨h1, h2⟩
    simp only [nunatak_cores.import.share_residues_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun k hk => ?_⟩
    have := h2 k hk
    simpa only [hk, if_true] using this
end Points

variable (W : Words64)
include W
theorem share_residues_spec {t i l j} (v : Slice U32) (f n : Usize) (s : mldsa.keccak.Stream) (hv : Red v.val) (hf : f.val ≤ 31) (hn : n.val ≤ 31)
    (h : Gives s t i) (e : manyBelowQ t (f.val * v.val.length) i = some (l, j)) :
    nunatak_cores.import.share_residues v f n s ⦃ r s' => r.val.length = n.val ∧ Gives s' t j ∧ ∀ k (hk : k < r.val.length), nats r.val[k].val =
      (nats v.val).mapIdx fun a (x : ℕ) => (valueAt f.val (x : Fq) (fun d => l[d * v.val.length + a]!) (pointQ k)).val ⦄ := by
  unfold nunatak_cores.import.share_residues
  have := umax W
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 v.len rfl as ⟨z, hz, _⟩
  step with alloc.vec.from_elem_spec _ z n (clone_vec core.clone.CloneU32 (fun _ => rfl) z) as ⟨out, ho, _⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 v.len rfl as ⟨next, hx, _⟩
  step as ⟨top, htop⟩
  set L := v.val.length with hL
  let c : ℕ → ℕ → Fq := fun a d => if d < f.val then (l[d * L + a]! : ℕ) else res v.val[a]!
  have key : nunatak_cores.import.share_residues_loop0 ⟨0#usize, top⟩ v f n s out next ⦃ s' r _ =>
      Gives s' t j ∧ Lines r n.val L fun k a => steps (c a) (pointQ k) (f.val + 1) ⦄ := by
    unfold nunatak_cores.import.share_residues_loop0
    refine index_loop _ (fun d (x : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec U32) =>
      x.2.2.val.length = L ∧ (Lines x.2.1 n.val L fun k a => steps (c a) (pointQ k) d) ∧
      ∃ j', Gives x.1 t j' ∧ manyBelowQ t ((f.val - d) * L) j' = some (l.drop (d * L), j)) _ _ _ _ (by simp)
      ⟨by simp [hx, hL], ⟨by simp [ho], fun k hk => ?_⟩, i, h, by simpa using e⟩ ?_ ?_
    · have : out.val[k]! = z := by simp [ho, hk]
      rw [this, hz]
      exact ⟨by simp [hL], fun a _ => Residue.isQ_of_val (n := 0) (Residue.replicate_zero rfl _ _) (by decide)⟩
    · rintro d it it' ⟨st, r, y⟩ hd e' ⟨h1, h2, j', h3, h4⟩
      dsimp only at h1 h2 h3
      simp only [nunatak_cores.import.share_residues_loop0.body, e', bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      have h1' : y.slice.val.length = L := h1
      split
      · have hd' : d.val < f.val := by scalar_tac
        rw [show (f.val - d.val) * L = L + (f.val - (d.val + 1)) * L by rw [show f.val - d.val = f.val - (d.val + 1) + 1 by omega]; ring] at h4
        obtain ⟨m, a1, a2⟩ := many_split _ _ _ h4
        simp only [bind_assoc]
        step with residues_spec st y.slice h3 (by rw [h1']; exact a1) as ⟨pr, hy, hs⟩
        obtain ⟨st', y'⟩ := pr
        dsimp only at hy hs
        simp only [uncurry_apply_pair, bind_tc_ok]
        obtain ⟨b1, b2, -⟩ := manyBelowQ_facts a1
        have ly : y'.val.length = L := by rw [← nats_length, hy]; exact b1
        have hc : ∀ a < L, IsQ y'.val[a]! (c a d.val) := fun a ha => by
          have q : (y'.val[a]!).val = l[d.val * L + a]! := by
            rw [← Residue.nats_get, hy]
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show a < v.val.length from ha), hL]
          simp only [c, if_pos hd']
          refine Residue.isQ_of_val q ?_
          rw [← q, ← Residue.nats_get, getElem!_pos _ _ (by rw [nats_length]; omega)]
          exact b2 _ (hy ▸ List.getElem_mem _)
        step with rows_step r ⟨y'⟩ n (fun a => c a d.val) hn h2 ly hc as ⟨r', hr⟩
        exact ⟨_, rfl, ly, hr, m, hs, by rw [a2, List.drop_drop, Nat.add_mul, Nat.one_mul]⟩
      · have hd' : d.val = f.val := by scalar_tac
        simp only [bind_assoc]
        step as ⟨y', hy⟩
        have hc : ∀ a < L, IsQ y'.val[a]! (c a d.val) := fun a ha => by
          simp only [c, hd', lt_irrefl, if_false, hy]
          exact Residue.isQ_self (Residue.red_get hv a)
        step with rows_step r ⟨y'⟩ n (fun a => c a d.val) hn h2 (by rw [hy]; rfl) hc as ⟨r', hr⟩
        refine ⟨_, rfl, by rw [hy]; rfl, hr, j', h3, ?_⟩
        rw [hd', Nat.sub_self, Nat.zero_mul] at h4
        obtain ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj h4)
        rw [hd', show f.val - (f.val + 1) = 0 by omega, Nat.zero_mul, Nat.add_mul, ← List.drop_drop, ← q1, ← q2, List.drop_nil]; rfl
    · rintro it it' ⟨st, r, y⟩ e' ⟨h1, h2, j', h3, h4⟩
      dsimp only at h1 h2 h3
      simp only [nunatak_cores.import.share_residues_loop0.body, e', bind_tc_ok]
      rw [htop] at h2 h4
      rw [show f.val - (f.val + 1) = 0 by omega, Nat.zero_mul] at h4
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h4)
      exact (spec_ok _).2 ⟨_, rfl, h3, h2⟩
  step with key as ⟨s', r, y, h1, h2⟩
  obtain ⟨h2, h3⟩ := h2
  step with wipe (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) y
  refine ⟨h2, h1, fun k hk => ?_⟩
  obtain ⟨b1, b2⟩ := h3 k (by omega)
  rw [getElem!_pos r.val k hk] at b1 b2
  refine List.ext_getElem (by simp [b1, hL]) fun a q1 q2 => ?_
  have ha : a < L := by simpa [b1] using q1
  obtain ⟨c1, c2⟩ := b2 a ha
  rw [getElem!_pos _ _ (by omega)] at c1 c2
  simp only [List.getElem_mapIdx, nats, List.getElem_map]
  rw [← steps_all]
  have : (fun d => if d < f.val then ((l[d * L + a]! : ℕ) : Fq) else (v.val[a].val : Fq)) = c a := by
    simp only [c, res, getElem!_pos v.val a ha]
  have c3 : res r.val[k].val[a] = steps (c a) (pointQ k) (f.val + 1) := c2
  rw [this, ← c3, res, ZMod.val_natCast, Nat.mod_eq_of_lt c1]


end Refine.NunatakCores.Proof
