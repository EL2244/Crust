import Refine.Frazil.Proof.Second.Program
import Refine.Frazil.Proof.SecondDraw.Sums
/-! # What a holder gives in a move, and what it adds at its pass -/
noncomputable section
namespace Refine.Frazil.Second.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.fixed (Moved Layout Masks Mover Host)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp RedP)
open Refine.Frazil.Proof Refine.Frazil.Proof.Keys
open seed_engine.program (Wire Public)
open seed_engine.run (Run)
open Keygen (size Takes Shows residuesIn Hold)
open Keygen.Proof (After give_small_spec give_large_spec public_residues_spec shows_spec isP_self val_of residues_get)
variable [X : Ext]

omit X in
theorem nats_at' {ty} {l : List (UScalar ty)} {i : ℕ} (h : i < l.length) : (nats l)[i]! = l[i].val := by
  rw [getElem!_pos _ i (by simpa using h)]; simp [nats]
omit X in
theorem nats_slice {ty} (l : List (UScalar ty)) {a b i : ℕ} (hb : b ≤ l.length) (hi : a + i < b) : (nats (l.slice a b))[i]! = (nats l)[a + i]! := by
  rw [nats_at' (by simp [List.slice]; omega), nats_at' (by omega)]; simp [List.slice]
omit X in
theorem cast_wide (x : U128) (h : x.val < P) : (UScalar.cast .U64 x).val = x.val := by
  have := P_lt
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (h.trans (this.trans (by decide)))]
/-- The gifts for the pieces of the key. -/
def pieces (sh : Share) (l : Layout) (x : Masks) : List (Wire × seed_engine.store.Data) :=
  l.key.val.mapIdx fun k w => Keygen.small w.1 ((List.range (size sh.group.profile 1280 k)).map fun i =>
    ((nats (sh.lanes.val[0]!).val)[cut sh.group.profile 1280 k + i]! - (nats x.long.val.val)[cut sh.group.profile 1280 k + i]! : Fq))
theorem give_key {sh : Share} (h : ShareOn Tabled sh) (hf : Fixed sh.group.profile) {S x l r} (hx : Masked sh.group.profile S sh.me.val x)
    (hl : Laid sh.group.profile l) (ha : Accepts sh.group.profile l r) :
    Mover.give_loop0 ⟨0#usize, l.key.len⟩ l.key sh x r ⦃ a b r' => a = sh ∧ b = x ∧ r' = (pieces sh l x).foldl Keygen.give r ∧ After r r' ⦄ := by
  have one : sh.lanes.val.length = 1 := by rw [h.vectors.lane.1, storedLanes, if_pos hf]
  obtain ⟨l0, r0⟩ := h.vectors.lane.2 _ (List.getElem_mem (show 0 < sh.lanes.val.length by omega))
  have long : 1280 ≤ x.long.val.val.length := by rw [hx.1.1]; omega
  unfold Mover.give_loop0
  refine index_loop _ (fun k (r' : Run) => r' = ((pieces sh l x).take k).foldl Keygen.give r ∧ After r r') _ _ _ _ (by simp) ⟨rfl, .refl r⟩ ?_ ?_
  · rintro i it it' r' hi e ⟨h1, h2⟩
    have hi : i.val < l.key.val.length := by simpa using hi
    simp only [Mover.give_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with piece0 h.group.row i (hl.1 ▸ hi) as ⟨a, b, ea, eb, ab, b1⟩
    step as ⟨w, u, hw⟩
    step as ⟨v, hv⟩
    obtain rfl : v = sh.lanes.val[0] := by simpa using hv
    step as ⟨s, hs, ls⟩
    step as ⟨s1, hs1, ls1⟩
    have ls : s.val.length = b.val - a.val := ls
    have ls1 : s1.val.length = b.val - a.val := ls1
    step with less_spec s s1 (fun y hy => r0 y (List.mem_of_mem_drop (List.mem_of_mem_take (hs ▸ hy))))
      (fun y hy => hx.1.2 y (List.mem_of_mem_drop (List.mem_of_mem_take (hs1 ▸ hy)))) (by omega) as ⟨y, hy⟩
    have tk : Takes r .Residue (w, size sh.group.profile 1280 i.val) := by
      have := ha.1 (l.key.val[i.val], i.val) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
      rwa [← hw] at this
    have sz : size sh.group.profile 1280 i.val = b.val - a.val := by rw [ea, eb]; rfl
    step with give_small_spec r' w y (h2.takes tk) (l := (List.range (size sh.group.profile 1280 i.val)).map fun k =>
      ((nats (sh.lanes.val[0]!).val)[cut sh.group.profile 1280 i.val + k]! - (nats x.long.val.val)[cut sh.group.profile 1280 i.val + k]! : Fq)) (by
        rw [hy, residues, List.map_map, ls, sz, getElem!_pos sh.lanes.val 0 (by omega), ← ea]
        refine List.map_congr_left fun k hk => ?_
        have := List.mem_range.1 hk
        rw [hs, hs1, nats_slice _ (by omega) (by omega), nats_slice _ (by omega) (by omega)]
        rfl) (by simp) as ⟨r2, hr⟩
    refine ⟨_, rfl, ?_, hr ▸ h2.give tk _⟩
    rw [hr, List.take_succ_eq_append_getElem (by simpa [pieces] using hi), List.foldl_append, ← h1]
    simp [pieces, ← hw]
  · rintro it it' r' e ⟨h1, h2⟩
    simp only [Mover.give_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by rw [h1, List.take_of_length_le (by simp [pieces])], h2⟩
theorem give_spec (M : Mover) {sh : Share} (h : ShareOn Tabled sh) (hf : Fixed sh.group.profile) {S x r} (hx : Masked sh.group.profile S sh.me.val x)
    (hl : Laid sh.group.profile M.layout) (ha : Accepts sh.group.profile M.layout r) :
    Mover.give M sh x r ⦃ r' => r' = (gifts sh M.layout x).foldl Keygen.give r ⦄ := by
  unfold Mover.give
  step with give_key h hf hx hl ha as ⟨a, b, r1, e1, e2, e3, af⟩
  subst e1 e2
  have g := gamma_val
  cases eg : M.layout.gamma with
  | none => exact (spec_ok _).2 (by simp [gifts, eg, e3, pieces])
  | some w =>
    obtain ⟨w, u⟩ := w
    have three : Three a.group.profile := hl.2.1 (by simp [eg])
    have wide : 128 ≤ b.large.val.val.length := by rw [hx.2.1, if_pos three]; omega
    have lg := h.vectors.gamma.1
    dsimp only
    step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 profile.GAMMA rfl as ⟨z, hz⟩
    have loop : Mover.give_loop1 ⟨0#usize, profile.GAMMA⟩ a b z ⦃ v => Hold v.val ((List.range 128).map fun i =>
        (((nats a.gamma.val)[i]! : ℕ) - ((nats b.large.val.val)[i]! : ℕ) : Fp)) ⦄ := by
      unfold Mover.give_loop1
      refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = 128 ∧ Hold (v.val.take k) ((List.range k).map fun i =>
        (((nats a.gamma.val)[i]! : ℕ) - ((nats b.large.val.val)[i]! : ℕ) : Fp))) _ _ _ _ (by simp) ⟨by simp [hz, g], rfl⟩ ?_ ?_
      · rintro i it it' v hi e ⟨h1, h2⟩
        simp only [Mover.give_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
        step as ⟨y, hy⟩
        step as ⟨m, hm⟩
        have mp : m.val < P := hx.2.2 m (hm ▸ List.getElem_mem _)
        step with Keygen.Proof.sub_spec y _ (h.vectors.gamma.2 y (hy ▸ List.getElem_mem _)) ((cast_wide m mp).symm ▸ mp) as ⟨d, hd⟩
        step as ⟨_, back, _, hb⟩
        refine ⟨_, rfl, by simp [hb, h1], ?_⟩
        rw [hb, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, List.getElem_set_self,
          List.range_succ, List.map_append]
        refine h2.snoc ?_
        beta_reduce
        rw [nats_at' (l := a.gamma.val) (by omega), nats_at' (l := b.large.val.val) (by omega), ← hy, ← hm, ← cast_wide m mp]
        exact hd
      · rintro it it' v e ⟨h1, h2⟩
        simp only [Mover.give_loop1.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨v, rfl, by rwa [g, List.take_of_length_le h1.le] at h2⟩
    step with loop as ⟨v, hv⟩
    refine spec_mono (give_large_spec r1 w v (af.takes (ha.2 (w, u) eg)) hv (by simp)) fun r2 hr => ?_
    rw [hr, e3, gifts, eg, List.foldl_append]
    rfl

end Refine.Frazil.Second.Proof
