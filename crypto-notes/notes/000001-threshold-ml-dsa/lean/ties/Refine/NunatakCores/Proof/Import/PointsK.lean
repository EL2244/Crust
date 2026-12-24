import Refine.NunatakCores.Statement.Import
import Refine.NunatakCores.Proof.Import.Draws
/-! # The points of a split over K -/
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
theorem horner_k_spec (row next : Slice seed_engine.k.K) (x : seed_engine.k.K) (a b : Usize) (hl : next.val.length = row.val.length)
    (hab : a.val ≤ b.val) (hb : b.val ≤ row.val.length) :
    nunatak_cores.import.horner_k row x next a b ⦃ r => r.val.length = row.val.length ∧ ∀ i, elK r.val[i]! =
      if a.val ≤ i ∧ i < b.val then elK row.val[i]! * elK x + elK next.val[i]! else elK row.val[i]! ⦄ := by
  unfold nunatak_cores.import.horner_k nunatak_cores.import.horner_k_loop
  refine index_loop _ (fun k (r : Slice seed_engine.k.K) => a.val ≤ k ∧ r.val.length = row.val.length ∧ ∀ i, elK r.val[i]! =
      if a.val ≤ i ∧ i < k then elK row.val[i]! * elK x + elK next.val[i]! else elK row.val[i]!) _ _ _ _ hab
      ⟨le_rfl, rfl, fun i => by rw [if_neg (by omega)]⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h0, h1, h2⟩
    simp only [nunatak_cores.import.horner_k_loop.body, e, bind_tc_ok]
    step with Residue.slice_at_spec r k (by omega) as ⟨u, hu⟩
    step as ⟨m, hm⟩
    step with Residue.slice_at_spec next k (by omega) as ⟨v, hv⟩
    step as ⟨z, hz⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by omega, by simp [hr', h1], fun i => ?_⟩
    rw [hr', Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i q; rw [q, if_pos (by omega), hz, hm, hu, hv, h2, if_neg (by omega)]
    · rw [h2]; congr 1; apply propext; omega
  · rintro it it' r e ⟨-, h1, h2⟩
    simp only [nunatak_cores.import.horner_k_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩

theorem within {u v w e lo hi : ℕ} (he : e < w) (hh : hi ≤ w) : (v * w + lo ≤ u * w + e ∧ u * w + e < v * w + hi) ↔ u = v ∧ lo ≤ e ∧ e < hi := by
  rcases lt_trichotomy u v with c | rfl | c
  · have := Nat.mul_le_mul_right w (show u + 1 ≤ v from c)
    rw [Nat.add_mul] at this; omega
  · omega
  · have := Nat.mul_le_mul_right w (show v + 1 ≤ u from c)
    rw [Nat.add_mul] at this; omega

variable (W : Words64) {p : Profile} (hp : Row p)
include W hp
theorem slot_step (row next : Slice seed_engine.k.K) (ws : Slice Usize) (c : Usize) (x : seed_engine.k.K) (hc : c.val < p.slots.val)
    (hw : nats ws.val = (List.range (p.slots.val + 1)).map (words p)) (hr : row.val.length = p.n.val * allWords p)
    (hn : next.val.length = row.val.length) :
    nunatak_cores.import.horner_slots_loop0_loop0 ⟨0#usize, p.n⟩ row p.slots ws next c x ⦃ r => r.val.length = row.val.length ∧
      ∀ u < p.n.val, ∀ e < allWords p, elK r.val[u * allWords p + e]! = if words p c.val ≤ e ∧ e < words p (c.val + 1) then
        elK row.val[u * allWords p + e]! * elK x + elK next.val[u * allWords p + e]! else elK row.val[u * allWords p + e]! ⦄ := by
  unfold nunatak_cores.import.horner_slots_loop0_loop0
  have lw : ws.val.length = p.slots.val + 1 := by simpa using congrArg List.length hw
  have at' : ∀ i ≤ p.slots.val, (ws.val[i]!).val = words p i := fun i hi => by
    rw [← Residue.nats_get, hw]; simp [show i < p.slots.val + 1 by omega]
  obtain ⟨-, s1, -, s2, -, s3⟩ := sizes hp
  have := umax W
  have m1 : words p c.val ≤ words p (c.val + 1) := words_mono p (by omega)
  have m2 : words p (c.val + 1) ≤ allWords p := words_mono p hc
  refine index_loop _ (fun k (r : Slice seed_engine.k.K) => r.val.length = row.val.length ∧
    ∀ u < p.n.val, ∀ e < allWords p, elK r.val[u * allWords p + e]! = if u < k ∧ words p c.val ≤ e ∧ e < words p (c.val + 1) then
      elK row.val[u * allWords p + e]! * elK x + elK next.val[u * allWords p + e]! else elK row.val[u * allWords p + e]!) _ _ _ _ (by simp)
    ⟨rfl, fun u _ e _ => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro v it it' r hv e' ⟨h1, h2⟩
    simp only [nunatak_cores.import.horner_slots_loop0_loop0.body, e', bind_tc_ok]
    have b1 := Nat.mul_le_mul_right (allWords p) (show v.val + 1 ≤ p.n.val from hv)
    have b2 := Nat.mul_le_mul s1 s3
    rw [Nat.add_mul, Nat.one_mul] at b1
    step with Residue.slice_at_spec ws p.slots (by omega) as ⟨w, hw1⟩
    have hw1 : w.val = allWords p := by rw [hw1, at' _ le_rfl]; rfl
    step with Usize.mul_spec (x := v) (y := w) (by rw [hw1]; omega) as ⟨o, ho⟩
    rw [hw1] at ho
    step with Residue.slice_at_spec ws c (by omega) as ⟨lo, hlo⟩
    have hlo : lo.val = words p c.val := by rw [hlo, at' _ hc.le]
    step as ⟨a, ha⟩
    step as ⟨c1, hc1⟩
    step with Residue.slice_at_spec ws c1 (by omega) as ⟨hi, hhi⟩
    have hhi : hi.val = words p (c.val + 1) := by rw [hhi, hc1, at' _ hc]
    step as ⟨b, hb⟩
    step with horner_k_spec r next x a b (by omega) (by omega) (by omega) as ⟨r', q1, q2⟩
    refine ⟨_, rfl, by omega, fun u hu e he => ?_⟩
    rw [q2, ha, hb, ho, hlo, hhi]
    simp only [within he m2]
    by_cases q : u = v.val
    · subst q
      rw [h2 _ hu _ he]
      simp
    · rw [if_neg (fun z => q z.1), h2 _ hu _ he]
      congr 1; apply propext; omega
  · rintro it it' r e' ⟨h1, h2⟩
    simp only [nunatak_cores.import.horner_slots_loop0_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun u hu e he => by simpa only [hu, true_and] using h2 u hu e he⟩

omit W hp in
/-- The elements of all tag keys, by holder, slot and place. -/
def Line (p : Profile) (row : List seed_engine.k.K) (a : ℕ → ℕ → ℕ → K) : Prop := row.length = p.n.val * allWords p ∧
  ∀ u < p.n.val, ∀ c < p.slots.val, ∀ e, words p c ≤ e → e < words p (c + 1) → elK row[u * allWords p + e]! = a u c e
theorem horner_slots_spec (row next : Slice seed_engine.k.K) (ws : Slice Usize) (j : Usize) {a} (hj : j.val < p.n.val)
    (hw : nats ws.val = (List.range (p.slots.val + 1)).map (words p)) (hr : Line p row.val a) (hn : next.val.length = row.val.length) :
    nunatak_cores.import.horner_slots row p ws j next ⦃ r => Line p r.val fun u c e =>
      a u c e * (pointE (deg p) j.val - slotE p c) + elK next.val[u * allWords p + e]! ⦄ := by
  unfold nunatak_cores.import.horner_slots nunatak_cores.import.horner_slots_loop0
  obtain ⟨-, s1, s0, s2, s4, s3⟩ := sizes hp
  refine index_loop _ (fun k (r : Slice seed_engine.k.K) => Line p r.val fun u c e =>
    if c < k then a u c e * (pointE (deg p) j.val - slotE p c) + elK next.val[u * allWords p + e]! else a u c e) _ _ _ _ (by simp)
    (by simpa using hr) ?_ ?_
  · rintro k it it' r hk e' ⟨h1, h2⟩
    simp only [nunatak_cores.import.horner_slots_loop0.body, e', bind_tc_ok, lift]
    step with small' W hp as ⟨E, hE⟩
    have e1 : (UScalar.cast .U8 j).val = j.val := by rw [UScalar.cast_val_eq]; simp; omega
    step as ⟨y, hy⟩
    step with slot' W hp k hk as ⟨z, hz⟩
    step with embedK_spec E _ hE ((isE_point (n := p.n.val) (by omega) hj (by omega : y.val = j.val + 1)).xor hz) as ⟨x, hx⟩
    step with slot_step W hp r next ws k x hk hw h1 (by rw [hn, h1, hr.1]) as ⟨r', q1, q2⟩
    refine ⟨_, rfl, by omega, fun u hu c hc e l1 l2 => ?_⟩
    have := words_mono p (show c + 1 ≤ p.slots.val from hc)
    rw [q2 u hu e (by unfold allWords; omega), h2 u hu c hc e l1 l2]
    rcases lt_trichotomy c k.val with q | q | q
    · have := words_mono p (show c + 1 ≤ k.val from q)
      rw [if_neg (by omega)]; simp only [q, show c < k.val + 1 by omega]
    · subst q
      rw [if_pos ⟨l1, l2⟩, hx]; simp [CharTwo.sub_eq_add]
    · have := words_mono p (show k.val + 1 ≤ c from q)
      rw [if_neg (by omega)]; simp only [show ¬ c < k.val by omega, show ¬ c < k.val + 1 by omega]
  · rintro it it' r e' ⟨h1, h2⟩
    simp only [nunatak_cores.import.horner_slots_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun u hu c hc e l1 l2 => by simpa only [hc, if_true] using h2 u hu c hc e l1 l2⟩

omit W hp in
def LinesK (p : Profile) (out : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) (a : ℕ → ℕ → ℕ → ℕ → K) : Prop :=
  out.val.length = p.n.val ∧ ∀ k < p.n.val, Line p (out.val[k]!).val (a k)
theorem lines_step (out : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) (next : alloc.vec.Vec seed_engine.k.K) (ws : alloc.vec.Vec Usize) {a}
    (hw : nats ws.val = (List.range (p.slots.val + 1)).map (words p)) (h : LinesK p out a) (hl : next.val.length = p.n.val * allWords p) :
    nunatak_cores.import.share_k_loop0_loop0 ⟨0#usize, p.n⟩ p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits p.masks p.slots
      p.approvers p.sealed ws out next ⦃ r => LinesK p r fun k u c e =>
        a k u c e * (pointE (deg p) k - slotE p c) + elK next.val[u * allWords p + e]! ⦄ := by
  unfold nunatak_cores.import.share_k_loop0_loop0
  refine index_loop _ (fun j r => LinesK p r fun k u c e =>
    if k < j then a k u c e * (pointE (deg p) k - slotE p c) + elK next.val[u * allWords p + e]! else a k u c e) _ _ _ _ (by simp)
    (by simpa using h) ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    simp only [nunatak_cores.import.share_k_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨v, back, hv, hb⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
    have hv' : v = r.val[j.val]! := by rw [hv, getElem!_pos]
    have a1 := h2 _ hj
    rw [← hv'] at a1
    simp only [lt_irrefl, if_false] at a1
    step with horner_slots_spec W hp v.slice next.deref ws.deref j hj (by rw [deref_val]; exact hw) a1
      (by rw [deref_val, hl]; exact a1.1.symm) as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hb, h1], fun k hk => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · rename_i q
      simp only [q, Nat.lt_succ_self, if_true]
      rw [deref_val] at hs
      exact hs
    · have := h2 k hk
      simp only [show k < j.val + 1 ↔ k < j.val by omega]
      exact this
  · rintro it it' r e ⟨h1, h2⟩
    simp only [nunatak_cores.import.share_k_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun k hk => ?_⟩
    have := h2 k hk
    simpa only [hk, if_true] using this
end Points

variable (W : Words64)
include W
theorem share_k_spec {t i} (v : Slice seed_engine.k.K) (p : Profile) (s : mldsa.keccak.Stream) (hp : Row p)
    (hv : v.val.length = p.n.val * allWords p) (h : Gives s t i) :
    nunatak_cores.import.share_k v p s ⦃ r _ => r.val.length = p.n.val ∧ ∀ k (hk : k < r.val.length), r.val[k].val.length = v.val.length ∧
      ∀ u < p.n.val, ∀ c < p.slots.val, ∀ e, words p c ≤ e → e < words p (c + 1) → (elsK r.val[k].val)[u * allWords p + e]? =
        some (valueAt p.f.val (elK v.val[u * allWords p + e]!) (fun d => drawnK t i (d * v.val.length + (u * allWords p + e)))
          (pointE (deg p) k - slotE p c)) ⦄ := by
  unfold nunatak_cores.import.share_k
  have := umax W
  obtain ⟨s0, s1, -⟩ := sizes hp
  step with words' W hp as ⟨ws, hw⟩
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO v.len rfl as ⟨z, hz, _⟩
  step with alloc.vec.from_elem_spec _ z p.n (clone_vec seed_engine.k.K.Insts.CoreCloneClone (fun _ => rfl) z) as ⟨out, ho, _⟩
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO v.len rfl as ⟨next, hx, _⟩
  step as ⟨top, htop⟩
  have inside : ∀ u < p.n.val, ∀ c < p.slots.val, ∀ e, e < words p (c + 1) → u * allWords p + e < v.val.length := fun u hu c hc e he => by
    have := words_mono p (show c + 1 ≤ p.slots.val from hc)
    have := Nat.mul_le_mul_right (allWords p) (show u + 1 ≤ p.n.val from hu)
    rw [Nat.add_mul] at this
    unfold allWords at *; omega
  obtain ⟨co, hco⟩ : ∃ co : ℕ → ℕ → K, co = fun a d => if d < p.f.val then drawnK t i (d * v.val.length + a) else elK v.val[a]! := ⟨_, rfl⟩
  have key : nunatak_cores.import.share_k_loop0 p ⟨0#usize, top⟩ v p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits p.masks
      p.slots p.approvers p.sealed s ws out next ⦃ _ r _ =>
      LinesK p r fun k u c e => steps (co (u * allWords p + e)) (pointE (deg p) k - slotE p c) (p.f.val + 1) ⦄ := by
    unfold nunatak_cores.import.share_k_loop0
    refine index_loop _ (fun d (x : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K) × alloc.vec.Vec seed_engine.k.K) =>
      x.2.2.val.length = v.val.length ∧ (LinesK p x.2.1 fun k u c e => steps (co (u * allWords p + e)) (pointE (deg p) k - slotE p c) d) ∧
      (d ≤ p.f.val → Gives x.1 t (i + 32 * (d * v.val.length)))) _ _ _ _ (by simp)
      ⟨by simp [hx], ⟨by simp [ho], fun k hk => ?_⟩, fun _ => by simpa using h⟩ ?_ ?_
    · have : out.val[k]! = z := by simp [ho, hk]
      rw [this, hz]
      refine ⟨by simp [hv], fun u hu c hc e _ he => ?_⟩
      have := inside u hu c hc e he
      rw [getElem!_pos _ _ (by simpa using this), List.getElem_replicate, elK_zero]; rfl
    · rintro d it it' ⟨st, r, y⟩ hd e' ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      simp only [nunatak_cores.import.share_k_loop0.body, e', bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      have h1' : y.slice.val.length = v.val.length := h1
      have fin : ∀ (y' : Slice seed_engine.k.K) (r' : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)),
          (∀ a < v.val.length, elK y'.val[a]! = co a d.val) → (LinesK p r' fun k u c e =>
            steps (co (u * allWords p + e)) (pointE (deg p) k - slotE p c) d.val * (pointE (deg p) k - slotE p c) +
              elK y'.val[u * allWords p + e]!) →
          LinesK p r' fun k u c e => steps (co (u * allWords p + e)) (pointE (deg p) k - slotE p c) (d.val + 1) :=
        fun y' r' hy hr => ⟨hr.1, fun k hk => ⟨(hr.2 k hk).1, fun u hu c hc e l1 l2 => by
          rw [(hr.2 k hk).2 u hu c hc e l1 l2]; beta_reduce; rw [hy _ (inside u hu c hc e l2)]; rfl⟩⟩
      split
      · have hd' : d.val < p.f.val := by scalar_tac
        simp only [bind_assoc]
        step with draw_k_spec st y.slice (h3 hd'.le) as ⟨pr, hy, hs⟩
        obtain ⟨st', y'⟩ := pr
        dsimp only at hy hs
        simp only [uncurry_apply_pair, bind_tc_ok]
        rw [h1'] at hy hs
        have ly : y'.val.length = v.val.length := by simpa [elsK] using congrArg List.length hy
        step with lines_step W hp r ⟨y'⟩ ws hw h2 (ly.trans hv) as ⟨r', hr⟩
        refine ⟨_, rfl, ly, fin y' r' (fun a ha => ?_) hr, fun _ => by rwa [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.add_assoc]⟩
        rw [← elsK_getD _ (by omega), hy, hco]
        simp [ha, hd', drawnK, Nat.mul_add, Nat.add_assoc]
      · have hd' : d.val = p.f.val := by scalar_tac
        simp only [bind_assoc]
        step as ⟨y', hy⟩
        step with lines_step W hp r ⟨y'⟩ ws hw h2 (by rw [hy]; exact hv) as ⟨r', hr⟩
        refine ⟨_, rfl, by rw [hy]; rfl, fin y' r' (fun a ha => ?_) hr, fun z => by omega⟩
        simp only [hco, hd', lt_irrefl, if_false, hy]
    · rintro it it' ⟨st, r, y⟩ e' ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      simp only [nunatak_cores.import.share_k_loop0.body, e', bind_tc_ok]
      rw [htop] at h2
      exact (spec_ok _).2 ⟨_, rfl, h2⟩
  step with key as ⟨s', r, y, h2⟩
  obtain ⟨h2, h3⟩ := h2
  step with wipe (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) k_returns y
  refine ⟨h2, fun k hk => ?_⟩
  obtain ⟨b1, b2⟩ := h3 k (by omega)
  rw [getElem!_pos r.val k hk] at b1 b2
  refine ⟨b1.trans hv.symm, fun u hu c hc e l1 l2 => ?_⟩
  have q := inside u hu c hc e l2
  have := b2 u hu c hc e l1 l2
  rw [getElem!_pos _ _ (by omega)] at this
  rw [elsK, List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, this, ← steps_all, hco]

end Refine.NunatakCores.Proof
