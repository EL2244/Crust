import Refine.FrazilRobust.Proof.Audit.Claims
import Refine.FrazilRobust.Proof.Audit.Sums
import Refine.SeedEngineFirm.Proof.Fit
/-! # The tests of the coordinator -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.sources (Want)
open frazil_robust.commit (At)
open Common (Bytes Vec)
open Refine.Mldsa (Gives)
open Rust.Scalar Refine.SeedEngine.Proof Refine.Frazil.Proof.Commit
open Refine.SeedEngine.Proof.Roots (sget vget vmut set_same set_other)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open seed_engine (Abort)
open frazil_robust.letter (Reader)
open Refine.SeedEngine.Batch.Proof.Codes (unpack_some unpack_pack unpackQ_some unpackQ_pack unpackBits_some chunks chunk_length kBytes_kOf)
open Refine.SeedEngineFirm (ArePoints Fitting)
open seed_engine.store (Data)
variable {p : Profile}

theorem clone_words (v : alloc.vec.Vec U64) : alloc.vec.CloneVec.clone core.clone.CloneU64 v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
/-- Vectors listed by rank are the points of the senders. -/
theorem points_of {t : seed_engine.keys.Terms} {ring count S} {l : List audit.Sums} {y : List Totals} (h : List.Forall₂ IsTotals l y) (ly : y.length = card S)
    (g : audit.Sums → Data) (f : Totals → Batch.Vec) (hf : ∀ s, ∀ z ∈ y, IsTotals s z → Batch.IsVec (degreeOf t) (degreeOf t) ring count (g s) (f z) ∧ (f z).There) :
    ArePoints t ring count S (l.map g) fun j => f y[rankIn S j]! := by
  obtain ⟨e, h⟩ := List.forall₂_iff_get.1 h
  refine List.forall₂_iff_get.2 ⟨by rw [List.length_map, e, ly]; rfl, fun i h1 h2 => ?_⟩
  have hi : i < y.length := ly ▸ h2
  have : rankIn S (Batch.listed S)[i] = i := (Frazil.Proof.rising_nodup S).idxOf_getElem i h2
  simp only [this, getElem!_pos y i hi, List.get_eq_getElem, List.getElem_map]
  exact hf _ _ (List.getElem_mem hi) (h i (e ▸ hi) hi)

theorem fitted_spec [Ext] (W : Words64) (t : seed_engine.keys.Terms) (S : U32) (l : Slice audit.Sums) (y : List Totals) (ht : Valid t) (hs : Serves t p)
    (lt : S.val < 2 ^ p.n.val) (h0 : S.val ≠ 0) (h : List.Forall₂ IsTotals l.val y) (ly : y.length = card S.val) (hy : ∀ s ∈ y, s.Fits (deg p)) :
    audit.fitted t S l ⦃ r => r.map elK = fittedSum t S.val y ⦄ := by
  have big := usize_big
  have ll : l.val.length ≤ 32 := by rw [h.length_eq, ly]; exact Frazil.Proof.rising_le _
  let one {T : Type} (x : T) : alloc.vec.Vec T := alloc.slice.Slice.into_vec (Array.make 1#usize [x]).to_slice
  let I (k : List audit.Sums) (z : alloc.vec.Vec Data × alloc.vec.Vec Data × alloc.vec.Vec Data × alloc.vec.Vec Data) : Prop :=
    z.1.val = k.map (fun s => .Wide s.x.val[0]!) ∧ z.2.1.val = k.map (fun s => .Wide s.x.val[1]!) ∧ z.2.2.1.val = k.map (fun s => .F (one s.mu)) ∧
      z.2.2.2.val = k.map fun s => .K (one s.keys)
  unfold audit.fitted audit.fitted_loop
  refine spec_bind (index_loop _ (fun k => I (l.val.take k)) (I l.val) _ _ _ (by simp) ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_) fun ⟨a, b, c, d⟩ ⟨ha, hb, hc, hd⟩ => ?_
  · rintro i it it' ⟨a, b, c, d⟩ hi nx ⟨ha, hb, hc, hd⟩
    have hi : i.val < l.val.length := by simpa using hi
    have len {v : alloc.vec.Vec Data} {g} (e : v.val = (l.val.take i.val).map g) : v.val.length < Usize.max := by rw [e]; simp; omega
    obtain ⟨s, es, hs⟩ := spec_imp_exists (Slice.index_usize_spec l i hi)
    simp only [audit.fitted_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, es, aget s.x 0#usize (by simp), aget s.x 1#usize (by simp), clone_words, lift]
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (len ha)) fun a' ea => spec_bind (alloc.vec.Vec.push_spec _ _ (len hb)) fun b' eb =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (len hc)) fun c' ec => spec_bind (alloc.vec.Vec.push_spec _ _ (len hd)) fun d' ed => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [I, List.take_add_one, List.getElem?_eq_getElem hi, ← hs, Option.toList_some, List.map_append, List.map_singleton]
    exact ⟨ha ▸ ea, hb ▸ eb, hc ▸ ec, hd ▸ ed⟩
  · rintro it it' ⟨a, b, c, d⟩ nx hI
    simp only [audit.fitted_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩
  have sv := sums_val
  have fit {ring count} (hr : Batch.RingOk ring ∧ SeedEngineFirm.Served ring) (hc : 0 < count ∧ count < Batch.cap) : Fitting t ring count S.val :=
    ⟨ht, hs.1 ▸ lt, hr, hc⟩
  have wide (g : audit.Sums → alloc.vec.Vec U64) (f : Totals → List ℕ) (e : ∀ s, nats (g s).val = f (totalsIn s))
      (hf : ∀ z ∈ y, Bounded (64 * deg p) (2 ^ 17) (f z)) (v : alloc.vec.Vec Data) (hv : v.val = l.val.map fun s => .Wide (g s)) :
      seed_engine.firm.fit.fits t (.Z 17#usize) audit.SUMS S v.deref ⦃ r =>
        (r = true ↔ SeedEngineFirm.Lie t (.Z 17#usize) 64 S.val fun j => pointsIn (degreeOf t) 64 (f y[rankIn S.val j]!)) ⦄ := by
    have := (SeedEngineFirm.Proof.fitCalls_holds W t (.Z 17#usize) audit.SUMS S v.deref (fun j => pointsIn (degreeOf t) 64 (f y[rankIn S.val j]!))
      (fit ⟨.inr (.inl (.inl ⟨_, .inl rfl, by simp, by simp⟩)), nofun, nofun⟩ (by rw [sv]; decide)) ?_).1
    · rwa [sv] at this
    rw [deref_val, hv, sv]
    refine points_of h ly _ (fun z => pointsIn (degreeOf t) 64 (f z)) fun s z hz hs' => ⟨?_, nofun⟩
    obtain ⟨b1, b2⟩ := hf z hz
    rw [← hs'.1, ← e] at b1 b2 ⊢
    exact ⟨⟨_, rfl, by simp, by simp, by simp, by simp⟩, by rw [← nats_length, b1, hs.deg, Nat.mul_comm], fun x hx => b2 _ (List.mem_map_of_mem hx), rfl⟩
  have pF := points_of (t := t) (ring := .F) (count := 1) h ly (fun s => .F (one s.mu)) (fun z => .f [z.mu]) fun s z _ hs' =>
    ⟨⟨rfl, rfl, fun x hx => List.mem_singleton.1 hx ▸ hs'.2, by rw [← hs'.1]; rfl⟩, nofun⟩
  have pK := points_of (t := t) (ring := .K) (count := 1) h ly (fun s => .K (one s.keys)) (fun z => .k [z.keys]) fun s z _ hs' =>
    ⟨⟨rfl, rfl, by rw [← hs'.1]; rfl⟩, nofun⟩
  obtain ⟨onK, readK, -⟩ := SeedEngineFirm.Proof.fitCalls_holds W t .K 1#usize S d.deref _ (fit ⟨.inl (by simp [Batch.PlainRing]), nofun, nofun⟩ (by decide))
    (by rw [deref_val]; exact hd ▸ pK)
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (wide _ (·.first) (fun _ => rfl) (fun z hz => (hy z hz).1) a ha) fun g1 e1 =>
    spec_bind (wide _ (·.second) (fun _ => rfl) (fun z hz => (hy z hz).2) b hb) fun g2 e2 => ?_
  refine spec_bind (SeedEngineFirm.Proof.fitCalls_holds W t .F 1#usize S c.deref _ (fit ⟨.inl (by simp [Batch.PlainRing]), nofun, nofun⟩ (by decide))
    (by rw [deref_val]; exact hc ▸ pF)).1 fun g3 e3 => spec_bind onK fun g4 e4 => ?_
  unfold fittedSum
  split <;> rename_i u <;> simp only [Bool.and_eq_true, e1, e2, e3, e4, and_assoc] at u
  · refine spec_bind (readK (.Slot 0#usize) h0 (.inl ht.2.2.2.2.1)) fun r hr => ?_
    obtain ⟨v, rfl, lv, ev⟩ : ∃ v, r = .K v ∧ v.val.length = 1 ∧ elsK v.val = (SeedEngineFirm.through t .K 1 S.val
        (fun j => .k [y[rankIn S.val j]!.keys]) (SeedEngineFirm.slotAt t 0)).ks := by
      cases r <;> first | exact hr.elim | exact ⟨_, rfl, hr.2⟩ | exact nomatch hr.1
    simp only [seed_engine.store.Data.k, bind_tc_ok, sget v.deref 0#usize (by simp [lv]), spec_ok]
    refine Eq.trans ?_ (if_pos u).symm
    rw [← ev, Option.map_some, deref_val, Gaps.elsK_getD _ (by omega)]; rfl
  · exact (spec_ok _).2 (if_neg u).symm

theorem equal_spec (a b : Slice U64) (n : Usize) (hn : n.val < 64) (la : a.val.length = 64) (lb : b.val.length = 64) :
    audit.equal a b n ⦃ r => (r = true ↔ (nats a.val).map (· % 2 ^ n.val) = nats b.val) ⦄ := by
  have sv := sums_val
  unfold audit.equal audit.equal_loop
  refine spec_mono (all_loop _ (fun t => (a.val[t]!).val % 2 ^ n.val = (b.val[t]!).val) _ _ _ (by simp) ?_ ?_) fun r hr => hr.trans
    ⟨fun h => (Draw.nats_ext (by simp [la, lb]) fun j hj => ?_).symm, fun h => ⟨rfl, fun j _ hj => ?_⟩⟩
  · intro i it it' x _ hi nx
    simp only [audit.equal_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget a i (by omega), sget b i (by omega), lift]
    exact spec_bind (mask_spec n hn) fun m hm => (spec_ok _).2 ⟨_, rfl, by rw [Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, and_low hm]⟩
  · intro it it' x nx
    simp [audit.equal_loop.body, nx]
  · rw [Draw.Add.nth_eq, ← h.2 j (by simp) (by omega), Draw.map_at _ (by simp; omega), nats_at]
  · rw [← nats_at b.val, ← h, Draw.map_at _ (by simp; omega), nats_at]

theorem meets_part_spec (hp : Robust p) (a : At) (ha : (siteIn a).Fits p) {w : audit.Weights} {y : Blend} (hw : IsBlend p w y) (part j : Usize)
    (h : part.val < 2) (hj : j.val < p.n.val) (u v : Slice U64) (lu : u.val.length = (siteIn a).sent part.val j.val) (lv : v.val.length = 64 * deg p) :
    audit.meets_part p (a, w) (part, j) (u, v) ⦃ r => (r = true ↔ (((siteIn a).panel part.val).testBit j.val →
      y.on (17 - part.val) part.val (nats u.val) = (siteIn a).centres p part.val j.val 64 (pointIn (deg p) 64 (nats v.val)))) ⦄ := by
  have := hp.numbers
  unfold audit.meets_part
  refine spec_bind (sends_spec a part j h (by omega)) fun b hb => ?_
  rw [Site.sent, ← hb] at lu
  rw [← hb]
  cases b
  · simp
  simp only [if_true, forall_const] at lu ⊢
  refine spec_bind (on_spec hw part h u lu.ge) fun s hs => spec_bind (centres_spec hp a ha part j h hj v 64 (by omega)) fun z hz => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (ring_spec hp part h) fun n hn => spec_mono (equal_spec _ _ n (by omega) (by rw [deref_val, ← nats_length, hs]; exact (on_bounded ..).1)
    (by rw [deref_val, ← nats_length, hz]; simp [Site.centres])) fun r hr => ?_
  rw [hr, deref_val, deref_val, hs, hz, hn, on_mod _ (by omega)]; rfl

theorem meets_spec (hp : Robust p) (a : At) (ha : (siteIn a).Fits p) (w : audit.Weights) (y : Blend) (j : Usize) (o : audit.Opening) (s : audit.Sums)
    (z : Totals) (hw : IsBlend p w y) (hj : j.val < p.n.val) (ho : (shownIn o).Fits p (siteIn a) j.val) (hs : IsTotals s z) (hz : z.Fits (deg p))
    (hm : (siteIn a).members.testBit j.val) : audit.meets p (a, w) j o s ⦃ r => (r = true ↔ Meets p (siteIn a) y j.val (shownIn o) z) ⦄ := by
  obtain ⟨rfl, red⟩ := hs
  obtain ⟨-, a1, a2, a3⟩ := ho
  unfold audit.meets
  refine spec_bind (on_mu_spec hw _ (by rw [deref_val]; exact ⟨by simpa [shownIn] using a3.1, fun x hx => a3.2 _ (List.mem_map_of_mem hx)⟩)) fun f hf => ?_
  refine spec_bind (Residue.eqF_spec f s.mu) fun g hg => ?_
  simp only [bind_tc_ok, aget o.centres 0#usize (by simp), aget o.centres 1#usize (by simp), aget s.x 0#usize (by simp), aget s.x 1#usize (by simp)]
  refine spec_bind (meets_part_spec hp a ha hw 0#usize j (by simp) hj _ _ (by rw [deref_val, ← nats_length]; exact a1.1)
    (by rw [deref_val, ← nats_length]; exact hz.1.1)) fun b hb => ?_
  refine spec_bind (meets_part_spec hp a ha hw 1#usize j (by simp) hj _ _ (by rw [deref_val, ← nats_length]; exact a2.1.trans (if_pos hm).symm)
    (by rw [deref_val, ← nats_length]; exact hz.2.1)) fun c hc => (spec_ok _).2 ?_
  rw [deref_val] at hf
  rw [Bool.and_eq_true, Bool.and_eq_true, hg, hb, hc, and_assoc, Meets, Nat.forall_lt_succ_right, Nat.forall_lt_succ_right, deref_val, deref_val,
    deref_val, deref_val]
  exact and_congr ⟨fun e => hf.2.symm.trans (congrArg elF e), fun e => Rings.elF_inj hf.1 red (hf.2.trans e)⟩
    ⟨fun h => ⟨⟨nofun, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

theorem tests [Ext] : Tests := fun W _ hp => ⟨fitted_spec W, fun o _ => claimed_spec o, fun a ha => ⟨meets_spec hp a ha, false_keys_spec hp a ha⟩⟩

end Refine.FrazilRobust.Proof.Values
