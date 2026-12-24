import Refine.GlazeLevers.Proof.Session.Read
/-! # The erasure, and the small calls -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open GlazeLasting hiding Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val messages_loop message fails tests_loop upload uploaded project projected early testEarly crossed multiply multiplied commit others_at others_count partners_at others_spec partners_spec admitted_spec passed_spec
open GlazeSamples (Loaded Macs IsLoaded IsWrite IsOn Packed.Laws Load.Laws hashed blank dot modQ onQ)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open GlazeSamples.Session (blank_length zeros_spec rel_set rel_at)

variable [Arith.Laws] [X : Ext] [Streams.Laws] [Class.Laws] {s : session.Session} {σ : Sess}
theorem erase_spec (hp : PairsIs s.pairs σ.pairs) (hq : planOf s.plan = σ.plan) (fp : σ.plan.groups ≤ 64) (hd : AreZ s.pads.val σ.pads) (ld : σ.pads.length = σ.size * σ.plan.pads)
    {n} (hh : List.Forall₂ (fun (v : alloc.vec.Vec _) x => AreZ v.val x) s.held.val σ.held) (ht : List.Forall₂ (MacsIs n) s.tags.val σ.tags)
    (hk : List.Forall₂ (MacsIs n) s.keys.val σ.keys) (lt : σ.tags.length = σ.held.length ∧ σ.keys.length = σ.held.length)
    (ls : (∀ v ∈ σ.held, v.length = n) ∧ (∀ m ∈ σ.tags, m.joined.length = n) ∧ ∀ m ∈ σ.keys, m.joined.length = n) (a b : Usize) (c d : ℕ) (ab : a.val ≤ b.val ∧ b.val ≤ n)
    (hc : if a.val = 0 then c = 0 else c + (σ.plan.rows + 2) = a.val) (hd' : d + (σ.plan.rows + 2) = b.val) (cd : c ≤ d ∧ d ≤ σ.plan.pads) :
    s.erase a b ⦃ r => ∃ P H T K, r = { s with pads := P, held := H, tags := T, keys := K } ∧ let y := σ.erase a.val b.val c d
      AreZ P.val y.pads ∧ List.Forall₂ (fun (v : alloc.vec.Vec _) x => AreZ v.val x) H.val y.held ∧ List.Forall₂ (MacsIs n) T.val y.tags ∧ List.Forall₂ (MacsIs n) K.val y.keys ⦄ := by
  have := big_size; have few : σ.size ≤ 32 := hp.2.2.2.1
  have lh := hh.length_eq
  let wipe (m : Macs) : Macs := { m with joined := blank a.val b.val m.joined }
  unfold session.Session.erase session.Session.erase_loop0
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec zq.Zq) × alloc.vec.Vec session.Macs × alloc.vec.Vec session.Macs) =>
      List.Forall₂ (fun (v : alloc.vec.Vec _) x => AreZ v.val x) r.1.val ((σ.held.take k).map (blank a.val b.val) ++ σ.held.drop k) ∧
      List.Forall₂ (MacsIs n) r.2.1.val ((σ.tags.take k).map wipe ++ σ.tags.drop k) ∧ List.Forall₂ (MacsIs n) r.2.2.val ((σ.keys.take k).map wipe ++ σ.keys.drop k))
    (fun r => List.Forall₂ (fun (v : alloc.vec.Vec _) x => AreZ v.val x) r.1.val (σ.held.map (blank a.val b.val)) ∧
      List.Forall₂ (MacsIs n) r.2.1.val (σ.tags.map wipe) ∧ List.Forall₂ (MacsIs n) r.2.2.val (σ.keys.map wipe)) _ _ _ (by simp) (by simpa using ⟨hh, ht, hk⟩) ?_ ?_) ?_
  · rintro k it it' ⟨H, T, K⟩ hi e ⟨h1, h2, h3⟩
    have hi : k.val < σ.held.length := by simpa [lh] using hi
    dsimp only at h1 h2 h3
    have l1 := h1.length_eq; have l2 := h2.length_eq; have l3 := h3.length_eq
    simp only [List.length_append, List.length_map, List.length_take, List.length_drop] at l1 l2 l3
    simp only [session.Session.erase_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_mut]
    step as ⟨v, b1, e1, f1⟩
    refine spec_bind (zeros_spec v (e1 ▸ rel_at h1 hi _) a b ab.1 (ls.1 _ (List.getElem_mem _) ▸ ab.2)) fun ⟨_, _⟩ q => spec_bind q fun u hu => ?_
    step as ⟨m, b2, e2, f2⟩
    have g2 : MacsIs n m σ.tags[k.val] := e2 ▸ rel_at h2 (by omega) _
    refine spec_bind (zeros_spec m.joined g2.2 a b ab.1 (ab.2.trans (ls.2.1 _ (List.getElem_mem _)).ge)) fun ⟨_, _⟩ q => spec_bind q fun u2 hu2 => ?_
    step as ⟨m', b3, e3, f3⟩
    have g3 : MacsIs n m' σ.keys[k.val] := e3 ▸ rel_at h3 (by omega) _
    refine spec_bind (zeros_spec m'.joined g3.2 a b ab.1 (ab.2.trans (ls.2.2 _ (List.getElem_mem _)).ge)) fun ⟨_, _⟩ q => spec_bind q fun u3 hu3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [f1, f2, f3, alloc.vec.Vec.set_val_eq]
    exact ⟨rel_set h1 hi hu, rel_set h2 (by omega) ⟨g2.1, hu2⟩, rel_set h3 (by omega) ⟨g3.1, hu3⟩⟩
  · rintro it it' ⟨H, T, K⟩ e g
    simp only [session.Session.erase_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show s.held.len.val = σ.held.length by simpa using lh, List.take_length, List.drop_length, List.take_of_length_le lt.1.le, List.drop_of_length_le lt.1.le,
      List.take_of_length_le lt.2.le, List.drop_of_length_le lt.2.le] at g
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩
  rintro ⟨H, T, K⟩ ⟨g1, g2, g3⟩
  have rs := sess_small σ
  refine spec_bind (Sums.pads_spec _ (by rw [← hq] at fp; exact fp)) fun w hw => spec_bind (Sums.first_spec _ 0#usize (by simp)) fun f0 hf0 => ?_
  rw [hq] at hw hf0
  have hf0 : f0.val = σ.plan.rows + 8 := hf0
  have cl : session.CLAIMS.val = 3 := by simp [session.CLAIMS]
  step as ⟨two, htwo⟩; step as ⟨gr, hgr⟩
  refine spec_bind (Pₘ := fun f : Usize => f.val = c) ?_ fun f hf => spec_bind (Streams.Laws.len hp) fun z hz => ?_
  · split
    · next q => rw [if_pos (by simp [q])] at hc; simp [hc]
    · next q =>
      rw [if_neg fun z => q (by scalar_tac)] at hc
      have : σ.plan.pads ≤ 646 := by unfold Plan.pads; omega
      step*
  have hz : z.val = σ.size := hz
  have ep : σ.plan.pads = 6 + 10 * σ.plan.groups := rfl
  unfold session.Session.erase_loop1
  refine spec_bind (index_loop _ (fun k (P : alloc.vec.Vec zq.Zq) => AreZ P.val (σ.pads.mapIdx fun i x => if i / σ.plan.pads < k ∧ c ≤ i % σ.plan.pads ∧ i % σ.plan.pads < d then 0 else x))
    (fun P => AreZ P.val (σ.erase a.val b.val c d).pads) _ _ _ (by simp) (by simpa [List.mapIdx_eq_zipIdx_map, Function.comp_def] using hd) ?_ ?_)
    fun P hP => (spec_ok _).2 ⟨P, H, T, K, rfl, hP, g1, g2, g3⟩
  · intro j it it' P hj e h
    have a1 : σ.plan.pads * (j.val + 1) ≤ σ.plan.pads * σ.size := Nat.mul_le_mul_left _ (by omega)
    have a2 : σ.plan.pads * σ.size ≤ 646 * 32 := Nat.mul_le_mul (by omega) few
    rw [Nat.mul_succ] at a1; rw [Nat.mul_comm] at ld
    have : w.val * j.val = σ.plan.pads * j.val := by rw [hw]
    simp only [session.Session.erase_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_mut]
    step as ⟨i0, e0⟩; step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i6, e6⟩
    refine spec_bind (zeros_spec P h i1 i6 (by omega) (by simp; omega)) fun ⟨_, _⟩ q => spec_bind q fun u hu => (spec_ok _).2 ⟨_, rfl, hu.congr ?_⟩
    refine List.ext_getElem (by simp [blank]) fun i p q => ?_
    simp only [blank, List.getElem_mapIdx]
    have dm := Nat.div_add_mod i σ.plan.pads; have lt := Nat.mod_lt i (show 0 < σ.plan.pads by omega)
    by_cases q : i / σ.plan.pads = j.val
    · rw [q] at dm ⊢; split_ifs <;> first | rfl | omega
    · have out : ¬ (i1.val ≤ i ∧ i < i6.val) := fun r => q (Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm, Nat.mul_succ]; omega))
      rw [if_neg out]; simp only [show i / σ.plan.pads < j.val + 1 ↔ i / σ.plan.pads < j.val by omega]
  · intro it it' P e h
    simp only [session.Session.erase_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h.congr (List.ext_getElem (by simp [Sess.erase]) fun i p q => ?_)⟩
    have : i / σ.plan.pads < z.val := Nat.div_lt_of_lt_mul (by rw [hz, Nat.mul_comm, ← ld]; simpa using p)
    simp [Sess.erase, this]
omit X [Streams.Laws] [Arith.Laws] [Class.Laws] in
theorem erase_fine (f : σ.Fine) (a b c d) : (σ.erase a b c d).Fine :=
  { f with
    lasting := by simpa [Sess.erase, Sess.size] using f.lasting
    held := by simpa [Sess.erase, Sess.size, blank_length] using f.held
    tags := by simpa [Sess.erase, Sess.size, blank_length] using f.tags
    keys := by simpa [Sess.erase, Sess.size, blank_length] using f.keys }
theorem erase_law (g : ℕ) (a b : Usize) (h : SessionIs s σ) (st : 2 ≤ σ.stage) (hg : g < σ.plan.groups) (ha : a.val = σ.plan.first g) (hb : b.val = σ.plan.first (g + 1)) :
    s.erase a b ⦃ r => SessionIs r (σ.erase a.val b.val (6 + 10 * g) (16 + 10 * g)) ⦄ := by
  have f := h.fine; have ks := f.keys; rw [if_neg (by omega)] at ks
  unfold Plan.first at ha hb
  refine spec_mono (erase_spec h.pairs h.plan f.plan.2.2.2.1 h.residues.2.2.2.2 f.lasting.2.2.2 h.held h.macs.1 h.macs.2 ⟨by have := f.held.1; have := f.tags.1; omega,
    by have := f.held.1; omega⟩ ⟨f.held.2, fun m q => (f.tags.2 m q).1, fun m q => (ks.2.1 m q).1⟩ a b (6 + 10 * g) (16 + 10 * g) (by unfold Plan.handed; omega) (by rw [if_neg (by omega)]; omega)
    (by omega) (by unfold Plan.pads; omega)) ?_
  rintro _ ⟨P, H, T, K, rfl, g1, g2, g3, g4⟩
  exact { h with residues := ⟨h.residues.1, h.residues.2.1, h.residues.2.2.1, h.residues.2.2.2.1, g1⟩, held := g2, macs := ⟨g3, g4⟩, fine := erase_fine f .. }
omit X [Streams.Laws] [Arith.Laws] [Class.Laws] in
theorem erase_products_law (h : SessionIs s σ) : s.erase_products ⦃ r => SessionIs r σ.eraseProducts ⦄ := by
  unfold session.Session.erase_products
  simp only [secret_mut, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut, lift]
  refine spec_bind (core.slice.Slice.fill.spec _ _ _ (by simp [moulin_core.field.Fp.Insts.CoreCloneClone.clone])) fun u ⟨_, e⟩ => (spec_ok _).2 ?_
  refine { h with slots := ⟨h.slots.1, ?_⟩, fine := { h.fine with products := fun z => by simpa [Sess.eraseProducts] using h.fine.products z } }
  simpa [MoulinUnaided.Wire.Holding, nats, Sess.eraseProducts, e, moulin_core.field.Fp.ZERO] using show s.products.slice.val.length = _ from h.slots.2.size_eq

omit X [Streams.Laws] [Arith.Laws] [Class.Laws] in
theorem small : Small := fun _ _ _ _ _ _ => {
  context := fun dg x h => context_spec dg x h
  hashed := fun cx p v m x _ => hashed_spec cx p v m x
  others := fun h => others_spec h.pairs
  partners := fun h => partners_spec h.pairs
  ready := fun {s _} h => by
    unfold session.Session.ready
    rw [spec_ok, decide_eq_true_eq, ← h.numbers.2.1]
    exact ⟨fun e => by simp [e, session.READY], fun e => UScalar.eq_of_val_eq (by simp [e, session.READY])⟩
  admitted := fun h hl => admitted_spec h.pairs h.numbers.1 hl
  passed := fun x b h hl hx => passed_spec h.pairs h.numbers.1 hl x b hx
  toward := fun j g h hj hg => spec_mono (toward_spec h.plan h.fine.plan.2.2.2.1 h.fine.size.2 h.residues.2.2.2.2 h.fine.lasting.2.2.2 j g hj hg) fun _ q => q.1
  erase := erase_law
  read := fun step context x count h a => read_spec h.pairs step context x count a
  slots := fun h => by simpa [session.Session.impl.slots, MoulinUnaided.secret_deref] using h.slots.1
  products := fun h => by simpa [session.Session.impl.products, MoulinUnaided.secret_deref] using h.slots.2
  eraseProducts := erase_products_law
  constants := fun h => spec_mono (constants_spec h.plan) fun _ c => c.2.2.2.2.2.2.2.2 }

end Refine.GlazeLevers.Session
