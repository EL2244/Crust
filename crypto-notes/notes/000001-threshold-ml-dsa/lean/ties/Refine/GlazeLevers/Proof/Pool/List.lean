import Refine.GlazeLevers.Proof.Pool.Send
import Refine.GlazeLevers.Proof.Pool.Fill
import Refine.GlazeJoined.Proof.Pool.List
/-! # List -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store Sends
open GlazeLasting.Pool hiding Ask Run Next RequestIs TaskIs Requests Reads RunIs NextIs Starts Laws Fns Seat Drawn Went Sits Took
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs Runs.step Runs.bind Runs.map Runs.some)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb readMod residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs
open GlazeLasting.Relation (Short leafOf LeafOk)
open GlazeSamples.Prover (blockOf)
open GlazeSamples.Pool (own_of)
open GlazeLasting.Strings (front)
open GlazeJoined.Pooled.Sn (runs_each head_spec)

variable [Ext] (w : Words64) [Requests] [Strings.Laws] [Starts] [Load.Laws] {R} [GlazeSamples.Prover.Laws R]
  {r : pool.Run} {ρ : Run} (h : Reads r ρ) {L l} (hL : IsLoaded L l) (K : glaze_joined.keys.Key) (ν) (hk : Small 31 (ip K.tested.kappa))
/-- The lengths that List reads. -/
structure Drawn (ρ : Run) : Prop where
  (place : ρ.place < ρ.size) (seeds : ρ.seeds.length = ρ.ask.L.blocks) (mu : ρ.mu.length = ρ.ask.L.blocks) (e : ρ.e.length = ρ.ask.L.coins)
include w h hL
theorem leaves_runs (d : Drawn ρ) (b : Usize) (hb : b.val < ρ.ask.L.blocks) (x) :
    Runs (r.leaves L x b) (do
      let held ← (List.range' (b.val * ρ.ask.L.per) ρ.ask.L.per).mapM fun k => (GlazeJoined.fixing cshake (blockOf x).context (blockOf x).seed k).map fun f =>
        (⟨f.a, (f.j, f.j'), ρ.e[k]!, ρ.mu[b.val]!⟩ : Merged.Leaf)
      R.leaves (ρ.places l ρ.party b.val) l.store.own (blockOf x) (b.val * ρ.ask.L.per) held) fun v l => List.Forall₂ Short v.val l ∧ l.length = ρ.ask.L.per := by
  have big : Usize.max = 2 ^ 64 - 1 := wide w
  have fit := h.request.fits.layout
  have := h.request.layout.good.coins_le
  have per := h.request.layout.fields.1
  have room : (b.val + 1) * ρ.ask.L.per ≤ ρ.ask.L.coins := by rw [Layout.coins, mul_comm ρ.ask.L.per]; exact Nat.mul_le_mul_right _ hb
  have split : (b.val + 1) * ρ.ask.L.per = b.val * ρ.ask.L.per + ρ.ask.L.per := by ring
  have := h.request.fits.blocks
  have le : r.listed.e.val.length = ρ.ask.L.coins := by rw [← d.e, ← h.e.2, List.length_map]
  have lm : r.listed.mu.val.length = ρ.ask.L.blocks := by rw [← d.mu, ← h.mu.1, List.length_map]
  unfold pool.Run.leaves
  refine Runs.step (spec_mono (Usize.mul_spec (by rw [per]; omega)) fun i1 h1 => Runs.step (spec_mono (Usize.add_spec (by simp; omega)) fun i2 h2 =>
    Runs.step (spec_mono (Usize.mul_spec (by rw [per, h2]; simp; omega)) fun i3 h3 => ?_)))
  rw [per] at h1 h3; rw [h2] at h3
  simp only [← h1]
  refine Runs.bind (Q := fun (v : pool.Listed × glaze_lasting_samples.relation.Block × alloc.vec.Vec glaze_lasting.relation.Pre) t => v.1 = r.listed ∧ v.2.1 = x ∧ v.2.2.val.map leafOf = t ∧ (∀ y ∈ v.2.2.val, LeafOk y) ∧
    t.length = ρ.ask.L.per) ?_ ?_
  · unfold pool.Run.leaves_loop
    refine runs_each _ _ (fun (v : alloc.vec.Vec glaze_lasting.relation.Pre) t => v.val.map leafOf = t ∧ ∀ y ∈ v.val, LeafOk y) _ _ _ _ (by simp at h3; omega) _
      ⟨rfl, nofun⟩ (fun i it it' v t hi ht e ⟨p1, p2⟩ => ?_) fun it it' v t e ht p => ?_
    · simp only [pool.Run.leaves_loop.body, e, bind_tc_ok, Std.lift, Std.uncurry_apply_pair]
      have lt : i.val < r.listed.e.val.length := by omega
      have run := Strings.Laws.fixed x.context.to_slice x.seed i (by simp)
      rw [to_slice_val] at run
      refine Runs.map run fun f y _ ⟨f1, f2⟩ => ?_
      subst f1
      obtain ⟨-, -, g1, g2, g3, g4⟩ := f2
      simp only [vec_at _ lt, vec_at _ (show b.val < r.listed.mu.val.length by omega), bind_tc_ok]
      have m1 : r.listed.e.val[i.val]! ∈ r.listed.e.val := by rw [getElem!_pos r.listed.e.val i.val lt]; exact List.getElem_mem _
      have m2 : r.listed.mu.val[b.val]! ∈ r.listed.mu.val := by rw [getElem!_pos r.listed.mu.val b.val (by omega)]; exact List.getElem_mem _
      refine spec_bind (Strings.Laws.pre f _ _ (by simpa [Glaze.fixedOf] using g1) (fun v hv => g2 _ (List.mem_map_of_mem hv))
        (lt_trans g3 (by norm_num)) (lt_trans g4 (by norm_num)) (List.forall_mem_cons.2 ⟨h.e.1 _ m1, h.mu.2 _ m2⟩)) fun p hp => ?_
      have : v.val.length = t.length := by rw [← p1, List.length_map]
      refine spec_bind (alloc.vec.Vec.push_spec v p (by have := h.request.layout.good.per_le; omega)) fun v' hv' => ?_
      rw [Glaze.vec_zeroize _ 0#i128 fun _ => rfl, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [hv', List.map_append, p1, List.map_singleton, hp.1, ← h.e.2, ← h.mu.1]
        simp [Glaze.fixedOf, lt, show b.val < r.listed.mu.val.length by omega]
      · intro y hy; rw [hv'] at hy
        exact (List.mem_append.1 hy).elim (p2 y) fun q => List.mem_singleton.1 q ▸ hp.2
    · simp only [pool.Run.leaves_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, p.1, p.2, ht⟩
  rintro ⟨_, x', pre⟩ held - ⟨rfl, e', q1, q2, q3⟩
  obtain rfl : x = x' := e'.symm
  have lp : pre.val.length = ρ.ask.L.per := by rw [← q3, ← q1, List.length_map]
  simp only [bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
  refine Runs.step (spec_mono (party_spec w h d.place) fun j ⟨hj, _⟩ => Runs.step (spec_mono (places_spec h hL j b) fun pl hpl => ?_))
  rw [hj] at hpl
  simp only [plumb]
  refine Runs.step (spec_mono (Usize.mul_spec (by rw [per]; omega)) fun i4 h4 => ?_)
  rw [per, ← h1] at h4
  have cast : (UScalar.cast .U64 i4).val = i1.val := by rw [UScalar.cast_val_eq, h4]; exact Nat.mod_eq_of_lt (by simp; omega)
  have c := GlazeSamples.Prover.Laws.leaves x (UScalar.cast .U64 i4) pre.deref hpl (own_of hL) (by simp [cast, lp]; omega) (by simpa using q2)
  rw [cast, deref_val, show pre.val.map leafOf = held from q1] at c
  exact c.mono fun v l _ hl => ⟨hl.1, by rw [hl.2]; simpa using lp⟩
include hk
theorem node_runs (d : Drawn ρ) (b : Usize) (hb : b.val < ρ.ask.L.blocks) (few : ρ.leaves.length < 2 ^ 20) :
    Runs (r.node K L b) (ρ.node R (keyWith K ν) l b.val) fun x y => bytes x.1.val = y.1 ∧ y.2.length = 48 * ρ.ask.L.per ∧
      Reads x.2 { ρ with leaves := ρ.leaves ++ [y.2] } := by
  have big := usize_big
  have fit := h.request.fits.layout
  have := h.request.layout.good.per_le; have := fit.1
  have l1 : r.listed.leaves.val.length = ρ.leaves.length := by rw [← h.kept.2, owned, List.length_map]
  unfold pool.Run.node Run.node
  refine Runs.step (spec_mono (block_spec w h d.place d.seeds K ν hk b hb) fun x hx => ?_)
  simp only [← hx, ← LawfulMonad.bind_assoc (m := Option)]
  refine Runs.bind (leaves_runs w h hL d b hb x) fun lv y _ ⟨hl, ll⟩ => Runs.some ?_
  obtain ⟨us, each⟩ := shorts_front hl
  have lv' : lv.val.length = ρ.ask.L.per := hl.length_eq.trans ll
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Strings.Laws.rootAndPath x.context.to_slice lv.deref 0#usize (by simp) (by simp [lv']; omega) (by simp [lv']; omega)) fun ⟨o, _⟩ ⟨ho, _⟩ => ?_
  refine spec_bind (Strings.Laws.packed lv.deref (by simp [lv']; omega)) fun v hv => spec_bind (alloc.vec.Vec.push_spec _ v (by omega)) fun v1 hv1 => ?_
  simp only [deref_val, to_slice_val, us] at ho hv
  have fl : text v = y.flatten := by rw [hv, List.flatMap_def, us]
  have lf : y.flatten.length = 48 * ρ.ask.L.per := by rw [List.length_flatten, List.map_congr_left each]; simp [ll, mul_comm]
  have kept : owned v1.val = ρ.leaves ++ [y.flatten] := by rw [hv1, ← h.kept.2, ← fl]; simp [owned, text]
  refine spec_bind (Starts.node x.context.to_slice o (by simp)) fun nd hnd => (spec_ok _).2 ?_
  rw [to_slice_val, ho] at hnd
  exact ⟨hnd, lf, { h with kept := ⟨h.kept.1, kept⟩ }⟩
theorem listing_runs (d : Drawn ρ) (fresh : ρ.leaves = []) :
    Runs (r.list K L) (ρ.listing R (keyWith K ν) l) fun x y => text x.1 = y.1 ∧ y.1.length = ρ.ask.entry ∧ Reads x.2 y.2 ∧
      ∃ leaves, y.2 = { ρ with leaves } ∧ leaves.length = ρ.ask.L.blocks ∧ ∀ v ∈ leaves, v.length = 48 * ρ.ask.L.per := by
  have big := usize_big
  have := h.request.fits.blocks
  let I (s : pool.Run × alloc.vec.Vec U8) (t : List (Bytes × Bytes)) := Reads s.1 { ρ with leaves := t.map (·.2) } ∧ text s.2 = t.flatMap (·.1) ∧
    s.2.val.length = 48 * t.length ∧ ∀ y ∈ t, y.2.length = 48 * ρ.ask.L.per
  unfold pool.Run.list Run.listing
  refine Runs.step (spec_mono (size_spec w h) fun i _ => ?_)
  simp only [pool.Run.blocks, bind_tc_ok]
  refine Runs.bind (Q := fun s t => I s t ∧ t.length = ρ.ask.L.blocks) ?_ ?_
  · unfold pool.Run.list_loop
    rw [List.range_eq_range']
    refine runs_each _ _ I _ 0#usize _ _ (by simp [h.request.layout.fields.2.1]) _ ⟨by simpa only [List.map_nil, ← fresh] using h, rfl, rfl, nofun⟩
      (fun b it it' ⟨s, v⟩ t hb ht e ⟨p1, p2, p3, p4⟩ => ?_) fun it it' ⟨s, v⟩ t e ht p => ?_
    · simp only [pool.Run.list_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      have run := node_runs w p1 hL K ν hk (R := R) ⟨d.place, d.seeds, d.mu, d.e⟩ b (by simp at hb; dsimp only; omega) (by simp; omega)
      rw [← bind_pure (Run.node _ _ _ _ _)]
      refine Runs.bind run fun ⟨a, s'⟩ y _ ⟨q1, q2, q4⟩ => Runs.some ?_
      dsimp only at p2 p3 q1
      simp only [Std.uncurry_apply_pair, Std.lift, bind_tc_ok]
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, by simpa using q4, by rw [List.flatMap_append, ← p2, text, hv', bytes_append, to_slice_val, q1]; simp [text], by simp [hv', p3]; omega,
        fun z hz => (List.mem_append.1 hz).elim (p4 z) fun q => List.mem_singleton.1 q ▸ q2⟩
    · simp only [pool.Run.list_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, p, ht⟩
  rintro ⟨s, v⟩ t - ⟨⟨p1, p2, p3, p4⟩, lt⟩
  dsimp only at p1 p2 p3
  refine Runs.some ?_
  simp only [sid_eq p1, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
  refine spec_bind (party_spec w p1 d.place) fun j ⟨hj, _⟩ => ?_
  refine spec_bind (Strings.Laws.tossCommit _ j s.listed.secret.to_slice (by simp)) fun c hc => ?_
  rw [sid_bytes p1, hj, to_slice_val, p1.secret] at hc
  step as ⟨v', hv'⟩
  have e : text v' = t.flatMap (·.1) ++ Strings.tossCommit cshake ρ.sid ρ.party ρ.secret := by
    rw [text, hv', bytes_append, to_slice_val, hc, ← p2]; rfl
  exact ⟨e, by rw [← e, text, bytes_length, hv']; simp [p3, lt, Ask.entry], p1, _, rfl, by simp [lt], by simpa using fun a b m => p4 _ m⟩
end Refine.GlazeLevers.Pool
