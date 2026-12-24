import Refine.LargeEngine.Proof.Run.Start.Admits
/-! The streams of a run, and the drafts of all pools. -/
noncomputable section
namespace Refine.LargeEngine.Start
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false
variable [W : Fact Words64]

omit W in
theorem tapsFor_fit {k : Keys} {P : Plan} (hk : Fit k) (e : k.terms = P.terms) (rid fresh : Bytes) : let s := tapsFor k P rid fresh
    s.Fit P.terms ∧ (s.trio = [] ∨ s.trio.length = (groupsOf P.terms.n.val k.me.val).length) := by
  have := hk.pairs
  have g := hk.groups
  rw [e] at this g
  refine ⟨by simp [Taps.Fit, tapsFor, tapsOf, keyList, this], ?_⟩
  simp only [tapsFor]
  split
  · rcases g with g | g <;> simp [trioTaps, keyList, g]
  · exact .inl rfl

theorem streams_spec (k : Keys) (P : Plan) (rid : Digest) (fresh : Array U8 32#usize) (kept : Slice U8) (hk : Fit k) (e : k.terms = P.terms)
    (ek : bytes kept.val = storedOf k) : run.streams k P rid (fresh, kept) ⦃ r => IsStreams r (tapsFor k P (bytes rid.val) (bytes fresh.val)) ⦄ := by
  have v : Valid P.terms := e ▸ hk.terms
  simp only [run.streams, lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step with SeedEngine.Proof.short_spec fresh "large-engine/own" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with ((pooled_holds W.out).2 _ v).2.2 k.me k.pairs.deref a rid as ⟨s, hs⟩
  have ea : bytes a.val = short (bytes fresh.val) "large-engine/own" (bytes rid.val ++ le 1 (numberAt P.terms k.me.val) ++ storedOf k) := by
    rw [ha, ← hi, ← Pairs.byte_cast, ← ek]; simp [joined, parts, Array.make, bytes]
  rw [ea, deref_val] at hs
  unfold tapsFor
  split
  · step with (trios_holds W.out _ v).2 k.groups.deref k.me rid (e ▸ hk.me) (by
      rcases hk.groups with g | g <;> simp [alloc.vec.Vec.deref, g, ← e]) as ⟨g, hg⟩
    rw [deref_val] at hg
    exact ⟨hs.1, hs.2.1, hg⟩
  · exact (spec_ok _).2 hs

/-- One pool of dealPools. -/
def poolTurn (P : Plan) (me : ℕ) (rid : Bytes) (x : List (List Vector) × Bits × Taps) (i : ℕ) : Option (List (List Vector) × Bits × Taps) :=
  (fun y => (x.1 ++ [y.1], x.2.1 ++ y.2.1, y.2.2)) <$> deal P.terms me (poolAt P i).1 (poolAt P i).2.val (firstOf P.terms rid P.pools.val i) x.2.2
/-- The drafts of the first pools have their sizes. -/
def PoolsSized (P : Plan) (n : ℕ) (D : List (List Vector)) : Prop := D.length = n ∧ ∀ k < n,
  List.Forall₂ (fun v (x : Ring × Option supply.Kind) => Sized v x.1 (coords x.1) (poolAt P k).2.val) (D.getD k []) (partsOf (poolAt P k).1)

theorem deal_all_spec (P : Plan) (hP : Formed P) (me : Usize) (hme : me.val < P.terms.n.val) (rid : Digest) (st : supply.Streams) (s : Taps)
    (t : Text) (w : U64) (hs : IsStreams st s) (hf : s.Fit P.terms) (hg : s.trio = [] ∨ s.trio.length = (groupsOf P.terms.n.val me.val).length)
    (ht : Wrote t []) {y} (hy : dealPools P me.val (bytes rid.val) s = some y) : run.deal_all P (me, rid) st t w ⦃ r st' t' =>
      List.Forall₂ (fun a b => AreData a.val b) r.val y.1 ∧ IsStreams st' y.2.2 ∧ Wrote t' y.2.1 ∧ PoolsSized P P.pools.val.length y.1 ∧
        y.2.1.length ≤ 2 ^ 57 ∧ y.2.2.Fit P.terms ⦄ := by
  have um := Calls.wide
  have := hP.mass
  have := Build.pools_le P
  have small := hP.terms.small
  have total : (P.pools.val.map fun x => x.2.val + 1).sum ≤ mass P := by unfold mass; omega
  unfold run.deal_all run.deal_all_loop
  simp only [uncurry_apply_pair]
  step as ⟨n, en⟩
  refine index_loop _ (fun i (x : supply.Streams × Text × alloc.vec.Vec (alloc.vec.Vec base.Data)) => ∃ z,
    ((List.range P.pools.val.length).take i).foldlM (poolTurn P me.val (bytes rid.val)) ([], [], s) = some z ∧
    List.Forall₂ (fun a b => AreData a.val b) x.2.2.val z.1 ∧ IsStreams x.1 z.2.2 ∧ Wrote x.2.1 z.2.1 ∧ PoolsSized P i z.1 ∧
    z.2.1.length ≤ 2 ^ 22 * ((P.pools.val.take i).map fun x => x.2.val + 1).sum ∧ z.2.2.Fit P.terms ∧ z.2.2.trio.length = s.trio.length)
    _ _ _ _ (by simp) ⟨_, rfl, by simp [alloc.vec.Vec.with_capacity], hs, ht, ⟨rfl, by simp⟩, by simp, hf, rfl⟩ ?_ ?_
  · rintro i it it' ⟨a, b, out⟩ hi e ⟨z, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hi' : i.val < P.pools.val.length := by simpa using hi
    dsimp only at h2 h3 h4
    obtain ⟨x, hx⟩ := foldlM_some (i := i.val) (by simpa using hi') h1 hy
    have nx := foldlM_next (i := i.val) (by simpa using hi') h1
    rw [hx] at nx
    simp only [List.getElem_range, poolTurn, Option.map_eq_map, Option.map_eq_some_iff] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    have ok := hP.pools.2 _ hi'
    have le := Build.pool_le P i.val
    have part := ((List.take_sublist i.val P.pools.val).map fun x => x.2.val + 1).sum_le_sum fun _ _ => Nat.zero_le _
    have lo := h2.length_eq.trans h5.1
    have g : z.2.2.trio = [] ∨ z.2.2.trio.length = (groupsOf P.terms.n.val me.val).length :=
      hg.imp (fun e => List.length_eq_zero_iff.1 (by rw [h8, e]; rfl)) (h8.trans ·)
    simp only [run.deal_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, Build.idx _ _ hi', ← Build.poolAt_lt hi', Build.unc]
    step with ((pooled_holds W.out).2 _ hP.terms).2.1 rid P.pools.deref i (by simpa [alloc.vec.Vec.deref] using hi')
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; omega) (fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show x ∈ P.pools.val by simpa [alloc.vec.Vec.deref] using hx)
        have := (hP.pools.2 j hj).2.1
        have := Build.pool_le P j
        rw [Build.poolAt_lt hj] at *
        omega) as ⟨f, hf⟩
    have hf' : f.val = firstOf P.terms (bytes rid.val) P.pools.val i.val := by simpa [alloc.vec.Vec.deref] using hf
    rw [← hf'] at hd
    have pool : Pool.Ok ⟨P.terms, ringOf (poolAt P i.val).1, (poolAt P i.val).2.val, f.val⟩ :=
      ⟨hP.terms, ok.2.1, by dsimp only; omega, by rw [hf']; exact Nat.mod_lt _ (by omega)⟩
    have sh := deal_shape pool (informs_holds _ hP.terms) ok.1 hme h7 g hd
    step with dealing_holds W.out P.terms me _ f _ a _ b _ w d (informs_holds _ hP.terms) pool ok.1 hme h3 h7 g h4 (by omega) hd
      as ⟨v, a', b', e1, e2, e3⟩
    step as ⟨out', eo⟩
    refine ⟨_, rfl, _, nx, eo ▸ forall₂_snoc h2 e1, e3, e2, ⟨by simp [h5.1], fun k hk => ?_⟩, ?_, sh.2.2.1, sh.2.2.2.trans h8⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
      · rw [List.getD_append _ _ _ _ (h5.1 ▸ c)]; exact h5.2 k c
      · rw [List.getD_append_right _ _ _ _ h5.1.le, h5.1, Nat.sub_self]; exact sh.1
    · have := sh.2.1
      rw [List.take_succ_eq_append_getElem hi', List.map_append, List.sum_append, List.length_append, ← Build.poolAt_lt hi']
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  · rintro it it' ⟨a, b, out⟩ e ⟨z, h1, h2, h3, h4, h5, h6, h7, -⟩
    simp only [run.deal_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at h1 h6
    obtain rfl : z = y := Option.some.inj (h1.symm.trans hy)
    exact ⟨h2, h3, h4, by simpa using h5, by omega, h7⟩

end Refine.LargeEngine.Start
