import Refine.MoulinMajorityFull.Proof.CoordinatorOut
import Refine.MoulinMajorityFull.Proof.ReplayBase
import Refine.MoulinMajorityFull.Proof.ReplayCodeShow
open Common MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {A : replay.Log} {L : Log G} {B : replay.Inquiry} {I : Inquiry G} {p : Usize}
namespace Rc
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)
open Refine.MoulinMajorityFull.Coordinator.Again (computes_hash computes_g computes_mapM)

theorem pieces_seeds : ∀ (K : ℕ) (d : Bytes), pieces (.replicate K 64) d = (List.range K).map fun k => (d.drop (64 * k)).take 64
  | 0, _ => rfl
  | K + 1, d => by
    rw [List.replicate_succ, pieces, pieces_seeds K, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ _ (by simp) (List.map_congr_left fun k _ => ?_)
    simp only [Function.comp, List.drop_drop]; congr 2; omega
def seedHash (X : Tables) (t : MoulinMajority.Task G) (L : Log G) (i : Party G) (d : Bytes) (k : ℕ) : Bytes :=
  (X.gOf "seed" [(d.drop (64 * k)).take 64, L.nonce t i, MoulinMajority.le 2 (t.number i), MoulinMajority.le 2 k]).read 0 192
def meetsAt (X : Tables) (t : MoulinMajority.Task G) (L : Log G) (i : Party G) (d : Bytes) : Bool :=
  let told (n : ℕ) := (L.told.getD n []).getD (t.partyList.idxOf i) []
  ((List.range (many t i)).flatMap (seedHash X t L i d) = told 0 ∧ ((t.partners i).flatMap fun j => (X.gOf "key" (keyOf t i d j ::
    X.hashed "rid" (L.parts ++ sixties (L.commons.headD [])) :: ((bareLink t 0 i).ends j).map (MoulinMajority.le 2 ∘ t.number))).read 0 192) = told 1)
theorem computes_meets (X : Tables) (d : Bytes) : Computes X (L.meets t i d) (meetsAt X t L i d) := by
  refine (computes_hash _ _).bind ((computes_mapM _ fun y _ => (computes_g _ _).map _).bind
    ((computes_mapM _ fun y _ => (computes_g _ _).map _).bind ?_))
  have : ((seedsOf t i d).zipIdx.map fun y => (X.gOf "seed" [y.1, L.nonce t i, MoulinMajority.le 2 (t.number i), MoulinMajority.le 2 y.2]).read 0 192) =
      (List.range (many t i)).map (seedHash X t L i d) := by
    rw [seedsOf, pieces_seeds]
    refine List.ext_getElem (by simp) fun k _ _ => by simp [seedHash]
  rw [this]
  exact computes_pure _
variable [X : MoulinMajority.Rust.Ext]
theorem seed_hash_spec (seed nonce : Slice U8) (seat : U16) (k : Usize) (hc : k.val < 2 ^ 16) : audit.seed_hash seed nonce seat k ⦃ r =>
    bytes r.val = (X.gOf "seed" [bytes seed.val, bytes nonce.val, MoulinMajority.le 2 seat.val, MoulinMajority.le 2 k.val]).read 0 192 ⦄ := by
  unfold audit.seed_hash
  have e : (UScalar.cast .U16 k).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hc
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (g_under_spec seed (spells_toStr "seed" (by decide +kernel)) _) fun s hs => ?_
  replace hs : Opens s (X.gOf "seed" [bytes seed.val, bytes nonce.val, MoulinMajority.le 2 seat.val, MoulinMajority.le 2 k.val]) := by
    rw [← e, ← u16_to_le, ← u16_to_le]
    simpa [parts, Array.make] using hs
  generalize X.gOf "seed" _ = g at hs ⊢
  step with hs.at.bytes 192#usize (by simp) as ⟨a, _, h, _⟩
  exact h
theorem full_index (v : alloc.vec.Vec U8) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () ⦃ s => s.val = v.val ⦄ := by
  simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index]; rfl
theorem meets_spec (h : QuorumFits c t) (e : LogIs c t A L) (w : L.Whole t) (hp : At t p i) (d : Slice U8) (hd : d.val.length = disclosureLength t i) :
    A.meets p d ⦃ r => r = meetsAt X.toTables t L i (bytes d.val) ⦄ := by
  have := many_le (i := i) h; have := partners_le (i := i) h; have := big; have := run_key; have lt := at_lt hp; have := olds_le h
  rw [disclosureLength] at hd
  have n : A.commons.val.length = L.commons.length := by simpa using congrArg List.length e.commons
  have w' := w
  obtain ⟨w1, w2, -, -, w4, -⟩ := w'
  replace w2 : 1 ≤ L.commons.length := by omega
  have c0 : bytes (A.commons.val[0]'(by omega)).val.val = L.commons.headD [] := by
    rw [← e.commons, List.headD_eq_head?_getD, List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  rw [← Finset.length_sort (· ≤ ·), ← e.told] at w4
  change _ = [t.partyList.length, t.partyList.length] at w4
  obtain ⟨x, y, et⟩ := List.length_eq_two.1 (show A.told.val.length = 2 by simpa using congrArg List.length w4)
  have lx : x.val.length = t.partyList.length ∧ y.val.length = t.partyList.length := by simpa [et, owned] using w4
  have tx : (L.told.getD 0 []).getD (t.partyList.idxOf i) [] = bytes (x.val[p.val]'(by omega)).val := by
    rw [← e.told, et, at_idx hp]; simp [owned, lx.1, lt]
  have ty : (L.told.getD 1 []).getD (t.partyList.idxOf i) [] = bytes (y.val[p.val]'(by omega)).val := by
    rw [← e.told, et, at_idx hp]; simp [owned, lx.2, lt]
  unfold replay.Log.meets
  simp only [deref_arc, e.group, bind_tc_ok]
  refine spec_bind (Out.number h hp) fun seat hs => ?_
  step as ⟨a, ha⟩
  refine spec_bind (task_sid_spec A.task (by rw [e.parties]; have := congrArg List.length h.is.old; simp at this; omega) _) fun rid hr => ?_
  rw [Code.deref_val, ha, c0, e.parts] at hr
  refine spec_bind (seeds_spec h e hp) fun sd hsd => ?_
  step as ⟨m, hm⟩
  have hm : m.val = many t i := by rw [hm, hsd, run_key]; omega
  have loop : replay.Log.meets_loop ⟨0#usize, m⟩ A.task A.quorum A.params A.sent A.commons A.deal A.told A.privates A.fields p d seat (alloc.vec.Vec.new U8) ⦃ r =>
      bytes r.val = (List.range (many t i)).flatMap (seedHash X.toTables t L i (bytes d.val)) ⦄ := by
    unfold replay.Log.meets_loop
    refine span_loop _ (fun k (s : alloc.vec.Vec U8) => s.val.length = 192 * k ∧ bytes s.val = (List.range k).flatMap (seedHash X.toTables t L i (bytes d.val)))
      _ _ _ _ (by simp) (by simp) (fun k it it' s _ hk nx ⟨ls, hs'⟩ => ?_) fun it s nx hs' => ?_
    · simp only [replay.Log.meets_loop.body, nx, bind_tc_ok, Std.lift]
      step as ⟨a1, h1⟩
      step as ⟨a2, h2⟩
      step as ⟨a3, h3⟩
      step as ⟨s1, e1, _⟩
      rw [run_key] at h1 h3
      refine spec_bind (nonce_spec (A := A) h e w hp) fun nn ⟨hn, _⟩ => ?_
      refine spec_bind (seed_hash_spec s1 nn seat k (by omega)) fun o ho => ?_
      refine spec_bind (Code.extend_spec s _ (by simp; omega)) fun r hr => (spec_ok _).2 ⟨rfl, by simp [hr]; omega, ?_⟩
      rw [hr, List.range_succ, List.flatMap_append, bytes_append, hs', Code.to_slice_val, ho, hn, hs, e1, List.slice, bytes_take, bytes_drop,
        show a3.val - a1.val = 64 by omega, show a1.val = 64 * k.val by omega]
      simp [seedHash]
    · simp only [replay.Log.meets_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 (hm ▸ hs'.2)
  refine spec_bind loop fun hh hh' => spec_bind (full_index hh) fun s1 e1 => ?_
  step as ⟨v1, h1⟩
  obtain rfl : v1 = x := by simp [h1, et]
  step as ⟨v2, h2⟩
  refine spec_bind (full_index v2) fun s2 e2 => ?_
  rw [Code.slice_eq, bind_tc_ok, e1, e2, hh', h2, ← tx, meetsAt]
  split
  · rename_i u
    step as ⟨s3, e3, _⟩
    refine spec_bind (Out.key_hashes h hp rid s3 (by simp [e3]; omega)) fun v3 h3 => spec_bind (full_index v3) fun s4 e4 => ?_
    step as ⟨v4, h4⟩
    obtain rfl : v4 = y := by simp [h4, et]
    step as ⟨v5, h5⟩
    refine spec_bind (full_index v5) fun s5 e5 => ?_
    rw [Code.slice_eq, e4, e5, h3, h5, ← ty, hr, e3, bytes_drop, hsd]
    refine (spec_ok _).2 ?_
    simp only [List.drop_drop, ← Nat.mul_add, keyOf, of_decide_eq_true u, true_and]
  · rename_i u
    exact (spec_ok _).2 (decide_eq_false fun z => u (decide_eq_true z.1)).symm
theorem misses_spec (h : QuorumFits c t) (e : InquiryIs c t B I) (w : Long t I) :
    replay.Inquiry.finding_loop0 ⟨0#usize, B.disclosures.len⟩ B.log B.disclosures (alloc.vec.Vec.new Usize) ⦃ r =>
      nats r.val = (t.partyList.filter fun i => !meetsAt X.toTables t I.log i (I.disclosures i)).map t.partyList.idxOf ⦄ := by
  have n := shows_length e; have := olds_le h; have := big
  unfold replay.Inquiry.finding_loop0
  refine span_loop _ (fun k (s : alloc.vec.Vec Usize) => nats s.val =
    ((t.partyList.take k).filter fun i => !meetsAt X.toTables t I.log i (I.disclosures i)).map t.partyList.idxOf) _ _ _ _
    (by simp) rfl (fun k it it' s _ hk nx hs => ?_) fun it s nx hs => ?_
  · have hk : k.val < t.partyList.length := by simpa [n] using hk
    have ls : s.val.length ≤ 128 := by
      have := congrArg List.length hs
      simp only [nats_length, List.length_map] at this
      exact this.trans_le ((List.length_filter_le ..).trans (by simp; omega))
    obtain ⟨u, v⟩ := show_at e (at_of_lt hk)
    simp only [replay.Inquiry.finding_loop0.body, nx, bind_tc_ok]
    step as ⟨x, hx⟩
    refine spec_bind (meets_spec h e.log e.whole (at_of_lt hk) _ (by
      rw [Code.deref_val, hx, ← bytes_length, v]; exact w _ (mem_olds.1 (List.getElem_mem hk)))) fun b hb => ?_
    rw [Code.deref_val, hx, v] at hb
    rw [take_succ hk, List.filter_append, List.map_append, ← hs]
    split
    · exact (spec_ok _).2 ⟨rfl, by simp [← hb, ‹b = true›]⟩
    · step as ⟨o, ho⟩
      have : b = false := by simpa using ‹¬ b = true›
      simp [ho, ← hb, this, nats, (nodup t).idxOf_getElem]
  · simp only [replay.Inquiry.finding_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 (by simpa [n] using hs)
end Rc
end Refine.MoulinMajorityFull.Coordinator
