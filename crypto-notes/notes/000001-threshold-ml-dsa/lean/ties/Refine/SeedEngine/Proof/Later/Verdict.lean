import Refine.SeedEngine.Proof.Later.VerdictMath
import Refine.SeedEngine.Proof.Run.Base
import Refine.SeedEngine.Proof.Relay.Chain
/-! # The Verdict of a check in a run passes if the blinded sums add up to zero -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Later
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Wide Codes Relay
open Verdict (bytesOf zip_bytes)

/-- What judge gives, in terms of the blinded sums. -/
theorem judge_ok {aes k} {x y : Online} {c : ℕ} {t : Bytes} (h : x.judge aes k c = .ok (t, y))
    (hw : ∀ f ∈ (checkOf x.plan c).folds.val, f.ring = .K ∨ f.ring = .F ∨ f.ring = .P26) :
    let rings := (checkOf x.plan c).folds.val.map (·.ring)
    let others := (listed (preparers x.plan)).erase x.me
    let toward (v : ℕ) := (covered k rings v x.g others (x.blindedTo aes k c v)).map fun l => (List.zipWith (encode (deg x.plan)) rings l).flatten
    (∀ v, Each (deg x.plan) rings (x.blindedTo aes k c v)) ∧ toward x.me = some y.kept ∧ ∃ out, others.mapM toward = some out ∧ t = out.flatten := by
  intro rings others toward
  unfold Online.judge at h
  obtain ⟨⟨-, h1, -⟩, h⟩ := need_bind.1 h
  obtain ⟨out, h2, h⟩ := draws_bind.1 h
  obtain ⟨kept, h3, h⟩ := draws_bind.1 h
  simp only [halts_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨fun v => ?_, h3, out, h2, rfl⟩
  have len : (x.pending.filter (·.check = c)).length = rings.length := by simpa [rings] using congrArg List.length h1
  refine ⟨by rw [Online.blindedTo, List.length_map, len], fun i hi => ?_⟩
  have hi' := len ▸ hi
  have lt : i < (checkOf x.plan c).folds.val.length := by simpa [rings] using hi
  have e1 : ((x.pending.filter (·.check = c))[i]).ring = i := by
    have := congrArg (·[i]?) h1
    simpa [hi', lt] using this
  have e2 : ((x.pending.filter (·.check = c))[i]).check = c := by simpa using (List.mem_filter.1 (List.getElem_mem hi')).2
  have ef : ((x.pending.filter (·.check = c))[i]).folds x.plan = (checkOf x.plan c).folds.val[i] := by
    rw [Pending.folds, foldsAt, e1, e2, getElem!_pos _ i lt]
  have lb : i < (x.blindedTo aes k c v).length := by rwa [Online.blindedTo, List.length_map]
  rw [getElem!_pos rings i hi, getElem!_pos (x.blindedTo aes k c v) i lb]
  simp only [rings, Online.blindedTo, List.getElem_map, ef]
  exact blind_told (hw _ (List.getElem_mem lt))

/-- Judging, on keys of either kind that match. -/
structure Judged (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (r c : ℕ) (x y : ℕ → Online) (M : List Bytes) : Prop where
  plan : Plain P ∧ P.run = true ∧ verdictIn P r = some c
  keys : Matched P k
  judge : ∃ (g : Bytes) (t : ℕ → Bytes), (∀ j ∈ allTargets P, (x j).plan = P ∧ (x j).me = j ∧ (x j).g = g ∧ (x j).judge aes (k j) c = .ok (t j, y j)) ∧
    ∀ v ∈ ranks P, M[v]!.drop (sentBy P r (holder P v) (places P r)) = t (holder P v)
  zero : ∀ v ∈ allTargets P, ∀ i < (ringsIn P r).length, let zero := Vec.zero (ringsIn P r)[i]! 1
    (allTargets P).foldl (fun sum j => sum.add ((x j).blindedTo aes (k j) c v)[i]!) zero = zero
theorem run_verdict {aes P k r c x y M} (J : Judged aes P k r c x y M) : ∀ v ∈ ranks P, ∃ e, verdictTo P r M v = some e ∧
    ∀ (z : Online) (a : Bytes), z.plan = P → z.kept = (y (holder P v)).kept → (z.judged r (a ++ e)).1 = .ok () := by
  obtain ⟨⟨h, run, hc⟩, A, ⟨g, t, hj, hM⟩, hs⟩ := J
  intro v hv
  have hm := h.degree
  have er : ringsIn P r = (checkOf P c).folds.val.map (·.ring) := by simp [ringsIn, hc]
  have all : listed (preparers P) = allTargets P := by
    have := h.batch
    rw [if_pos run] at this
    rw [allTargets, this.2.2.1, Nat.or_zero]
  have hw : ∀ ring ∈ ringsIn P r, ring = .K ∨ ring = .F ∨ ring = .P26 := fun ring m => by
    have lt := verdictIn_lt hc
    have := (h.rings.1 (checkOf P c) (by rw [checkOf, getElem!_pos _ c lt]; exact List.getElem_mem lt)).subset (er ▸ m)
    simpa using this
  have ok : ∀ ring ∈ ringsIn P r, RingOk ring := fun ring m => by rcases hw ring m with rfl | rfl | rfl <;> simp [RingOk, PlainRing, ShortRing]
  have okAt {i} (hi : i < (ringsIn P r).length) : RingOk (ringsIn P r)[i]! := ok _ (getElem!_pos (ringsIn P r) i hi ▸ List.getElem_mem hi)
  have nd : (allTargets P).Nodup := listed_nodup _
  let C (j u : ℕ) := covered (k j) (ringsIn P r) u g ((allTargets P).erase j) ((x j).blindedTo aes (k j) c u)
  have got (j) (m : j ∈ allTargets P) : (∀ u, Each (deg P) (ringsIn P r) ((x j).blindedTo aes (k j) c u)) ∧
      (C j j).map (fun l => (List.zipWith (encode (deg P)) (ringsIn P r) l).flatten) = some (y j).kept ∧ ∃ out,
      ((allTargets P).erase j).mapM (fun u => (C j u).map fun l => (List.zipWith (encode (deg P)) (ringsIn P r) l).flatten) = some out ∧
        t j = out.flatten := by
    obtain ⟨e1, e2, e3, e4⟩ := hj j m
    have := judge_ok e4 fun f hf => hw _ (by rw [er, ← e1]; exact List.mem_map_of_mem hf)
    simp only [e1, e2, e3, all, ← er] at this
    exact this
  have mv := holder_mem hv
  have there (j) (m : j ∈ allTargets P) : ∃ l, C j (holder P v) = some l := by
    obtain ⟨-, a, out, b, -⟩ := got j m
    by_cases e : j = holder P v
    · obtain ⟨l, e', -⟩ := Option.map_eq_some_iff.1 a
      exact ⟨l, e ▸ e'⟩
    · have m' : holder P v ∈ (allTargets P).erase j := (List.mem_erase_of_ne (Ne.symm e)).2 mv
      have := List.mem_map_of_mem (f := fun u => (C j u).map fun l => (List.zipWith (encode (deg P)) (ringsIn P r) l).flatten) m'
      rw [mapM_some.1 b] at this
      obtain ⟨_, -, e'⟩ := List.mem_map.1 this
      obtain ⟨l, e'', -⟩ := Option.map_eq_some_iff.1 e'.symm
      exact ⟨l, e''⟩
  choose! E hE using there
  have fine (j) (m : j ∈ allTargets P) := covered_ok hm ok ((got j m).1 _) (hE j m)
  have part {a i} (ha : a ∈ ranks P) (ne : a ≠ v) (hi : i < (ringsIn P r).length) :
      piece (t (holder P a)) (eachBytes (ringsIn P r) * (if a < v then v - 1 else v) + eachBytes ((ringsIn P r).take i))
        (ringBytes (ringsIn P r)[i]! 1) = encode (deg P) (ringsIn P r)[i]! (E (holder P a))[i]! := by
    have ma := holder_mem ha
    obtain ⟨each, -, out, b, e⟩ := got _ ma
    have b := mapM_some.1 b
    have size : ∀ z ∈ out, z.length = eachBytes (ringsIn P r) := fun z hz => by
      have : some z ∈ out.map some := List.mem_map_of_mem hz
      rw [← b] at this
      obtain ⟨u, -, e'⟩ := List.mem_map.1 this
      obtain ⟨l, e'', rfl⟩ := Option.map_eq_some_iff.1 e'
      have := (covered_ok hm ok (each u) e'').1
      rw [zip_bytes this.1, bytesOf_length hm this.2]
    obtain ⟨lt, at'⟩ := erase_at nd (mem_ranks.1 ha) (mem_ranks.1 hv) ne
    have lo : ((allTargets P).erase (holder P a)).length = out.length := by simpa using congrArg List.length b
    have one := congrArg (·[if a < v then v - 1 else v]?) b
    simp only [List.getElem?_map, List.getElem?_eq_getElem (lo ▸ lt : _ < out.length)] at one
    rw [show ((allTargets P).erase (holder P a))[if a < v then v - 1 else v]? = some (holder P v) from
      (List.getElem?_eq_getElem lt).trans (congrArg some at'), Option.map_some, hE _ ma] at one
    simp only [Option.map_some, Option.some.injEq] at one
    have fit : eachBytes ((ringsIn P r).take i) + ringBytes (ringsIn P r)[i]! 1 ≤ eachBytes (ringsIn P r) := by
      rw [getElem!_pos (ringsIn P r) i hi, ← eachBytes_take hi]; exact eachBytes_mono ..
    rw [e, ← Verdict.piece_piece _ fit, piece, piece, chunk_flatten size (lo ▸ lt), ← one, zip_bytes (fine _ ma).1.1]
    exact bytesOf_piece hm (fine _ ma).1.2 hi
  have total {i} (hi : i < (ringsIn P r).length) (a : ℕ) : ((allTargets P).map fun j => lanes (ringsIn P r)[i]! (E j)[i]! a).sum = 0 := by
    have base := (Wide.fold_add hm (L := allTargets P) (f := fun j => ((x j).blindedTo aes (k j) c (holder P v))[i]!) (.zero (okAt hi))
      fun j m => ((got j m).1 _).2 i hi).2 a
    rw [hs _ mv i hi, lanes_zero hm (okAt hi), zero_add] at base
    rw [List.map_congr_left fun j m => (fine j m).2 i hi a, List.sum_map_add, ← base, zero_add, ← List.sum_toFinset _ nd,
      ← Pads.cancel (allTargets P).toFinset (fun j l => pad (k j) (ringsIn P r) (holder P v) g l i a) fun j m l m' ne =>
        pad_symm A (List.mem_toFinset.1 m) (List.mem_toFinset.1 m') ne ..]
    refine sum_congr rfl fun j m => ?_
    rw [← List.sum_toFinset _ (nd.erase j), (A j (List.mem_toFinset.1 m)).1]
    exact sum_congr (by ext l; simp [nd.mem_erase_iff]) fun _ _ => rfl
  have sums : ∀ i, ∃ s : Vec, i < (ringsIn P r).length →
      sumOf (ringsIn P r)[i]! 1 (((ranks P).filter (· ≠ v)).map fun a => encode (deg P) (ringsIn P r)[i]! (E (holder P a))[i]!) = some s ∧
      Told (deg P) (ringsIn P r)[i]! 1 s ∧ s.neg = (E (holder P v))[i]! := fun i => by
    by_cases hi : i < (ringsIn P r).length
    · obtain ⟨s, s1, s2, s3⟩ := sumOf_ok hm (okAt hi) (L := (ranks P).filter (· ≠ v)) (f := fun a => (E (holder P a))[i]!)
        fun a ha => (fine _ (holder_mem (List.mem_filter.1 ha).1)).1.2 i hi
      refine ⟨s, fun _ => ⟨s1, s2, s2.neg.ext hm ((fine _ mv).1.2 i hi) fun a => ?_⟩⟩
      have z := total hi a
      rw [← map_holder, List.map_map, ← (List.perm_cons_erase hv).symm.map _ |>.sum_eq, List.map_cons, List.sum_cons,
        (show (ranks P).Nodup from List.nodup_range).erase_eq_filter] at z
      rw [s2.lanes_neg hm, s3]
      refine neg_eq_of_add_eq_zero_left (z ▸ congrArg _ (congrArg List.sum (congrArg _ ?_)))
      exact List.filter_congr fun a _ => by by_cases e : a = v <;> simp [e]
    · exact ⟨.none, fun c => (hi c).elim⟩
  choose S hS using sums
  refine ⟨bytesOf (deg P) (ringsIn P r) S, ?_, fun z a ez ek => ?_⟩
  · unfold verdictTo toward
    rw [Option.map_eq_some_iff]
    refine ⟨_, mapM_some.2 ?_, rfl⟩
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [List.map_congr_left (g := fun a => encode (deg P) (ringsIn P r)[i]! (E (holder P a))[i]!) fun a ha => ?_, (hS i hi).1]
    · rfl
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
      have lt := mem_ranks.1 h1
      rw [getElem!_pos (List.map _ _) a (by simpa [ranks] using lt), List.getElem_map, show (ranks P)[a]'(by simpa [ranks] using lt) = a by
        simp [ranks], hM a h1]
      exact part h1 (by simpa using h2) hi
  · have len := bytesOf_length hm fun i hi => (hS i hi).2.1
    have kept := (got _ mv).2.1
    rw [hE _ mv, Option.map_some, Option.some.injEq, zip_bytes (fine _ mv).1.1] at kept
    have same : bytesOf (deg P) (ringsIn P r) (fun i => (S i).neg) = z.kept := by
      rw [ek, ← kept, bytesOf, bytesOf]
      exact congrArg _ (List.map_congr_left fun i hi => by rw [(hS i (List.mem_range.1 hi)).2.2])
    unfold Online.judged
    rw [ez, if_neg (by simp [hc]), tailBytes, List.length_append, len, Nat.add_sub_cancel, List.drop_left,
      negated_bytes hm (fun i hi => (hS i hi).2.1) hw]
    simp only [same, if_true]
theorem runVerdict_holds : RunVerdict := fun _ _ _ _ _ _ _ _ ⟨p, ⟨_, _, A⟩, j, z⟩ => run_verdict ⟨p, A.matched p.1, j, z⟩

end Refine.SeedEngine.Batch.Proof.Later
