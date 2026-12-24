import Refine.FrazilRobust.Proof.Safe.Plans.Base
/-! # The values that a round reads from a stream of pads or covers -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
open Refine.SeedEngineFirm (Load loads bundles bundleOn single reachIn coverAt classOf units wordCount)
open Refine.SeedEngine.Batch.Check (upto)
variable {P : Plan} {r : ℕ} {α : Type}

theorem sum_filter (l : List α) (p : α → Bool) (f : α → ℕ) : ((l.filter p).map f).sum = (l.map fun i => if p i then f i else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases e : p a <;> simp [e, ih]
theorem sum_filter_le (l : List α) (p : α → Bool) (f : α → ℕ) : ((l.filter p).map f).sum ≤ (l.map f).sum :=
  (List.filter_sublist.map f).sum_le_sum fun _ _ => Nat.zero_le _
theorem sum_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := (Finset.sum_list_map_count ..).trans (by
  rw [List.toFinset_range]; exact Finset.sum_congr rfl fun i m => by rw [List.count_eq_one_of_mem List.nodup_range (by simpa using m), one_nsmul])
theorem sum_flat {β : Type} (l : List α) (f : α → List β) (φ : β → ℕ) : ((l.flatMap f).map φ).sum = (l.map fun a => ((f a).map φ).sum).sum := by
  induction l <;> simp [*]
theorem upto_mul {a m : ℕ} : upto a m * m ≤ a + (m - 1) := (Nat.div_mul_le_self _ _).trans (by omega)
/-- The vectors of a round are its bundles and then its other places. -/
theorem loads_eq (P : Plan) (r : ℕ) : ∃ l, loads P r = bundles P r ++ l ∧
    List.Forall₂ (fun p x => ∃ w, x = single P p w) ((places P r).filter fun p => (step P p).packed = none) l := by
  unfold loads
  generalize (places P r).filter _ = l
  generalize bundles P r = b
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], by simp, .nil⟩
  | append_singleton l p ih =>
    obtain ⟨o, e, f⟩ := ih
    exact ⟨o ++ [_], by rw [List.foldl_append, e, List.foldl_cons, List.foldl_nil, List.append_assoc], List.rel_append f (.cons ⟨_, rfl⟩ .nil)⟩
/-- The lanes of a ring in round r that are packed from slot first on. -/
def lanesFrom (P : Plan) (r : ℕ) (ring : Ring) (first : ℕ) : ℕ :=
  ((places P r).map fun p => if (step P p).ring = ring ∧ ∃ k ∈ (step P p).packed, first ≤ k.val then (step P p).count.val else 0).sum
theorem bundle_facts {ring first len x} (h : bundleOn P r ring first len = some x) :
    x.ring = ring ∧ x.Packed ∧ ∃ M, x.count = wordCount (deg P) ring M ∧ 0 < M ∧ M ≤ lanesFrom P r ring first := by
  unfold bundleOn at h
  extract_lets all lanes M count at h
  split at h
  · cases h
  cases h
  refine ⟨rfl, ⟨_, rfl⟩, M, rfl, by omega, Finset.sup_le fun s _ => ?_⟩
  refine (sum_filter_le ..).trans ?_
  rw [List.take_length, lanesFrom]
  simp only [all]
  induction places P r with
  | nil => exact le_rfl
  | cons p l ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons]
    split
    · omega
    · rename_i y e
      obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 a
      have b := of_decide_eq_true b
      rw [List.map_cons, List.sum_cons, if_pos ⟨b.1, k, a, b.2.1⟩]
      exact Nat.add_le_add_left ih _
theorem mem_bundles {x} (h : x ∈ bundles P r) : ∃ k ring len y, bundleOn P r ring (span P * k) len = some y ∧ x = { y with word := x.word } := by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
  obtain ⟨k, -, m⟩ := List.mem_flatMap.1 (List.getElem_mem hi)
  obtain ⟨ring, -, e⟩ := List.mem_filterMap.1 m
  exact ⟨k, ring, _, _, e, rfl⟩
theorem single_facts (p w) : (single P p w).ring = (step P p).ring ∧ ¬ (single P p w).Packed := by
  unfold single; dsimp only; split_ifs <;> simp [Load.Packed]
/-- What a place adds at most to a stream of class c. -/
def weightAt (c : ℕ) (s : Step) : ℕ := if classOf s.ring = c then match s.ring with
  | .Bit => s.count.val + 8
  | .K => 256 * s.count.val
  | .Z _ => 2 * s.count.val
  | _ => 512 * s.count.val else 0
theorem one_ring (ring : Ring) (k : ℕ) : ((List.range 64).map fun n => if ring = zRing n then k else 0).sum ≤ if ∃ n, ring = .Z n then k else 0 := by
  rw [sum_range, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  split
  · refine (Nat.mul_le_mul_right _ (Finset.card_le_one.2 fun a ha b hb => ?_)).trans (one_mul _).le
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have : word a = word b := seed_engine.program.Ring.Z.inj (ha.2.symm.trans hb.2)
    rw [← wval (n := a) (by omega), this, wval (by omega)]
  · rename_i h
    rw [Finset.filter_false_of_mem (p := fun n => ring = zRing n) fun n _ e => h ⟨_, e⟩]; simp

variable (hm : 0 < deg P ∧ deg P ≤ 8) (run : P.run = false) (bare : ∀ p, ¬ SeedEngineFirm.IsBare P p)
  (hs : ∀ p ∈ places P r, let s := step P p; (s.ring = .Bit ∨ s.ring = .K ∨ (∃ n, s.ring = .Z n ∧ n.val ≤ 22) ∨ s.ring = .L 22#usize) ∧
    ((∀ k, s.kind ≠ .Cut k) ∧ ∀ k ∈ s.packed, k.val < span P))
include hm hs
theorem cover_le : coverAt (deg P) (loads P r) (loads P r).length ≤ ((places P r).map fun p => weightAt 3 (step P p)).sum + 896 := by
  obtain ⟨l, e, f⟩ := loads_eq P r
  rw [coverAt, List.take_length, e, List.filter_append, (List.filter_eq_nil_iff (l := l)).2 fun x m => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    obtain ⟨w, q⟩ := (List.forall₂_iff_get.1 f).2 i (f.length_eq ▸ hi) hi
    simpa [show l[i] = _ from q] using (single_facts _ w).2, List.append_nil]
  refine (sum_filter_le ..).trans ?_
  generalize hφ : (fun a : Load => match a.ring with | .Z n => units n.val * deg P * a.count | _ => 0) = φ
  have w (l : List Load) : (l.mapIdx fun i l => { l with word := if P.run then some i else none }).map φ = l.map φ :=
    List.ext_getElem (by simp) fun i _ _ => by simp [← hφ]
  have one (k len ring) : (((bundleOn P r ring (span P * k) len).toList).map φ).sum ≤
      if k = 0 ∧ ∃ n, ring = .Z n then 2 * lanesFrom P r ring 0 + 14 else 0 := by
    cases e : bundleOn P r ring (span P * k) len with
    | none => exact Nat.zero_le _
    | some y =>
      obtain ⟨a, -, M, b, d, g⟩ := bundle_facts e
      obtain ⟨_, m', q⟩ := List.exists_mem_ne_zero_of_sum_ne_zero (d.trans_le g).ne'
      obtain ⟨p, m, rfl⟩ := List.mem_map.1 m'
      obtain ⟨⟨rfl, j, hj, u⟩, -⟩ := ite_ne_right_iff.1 q
      have := (hs p m).2.2 j hj
      obtain rfl : k = 0 := by by_contra z; have := Nat.le_mul_of_pos_right (span P) (Nat.pos_of_ne_zero z); omega
      simp only [Option.toList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ← hφ, a, b]
      rcases (hs p m).1 with z | z | ⟨n, z, n22⟩ | z <;> rw [z] at g ⊢ <;> simp only [wordCount, true_and]
      iterate 2 exact Nat.zero_le _
      · have u : units n.val ≤ 2 := by unfold units upto; omega
        have v := upto_mul (a := M) (m := deg P)
        rw [if_pos ⟨n, rfl⟩, Nat.mul_assoc, Nat.mul_comm (deg P)]
        have := Nat.mul_le_mul u v
        rw [Nat.mul_zero] at g
        omega
      · exact Nat.zero_le _
  have each (k len) : ((([seed_engine.program.Ring.Bit, .Residue, .Short] ++ (List.range 64).map zRing).filterMap fun ring =>
      bundleOn P r ring (span P * k) len).map φ).sum ≤ if k = 0 then ((List.range 64).map fun n => 2 * lanesFrom P r (zRing n) 0 + 14).sum else 0 := by
    rw [List.filterMap_eq_flatMap_toList, sum_flat]
    refine (List.sum_le_sum fun ring _ => one k len ring).trans ?_
    by_cases z : k = 0 <;> simp [z, zRing, Function.comp_def]
  rw [SeedEngineFirm.bundles, w, sum_flat]
  refine (List.sum_le_sum fun k _ => each k _).trans ?_
  rw [sum_range, Finset.sum_ite_eq']
  refine le_trans (b := ((List.range 64).map fun n => 2 * lanesFrom P r (zRing n) 0 + 14).sum) (by split <;> simp) ?_
  rw [List.sum_map_add, List.sum_map_mul_left]
  refine Nat.add_le_add ?_ (by simp)
  unfold lanesFrom
  induction places P r with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, Nat.mul_add]
    refine Nat.add_le_add ((Nat.mul_le_mul_left 2 ((List.sum_le_sum fun n _ => ?_).trans (one_ring (step P p).ring (step P p).count.val))).trans ?_) ih
    · split_ifs with a b <;> first | omega | exact absurd a.1 b
    · split
      · rename_i z; obtain ⟨n, z⟩ := z; simp [weightAt, z, classOf]
      · exact Nat.zero_le _
include run bare
theorem reachIn_le (c : ℕ) : reachIn P r c ≤ ((places P r).map fun p => weightAt c (step P p)).sum + 896 := by
  obtain ⟨l, e, f⟩ := loads_eq P r
  refine max_le ?_ ?_
  · rw [List.filter_filter, ← List.sum_map_mul_right, e, List.filter_append, (List.filter_eq_nil_iff (l := bundles P r)).2 fun x m => by
      obtain ⟨k, ring, len, y, a, b⟩ := mem_bundles m
      obtain ⟨s, q⟩ := (bundle_facts a).2.1
      rw [b]; simp [Load.Plain, q], List.nil_append, sum_filter]
    refine le_trans ?_ ((sum_filter_le (places P r) (fun p => (step P p).packed = none) _).trans (Nat.le_add_right ..))
    have hs' : ∀ p ∈ (places P r).filter fun p => (step P p).packed = none, _ := fun p m => hs p (List.mem_of_mem_filter m)
    clear e
    generalize (places P r).filter _ = q at f hs'
    induction f with
    | nil => exact le_rfl
    | @cons p x _ _ a _ ih =>
      obtain ⟨w, rfl⟩ := a
      simp only [List.map_cons, List.sum_cons]
      refine Nat.add_le_add ?_ (ih fun q m => hs' q (by simp [m]))
      obtain ⟨z, k, -⟩ := hs' p (by simp)
      split
      swap
      · exact Nat.zero_le _
      rename_i y
      simp only [Bool.and_eq_true, decide_eq_true_eq, (single_facts p w).1] at y
      obtain ⟨y, rfl⟩ := y
      have sz : size (step P p) = ringBytes (step P p).ring (step P p).count.val := by
        unfold Batch.size; split
        exacts [absurd ‹_› (k _), rfl]
      unfold single at y ⊢
      simp only [if_neg (bare p), run, Bool.false_eq_true, if_false, weightAt, sz, if_true] at y ⊢
      split_ifs at y ⊢ <;> try simp [Load.Plain] at y
      all_goals rcases z with z | z | ⟨n, z, n22⟩ | z <;> simp_all [classOf, ringBytes, units, upto] <;> first | omega | skip
      have : (n.val + 15) / 16 ≤ 2 := by omega
      exact Nat.mul_le_mul_right _ this
  split
  · rename_i z; rw [z]; exact cover_le hm hs
  rename_i z
  refine most_map fun x m => ?_
  obtain ⟨m, pk⟩ := List.mem_filter.1 m
  obtain ⟨m, cl⟩ := List.mem_filter.1 m
  rw [e] at m
  rcases List.mem_append.1 m with m | m
  · obtain ⟨k, ring, len, y, a, b⟩ := mem_bundles m
    obtain ⟨a, -, M, b', d, g⟩ := bundle_facts a
    obtain ⟨_, m', q⟩ := List.exists_mem_ne_zero_of_sum_ne_zero (d.trans_le g).ne'
    obtain ⟨p, m, rfl⟩ := List.mem_map.1 m'
    obtain ⟨⟨rfl, -⟩, -⟩ := ite_ne_right_iff.1 q
    have cl : classOf (step P p).ring = c := by rw [← a]; rw [b] at cl; simpa using cl
    have le : lanesFrom P r (step P p).ring (span P * k) * (if (step P p).ring = .K then 256 else 1) ≤ ((places P r).map fun p => weightAt c (step P p)).sum := by
      rw [lanesFrom, ← List.sum_map_mul_right]
      refine List.sum_le_sum fun j _ => ?_
      split
      · rename_i t
        rw [weightAt, t.1, if_pos cl]
        rcases (hs p m).1 with u | u | ⟨n, u, -⟩ | u <;> rw [u] <;> simp <;> omega
      · simp
    rw [b, b']
    have v := upto_mul (a := M) (m := deg P)
    have v' := Nat.div_mul_le_self (M * 256) (deg P)
    rcases (hs p m).1 with u | u | ⟨n, u, -⟩ | u <;> rw [u] at cl le g ⊢ <;> simp [classOf] at cl <;> subst cl <;> simp [wordCount] at le z ⊢ <;> omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    obtain ⟨w, q⟩ := (List.forall₂_iff_get.1 f).2 i (f.length_eq ▸ hi) hi
    exact absurd (of_decide_eq_true pk) (by rw [show l[i] = _ from q]; exact (single_facts _ w).2)

end Refine.RobustPlans
