import Refine.SeedEngineFirm.Proof.Vectors.Loads
import Refine.SeedEngine.Proof.Relay.Chain
/-! # The desk: each place lies in one vector -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors
open Refine.SeedEngine.Batch.Check (upto)
variable {P : Plan} {r : ℕ} {l : Load}

/-- The places of a vector. -/
def keys (P : Plan) (l : Load) : List ℕ := (l.places P).map (·.1)
theorem fold_split (L : List ℕ) (init : List Load) : ∃ S, (L.foldl (init := init) fun out p =>
    out ++ [single P p (out.filter (·.word.isSome)).length]) = init ++ S ∧ List.Forall₂ (fun l p => ∃ w, l = single P p w) S L := by
  induction L generalizing init with
  | nil => exact ⟨[], by simp, .nil⟩
  | cons a L ih =>
    obtain ⟨S, e, f⟩ := ih (init ++ [single P a (init.filter (·.word.isSome)).length])
    exact ⟨_ :: S, by rw [List.foldl_cons, e, List.append_assoc]; rfl, .cons ⟨_, rfl⟩ f⟩
/-- The places of round r that are not packed. -/
def loose (P : Plan) (r : ℕ) : List ℕ := (places P r).filter fun p => (step P p).packed = none
/-- The bundles come first, and then one vector for each such place. -/
theorem loads_split : ∃ S, loads P r = bundles P r ++ S ∧ List.Forall₂ (fun l p => ∃ w, l = single P p w) S (loose P r) := fold_split ..
theorem keys_single (p w : ℕ) : keys P (single P p w) = [p] := by
  unfold single; dsimp only; split_ifs <;> rfl
/-- Place p lies in the bundle of a ring on a run of slots. -/
def Home (P : Plan) (r : ℕ) (ring : Batch.Ring) (first len p : ℕ) : Prop :=
  p ∈ places P r ∧ ∃ s ∈ (step P p).packed, (step P p).ring = ring ∧ first ≤ s.val ∧ s.val < first + len
theorem keys_bundle {ring first len} (e : bundleOn P r ring first len = some l) :
    l.Packed ∧ ∀ p, p ∈ keys P l ↔ Home P r ring first len p := by
  unfold bundleOn at e
  extract_lets all lanes most count at e
  split at e
  · cases e
  obtain rfl := Option.some.inj e
  refine ⟨⟨_, rfl⟩, fun p => ?_⟩
  have : keys P ⟨.packed (all.mapIdx fun k a => (a.1, a.2, lanes k a.2)), ring, preparers P, count, (first, len), none,
      ringBytes ring (if ring = .Bit ∨ ∃ n, ring = .Z n then deg P * count else most)⟩ = all.map (·.1) :=
    List.ext_getElem (by simp [keys, Load.places]) fun i _ _ => by simp [keys, Load.places]
  rw [this]
  simp only [all, Home, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq, Option.mem_def]
  exact ⟨fun ⟨_, ⟨q, a, s, b, e⟩, c⟩ => by subst e; exact ⟨c ▸ a, s, c ▸ b⟩, fun ⟨a, s, b⟩ => ⟨_, ⟨p, a, s, b, rfl⟩, rfl⟩⟩
theorem bundle_some {ring first len p} (h : Home P r ring first len p) (hc : 0 < (step P p).count.val) :
    ∃ l, bundleOn P r ring first len = some l := by
  unfold bundleOn
  extract_lets all lanes most count
  refine ⟨_, if_neg fun z => ?_⟩
  obtain ⟨a, s, b, c⟩ := h
  have := (Finset.sup_eq_bot_iff _ _).1 z s.val (Finset.mem_range.2 c.2.2)
  have mem : (p, s.val) ∈ all := List.mem_filterMap.2 ⟨p, a, Option.map_eq_some_iff.2 ⟨s, Option.filter_eq_some_iff.2 ⟨b, by simpa using c⟩, rfl⟩⟩
  have := List.sum_eq_zero_iff.1 this (step P p).count.val (List.mem_map.2 ⟨(p, s.val), List.mem_filter.2 ⟨by simpa using mem, by simp⟩, rfl⟩)
  omega
/-- The rings of bundles. -/
def laneRings : List Batch.Ring := [.Bit, .Residue, .Short] ++ (List.range 64).map zRing
theorem laneRings_nodup : laneRings.Nodup := by
  refine List.nodup_append.2 ⟨by simp, List.nodup_range.map_on fun a ha b hb e => ?_, by simp [zRing]⟩
  have ha := List.mem_range.1 ha
  have hb := List.mem_range.1 hb
  exact ((zRing_val (n := a) (by omega)).1 rfl).symm.trans ((zRing_val (n := b) (by omega)).1 e)
/-- The bundles before they take words. -/
def rawBundles (P : Plan) (r : ℕ) : List Load := (List.range (upto P.terms.slots.val (span P))).flatMap fun k => laneRings.filterMap fun ring =>
  bundleOn P r ring (span P * k) (min (span P) (P.terms.slots.val - span P * k))
theorem bundles_map {α : Type} (f : Carry → α) : (bundles P r).map (fun l => f l.carry) = (rawBundles P r).map fun l => f l.carry :=
  List.ext_getElem (by simp [bundles, rawBundles, laneRings]) fun i _ _ => by simp [bundles, rawBundles, laneRings]
theorem bundles_keys : (bundles P r).map (keys P) = (rawBundles P r).map (keys P) :=
  bundles_map fun c => keys P { (default : Load) with carry := c }
theorem raw_packed (h : l ∈ rawBundles P r) : l.Packed ∧ ∀ p ∈ keys P l, (step P p).packed ≠ none ∧ p ∈ places P r := by
  obtain ⟨k, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨ring, -, h⟩ := List.mem_filterMap.1 h
  refine ⟨(keys_bundle h).1, fun p hp => ?_⟩
  obtain ⟨a, s, b, -⟩ := ((keys_bundle h).2 p).1 hp
  exact ⟨by rw [Option.mem_def.1 b]; nofun, a⟩
theorem bundles_packed (h : l ∈ bundles P r) : l.Packed := by
  have : l.carry ∈ (rawBundles P r).map (·.carry) := bundles_map id ▸ List.mem_map_of_mem h
  obtain ⟨a, ha, e⟩ := List.mem_map.1 this
  exact (raw_packed ha).1.imp fun _ c => e ▸ c
theorem singles_keys {S : List Load} {L : List ℕ} (h : List.Forall₂ (fun l p => ∃ w, l = single P p w) S L) : S.map (keys P) = L.map ([·]) := by
  induction h with
  | nil => rfl
  | cons a _ ih => obtain ⟨w, rfl⟩ := a; simp [keys_single, ih]
variable (h : Laid P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
include h h1 h2
theorem keys_apart : ((loads P r).map (keys P)).Pairwise List.Disjoint := by
  obtain ⟨S, e, f⟩ := loads_split (P := P) (r := r)
  rw [e, List.map_append, bundles_keys, singles_keys f, List.pairwise_append]
  refine ⟨List.pairwise_map.2 (List.pairwise_flatMap.2 ⟨fun k _ => List.pairwise_filterMap.2 (laneRings_nodup.imp ?_), ?_⟩), ?_, ?_⟩
  · intro a b n x hx y hy p px py
    obtain ⟨-, -, -, c, -⟩ := ((keys_bundle hx).2 p).1 px
    obtain ⟨-, -, -, d, -⟩ := ((keys_bundle hy).2 p).1 py
    exact n (c.symm.trans d)
  · refine List.pairwise_lt_range.imp fun {a b} lt x hx y hy p px py => ?_
    obtain ⟨_, -, hx⟩ := List.mem_filterMap.1 hx
    obtain ⟨_, -, hy⟩ := List.mem_filterMap.1 hy
    obtain ⟨-, s, c, -, -, c'⟩ := ((keys_bundle hx).2 p).1 px
    obtain ⟨-, t, d, -, d', -⟩ := ((keys_bundle hy).2 p).1 py
    obtain rfl : s = t := Option.some.inj ((Option.mem_def.1 c).symm.trans d)
    have := Nat.mul_le_mul_left (span P) (show a + 1 ≤ b from lt)
    rw [Nat.mul_succ] at this
    omega
  · exact List.pairwise_map.2 (((h.toFramed.places_sorted h1 h2).filter _).imp fun lt => by simpa using lt.ne')
  · intro a ha b hb p pa pb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    obtain rfl := List.mem_singleton.1 pb
    exact ((raw_packed hx).2 p pa).1 (of_decide_eq_true (List.mem_filter.1 hq).2)
/-- A place lies in one vector at most. -/
theorem home_unique {i k p : ℕ} (hi : i < (loads P r).length) (hk : k < (loads P r).length) (a : p ∈ keys P (loads P r)[i]!)
    (b : p ∈ keys P (loads P r)[k]!) : i = k := by
  have := List.pairwise_iff_getElem.1 (keys_apart h h1 h2)
  rw [getElem!_pos (loads P r) i hi] at a
  rw [getElem!_pos (loads P r) k hk] at b
  rcases lt_trichotomy i k with c | c | c
  · exact (this i k (by simpa) (by simpa) c (by simpa using a) (by simpa using b)).elim
  · exact c
  · exact (this k i (by simpa) (by simpa) c (by simpa using b) (by simpa using a)).elim
/-- Each place of the round lies in a vector. -/
theorem home_exists {p : ℕ} (hp : p ∈ places P r) : ∃ i < (loads P r).length, p ∈ keys P (loads P r)[i]! := by
  suffices ∃ K ∈ (loads P r).map (keys P), p ∈ K by
    obtain ⟨K, a, b⟩ := this
    obtain ⟨x, a', rfl⟩ := List.mem_map.1 a
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem a'
    exact ⟨i, hi, by rwa [getElem!_pos (loads P r) i hi]⟩
  obtain ⟨S, e, f⟩ := loads_split (P := P) (r := r)
  rw [e, List.map_append, bundles_keys, singles_keys f]
  have lt := ((h.toFramed.mem_places h1 h2).1 hp).1
  cases c : (step P p).packed with
  | none => exact ⟨[p], List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hp, by simpa using c⟩)), by simp⟩
  | some s =>
    obtain ⟨-, a, -, b⟩ := h.toFramed.packed lt c
    have sp := h.span.1
    have d1 := Nat.div_add_mod s.val (span P)
    have d2 := Nat.mod_lt s.val sp
    have home : Home P r (step P p).ring (span P * (s.val / span P)) (min (span P) (P.terms.slots.val - span P * (s.val / span P))) p :=
      ⟨hp, s, c, rfl, by omega, by omega⟩
    obtain ⟨x, hx⟩ := bundle_some home (h.toFramed.sized lt).pos
    refine ⟨keys P x, List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨s.val / span P, List.mem_range.2 ?_,
      List.mem_filterMap.2 ⟨_, ?_, hx⟩⟩)), ((keys_bundle hx).2 p).2 home⟩
    · rw [upto, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le sp, Nat.add_mul, Nat.mul_comm]
      omega
    · rcases b with b | b | ⟨n, b⟩ | b
      any_goals simp [laneRings, b]
      have := (RingOk.bits (.inl (b ▸ (h.toFramed.sized lt).ring))).2
      exact ⟨n.val, by omega, zRing_self n (by omega)⟩

end Refine.SeedEngineFirm.Proof.Desk
