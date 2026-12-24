import Refine.SeedEngineFirm.Proof.SearchEnds.Algebra
/-! # Lanes of public vectors and of bundles -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
open Honest.Rows (Lane laneK laneQ laneS laneL fieldE inE_mem getD_mem)
open Honest.Round (told_z told_bit lies_planes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {P : Plan} {ring : Ring} {S : Type} [CommRing S]

/-- Public lanes are numbers, points of bundles are small, and a place reads one coordinate of each point. -/
structure Flat (V : Sight C P ring S) : Prop where
  number : ∀ {c v}, Wide.Told (deg P) ring c v → ∀ i, ∃ a : ℕ, V.A.get v i = a
  taken : ∀ (l : Load) b v, l.ring = ring → takeBundle (deg P) l b = some v → v.Has ring l.count ∧ ∀ i, ∃ y, (V.A.get v i, y) ∈ V.G
  told : ∀ c a n v, Wide.Told (deg P) ring n (unlaid (deg P) ring c a n v)
  lane : ∀ c a n v, ∀ t < n, ∀ y, (a + t) / c < eachOf P ring → 0 < c → (V.A.get v ((a + t) % c), y) ∈ V.G →
    V.A.get (unlaid (deg P) ring c a n v) t = (C.coordinate y ((a + t) / c) (bitsOf ring) : ℕ)

theorem getD_nat {α : Type} [CommRing α] {l : List α} (h : ∀ y ∈ l, ∃ a : ℕ, y = a) (i : ℕ) : ∃ a : ℕ, l.getD i 0 = a := by
  by_cases c : i < l.length
  · rw [List.getD_eq_getElem _ _ c]; exact h _ (List.getElem_mem c)
  · exact ⟨0, by rw [List.getD_eq_default _ _ (not_lt.1 c), Nat.cast_zero]⟩
theorem range'_get {α : Type} [Zero α] (f : ℕ → α) {a n t : ℕ} (h : t < n) : ((List.range' a n).map f).getD t 0 = f (a + t) := by
  simp [List.getD_eq_getElem?_getD, h]
theorem one_lane {k c : ℕ} (h : k / c < 1) (hc : 0 < c) : k % c = k := Nat.mod_eq_of_lt (by simpa [Nat.div_lt_iff_lt_mul hc] using h)
variable (hP : Valid P.terms)
theorem flatBit (A : Algebra (deadK (deg P)) P) : Flat (bundledBit hP A).toSight :=
  have hm : Degree (deg P) := (degree_of hP).1
  { number := fun h => getD_nat fun y hy => let ⟨b, e⟩ := plane_one.1 ((told_bit h).lanes y hy); ⟨_, e⟩
    taken := fun l b v e h => by
      rw [takeBundle, e] at h
      obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨⟨rfl, by simp [Vec.ks]⟩, fun i => ⟨_, mem_image.2 ⟨rfl, getD_mem _ (fun y hy => ?_) i⟩⟩⟩
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
      exact lies_planes hm _
    told := fun c a n v => .inl ⟨.inl rfl, by simp, .inr ⟨rfl, fun y hy => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
      exact plane_one.2 ⟨_, rfl⟩⟩⟩
    lane := fun c a n v t ht y _ _ h => by
      obtain ⟨e, x, hx, ex⟩ := mem_image.1 h
      refine (range'_get _ ht).trans ?_
      rw [show y = _ from (ex.trans e).symm, coordinate_K A hx, show v.ks.getD ((a + t) % c) 0 = _ from ex.symm, coords_inE hm hx]
      rfl }
theorem flatQ (A : Algebra deadF P) : Flat (bundledQ hP A).toSight :=
  { number := fun _ _ => ⟨_, (ZMod.natCast_zmod_val _).symm⟩
    taken := fun l b v e h => by
      rw [takeBundle, e] at h
      exact ⟨has_of_decode okQ h, fun i => ⟨_, mem_image.2 ⟨rfl, trivial⟩⟩⟩
    told := fun c a n v => Honest.Pair.told_of_has (.inl rfl) ⟨rfl, by simp [unlaid, Vec.qs]⟩
    lane := fun c a n v t ht y b hc h => by
      rw [show eachOf P .Residue = 1 from if_neg (by simp)] at b
      refine (range'_get _ ht).trans ?_
      rw [one_lane b hc] at h
      rw [← (mem_image.1 h).1, Dead.coordinate, if_neg (show ¬ deadF.cls = 0 from nofun), if_neg (show ¬ deadF.Wide from nofun),
        A.coords [(v.qs.getD (a + t) 0).val] _ ⟨rfl, fun _ m => List.mem_singleton.1 m ▸ ZMod.val_lt _, by
          simp only [deadF, List.getElem!_cons_zero, ← map_natCast toF, ZMod.natCast_zmod_val]; rfl⟩]
      exact (ZMod.natCast_zmod_val _).symm }
theorem flatS (A : Algebra deadP P) : Flat (bundledS hP A).toSight :=
  { number := fun _ _ => ⟨_, (ZMod.natCast_zmod_val _).symm⟩
    taken := fun l b v e h => by
      rw [takeBundle, e] at h
      exact ⟨has_of_decode okS h, fun i => ⟨_, mem_image.2 ⟨rfl, trivial⟩⟩⟩
    told := fun c a n v => Honest.Pair.told_of_has (.inr (.inr (.inr (.inl (.inl rfl))))) ⟨rfl, by simp [unlaid, Vec.ss]⟩
    lane := fun c a n v t ht y b hc h => by
      rw [show eachOf P .Short = 1 from if_neg (by simp)] at b
      refine (range'_get _ ht).trans ?_
      rw [one_lane b hc] at h
      rw [← (mem_image.1 h).1, Dead.coordinate, if_neg (show ¬ deadP.cls = 0 from nofun), if_neg (show ¬ deadP.Wide from nofun),
        A.coords [(v.ss.getD (a + t) 0).val] _ ⟨rfl, fun _ m => List.mem_singleton.1 m ▸ ZMod.val_lt _, by
          simp only [deadP, List.getElem!_cons_zero, ← map_natCast toP', ZMod.natCast_zmod_val]; rfl⟩]
      exact (ZMod.natCast_zmod_val _).symm }
theorem flatZ {n : Usize} (p : 1 ≤ n.val) (le : n.val ≤ 22) (A : Algebra (deadL (deg P)) P) : Flat (bundledZ p le hP A).toSight :=
  have hm : Degree (deg P) := (degree_of hP).1
  { number := fun h => by
      obtain ⟨l, -, rfl⟩ := told_z h
      refine getD_nat fun y hy => ?_
      rw [Codes.numbersOf_eq] at hy
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 (Honest.Round.mem_two hy)
      exact ⟨a, rfl⟩
    taken := fun l b v e h => by
      rw [takeBundle, e] at h
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨⟨by rw [Vec.ls_two], by simp⟩, fun i => ⟨_, lifts_lift hm p le le_rfl (fun y hy => ?_) i⟩⟩
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨_, rfl⟩
    told := fun c a k v => .inr (.inl ⟨.inl ⟨n, .inl rfl, p, by omega⟩, _, by simp [Codes.wideLen], rfl⟩)
    lane := fun c a k v t ht y b hc h => by
      rw [show eachOf P (.Z n) = deg P from if_pos (.inr ⟨n, rfl⟩)] at b
      obtain ⟨f, lt, e, rfl⟩ := lifts_eq hm p le h
      rw [Dead.coordinate, if_neg (show ¬ (deadL (deg P)).cls = 0 from nofun), if_pos (show (deadL (deg P)).Wide from rfl), (coords_along A lt).2,
        bang_range _ b, show bitsOf (.Z n) = n.val from rfl, ← coordsZ_along hm p f b, ← e]
      simp only [unlaid, Codes.numbersOf_eq, List.map_map]
      exact (congrArg (List.getD · t 0) (Vec.ls_two _)).trans (range'_get _ ht) }
/-- Each ring of places of this class is seen so. -/
theorem seen {Q : Prop} (L : Laws C P I) (h : FirmOk P) (hr : FirmRing (firmBits P) ring)
    (hc : classOf ring = C.cls) (k : ∀ (S : Type) [CommRing S] (V : Sight C P ring S), (¬ IsWhole ring → Flat V) → Q) : Q := by
  have hP := h.toFramed.terms
  have A := L.toAlgebra
  have K := L.known
  clear L
  cases K <;> rcases hr with (rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨n, p, ⟨rfl, le⟩ | ⟨rfl, e⟩⟩ <;> first | (cases hc; done) | skip
  · exact k _ _ fun _ => flatBit hP A
  · exact k _ (exactK A).sight fun w => (w trivial).elim
  · exact k _ _ fun _ => flatQ hP A
  · exact k _ (exactF A).sight fun w => (w trivial).elim
  · exact k _ _ fun _ => flatS hP A
  · exact k _ (exactP A).sight fun w => (w trivial).elim
  · exact k _ _ fun _ => flatZ hP p (le.trans h.rings.1) A
  · exact k _ (exactL A (by omega)).sight fun w => (w trivial).elim

variable (V : Sight C P ring S)
theorem lane_in {c v} (h : v.Has ring c) (k : ∀ i < c, ∃ y, (V.A.get v i, y) ∈ V.G) {i} (hi : i < c) : (V.A.get v i, C.lane ring v i) ∈ V.G :=
  V.inside (Lane.at_has h) k i hi
theorem told_in (F : ¬ IsWhole ring → Flat V) (hm : Degree (deg P)) {c v} (h : Wide.Told (deg P) ring c v) {i} (hi : i < c) :
    (V.A.get v i, C.lane ring v i) ∈ V.G := lane_in V (h.has hm) (fun j _ => by
  by_cases w : IsWhole ring
  · exact V.total w _
  · obtain ⟨a, e⟩ := (F w).number h j
    exact ⟨a, e ▸ natCast_mem V.G a⟩) hi
theorem fold_told (hm : Degree (deg P)) {c} : ∀ (l : List Vec) (z : Vec), Wide.Told (deg P) ring c z → (∀ x ∈ l, Wide.Told (deg P) ring c x) →
    Wide.Told (deg P) ring c (l.foldl Vec.add z) ∧ ∀ i, V.A.get (l.foldl Vec.add z) i = V.A.get z i + (l.map (V.A.get · i)).sum
  | [], z, h, _ => by simpa using h
  | x :: l, z, h, k => by
    have hx := k x (.head _)
    obtain ⟨a, b⟩ := fold_told hm l _ (h.add hm hx) fun y m => k y (.tail _ m)
    exact ⟨a, fun i => by rw [List.foldl_cons, b, Lane.get_add (h.has hm) (hx.has hm), List.map_cons, List.sum_cons, add_assoc]⟩
/-- Values over one lane agree, times the shift. -/
theorem same (E : Tame C P) (hr : ring = C.whole ∨ C.narrow ring) (A : Algebra C P) {s a b} (ha : (s, a) ∈ V.G) (hb : (s, b) ∈ V.G) :
    C.shift ring * a = C.shift ring * b := by
  have := V.same ha hb
  rcases hr with e | hr
  · rw [if_pos (e ▸ A.shape.2.2.2.2.2.2.2.1)] at this; rw [this]
  · have w := (A.narrow _ hr).1
    rw [if_neg w] at this
    exact E.agree _ hr a b (sub_mem ((E.small _).1 (V.small w ha)) ((E.small _).1 (V.small w hb))) this

end Refine.SeedEngineFirm.Dispute.Ends
