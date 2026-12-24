import Refine.SeedEngineFirm.Proof.HonestSearch.Base
import Refine.SeedEngineFirm.Proof.Honest.Rows.Inside
import Refine.SeedEngine.Proof.Terms.Bridge
import Refine.SeedEngine.Proof.Run.Part
import Refine.SeedEngineFirm.Proof.Dispute.Carrier
/-! # Vectors of a party, seen in the ring of the search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T}
open Refine.SeedEngineFirm.Honest.Rows (Lane Flat Point)

/-- What a sender keeps of its term: the coefficient of z^0 for bits and values modulo 2^n. -/
def flatOf (C : Dead R T) (ring : Ring) (y : R) : R := if ring = .Bit ∨ ∃ n, ring = .Z n then small C (C.coordinate y 0 (bitsOf ring)) else y
/-- The spot under lane i of a vector, and the value of a key there. -/
def spotAt (P : Plan) (rid g : Bytes) (r : ℕ) (c : Carrier) (i B : ℕ) : Site :=
  ⟨rid, g, classAt c.load.ring, B, r, (offsets P c i B).1, (offsets P c i B).2.1, (offsets P c i B).2.2⟩
def valueAt' (C : Dead R T) (ring : Ring) (setup key : Bytes) (s : Site) : R := (keyValue C ring s (spotValue setup key s)).getD 0
/-- The lanes of vectors of a ring lie in S, and G pairs them with the values that the search reads. -/
structure Sight (C : Dead R T) (P : Plan) (ring : Ring) (S : Type) [CommRing S] where
  A : Lane ring S
  G : Subring (S × R)
  At : ℕ → Vec → (ℕ → S) → Prop
  flat : S → S
  reads : ∀ c, Bridge.Reads ring c (At c)
  un : ∀ {c v f}, At c v f → A.un v = (List.range c).map f
  congr : ∀ {c v f g}, At c v f → (∀ i < c, f i = g i) → At c v g
  has : ∀ {c v}, v.Has ring c → At c v (A.get v)
  exact : (∀ n, ring ≠ .Z n) → ∀ {c v f}, At c v f → A.At c v f
  dot : ring = .Bit ∨ ring = .Short → ∀ d a b, dotOn d (A.wrap a) (A.wrap b) = A.wrap (dotLanes d a b)
  same : ∀ {s a b}, (s, a) ∈ G → (s, b) ∈ G → if IsWhole ring then a = b else C.Agree (bitsOf ring) a b
  total : IsWhole ring → ∀ s, ∃ y, (s, y) ∈ G
  small : ¬ IsWhole ring → ∀ {s y}, (s, y) ∈ G → Small C y
  point : ∀ {c d v}, IsVec (deg P) (deg P) ring c d v → v.There → At c v (A.get v) ∧ ∀ i, (A.get v i, C.lane ring v i) ∈ G
  shown : ∀ {c d v}, IsVec (deg P) 1 ring c d v → v.There → At c v (A.get v) ∧ ∀ i, (A.get v i, C.lane ring v i) ∈ G
  inside : ∀ {c v f}, A.At c v f → (∀ i < c, ∃ y, (f i, y) ∈ G) → ∀ i < c, (f i, C.lane ring v i) ∈ G
  weight : ∀ U j s, U < 2 ^ P.terms.n.val → j < P.terms.n.val → (A.ρ (weightsAt P.terms U j s), C.weight P.terms U j s) ∈ G ∧
    ∀ {c v f}, At c v f → At c (v.scale (weightsAt P.terms U j s)) fun i => A.ρ (weightsAt P.terms U j s) * f i
  first : ∀ {c v f}, At c v f → A.At c (if ring = .Bit then v.low (deg P) else v.first (deg P) ring) fun i => flat (f i)
  add : ∀ {a b x y}, (a, x) ∈ G → (b, y) ∈ G → flat (a + b) = flat a + flat b
  cut : ∀ {a x}, (a, x) ∈ G → (flat a, flatOf C ring x) ∈ G
  pad : ∀ setup key rid g r B (c : Carrier) (s : Step) i, c.load.ring = ring → s.ring = ring → ¬ c.load.Packed → c.load.count = plainCount P s →
    i < s.count.val → (A.get (padOf key (padInput setup r g (classAt ring) B) ring s.count.val (padAt c.loads c.i B)) i,
      valueAt' C ring setup key (spotAt P rid g r c i B)) ∈ G
/-- The same for the rings of bundles. -/
structure Bundled (C : Dead R T) (P : Plan) (ring : Ring) (S : Type) [CommRing S] extends Sight C P ring S where
  F : Point (deg P) ring S
  lanes : F.toLane = A
  planes : F.planes = if ring = .Bit ∨ ∃ n, ring = .Z n then deg P else 1
  root : ∀ b < F.planes, (F.z ^ b, C.z ^ b) ∈ G
  within : ∀ {s y}, (s, y) ∈ G → s ∈ F.S
  zeros : ∀ σ U j, (A.ρ (zerosAt P.terms σ none U (holderAt (deg P) j)), C.pick (zerosAt P.terms σ none U (holderAt (deg P) j))) ∈ G
  indicator : ∀ σ j s, σ.1 + σ.2 ≤ P.terms.slots.val → s < P.terms.slots.val →
    (A.ρ (indicatorAt P.terms σ j s), C.pick (indicatorAt P.terms σ j s)) ∈ G
  cover : ∀ setup key rid g r B (c : Carrier) i, c.load.ring = ring → c.load.Packed → 0 < c.load.count →
    (F.planes = 1 → c.first + i < c.load.count) → (A.get (coverRow P c.load (coverAt (deg P) c.loads c.i)
      (padValue key (padInput setup r g (classAt ring) B) (classAt ring))) ((c.first + i) % c.load.count),
      valueAt' C ring setup key (spotAt P rid g r c i B)) ∈ G

/-- The pairs on which two maps agree, with the second in a subring. -/
def graph {S U : Type} [CommRing S] [CommRing U] (ψ : S →+* U) (φ : R →+* U) (J : Subring R) : Subring (S × R) :=
  (ψ.comp (RingHom.fst S R)).eqLocus (φ.comp (RingHom.snd S R)) ⊓ J.comap (RingHom.snd S R)
theorem mem_graph {S U : Type} [CommRing S] [CommRing U] {ψ : S →+* U} {φ : R →+* U} {J : Subring R} {s y} :
    (s, y) ∈ graph ψ φ J ↔ ψ s = φ y ∧ y ∈ J := Iff.rfl
theorem pair_sum {S α : Type} [CommRing S] (G : Subring (S × R)) {l : List α} {f : α → S} {g : α → R} (h : ∀ a ∈ l, (f a, g a) ∈ G) : ((l.map f).sum, (l.map g).sum) ∈ G := by
  induction l with
  | nil => exact zero_mem G
  | cons a l ih => exact add_mem (h a (.head _)) (ih fun b m => h b (.tail _ m))
theorem pair_total {S α : Type} [CommRing S] (G : Subring (S × R)) {s : Finset α} {f : α → S} {g : α → R}
    (h : ∀ a ∈ s, (f a, g a) ∈ G) : (∑ a ∈ s, f a, ∑ a ∈ s, g a) ∈ G :=
  prod_mk_sum s f g ▸ sum_mem h
theorem agree_refl (h : C.Coords (List.replicate C.parts 0) 0) (u : ∀ l y, C.Coords l y → C.coords y = l) (n : ℕ) (y : R) : C.Agree n y y :=
  fun c m => by rw [sub_self, u _ _ h] at m; simp [List.eq_of_mem_replicate m]
section Point
variable {m : ℕ} {ring : Ring} {S : Type} [CommRing S] (F : Point m ring S) {t : keys.Terms} (e : degreeOf t = m)
include e
theorem weight_in (U j s : ℕ) : F.ρ (weightsAt t U j s) ∈ F.S := by
  obtain ⟨a, b, c⟩ := F.sites t e
  rw [c]
  exact prod_mem fun _ _ => mul_mem (sub_mem (b _) (a _)) (F.inv _ (sub_mem (a _) (a _)))
theorem zeros_in (σ but U) {a} (h : F.ρ a ∈ F.S) : F.ρ (zerosAt t σ but U a) ∈ F.S := by
  obtain ⟨x, y, -⟩ := F.sites t e
  simp only [zerosAt, (F.hom.1 _ _).1, F.hom.2, (F.hom.1 _ _).2.1, e]
  exact mul_mem (prod_mem fun _ _ => sub_mem h (y _)) (prod_mem fun _ _ => sub_mem h (x _))
theorem indicator_in (σ j s) : F.ρ (indicatorAt t σ j s) ∈ F.S := by
  obtain ⟨x, y, -⟩ := F.sites t e
  rw [indicatorAt, (F.hom.1 _ _).1, (F.hom.1 _ 1).2.2]
  exact mul_mem (zeros_in F e _ _ _ (e ▸ x _)) (F.inv _ (zeros_in F e _ _ _ (y _)))
end Point
/-- Vectors of one exact form are read lane by lane. -/
theorem lane_reads {ring : Ring} {S : Type} [CommRing S] (A : Lane ring S)
    (mul : ∀ a b, (A.wrap a).mul (A.wrap b) = A.wrap (List.zipWith (· * ·) a b)) (c : ℕ) : Bridge.Reads ring c (A.At c) :=
  ⟨Lane.at_zero, Lane.At.add, fun h h' => by rw [h, h', mul, Bridge.zip_range]; rfl, Lane.At.neg⟩

/-! ## The values at a spot -/
theorem spot_words {setup key : Bytes} {s : Site} (h : s.kind ≠ .Bits) (h' : s.kind ≠ .Large) : unpack (valueBits s) s.count (spotValue setup key s) =
    some ((List.range s.count).map fun i => padValue key (padInput setup s.round s.view s.kind s.set) s.kind (s.first + i * s.step)) := by
  have := Codes.unpack_pack (w := valueBits s) (l := (List.range s.count).map fun i =>
    padValue key (padInput setup s.round s.view s.kind s.set) s.kind (s.first + i * s.step)) fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact padValue_lt _ _ h' h _
  simpa [spotValue, h] using this
theorem spot_bits {setup key : Bytes} {s : Site} (h : s.kind = .Bits) : let t := padTape key (padInput setup s.round s.view .Bits s.set) 0
    (spotValue setup key s).length = (s.count + 7) / 8 ∧ number (spotValue setup key s) < 2 ^ s.count ∧ ∀ i < s.count,
      (number (spotValue setup key s)).testBit i = (t ((s.first + i * s.step) / 8)).val.testBit ((s.first + i * s.step) % 8) := by
  intro t
  let l := (List.range s.count).map fun i => ((t ((s.first + i * s.step) / 8)).val.testBit ((s.first + i * s.step) % 8)).toNat
  have e : spotValue setup key s = pack 1 l := by simp [spotValue, valueBits, h, classNo, padValue, l, t]
  have lt : ∀ x ∈ l, x < 2 ^ 1 := fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact Bool.toNat_lt _
  have u := Codes.unpack_pack lt
  rw [unpack, show l.length = s.count by simp [l]] at u
  split at u
  swap; · cases u
  next g =>
  rw [e]
  refine ⟨by simpa using g.1, by simpa using g.2, fun i hi => ?_⟩
  have := Bundles.pack_bit lt (show i < l.length by simpa [l] using hi)
  have inj : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
  exact inj _ _ (this.trans (by simp [l]))

end Refine.SeedEngineFirm.Dispute
