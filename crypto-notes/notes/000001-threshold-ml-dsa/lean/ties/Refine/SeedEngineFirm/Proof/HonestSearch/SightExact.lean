import Refine.SeedEngineFirm.Proof.HonestSearch.Sight
import Refine.SeedEngineFirm.Proof.Message.Pad
import Refine.SeedEngine.Proof.Honest.Curve
/-! # The rings whose vectors have one form -/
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
open Honest.Rows (laneK laneF laneP laneL fieldE inE_mem getD_mem)
variable {P : Plan} {ring : Ring} {S : Type} [CommRing S]

/-- The pairs of an element of a subring and its image. -/
def image (ψ : S →+* R) (J : Subring S) : Subring (S × R) := (ψ.comp (RingHom.fst S R)).eqLocus (RingHom.snd S R) ⊓ J.comap (RingHom.fst S R)
theorem mem_image {ψ : S →+* R} {J : Subring S} {s y} : (s, y) ∈ image ψ J ↔ ψ s = y ∧ s ∈ J := Iff.rfl
/-- What such a ring gives. -/
structure Exact (C : Dead R T) (P : Plan) (ring : Ring) (S : Type) [CommRing S] where
  A : Lane ring S
  ψ : S →+* R
  J : Subring S
  flat : S → S
  zero : C.Coords (List.replicate C.parts 0) 0 ∧ ∀ l y, C.Coords l y → C.coords y = l
  plain : ∀ n, ring ≠ .Z n
  lane : ∀ v i, C.lane ring v i = ψ (A.get v i)
  mul : ∀ a b, (A.wrap a).mul (A.wrap b) = A.wrap (List.zipWith (· * ·) a b)
  dot : ring = .Bit ∨ ring = .Short → ∀ d a b, dotOn d (A.wrap a) (A.wrap b) = A.wrap (dotLanes d a b)
  small : ¬ IsWhole ring → ∀ s ∈ J, Small C (ψ s)
  top : IsWhole ring → ∀ s, s ∈ J := by first | exact fun _ _ => trivial | exact nofun
  typed : ∀ pl c d v, pl = 1 ∨ pl = deg P → IsVec (deg P) pl ring c d v → v.There → ∀ y ∈ A.un v, y ∈ J
  weight : ∀ U j s, ψ (A.ρ (weightsAt P.terms U j s)) = C.weight P.terms U j s ∧ A.ρ (weightsAt P.terms U j s) ∈ J
  first : ∀ {c v f}, A.At c v f → A.At c (if ring = .Bit then v.low (deg P) else v.first (deg P) ring) fun i => flat (f i)
  add : ∀ a ∈ J, ∀ b ∈ J, flat (a + b) = flat a + flat b
  cut : ∀ a ∈ J, ψ (flat a) = flatOf C ring (ψ a) ∧ flat a ∈ J
  pad : ∀ setup key rid g r B (c : Carrier) (s : Step) i, c.load.ring = ring → s.ring = ring → ¬ c.load.Packed → c.load.count = plainCount P s →
    i < s.count.val → (A.get (padOf key (padInput setup r g (classAt ring) B) ring s.count.val (padAt c.loads c.i B)) i,
      valueAt' C ring setup key (spotAt P rid g r c i B)) ∈ image ψ J
def Exact.sight (E : Exact C P ring S) : Sight C P ring S :=
  have typed {pl c d v} (hp) (h : IsVec (deg P) pl ring c d v) (t : v.There) : E.A.At c v (E.A.get v) ∧ ∀ i, (E.A.get v i, C.lane ring v i) ∈ image E.ψ E.J :=
    ⟨Lane.at_has (h.has t (.inr E.plain)).2, fun i => ⟨(E.lane v i).symm, getD_mem _ (E.typed pl c d v hp h t) i⟩⟩
  { A := E.A, G := image E.ψ E.J, At := E.A.At, flat := E.flat, reads := lane_reads E.A E.mul, un := Lane.At.un, congr := Lane.At.congr
    has := Lane.at_has, exact := fun _ => id, dot := E.dot, total := fun w s => ⟨_, mem_image.2 ⟨rfl, E.top w s⟩⟩
    same := fun a b => by
      rw [← (mem_image.1 a).1, ← (mem_image.1 b).1]
      split; exacts [rfl, agree_refl E.zero.1 E.zero.2 _ _]
    small := fun w _ _ h => (mem_image.1 h).1 ▸ E.small w _ h.2
    point := typed (.inr rfl), shown := typed (.inl rfl)
    inside := fun a h i hi => ⟨by rw [E.lane, a.get, if_pos hi]; rfl, (h i hi).choose_spec.2⟩
    weight := fun U j s _ _ => ⟨E.weight U j s, fun h => h.scale _⟩
    first := E.first, add := fun a b => E.add _ a.2 _ b.2
    cut := fun a => mem_image.2 ((mem_image.1 a).1 ▸ E.cut _ a.2), pad := E.pad }
theorem flat_plain (h : ring ≠ .Bit) (h' : ∀ n, ring ≠ .Z n) (y : R) : flatOf C ring y = y := if_neg (by simp [h, h'])
theorem lane_small (h : ¬ IsWhole ring) (v i) : C.lane ring v i = (C.lanes v).getD i 0 := by rw [Dead.lane, if_neg h]
theorem lane_whole (h : IsWhole ring) (v i) : C.lane ring v i = (C.values v).getD i 0 := by rw [Dead.lane, if_pos h]
theorem first_plain (A : Lane ring S) (h : ring ≠ .Bit) (h' : ∀ n, ring ≠ .Z n) {m c v f} (a : A.At c v f) :
    A.At c (if ring = .Bit then v.low m else v.first m ring) fun i => id (f i) := by
  rw [if_neg h]; cases ring <;> first | exact a | exact absurd rfl (h' _)
theorem map_get {α β : Type} [Zero α] [Zero β] (f : α → β) (h : f 0 = 0) (l : List α) (i : ℕ) : (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [← h, List.getD_map]
theorem range_get {α : Type} [Zero α] (f : ℕ → α) {n i : ℕ} (h : i < n) : ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, h]
theorem chunk {α : Type} (f : ℕ → α) {n c i : ℕ} (h : i < c) : (((List.range (n * c)).map f).drop (n * i)).take n = (List.range n).map fun k => f (n * i + k) := by
  have := Nat.mul_le_mul_left n (show i + 1 ≤ c from h)
  rw [Nat.mul_succ] at this
  exact List.ext_getElem (by simp; omega) fun k _ _ => by simp

/-! ## Bits and K -/
theorem bit_value {m : ℕ} {setup key} {s : Site} (h : s.kind = .Bits) : let t := padTape key (padInput setup s.round s.view .Bits s.set) 0
    valueAt' (deadK m) .Bit setup key s = ∑ c ∈ range s.count,
      bitK ((t ((s.first + c * s.step) / 8)).val.testBit ((s.first + c * s.step) % 8)) * zeta m ^ c := by
  obtain ⟨a, b, c⟩ := spot_bits (setup := setup) (key := key) h
  simp only [valueAt', keyValue, unpack, one_mul, mul_one, a, b, and_self, if_true, Option.map_some, Option.getD_some]
  show inE m _ = _
  simp only [split, List.range_one, List.map_singleton, mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt b, List.getElem!_cons_zero]
  rw [inE, digits_eq _ b]
  exact sum_congr rfl fun i hi => by rw [c i (mem_range.1 hi), bitK]
theorem read_bit (t : Tape) (a n i : ℕ) (h : i / 8 < n) : (number (read t a n)).testBit i = (t (a + i / 8)).val.testBit (i % 8) := by
  rw [number_testBit]; simp [Refine.Mldsa.read, List.getD_eq_getElem?_getD, h]
variable (hP : Valid P.terms)
include hP
theorem small_E {y : K} (h : Lies (deg P) y) : Small (deadK (deg P)) y := let ⟨a, b, c⟩ := h; ⟨[a], rfl, fun _ m => List.mem_singleton.1 m ▸ b, c⟩
def exactBit (A : Algebra (deadK (deg P)) P) : Exact (deadK (deg P)) P .Bit K :=
  have hm : Degree (deg P) := (degree_of hP).1
  { A := laneK (.inl rfl), ψ := .id _, J := fieldE hm, flat := fun y => bitK (pr (deg P) y), zero := ⟨A.zero.1, A.coords⟩, plain := nofun
    lane := lane_small id, mul := fun _ _ => rfl, dot := fun _ _ _ _ => rfl, small := fun _ _ h => small_E hP h
    typed := fun pl c d v hp h t y hy => by
      obtain ⟨a, -, -, p⟩ := h.bit t
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 (p.2.2 ▸ (show y ∈ v.ks from hy) :)
      exact Lies.sum fun i _ => (Lies.bit hm _).mul hm ((Lies.zeta hm).pow hm i)
    weight := fun U j s => ⟨rfl, weight_in (Honest.Rows.onK hm) rfl U j s⟩
    first := fun {c v f} a => by rw [if_pos rfl, a]; exact congrArg Vec.k List.map_map
    add := fun a ha b hb => by rw [pr_add hm ha hb]; cases pr _ a <;> cases pr _ b <;> simp [bitK, CharTwo.add_self_eq_zero]
    cut := fun a ⟨n, hn, e⟩ => ⟨by
      subst e
      rw [flatOf, if_pos (.inl rfl), Dead.coordinate, if_pos (show (deadK _).cls = 0 from rfl), RingHom.id_apply, RingHom.id_apply,
        A.coords [n] (inE _ n) ⟨rfl, fun _ m => List.mem_singleton.1 m ▸ hn, rfl⟩, pr_inE hm hn]
      show _ = inE _ (n / 2 ^ 0 % 2)
      rw [Nat.testBit_zero, pow_zero, Nat.div_one]
      rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e, bitK, inE, digits_zero, digits_one], Lies.bit hm _⟩
    pad := fun setup key rid g r B c s i e _ np _ hi => by
      have k : (spotAt P rid g r c i B).kind = .Bits := by simp [spotAt, e, classAt, classOf]
      have l : (laneK (.inl rfl)).get (padOf key (padInput setup r g (classAt .Bit) B) .Bit s.count.val (padAt c.loads c.i B)) i = _ := range_get _ hi
      refine ⟨?_, l ▸ Lies.bit hm _⟩
      rw [bit_value k]
      refine l.trans ?_
      simp only [spotAt, offsets, e, np, false_and, if_false, classOf, if_true, sum_range_one, zero_mul, add_zero, pow_zero, mul_one]
      rw [read_bit _ _ _ _ (by omega), show (padAt c.loads c.i B * 8 + i) / 8 = padAt c.loads c.i B + i / 8 by omega,
        show (padAt c.loads c.i B * 8 + i) % 8 = i % 8 by omega]
      rfl }
omit hP in
def exactK (A : Algebra (deadK (deg P)) P) : Exact (deadK (deg P)) P .K K :=
  { A := laneK (.inr rfl), ψ := .id _, J := ⊤, flat := id, zero := ⟨A.zero.1, A.coords⟩, plain := nofun
    lane := lane_whole trivial, mul := fun _ _ => rfl, dot := nofun, small := fun h => (h trivial).elim, typed := fun _ _ _ _ _ _ _ _ _ => trivial
    weight := fun _ _ _ => ⟨rfl, trivial⟩, first := first_plain _ (by simp) (by simp), add := fun _ _ _ _ => rfl
    cut := fun _ _ => ⟨(flat_plain (by simp) (by simp) _).symm, trivial⟩
    pad := fun setup key rid g r B c s i e _ np _ hi => by
      have k : (spotAt P rid g r c i B).kind = .Bits := by simp [spotAt, e, classAt, classOf]
      obtain ⟨a, b, t⟩ := spot_bits (setup := setup) (key := key) k
      simp only [spotAt, offsets, e, np, false_and, if_false, classOf, if_true, mul_one] at a b t
      refine ⟨(range_get _ hi).trans ?_, trivial⟩
      simp only [valueAt', keyValue, Dead.take, if_true, spotAt, offsets, e, np, false_and, if_false, classOf, mul_one]
      rw [show (deadK (deg P)).whole = .K from rfl, decode, if_pos a]
      refine congrArg (digits gen) (Nat.eq_of_testBit_eq fun j => ?_)
      simp only [List.getElem_range, mul_zero, List.drop_zero, List.take_of_length_le a.le]
      by_cases cj : j < 256
      · rw [t j cj, number_testBit]
        have := Nat.mul_le_mul_left 32 (show i + 1 ≤ _ from hi)
        simp only [Refine.Mldsa.read, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
        rw [if_pos (by omega), List.getElem?_eq_getElem (by simp; omega), show (padAt c.loads c.i B * 8 + i * 256 + j) / 8 =
          padAt c.loads c.i B + (32 * i + j / 8) by omega, show (padAt c.loads c.i B * 8 + i * 256 + j) % 8 = j % 8 by omega]
        simp [classAt, classOf]
      · rw [Nat.testBit_lt_two_pow (b.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.1 cj))), number_testBit,
          List.getD_eq_default _ _ (by simp; omega)]
        simp }

end Refine.SeedEngineFirm.Dispute
