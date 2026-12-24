import Refine.SeedEngineFirm.Proof.HonestSearch.SightWide
import Refine.SeedEngineFirm.Proof.Honest.Round.Points
/-! # Small values and their coordinates -/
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
open Honest.Round (Lens lensK lensF lensP lensZ)
open Honest.Rows (fieldE inE_mem inverse_in slot_in)
variable {R T : Type} [CommRing R] {C : Dead R T} {P : Plan}

/-- The small values form the ring J. Times the shift of a ring of lanes, they are sums of numbers modulo top on the powers of z. -/
structure Tame (C : Dead R T) (P : Plan) where
  J : Subring R
  top : Ring → ℕ
  ring : Ring
  L : Lens P ring R
  pick : L.ρ = C.pick
  small : ∀ y, Small C y ↔ y ∈ J
  coords : ∀ l, C.ofCoords l ∈ J
  sites : (∀ j, C.point j ∈ J) ∧ (∀ s, C.slot P.terms s ∈ J) ∧ C.z ∈ J
  inv : ∀ y ∈ J, Ring.inverse y ∈ J
  span : ∀ r, C.narrow r → ∀ y ∈ J, (∀ b, C.coordinate y b (bitsOf r) < top r) ∧
    C.shift r * y = C.shift r * ∑ b ∈ range (eachOf P r), (C.coordinate y b (bitsOf r) : R) * C.z ^ b
  free : ∀ r, C.narrow r → ∀ f g : ℕ → ℕ, C.shift r * ∑ b ∈ range (eachOf P r), (f b : R) * C.z ^ b =
    C.shift r * ∑ b ∈ range (eachOf P r), (g b : R) * C.z ^ b → ∀ b < eachOf P r, f b ≡ g b [MOD top r]
  kill : ∀ r, C.narrow r → C.shift r * (top r : R) = 0
  agree : ∀ r, C.narrow r → ∀ a b, a - b ∈ J → C.Agree (bitsOf r) a b → C.shift r * a = C.shift r * b
  cast : ∀ r, C.narrow r → ∀ a < top r, Dispute.small C a = a
  shift : ∀ r, (C.narrow r ∨ r = C.whole) → C.shift r = match r with
    | .Z n => 2 ^ (22 - n.val)
    | _ => 1

theorem one_list {n : ℕ} {l : List ℕ} (h : l.length = 1) (k : ∀ c ∈ l, c < n) : ∃ a < n, l = [a] :=
  let ⟨a, e⟩ := List.length_eq_one_iff.1 h; ⟨a, k a (by simp [e]), e⟩
/-- A ring over residues. -/
def tamePrime {p : ℕ} [Fact p.Prime] (A : Algebra C P) (ι : ZMod p →+* R) (inj : Function.Injective ι) {ring r₀} (L : Lens P ring R) (pick : L.ρ = C.pick)
    (narrow : ∀ r, C.narrow r ↔ r = r₀) (plain : r₀ ≠ .Bit ∧ ∀ n, r₀ ≠ .Z n) (whole : ∀ n, C.whole ≠ .Z n) (top : C.top = p) (parts : C.parts = 1)
    (cls : C.cls ≠ 0 ∧ ¬ C.Wide) (co : ∀ l, C.ofCoords l = (l[0]! : ℕ)) (shift : ∀ r, C.shift r = 1)
    (sites : (∀ j, C.point j ∈ ι.range) ∧ (∀ s, C.slot P.terms s ∈ ι.range) ∧ C.z ∈ ι.range) : Tame C P :=
  have each : eachOf P r₀ = 1 := if_neg (by simp [plain.1, plain.2])
  have coord (a : ZMod p) : C.Coords [a.val] (ι a) := ⟨parts.symm, fun _ m => top ▸ List.mem_singleton.1 m ▸ a.val_lt, by
    rw [co, List.getElem!_cons_zero, ← map_natCast ι, ZMod.natCast_zmod_val]⟩
  { J := ι.range, top := fun _ => p, ring, L, pick, sites
    small := fun y => ⟨fun ⟨l, h⟩ => h.2.2 ▸ co l ▸ natCast_mem _ _, fun ⟨a, e⟩ => ⟨_, e ▸ coord a⟩⟩
    coords := fun l => co l ▸ natCast_mem _ _
    inv := fun y ⟨a, e⟩ => ⟨_, e ▸ Honest.Fit.map_inverse ι a⟩
    span := fun r hr y ⟨a, e⟩ => by
      obtain rfl := (narrow r).1 hr
      simp only [← e, Dead.coordinate, if_neg cls.1, if_neg cls.2, A.coords _ _ (coord a), List.getElem!_cons_zero, each, sum_range_one, pow_zero,
        mul_one, ← map_natCast ι, ZMod.natCast_zmod_val, and_true]
      exact fun _ => a.val_lt
    free := fun r hr f g e b hb => by
      obtain rfl := (narrow r).1 hr
      simp only [shift, one_mul, each, sum_range_one, pow_zero, mul_one, ← map_natCast ι] at e
      obtain rfl : b = 0 := by omega
      exact (ZMod.natCast_eq_natCast_iff ..).1 (inj e)
    kill := fun r _ => by rw [← map_natCast ι, ZMod.natCast_self, map_zero, mul_zero]
    agree := fun r _ a b ⟨c, e⟩ h => by
      have := h c.val (by rw [← e, A.coords _ _ (coord c)]; simp)
      rw [if_neg cls.2, ZMod.val_eq_zero] at this
      rw [shift, ← sub_eq_zero, ← mul_sub, ← e, this, map_zero, mul_zero]
    cast := fun r _ a _ => co _
    shift := fun r h => by
      rw [shift]
      split
      · next n => exact (h.elim (fun c => plain.2 n ((narrow _).1 c).symm) fun c => whole n c.symm).elim
      · rfl }
variable (hP : Valid P.terms)
def tameF (A : Algebra deadF P) : Tame deadF P := tamePrime A toF (have := isField_F.nontrivial; toF.injective) (lensF hP) rfl (fun _ => .rfl) ⟨nofun, nofun⟩ nofun rfl rfl
  ⟨nofun, nofun⟩ (fun _ => rfl) (fun _ => rfl) ⟨fun _ => ⟨_, rfl⟩, fun _ => neg_mem (natCast_mem _ _), ofNat_mem _ 2⟩
def tameP (A : Algebra deadP P) : Tame deadP P := tamePrime A toP' (have := isField_P26.nontrivial; toP'.injective) (lensP hP) rfl (fun _ => .rfl) ⟨nofun, nofun⟩ nofun rfl rfl
  ⟨nofun, nofun⟩ (fun _ => rfl) (fun _ => rfl) ⟨fun _ => ⟨_, rfl⟩, fun _ => neg_mem (natCast_mem _ _), ofNat_mem _ 2⟩
theorem cast_two (a : ℕ) : (a : K) = bitK (a.testBit 0) := by
  rw [← cast_mod_pow (n := 1) (by rw [pow_one]; exact CharTwo.two_eq_zero) a, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one a with e | e <;> simp [e, bitK]
theorem coordinate_K (A : Algebra (deadK (deg P)) P) {a : ℕ} (h : a < 2 ^ deg P) (b n : ℕ) :
    (deadK (deg P)).coordinate (inE (deg P) a) b n = (a.testBit b).toNat := by
  rw [Dead.coordinate, if_pos (show (deadK _).cls = 0 from rfl), A.coords [a] (inE _ a) ⟨rfl, fun _ m => List.mem_singleton.1 m ▸ h, rfl⟩,
    List.getElem!_cons_zero, Nat.toNat_testBit]
def tameK (A : Algebra (deadK (deg P)) P) : Tame (deadK (deg P)) P :=
  have hm : Degree (deg P) := (degree_of hP).1
  have each : eachOf P .Bit = deg P := if_pos (.inl rfl)
  { J := fieldE hm, top := fun _ => 2, ring := .Bit, L := lensK hP (.inr rfl), pick := rfl
    small := fun y => ⟨fun ⟨l, h⟩ => h.2.2 ▸ inE_mem hm _, small_E hP⟩
    coords := fun l => inE_mem hm _
    sites := ⟨fun _ => inE_mem hm _, fun s => HonestDraw.lies_slot hm s, Lies.zeta hm⟩
    inv := fun _ => Bundles.lies_inverse hm
    span := by
      rintro _ rfl _ ⟨a, ha, rfl⟩
      simp only [coordinate_K A ha, each]
      refine ⟨fun b => Bool.toNat_lt _, congrArg _ ?_⟩
      rw [inE, digits_eq _ ha]
      rfl
    free := by
      rintro _ rfl f g e b hb
      rw [each] at e hb
      have k (f : ℕ → ℕ) := Bundles.coords_bits hm (v := fun c => (f c : K)) (fun c => ⟨_, cast_two _⟩) hb
      have e' : ∑ b ∈ range (deg P), zeta (deg P) ^ b * (f b : K) = ∑ b ∈ range (deg P), zeta (deg P) ^ b * (g b : K) := by
        simpa only [mul_comm (zeta _ ^ _), show (deadK (deg P)).shift .Bit = 1 from rfl, one_mul, show (deadK (deg P)).z = zeta (deg P) from rfl] using e
      exact (CharP.natCast_eq_natCast K 2).1 ((k f).symm.trans (e' ▸ k g))
    kill := fun _ _ => mul_eq_zero_of_right _ (CharP.cast_eq_zero K 2)
    agree := by
      rintro _ rfl a b ⟨c, hc, e⟩ h
      have := h c (by rw [← e, A.coords [c] (inE _ c) ⟨rfl, fun _ m => List.mem_singleton.1 m ▸ hc, rfl⟩]; simp)
      rw [if_neg (show ¬ (deadK _).Wide from nofun)] at this
      rw [← sub_eq_zero, ← mul_sub, ← e, this, inE, digits_zero, mul_zero]
    cast := fun r _ a h => by
      interval_cases a
      exacts [A.zero.2.1.trans Nat.cast_zero.symm, A.zero.2.2.1.trans Nat.cast_one.symm]
    shift := by rintro _ (rfl | rfl) <;> rfl }
theorem shifted {m n : ℕ} (f : ℕ → ℕ) : (2 : Lam 22) ^ (22 - n) * ∑ b ∈ range m, (f b : Lam 22) * zetaL m 22 ^ b =
    along (zetaL m 22) m fun b => 2 ^ (22 - n) * f b := by
  simp only [SeedEngine.along, mul_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
theorem cut_low {n : ℕ} (le : n ≤ 22) (a : ℕ) : (2 : Lam 22) ^ (22 - n) * (a % 2 ^ n : ℕ) = 2 ^ (22 - n) * a := by
  conv_rhs => rw [← Nat.mod_add_div a (2 ^ n), Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add, ← mul_assoc, ← pow_add,
    two_pow_L (w := 22 - n + n) (by omega), zero_mul, add_zero]
def tameL (A : Algebra (deadL (deg P)) P) : Tame (deadL (deg P)) P :=
  have hm : Degree (deg P) := (degree_of hP).1
  have p : 1 ≤ 22 := by omega
  have wide : (deadL (deg P)).Wide := rfl
  have each (n) : eachOf P (.Z n) = deg P := if_pos (.inr ⟨n, rfl⟩)
  have form {y} (h : y ∈ (embedL hm p).range) : ∃ f : ℕ → ℕ, y = along (zetaL (deg P) 22) (deg P) f ∧
      (deadL (deg P)).Coords ((List.range (deg P)).map f) y ∧ (deadL (deg P)).coords y = (List.range (deg P)).map f := by
    obtain ⟨a, b⟩ := Wide.coords_facts hm p ((Wide.img_iff hm p).2 h)
    have c := coords_along A a
    rw [b] at c
    exact ⟨_, b.symm, c⟩
  { J := (embedL hm p).range, top := fun r => 2 ^ bitsOf r, ring := .Z 22#usize, L := lensZ (n := 22#usize) hP (by decide) (.inl rfl), pick := rfl
    small := fun y => ⟨fun ⟨l, h⟩ => h.2.2 ▸ (Wide.img_iff hm p).1 ⟨_, rfl⟩, fun h => let ⟨_, _, c, _⟩ := form h; ⟨_, c⟩⟩
    coords := fun l => (Wide.img_iff hm p).1 ⟨_, rfl⟩
    sites := ⟨fun _ => Wide.img_digits hm p _, slot_in hm p, _, embedL_gen hm p⟩
    inv := inverse_in hm p
    span := by
      rintro _ ⟨n, rfl, -, le⟩ y hy
      obtain ⟨f, e, -, c⟩ := form hy
      simp only [Dead.coordinate, if_neg (show ¬ (deadL (deg P)).cls = 0 from nofun), if_pos wide, c, each]
      refine ⟨fun b => Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
      rw [e, SeedEngine.along, mul_sum, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      rw [bang_range _ (mem_range.1 hb), ← mul_assoc, ← mul_assoc]
      exact congrArg (· * _) (cut_low le _).symm
    free := by
      rintro _ ⟨n, rfl, -, le⟩ f g e b hb
      rw [each] at e hb
      have := alongZ_inj hm p ((shifted f).symm.trans (e.trans (shifted g))) hb
      refine Nat.ModEq.mul_left_cancel' (c := 2 ^ (22 - n.val)) (Nat.two_pow_pos _).ne' ?_
      rwa [← pow_add, show 22 - n.val + bitsOf (.Z n) = 22 by simp only [bitsOf]; omega]
    kill := by
      rintro _ ⟨n, rfl, -, le⟩
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact (pow_add ..).symm.trans (two_pow_L (by simp only [bitsOf]; omega))
    agree := by
      rintro _ ⟨n, rfl, -, le⟩ a b hy h
      obtain ⟨f, e, -, c⟩ := form hy
      rw [← sub_eq_zero, ← mul_sub, e, SeedEngine.along, mul_sum]
      refine sum_eq_zero fun d hd => ?_
      have := h (f d) (c ▸ List.mem_map_of_mem (List.mem_range.2 (mem_range.1 hd)))
      rw [if_pos wide] at this
      rw [← mul_assoc]
      refine mul_eq_zero_of_left (((cut_low le _).symm.trans ?_)) _
      rw [show f d % 2 ^ n.val = 0 from this, Nat.cast_zero, mul_zero]
    cast := fun r _ a _ => A.numbers wide a
    shift := by rintro _ (⟨n, rfl, -⟩ | rfl) <;> rfl }
include hP in
theorem tame_of (K : Known P C) (A : Algebra C P) : Nonempty (Tame C P) := by
  cases K
  exacts [⟨tameK hP A⟩, ⟨tameF hP A⟩, ⟨tameP hP A⟩, ⟨tameL hP A⟩]

namespace Tame
variable (E : Tame C P) {r : Ring} (hr : C.narrow r)
/-- Coordinate b of a small value, times the shift. -/
def part (C : Dead R T) (r : Ring) (b : ℕ) (y : R) : R := C.shift r * (C.coordinate y b (bitsOf r) : ℕ)
include E hr
theorem mod {a b : ℕ} (h : a ≡ b [MOD E.top r]) : C.shift r * (a : R) = C.shift r * b := by
  have k (a : ℕ) : C.shift r * (a : R) = C.shift r * (a % E.top r : ℕ) := by
    conv_lhs => rw [← Nat.mod_add_div a (E.top r), Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, E.kill r hr, zero_mul, add_zero]
  rw [k a, k b, h]
/-- The coordinates of a sum on the powers of z. -/
theorem part_eq {y : R} (hy : y ∈ E.J) {f : ℕ → ℕ} (e : C.shift r * y = C.shift r * ∑ b ∈ range (eachOf P r), (f b : R) * C.z ^ b) {b : ℕ}
    (hb : b < eachOf P r) : part C r b y = C.shift r * f b := E.mod hr (E.free r hr _ _ ((E.span r hr y hy).2.symm.trans e) b hb)
theorem part_congr {x y : R} (hx : x ∈ E.J) (hy : y ∈ E.J) (e : C.shift r * x = C.shift r * y) {b : ℕ} (hb : b < eachOf P r) :
    part C r b x = part C r b y := E.part_eq hr hx (e.trans (E.span r hr y hy).2) hb
theorem part_add {x y : R} (hx : x ∈ E.J) (hy : y ∈ E.J) {b : ℕ} (hb : b < eachOf P r) : part C r b (x + y) = part C r b x + part C r b y := by
  rw [E.part_eq hr (add_mem hx hy) (f := fun b => C.coordinate x b (bitsOf r) + C.coordinate y b (bitsOf r)) (by
    rw [mul_add, (E.span r hr x hx).2, (E.span r hr y hy).2, ← mul_add, ← sum_add_distrib]
    simp only [Nat.cast_add, add_mul]) hb, Nat.cast_add, mul_add]
  rfl
/-- A number on one power of z. -/
theorem part_one {y : R} (hy : y ∈ E.J) {a c : ℕ} (hc : c < eachOf P r) (e : C.shift r * y = C.shift r * (C.z ^ c * a)) {b : ℕ} (hb : b < eachOf P r) :
    part C r b y = if b = c then C.shift r * a else 0 := by
  rw [E.part_eq hr hy (f := fun b => if b = c then a else 0) (by simp [e, hc, mul_comm]) hb]
  split <;> simp
theorem part_zero {b : ℕ} (hb : b < eachOf P r) : part C r b 0 = 0 := by
  simpa using E.part_one hr (zero_mem _) (a := 0) hb (by simp) hb
theorem part_sum {α : Type} {l : List α} {f : α → R} (h : ∀ a ∈ l, f a ∈ E.J) {b : ℕ} (hb : b < eachOf P r) :
    part C r b (l.map f).sum = (l.map fun a => part C r b (f a)).sum := by
  induction l with
  | nil => exact E.part_zero hr hb
  | cons a l ih =>
    have t := fun x m => h x (.tail _ m)
    rw [List.map_cons, List.sum_cons, E.part_add hr (h a (.head _)) (list_sum_mem fun y m => by
      obtain ⟨x, k, rfl⟩ := List.mem_map.1 m; exact t x k) hb, ih t, List.map_cons, List.sum_cons]
theorem coordinate_zero {y : R} (hy : y ∈ E.J) {b : ℕ} (hb : b < eachOf P r) (h : part C r b y = 0) : C.coordinate y b (bitsOf r) = 0 := by
  have := E.free r hr (fun c => if c = b then C.coordinate y b (bitsOf r) else 0) (fun _ => 0) (by
    simp only [Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, sum_ite_eq', mem_range, hb, if_true, sum_const_zero, mul_zero, ← mul_assoc]
    exact mul_eq_zero_of_left h _) b hb
  rw [if_pos rfl] at this
  exact Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_zero_iff_dvd).1 this) ((E.span r hr y hy).1 b)
omit hr in
theorem weight_mem (A : Algebra C P) (U j s : ℕ) : C.weight P.terms U j s ∈ E.J := by
  rw [A.weight, Dead.at', SeedEngine.weight]
  exact prod_mem fun _ _ => mul_mem (sub_mem (E.sites.2.1 _) (E.sites.1 _)) (E.inv _ (sub_mem (E.sites.1 _) (E.sites.1 _)))
omit hr in
theorem pt (A : Algebra C P) : E.L.pt = C.point := funext fun j => by rw [Lens.pt, E.pick, A.picks.1]
omit hr in
theorem sl (A : Algebra C P) : E.L.sl = C.slot P.terms := funext fun s => by rw [Lens.sl, E.pick, A.picks.2.1]
omit hr in
theorem zeros (A : Algebra C P) (σ but U a) : C.pick (zerosAt P.terms σ but U a) =
    (∏ s ∈ (Ico σ.1 (σ.1 + σ.2)).filter (some · ≠ but), (C.pick a - C.slot P.terms s)) * ∏ u ∈ members U, (C.pick a - C.point u) := by
  rw [← E.pick, E.L.zeros, E.pt A, E.sl A]
omit hr in
theorem zeros_mem (A : Algebra C P) (σ but U) {a} (h : C.pick a ∈ E.J) : C.pick (zerosAt P.terms σ but U a) ∈ E.J := by
  rw [E.zeros A]
  exact mul_mem (prod_mem fun _ _ => sub_mem h (E.sites.2.1 _)) (prod_mem fun _ _ => sub_mem h (E.sites.1 _))
omit hr in
theorem indicator_mem (A : Algebra C P) (σ j s) : C.pick (indicatorAt P.terms σ j s) ∈ E.J := by
  rw [indicatorAt, ← E.pick, E.L.mul, E.L.inv, E.pick]
  exact mul_mem (E.zeros_mem A _ _ _ (A.picks.1 j ▸ E.sites.1 j)) (E.inv _ (E.zeros_mem A _ _ _ (A.picks.2.1 s ▸ E.sites.2.1 s)))
end Tame

end Refine.SeedEngineFirm.Dispute.Ends
