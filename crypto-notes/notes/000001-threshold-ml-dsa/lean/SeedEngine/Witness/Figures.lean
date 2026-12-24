import SeedEngine.Proof.HonestFigures
import SeedEngine.Proof.Moduli
import SeedEngine.Witness.Rings

/-! # The sizes of the figures can be met, and the figures are sharp -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Setting
set_option exponentiation.threshold 600

/-- A check ring from points, slots and nodes. -/
def checkRing {H σ Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] (s : Spots H σ Λ) (h : ∃ ν : ℕ → Λ, Nodes ν) :
    CheckRing H σ := ⟨Λ, s.points, s.slots.a, s.slots.slot, h.choose, h.choose_spec⟩

/-- A basis of the field with `pᵏ` elements over the residues. -/
def basisP (p k : ℕ) [Fact p.Prime] [NeZero k] : Module.Basis (Fin k) (ZMod p) (GaloisField p k) :=
  Module.finBasisOfFinrankEq _ _ (GaloisField.finrank p (NeZero.ne k))

/-- Moduli, each with the degree of its check field. -/
structure Family where
  Mod : Type
  [mods : Fintype Mod]
  modulus : Mod → Modulus
  ok : ∀ m, (modulus m).Ok
  degree : Mod → ℕ
  [pos : ∀ m, NeZero (degree m)]
  room : ∀ m, 26 ≤ (modulus m).p
  sums : ∀ m, (modulus m).sums ≤ degree m

attribute [instance] Family.mods Family.pos

instance (D : Family) (m : D.Mod) : Fact (D.modulus m).p.Prime := ⟨(D.ok m).prime⟩

/-- The modulus `q` alone. -/
def alone : Family := ⟨Unit, fun _ => .large 9, fun _ => Proof.largeFits 9, fun _ => 11, fun _ => by norm_num, fun _ => by norm_num⟩

/-- The moduli `q` and 1021. -/
def both : Family where
  Mod := Bool
  modulus b := if b then .large 9 else .small 20
  ok b := by cases b; exacts [(Proof.smallFits 20).1, Proof.largeFits 9]
  degree b := if b then 11 else 26
  pos b := ⟨by cases b <;> simp⟩
  room b := by cases b <;> norm_num
  sums b := by cases b <;> simp

/-- 25 holders with `f = 8`, one slot, the rings of bits, of the moduli and one more, with no names of places. -/
def sizedSetting (D : Family) (l : ℕ) [NeZero l] (hl : 4 ≤ l) (s : Spots (Fin 25) (Fin 1) (GaloisField 2 l)) (R : Galois l)
    (t : Spots (Fin 25) (Fin 1) R.R) (w : GaloisField 2 l) : Setting where
  H := Fin 25
  f := 8
  corrupt := Iio 8
  σ := Fin 1
  base := 0
  S := Empty
  kind := nofun
  Mod := D.Mod
  modulus := D.modulus
  R := Unit
  K := checkRing s (nodes_of_four (residues_galoisField 2 l) hl)
  F m := checkRing ((primeSpots _ 25 1 (D.room m)).map (algebraMap _ (GaloisField (D.modulus m).p (D.degree m))))
    ((exists_nodes _ (by
      rw [residues_galoisField]
      exact le_trans (by have := D.room m; omega) (Nat.le_self_pow (NeZero.ne _) _))).imp fun _ => And.left)
  more _ := checkRing t (nodes_of_four R.residues_eq hl)
  E := GaloisField 2 l
  ptsE := s.points
  slotE := s.slots.a
  isSlotE := s.slots.slot
  prE := (bits s).pr
  prE_one := (congrArg (bits s).pr (map_one (algebraMap (ZMod 2) (GaloisField 2 l))).symm).trans ((bits s).pr_up (1 : ZMod 2))
  ptsQ m := (primeSpots _ 25 1 (D.room m)).points
  slotQ m := (primeSpots _ 25 1 (D.room m)).slots.a
  isSlotQ m := (primeSpots _ 25 1 (D.room m)).slots.slot
  embE := .id _
  embQ m := algebraMap _ (GaloisField (D.modulus m).p (D.degree m))
  θ m t := basisP _ (D.degree m) (Fin.castLE (D.sums m) t)
  w := w
  star := 2 ^ l - 1
  starPos := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow (NeZero.ne l))⟩
  deep := 30
  top := 9
  Place := Empty
  Claim := Empty
  Tie _ := Empty
  Num := Empty
  Digit := Empty
  sort := nofun
  claimSort := nofun
  Car := nofun
  Las := nofun
  Out := nofun
  cars := nofun
  lass := nofun
  outs := nofun
  lasSlot := nofun
  Stream := Unit
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Unit
  Dg := Fin 512 → ZMod 2
  Mac := Fin 256 → ZMod 2
  Name := Unit
  Str := Unit
  A := Unit
  B := Unit

theorem exists_generator (l : ℕ) [NeZero l] : ∃ w : GaloisField 2 l, orderOf w = 2 ^ l - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 l)ˣ)
  rw [Nat.card_units, GaloisField.card 2 l (NeZero.ne l), ← orderOf_units] at hg
  exact ⟨_, hg⟩

theorem basisP_free (D : Family) (m : D.Mod) (d : Fin (D.modulus m).sums → ZMod (D.modulus m).p)
    (hd : ∑ t, basisP (D.modulus m).p (D.degree m) (Fin.castLE (D.sums m) t) * algebraMap _ _ (d t) = 0) : d = 0 :=
  funext (Fintype.linearIndependent_iff.1
    ((basisP _ (D.degree m)).linearIndependent.comp (Fin.castLE (D.sums m)) (Fin.castLE_injective _)) d (by
      refine Eq.trans (sum_congr rfl fun t _ => ?_) hd
      rw [Algebra.smul_def, mul_comm]; rfl))

theorem exists_sized (D : Family) (l : ℕ) [NeZero l] (hl : 5 ≤ l) : ∃ (G : Setting) (_ : G.Chosen), G.Ok ∧ residues G.K.Λ = 2 ^ l ∧
    (∃ e : D.Mod ≃ G.Mod, ∀ m, G.modulus (e m) = D.modulus m ∧ residues (G.F (e m)).Λ = (D.modulus m).p ^ D.degree m) ∧
    G.star = 2 ^ l - 1 ∧ Fintype.card G.Dg = 2 ^ 512 ∧ Fintype.card G.Mac = 2 ^ 256 ∧ Fintype.card G.H = 25 ∧ G.f = 8 ∧
    #G.corrupt = 8 ∧ ∃ r, (∀ r', r' = r) ∧ residues (G.more r).Λ = 2 ^ l := by
  obtain ⟨s, -⟩ := exists_spots (H := Fin 25) (σ := Fin 1) (GaloisField 2 l) (by
    rw [GaloisField.card 2 l (NeZero.ne l)]
    exact le_trans (by simp) (Nat.pow_le_pow_right two_pos hl)) 0
  obtain ⟨R⟩ := exists_galois l
  obtain ⟨w, hw⟩ := exists_generator l
  letI c : (sizedSetting D l (by omega : 4 ≤ l) s R (s.lift R) w).Chosen := ⟨⟨(Iio 8 : Finset (Fin 25)), (by simp : #(Iio (8 : Fin 25)) = 8)⟩⟩
  refine ⟨_, c,
    ⟨(by norm_num : 1 ≤ 8), subset_rfl, Field.toIsField (GaloisField 2 l), (inferInstance : CharP (GaloisField 2 l) 2), hw,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, basisP_free D, D.ok⟩,
    residues_galoisField 2 l, ⟨.refl _, fun m => ⟨rfl, residues_galoisField _ _⟩⟩, rfl, ?_, ?_, Fintype.card_fin 25, rfl,
    (by simp : #(Iio (8 : Fin 25)) = 8), (), fun _ => rfl, R.residues_eq⟩
  · exact (Fintype.card_fun (α := Fin 512) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin])
  · exact (Fintype.card_fun (α := Fin 256) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin])

theorem exists_alone (l : ℕ) [NeZero l] (hl : 5 ≤ l) : ∃ (G : Setting) (_ : G.Chosen), G.Ok ∧ G.Sized l ∧ Fintype.card G.H = 25 ∧ G.f = 8 ∧
    ∃ r, (∀ r', r' = r) ∧ residues (G.more r).Λ = 2 ^ l := by
  obtain ⟨G, c, ok, two, ⟨e, he⟩, star, dg, mac, a, b, -, r⟩ := exists_sized alone l hl
  exact ⟨G, c, ok, ⟨two, ⟨e (), he (), fun m => (e.apply_symm_apply m).symm⟩, star, dg, mac⟩, a, b, r⟩

theorem exists_both (l : ℕ) [NeZero l] (hl : 5 ≤ l) : ∃ (G : Setting) (_ : G.Chosen), G.Ok ∧ G.Paired l ∧ Fintype.card G.H = 25 ∧ G.f = 8 ∧
    ∃ r, (∀ r', r' = r) ∧ residues (G.more r).Λ = 2 ^ l := by
  obtain ⟨G, c, ok, two, ⟨e, he⟩, star, dg, mac, a, b, -, r⟩ := exists_sized both l hl
  refine ⟨G, c, ok, ⟨two, ⟨e true, e false, he true, (he false).imp_left .inl, fun m => ?_⟩, star, dg, mac⟩, a, b, r⟩
  obtain ⟨x, rfl⟩ := e.surjective m
  cases x
  exacts [.inr rfl, .inl rfl]

/-- All rings but the further ones. -/
def basic (G : Setting) : Finset G.Rg := {c | ∀ r, c ≠ .more r}

theorem rings_all {G : Setting} {l : ℕ} (hl : l = 256 ∨ l = 260) (h : ∃ r, (∀ r', r' = r) ∧ residues (G.more r).Λ = 2 ^ l) :
    Nonempty G.R ∧ G.Rings l univ :=
  let ⟨r, one, k⟩ := h
  ⟨⟨r⟩, hl, fun c _ => ⟨one c ▸ k, fun c' _ => (one c').trans (one c).symm⟩⟩

/-- **The sizes can be met,** with 25 holders and `f = 8`, at 256 and at 260, with rows in all three rings. -/
theorem sizes_met (l : ℕ) (hl : l = 256 ∨ l = 260) :
    ∃ (G : Setting) (_ : G.Chosen), G.Ok ∧ G.Sized l ∧ Nonempty G.R ∧ G.Rings l univ ∧ Fintype.card G.H = 25 ∧ G.f = 8 := by
  have : NeZero l := ⟨by omega⟩
  obtain ⟨G, c, ok, s, a, b, r⟩ := exists_alone l (by omega)
  exact ⟨G, c, ok, s, (rings_all hl r).1, (rings_all hl r).2, a, b⟩

/-- **The sizes with two moduli can be met too.** -/
theorem paired_met (l : ℕ) (hl : l = 256 ∨ l = 260) :
    ∃ (G : Setting) (_ : G.Chosen), G.Ok ∧ G.Paired l ∧ Nonempty G.R ∧ G.Rings l univ ∧ Fintype.card G.H = 25 ∧ G.f = 8 := by
  have : NeZero l := ⟨by omega⟩
  obtain ⟨G, c, ok, s, a, b, r⟩ := exists_both l (by omega)
  exact ⟨G, c, ok, s, (rings_all hl r).1, (rings_all hl r).2, a, b⟩

/-- With rows in three rings at 256, the term for each call passes `141 · 2⁻²⁵⁶`, and so `2⁻²⁴⁹`. At `2¹²⁸` calls of the hash and no
step, the whole bound passes `141 · 2⁻¹²⁸`, and so `2⁻¹²¹`. -/
theorem threeRings (G : Setting) (X : G.Profile) (s : G.Sized 256) (m : G.Mod) (r : G.R) (k : residues (G.more r).Λ = 2 ^ 256)
    (h : X.rowed = {.two, .odd m, .more r}) :
    141 / 2 ^ 256 < X.perCall ∧ ∀ link, 141 / 2 ^ 128 < bound X ⟨2 ^ 128, 0, 0, 0, 0⟩ (q ^ 11) link := by
  obtain ⟨m', ⟨-, odd⟩, one⟩ := s.odd
  obtain rfl := one m
  have a : 141 / 2 ^ 256 < X.perCall := by
    rw [Profile.perCall, h, sum_insert (by simp), sum_pair (by simp)]
    show _ < 14 * (1 / (residues G.K.Λ : ℝ) + (1 / (residues (G.F m).Λ : ℝ) + 1 / (residues (G.more r).Λ : ℝ)))
    rw [s.two, odd, k]
    norm_num
  refine ⟨a, fun link => ?_⟩
  have c : Counts.calls ⟨2 ^ 128, 0, 0, 0, 0⟩ G = 2 ^ 128 := by rw [Counts.calls, Nat.mul_zero, Nat.add_zero]
  rw [bound, c, add_assoc, add_assoc]
  refine lt_add_of_nonneg_of_lt (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _)) ?_
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, add_zero]
  refine lt_of_eq_of_lt (by norm_num) (mul_lt_mul_of_pos_left a (by positivity))

/-- The figures lose less than one bit: with rows in `F` the term for each call passes `2⁻²⁵⁰`, and the term of the link passes
`2⁻¹⁹¹` at 256 and `2⁻¹⁹⁵` at 260. -/
theorem figures_tight (G : Setting) : (∀ (X : G.Profile) l m, G.Sized l → .odd m ∈ X.rowed → 1 / 2 ^ 250 < X.perCall) ∧
    (G.Sized 256 → 1 / 2 ^ 191 < G.perLink) ∧ (G.Sized 260 → 1 / 2 ^ 195 < G.perLink) := by
  refine ⟨fun X l m s h => ?_, fun s => ?_, fun s => ?_⟩
  · obtain ⟨m', ⟨-, odd⟩, one⟩ := s.odd
    obtain rfl := one m
    have := single_le_sum (f := fun c : G.Rg => 1 / (residues (G.ring c).Λ : ℝ)) (fun c _ => by positivity) h
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
    show _ < 14 * (1 / (residues (G.F m).Λ : ℝ))
    rw [odd]
    norm_num
  all_goals
    obtain ⟨m, ⟨h, -⟩, one⟩ := s.odd
    rw [(Proof.linkTerm G m 9 h).1 one, s.star]
    norm_num

/-- The figure `2⁻¹²⁰` loses less than one bit also with two rings. At 256, with rows in `K` and `F` and at most `2⁶⁴` calls in a step,
some capped counts with one step for each name give a bound over `2⁻¹²¹`. -/
theorem whole_tight (G : Setting) (X : G.Profile) (s : G.Sized 256) (m : G.Mod) (h : X.rowed = {.two, .odd m})
    (w : X.width ≤ 2 ^ 32) (few : 2 + (Fintype.card G.H + 1) * parts G.deep ≤ 2 ^ 64) :
    ∃ N : Counts, N.Capped X ∧ N.names ≤ N.steps ∧ 1 / 2 ^ 121 < bound X N (q ^ 11) 1 := by
  obtain ⟨m', ⟨e, odd⟩, one⟩ := s.odd
  obtain rfl := one m
  let n := 2 ^ 128 - (2 + (Fintype.card G.H + 1) * parts G.deep) * 2 ^ 64
  have k : Counts.calls ⟨n, 2 ^ 64, 0, 0, 2 ^ 64⟩ G = 2 ^ 128 :=
    Nat.sub_add_cancel ((Nat.mul_le_mul_right _ few).trans_eq (by norm_num))
  refine ⟨⟨n, 2 ^ 64, 0, 0, 2 ^ 64⟩, ⟨k.le, le_rfl, Nat.zero_le _, Nat.zero_le _, w⟩, le_rfl, ?_⟩
  have c : X.perCall = 14 * (1 / 2 ^ 256 + 1 / 8380417 ^ 11) := by
    rw [Profile.perCall, h, sum_pair (by simp)]
    show 14 * (1 / (residues G.K.Λ : ℝ) + 1 / (residues (G.F m).Λ : ℝ)) = _
    rw [s.two, odd]
    norm_num
  rw [bound, k, c, (Proof.linkTerm G m 9 e).1 one, s.star, add_assoc, add_assoc]
  refine lt_add_of_nonneg_of_lt (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _)) ?_
  dsimp only
  norm_num

/-- Control: the second modulus counts. At 256, with rows in all rings, the term for each call passes `2⁻²⁴⁹`, and the term of the
link passes `2⁻¹⁹⁰`. -/
theorem paired_more (G : Setting) (X : G.Profile) (s : G.Paired 256) (h : X.rowed = basic G) :
    1 / 2 ^ 249 < X.perCall ∧ 1 / 2 ^ 190 < G.perLink := by
  obtain ⟨m, m', ⟨e, k⟩, ⟨e', k'⟩, two⟩ := s.odd
  have ne := Proof.large_ne e e'
  refine ⟨?_, by rw [(Proof.linkTerm G m 9 e).2 m' 20 e' two, s.star]; norm_num⟩
  have all : basic G = {.two, .odd m, .odd m'} := by
    ext c
    cases c with
    | two => simp [basic]
    | odd x => simpa [basic] using two x
    | more r => simp [basic]
  rw [Profile.perCall, h, all, sum_insert (by simp), sum_pair (by simpa using ne)]
  show _ < 14 * (1 / (residues G.K.Λ : ℝ) + (1 / (residues (G.F m).Λ : ℝ) + 1 / (residues (G.F m').Λ : ℝ)))
  rw [s.two, k, k']
  norm_num

end SeedEngine.Witness
