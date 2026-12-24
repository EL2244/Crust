import OnProgram.Val
import Fips.SignEq
import Orc.Verify
import Orc.Read
import Routines.Math.Pack
/-! Arrays of integers against polynomials, and key generation. -/
namespace MlDsa.PPf
open Lean.Grind Sig Sig.NP Sig.Polys Sig.Encode MlDsa.Pm MlDsa.Orc MlDsa.Lang MlDsa.Pf Classical
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk pkOf skOf events)
open Sig.Codec (brv8 ζ ζ_pow_256 pkEncode pkT1)
open Problems (Mat tab polysQ polys)
open Rounding (power2Round highBits lowBits useHint makeHint modpm)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Fips.poly Fips.nttInv simpleBitUnpack simpleBitPack Sig.sumTo stream MlDsa.hash Fips.coeffs
  Sig.sibLoop Fips.expandA Fips.sampleInBall rowsA ballO Fips.halves
variable (O : Oracle)

theorem row_cast (A : List (List Nat)) (r s : Nat) {n : Nat} (hn : n < 256) :
    ((((A[5 * r + s]!)[n]! : Nat) : Int) : Fq) = NP.slot ζ (brv8 n) (Fips.matrix A r s) := by
  rw [← cast_hat, Fips.matrix, hat_unhat _ hn, cast_mod, Ring.intCast_natCast, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
  rfl
theorem times_coef (A : List (List Nat)) (f : Nat → Nat → Int) {r j : Nat} (hr : r < 6) (hj : j < 256) :
    ((Fips.times A ((List.range 5).map fun l => Fips.poly (f l)))[r]!)[j]! =
      coef (matVec (Fips.matrix A) (fun l => ofInts (f l)) r) j := by
  have H := fun n => isHom_slot (ψ := ζ) ζ_pow_256 n
  rw [Fips.times_set]
  rw [range_get _ hr, List.map_map]
  refine nttInv_coef (fun n hn => ?_) hj
  rw [poly_cast _ hn, intCast_sumTo, matVec, (H _).map_sumTo]
  refine sumTo_congr fun s hs => ?_
  rw [Ring.intCast_mul, range_get _ hs, Function.comp, ntt_hat _ hn, (H _).map_mul, row_cast A r s hn]
theorem scale_coef (c : Nat → Int) (f : Nat → Nat → Int) {n i j : Nat} (hi : i < n) (hj : j < 256) :
    ((Fips.scale (Fips.ntt (Fips.poly c)) ((List.range n).map fun i => Fips.ntt (Fips.poly (f i))))[i]!)[j]! =
      coef (toq (ofCoeffs c) * ofInts (f i)) j := by
  have H := fun n => isHom_slot (ψ := ζ) ζ_pow_256 n
  simp only [Fips.scale_eq]
  rw [List.map_map, range_get _ hi, Function.comp]
  refine nttInv_coef (fun k hk => ?_) hj
  rw [poly_cast _ hk, Ring.intCast_mul, ntt_hat _ hk, ntt_hat _ hk, toq_ofCoeffs, (H _).map_mul]
theorem wOf_gen (pk σ : Bytes) (h : Nat → Nat → Bool) (A : List (List Nat)) (c : Nat → Int) {r j : Nat} (hr : r < 6) (hj : j < 256) :
    wOf pk σ h A c r j = useHints (Fips.matrix A) (pkT1 pk) (toq (ofCoeffs c)) (sigZ σ) h r j := by
  have H := fun n => isHom_slot (ψ := ζ) ζ_pow_256 n
  unfold wOf useHints
  dsimp only
  rw [range_get _ hr]
  refine congrArg _ (nttInv_coef (fun n hn => ?_) hj)
  have t : ofInts (fun j => (simpleBitUnpack 10 ((pk.drop (32 + 320 * r)).take 320) j : Int)) = pkT1 pk r := by
    rw [pkT1, List.drop_drop, Nat.mul_comm r]
  rw [poly_cast _ hn, Ring.intCast_sub, Ring.intCast_mul, ntt_hat _ hn, ntt_hat _ hn, ofInts_shift, t, intCast_sumTo, approx,
    (H _).map_sub, matVec, (H _).map_sumTo, toq_ofCoeffs, Semiring.mul_assoc, (H _).map_mul (ofInts c)]
  refine congrArg (· - _) (sumTo_congr fun s hs => ?_)
  rw [Ring.intCast_mul, range_get _ hs, ntt_hat _ hn, (H _).map_mul, row_cast A r s hn]

theorem matVec_congr (A : Mat) {p p' : Nat → Rq} (h : ∀ l, l < 5 → p l = p' l) (i : Nat) : matVec A p i = matVec A p' i :=
  sumTo_congr fun l hl => by rw [h l hl]
theorem flat_at (p : Nat → Rq) (i : Nat) {j : Nat} (hj : j < 256) : flat p (256 * i + j) = coef (p i) j := by
  rw [flat, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
theorem simple_congr {c : Nat} {f g : Nat → Nat} (h : ∀ j, j < 256 → f j = g j) : simpleBitPack c f = simpleBitPack c g := by
  unfold simpleBitPack
  rw [flatMap_congr' fun j hj => by rw [h j (List.mem_range.1 hj)]]
theorem bitPack_congr {c : Nat} {b : Int} {f g : Nat → Int} (h : ∀ j, j < 256 → f j = g j) : bitPack c b f = bitPack c b g :=
  simple_congr fun j hj => by rw [h j hj]
theorem p2r_congr {x y : Int} (h : x % 8380417 = y % 8380417) : power2Round x = power2Round y := by
  simp only [Rounding.power2Round_eq, h]
theorem reveals_of {l : Lang.Events} (h : ∀ e ∈ l, ∃ x, e = .reveal x) : ∃ m : List (List Nat), l = m.map .reveal := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons e l ih =>
    obtain ⟨x, rfl⟩ := h e List.mem_cons_self
    obtain ⟨m, rfl⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    exact ⟨x :: m, rfl⟩

/-- The secret polynomials under O. -/
def rowS (ρ : Bytes) (r : Nat) : List Int := (Fips.halves (stream O .shake256 (ρ ++ [r, 0]) 512)).take 256
theorem gives_expandS (ρ : Bytes) : Gives O (Fips.expandS ρ) ((List.range 11).map (rowS O ρ)) := by
  rw [Fips.expandS_eq]
  exact Orc.gives_mapM _ fun _ _ => gives_bind O (hash_gives O ..) (gives_pure O _)
theorem secret_at (ρ : Bytes) {l j : Nat} (hl : l < 11) (hj : j < 256) :
    (rowS O ρ l)[j]! = secret (streamsS O ρ) (256 * l + j) := by
  rw [secret, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega, streamsS, getD_tab _ _ hl, rowS,
    List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getD_eq_getElem?_getD]
  rfl
theorem short_iff' (ρ : Bytes) :
    (∃ a ∈ (List.range 11).map (rowS O ρ), a.length < 256) ↔ Short ((streamsS O ρ).map Fips.halves) := by
  unfold Short streamsS tab rowS
  simp only [List.map_map, List.mem_map, Function.comp]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩; exact ⟨_, ⟨r, hr, rfl⟩, by rw [List.length_take] at h; omega⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩; exact ⟨_, ⟨r, hr, rfl⟩, by rw [List.length_take]; omega⟩

def tF (A : List (List Nat)) (s : List (List Int)) (i j : Nat) : Int × Int :=
  power2Round (((Fips.times A ((s.take 5).map fun a => Fips.poly (a[·]!)))[i]!)[j]! + (s[5 + i]!)[j]!)
attribute [local irreducible] Fips.expandS in
theorem keyGen_eq (ξ : Bytes) : Fips.keyGen ξ = (hash .shake256 (ξ ++ [6, 5]) 128).bind fun x => (Fips.expandA (x.take 32)).bind fun A =>
    (Fips.expandS ((x.drop 32).take 64)).bind fun s =>
      if (∃ a ∈ A, a.length < 256) ∨ ∃ a ∈ s, a.length < 256 then .ret none else
      (hash .shake256 (pkEncode (x.take 32) fun i j => (tF A s i j).1.toNat) 64).bind fun tr =>
        .ret (some (pkEncode (x.take 32) fun i j => (tF A s i j).1.toNat, x.take 32 ++ x.drop 96 ++ tr ++
          s.flatMap (fun a => bitPack 4 4 (a[·]!)) ++ (List.range 6).flatMap fun i => bitPack 13 4096 fun j => (tF A s i j).2)) := by
  rw [Fips.keyGen_eq]
  unfold tF
  rw [Fips.bitPack_eq]
  rfl
theorem tF_eq (A : List (List Nat)) (ρ : Bytes) {i j : Nat} (hi : i < 6) (hj : j < 256) :
    tF A ((List.range 11).map (rowS O ρ)) i j =
      power2Round (flat (Problems.abar (Fips.matrix A) (polysQ (secret (streamsS O ρ)))) (256 * i + j)) := by
  have e : ((List.range 11).map (rowS O ρ)).take 5 = (List.range 5).map (rowS O ρ) := by
    rw [← List.map_take, List.take_range]; rfl
  rw [tF, e, List.map_map, show ((fun a : List Int => Fips.poly (a[·]!)) ∘ rowS O ρ) = fun l => Fips.poly fun j => (rowS O ρ l)[j]! from rfl,
    times_coef A _ hi hj, range_get _ (by omega : 5 + i < 11), secret_at O ρ (by omega) hj, flat_at _ _ hj, Problems.abar, coef_add,
    matVec_congr (p' := polysQ (secret (streamsS O ρ))) _ fun l hl => ofInts_congr fun k hk => by rw [secret_at O ρ (by omega) hk]]
  refine p2r_congr ?_
  rw [polysQ, coef_ofInts _ hj]
  omega

/-- The output of KeyGen_internal under O. -/
noncomputable def keyO (ξ : Bytes) : Option (Bytes × Bytes) :=
  let x := stream O .shake256 (ξ ++ [6, 5]) 128
  let ss := streamsS O ((x.drop 32).take 64)
  let t := flat (Problems.abar (matA O (x.take 32)) (polysQ (secret ss)))
  if Short (rowsA O (x.take 32)) ∨ Short (ss.map Fips.halves) then none else
  some (pkOf (x.take 32) t, skOf (x.take 32) (x.drop 96) (stream O .shake256 (pkOf (x.take 32) t) 64) (secret ss) t)
attribute [local irreducible] tF streamsS rowS bitPack Problems.abar polysQ in
theorem gives_keyGen (ξ : Bytes) : Gives O (Fips.keyGen ξ) (keyO O ξ) := by
  rw [keyGen_eq]
  refine Gives.bind (hash_gives O ..) (Gives.bind (gives_expandA O _) (Gives.bind (gives_expandS O _) ?_))
  unfold keyO
  dsimp only
  generalize stream O .shake256 (ξ ++ [6, 5]) 128 = x
  by_cases c : Short (rowsA O (x.take 32)) ∨ Short ((streamsS O ((x.drop 32).take 64)).map Fips.halves)
  · rw [if_pos c]; exact (if_pos (c.imp id (short_iff' O _).2)).symm ▸ rfl
  rw [if_neg c]
  refine (if_neg fun h => c (Or.imp id (short_iff' O _).1 h)).symm ▸ ?_
  have e1 : (pkEncode (x.take 32) fun i j => (tF (rowsA O (x.take 32)) ((List.range 11).map (rowS O ((x.drop 32).take 64))) i j).1.toNat) =
      pkOf (x.take 32) (flat (Problems.abar (matA O (x.take 32)) (polysQ (secret (streamsS O ((x.drop 32).take 64)))))) := by
    rw [pkOf, matA_eq]
    exact Sig.Codec.pkEncode_congr _ fun i j hi hj => by rw [tF_eq O _ _ hi hj]; rfl
  rw [e1]
  refine Gives.bind (hash_gives O ..) ?_
  refine congrArg some (congrArg (Prod.mk _) ?_)
  unfold skOf packed
  rw [Fips.bitPack_eq, matA_eq, List.flatMap_map,
    flatMap_congr' (L := List.range 11) (g := fun i => bitPack 4 4 (rows (secret (streamsS O ((x.drop 32).take 64))) i))
      fun i hi => bitPack_congr fun j hj => secret_at O _ (List.mem_range.1 hi) hj,
    flatMap_congr' (L := List.range 6) (f := fun i => bitPack 13 4096 fun j => (tF _ _ i j).2)
      fun i hi => bitPack_congr fun j hj => by rw [tF_eq O _ _ (List.mem_range.1 hi) hj]]
  rfl
theorem keygenO_eq (ξ : Bytes) : ∃ l : List (List Nat),
    keygenO O ξ = l.map .reveal ++ [.reply ((keyO O ξ).getD ([], [])).1 ((keyO O ξ).getD ([], [])).2] := by
  unfold keygenO keyO
  dsimp only
  generalize stream O .shake256 (ξ ++ [6, 5]) 128 = x
  generalize streamsS O ((x.drop 32).take 64) = ss
  generalize flat (Problems.abar (matA O (x.take 32)) (polysQ (secret ss))) = t
  split
  · exact ⟨x.take 32 :: ss.map pattern, by rw [List.map_cons, List.map_map]; rfl⟩
  · exact ⟨x.take 32 :: ss.map pattern ++ [(pkOf (x.take 32) t).drop 32], by
      rw [List.map_append, List.map_cons, List.map_map, List.append_assoc]; rfl⟩
end MlDsa.PPf
