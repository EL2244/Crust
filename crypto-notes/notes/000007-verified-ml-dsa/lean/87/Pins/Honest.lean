import Pins.Echo
import OnProgram.Fips
/-! Under echo the matrix and the key are zero, and the first attempt is accepted. Under zero the mask is too long and every attempt is rejected. -/
namespace MlDsa.Witness
open Lean.Grind Sig Sig.NP Sig.Polys Sig.Encode MlDsa.Pm MlDsa.Orc MlDsa.Lang MlDsa.Pf MlDsa.PPf Classical
open MlDsa.Signer.Spec (Short Pass secret packed unpacked rows flat cent high failZ failR hint hintOk pkOf skOf)
open Problems (Mat tab polysQ abar)
attribute [local instance] Semiring.natCast Ring.intCast

def same (n : Nat) : Bytes := .replicate n fill.val
theorem stream_const {O : Oracle} {d x} (b : Fin 256) (h : ∀ j, O (d, x, j) = fun _ => b) (n : Nat) : stream O d x n = .replicate n b.val :=
  List.eq_replicate_iff.2 ⟨length_stream .., fun v hv => by
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hv)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
    rw [h]⟩
theorem seed {x : Bytes} (h : x.length = 34) (n : Nat) : stream echo .shake256 x n = same n :=
  stream_const fill (fun _ => funext fun _ => if_pos h) n
theorem again (m : Nat) (x : Bytes) (n : Nat) : stream echo .shake256 (same (32 + m) ++ x) n = same n :=
  stream_const fill (fun _ => funext fun i => by
    show (if _ then _ else _) = _
    split
    · rfl
    · have : i.val % 32 < 32 + m := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [same] using this), same, List.getElem?_replicate, if_pos this]
      rfl) n
theorem again' (m n : Nat) : stream echo .shake256 (same (32 + m)) n = same n := by
  have := again m [] n
  rwa [List.append_nil] at this
theorem cut (n a b : Nat) (h : a + b ≤ n) : ((same n).drop a).take b = same b := by
  simp only [same, List.drop_replicate, List.take_replicate]; congr 1; omega
attribute [local irreducible] stream

theorem getD_same {α : Type} (a : α) (n k : Nat) : (List.replicate n a).getD k a = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem rows_zero (ρ : Bytes) : rowsA echo ρ = tab 56 fun _ => .replicate 256 0 := by
  have e : (Fips.coeffs (.replicate 1008 0)).take 256 = .replicate 256 0 := by decide +kernel
  unfold rowsA
  congr 1; funext n
  rw [stream_const 0 (fun _ => rfl)]; exact e
theorem full (ρ : Bytes) : ¬ Short (rowsA echo ρ) := by
  rw [rows_zero]
  rintro ⟨_, m, h⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
  rw [List.length_replicate] at h; omega
theorem poly_zero {v : Nat → Int} {i : Nat} (h : ∀ j < 256, v (256 * i + j) = 0) : polysQ v i = 0 := ext_coeff fun j hj => by
  unfold polysQ ofInts
  rw [coeff_ofCoeffs _ hj]
  dsimp only
  rw [h j hj]
  exact (zero_f _).symm
theorem mat_zero (ρ : Bytes) (r s : Nat) : matA echo ρ r s = 0 := ext_coeff fun j hj => by
  have e : (fun k => ((rowsA echo ρ).getD (7 * r + s) []).getD k 0) = fun _ => 0 := funext fun k => by
    rw [rows_zero]
    by_cases h : 7 * r + s < 56
    · rw [getD_tab _ _ h, getD_same]
    · rw [List.getD_eq_getElem?_getD (l := tab ..), List.getElem?_eq_none (by rw [tab, List.length_map, List.length_range]; omega)]; rfl
  rw [matA_eq, Fips.matrix, e, unhat, interp, coeff_ofCoeffs _ hj]
  exact (congrArg _ (sumTo_eq_zero fun _ _ => Semiring.zero_mul _)).trans ((Semiring.mul_zero _).trans (zero_f _).symm)
attribute [local irreducible] matA rowsA sumTo
theorem times_zero (ρ : Bytes) (v : Nat → Rq) : matVec (matA echo ρ) v = fun _ => 0 :=
  funext fun _ => sumTo_eq_zero fun _ _ => by rw [mat_zero, Semiring.zero_mul]

theorem halves_same : Fips.halves (same 512) = .replicate 1024 0 := by decide +kernel
theorem streams_same : streamsS echo (same 64) = tab 15 fun _ => same 512 := by
  unfold streamsS; congr 1; funext r; exact again 32 ..
theorem secret_zero : secret (tab 15 fun _ => same 512) = fun _ => 0 := funext fun n => by
  unfold secret
  by_cases h : n / 256 < 15
  · rw [getD_tab _ _ h, halves_same, getD_same]
  · rw [List.getD_eq_getElem?_getD (l := tab ..), List.getElem?_eq_none (by simpa [tab] using h)]; rfl
def pk₀ : Bytes := pkOf (same 32) fun _ => 0
def sk₀ : Bytes := skOf (same 32) (same 32) (same 64) (fun _ => 0) fun _ => 0
attribute [local irreducible] Fips.halves streamsS secret packed in
theorem key {ξ : Bytes} (h : ξ.length = 32) : keyO echo ξ = some (pk₀, sk₀) := by
  have t : flat (abar (matA echo (same 32)) (polysQ fun _ => 0)) = fun _ => 0 := funext fun n => by
    unfold flat abar
    rw [times_zero, poly_zero fun _ _ => rfl, Semiring.add_zero, coef_zero]
  unfold keyO
  dsimp only
  rw [seed (by simp [h]), cut 128 32 64 (by decide), show (same 128).take 32 = same 32 from cut 128 0 32 (by decide),
    show (same 128).drop 96 = same 32 by decide, streams_same, secret_zero, t, if_neg]
  · rw [show stream echo .shake256 (pkOf (same 32) fun _ => 0) 64 = same 64 by
      rw [pkOf, Sig.Codec.pkEncode_eq rfl (by unfold Encode.IsBytes; decide)]; exact again 0 ..]; rfl
  · rintro (c | ⟨_, m, c⟩)
    · exact full _ c
    · simp only [tab, List.map_map, List.mem_map, Function.comp, halves_same] at m
      obtain ⟨_, -, rfl⟩ := m
      rw [List.length_replicate] at c; omega

attribute [local irreducible] packed unpacked
theorem sk_parts : sk₀.take 32 = same 32 ∧ (sk₀.drop 32).take 32 = same 32 ∧ (sk₀.drop 64).take 64 = same 64 := by
  unfold sk₀ skOf
  rw [List.append_assoc]
  generalize packed _ _ _ _ ++ packed _ _ _ _ = x
  exact ⟨rfl, rfl, rfl⟩
theorem s_zero {i : Nat} (hi : i < 15) : polysQ (unpacked 3 2 sk₀ 128) i = 0 := poly_zero fun j hj => by
  rw [sk₀, skOf, List.append_assoc, unpacked_packed _ (by decide +kernel) hi hj (by decide)]
theorem t_zero {i : Nat} (hi : i < 8) : polysQ (unpacked 13 4096 sk₀ 1568) i = 0 := poly_zero fun j hj => by
  have := unpacked_packed (c := 13) (n := 8) (o := 1568) (b := 4096) (v := fun _ => (Rounding.power2Round 0).2)
    (pre := same 32 ++ same 32 ++ same 64 ++ packed 3 2 15 fun _ => 0) [] (by simp only [List.length_append, length_packed]; decide) hi hj (by decide +kernel)
  rw [List.append_nil] at this
  exact this.trans (by decide +kernel)
theorem mask_short (j : Nat) (hj : j < 256) : (Sig.cmod (bitUnpack 20 524288 (same 640) j % 8380417) 8380417).natAbs < 524168 := by
  rw [show same 640 = simpleBitPack 20 fun j => if j % 2 = 0 then 0x22222 else 0x22222 by decide +kernel, bitUnpack, simpleBitUnpack_pack _ _ _ hj]
  split <;> decide
theorem ball_full : 256 ≤ (ballO echo (same 64)).2 := by
  unfold ballO
  rw [show stream echo .shake256 (same 64) 384 = same 384 from again' (64 - 32) _]
  decide +kernel
/-- The first attempt. -/
noncomputable def first : Pass := passO echo (matA echo (same 32)) (unpacked 3 2 sk₀ 128) (unpacked 13 4096 sk₀ 1568) (same 64) (same 64) 0
attribute [local irreducible] maskO Pf.sib toq polysQ ballO bitUnpack high matVec in
theorem accepted : first.accepts = true ∧ first.ct = same 64 ∧ ∀ i j, i < 8 → first.h i j = false := by
  unfold first passO Pass.accepts
  dsimp only
  rw [show stream echo .shake256 (same 64 ++ _) 64 = same 64 from again 32 .., times_zero]
  generalize toq _ = c
  have r : ∀ i < 8, (0 : Rq) - c * polysQ (unpacked 3 2 sk₀ 128) (7 + i) = 0 := fun i hi => by rw [s_zero (by omega)]; grind
  have t : ∀ i < 8, c * polysQ (unpacked 13 4096 sk₀ 1568) i = 0 := fun i hi => by rw [t_zero hi, Semiring.mul_zero]
  have h : ∀ i j, i < 8 → hint (fun i => c * polysQ (unpacked 13 4096 sk₀ 1568) i)
      (fun i => 0 - c * polysQ (unpacked 3 2 sk₀ 128) (7 + i)) i j = false := fun i j hi => by
    unfold hint; dsimp only; rw [r i hi, t i hi, coef_zero]; decide +kernel
  refine ⟨?_, rfl, h⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ← Bool.not_eq_true]
  refine ⟨⟨⟨ball_full, fun a => ?_⟩, fun a => ?_⟩, fun n hn => ?_, ?_⟩
  · obtain ⟨n, hn, a⟩ := (or_tab ..).1 a
    have := mask_short (n % 256) (Nat.mod_lt _ (by decide))
    unfold cent flat at a
    dsimp only at a
    rw [s_zero (by omega), Semiring.mul_zero, Semiring.add_zero, ← rowY_eq _ _ _ (by omega), coef_ofInts _ (Nat.mod_lt _ (by decide)), rowY,
      show stream echo .shake256 (same 64 ++ _) 640 = same 640 from again 32 ..] at a
    exact absurd a (Nat.not_le.2 this)
  · obtain ⟨n, hn, a⟩ := (or_tab ..).1 a
    unfold flat at a
    dsimp only at a
    rw [r _ (by omega), coef_zero] at a
    exact absurd a (by decide +kernel)
  · unfold cent flat
    dsimp only
    rw [t _ (by omega), coef_zero]; decide
  · rw [Sig.Encode.weight_to, weightTo_congr (h' := fun _ _ => false) _ fun i j hi _ => h i j hi]; decide +kernel
theorem sig_bytes : first.sig ≠ [] ∧ IsBytes first.sig := by
  obtain ⟨a, b, c⟩ := accepted
  generalize first = p at a b c ⊢
  rw [Pass.sig, if_pos a, b, sigEncode_congr _ (z' := rows p.z) (h' := fun _ _ => false) (fun _ _ _ _ => rfl) fun i j hi _ => c i j hi]
  exact ⟨sigEncode_ne (by decide +kernel), sigEncode_lt _ _ _⟩
attribute [local irreducible] passO in
theorem passes (rnd : Bytes) : passesO echo sk₀ (same 64) rnd = [first] := by
  unfold passesO
  rw [sk_parts.1, sk_parts.2.1, List.append_assoc, show stream echo .shake256 (same 32 ++ _) 64 = same 64 from again 0 .., upToO]
  exact if_pos (show first.stops = true by rw [Pass.stops, accepted.1, Bool.or_true])
attribute [local irreducible] first passesO Fips.signMu sk₀ Pass.sig
theorem reply_after (l : List (List Nat)) (a b : Bytes) : Signer.reply (l.map .reveal ++ [.reply a b]) = (a, b) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih
theorem some_of {r : Option Bytes} {p : Pass} (h : p.sig ≠ []) (e : r.getD [] = [p].getLast?.elim [] (·.sig)) : r = some p.sig := by
  cases r with
  | none => exact absurd e.symm h
  | some σ => exact congrArg some e
theorem signs {M : Bytes} (hM : M ≠ []) (rnd : Bytes) : Gives echo (Fips.sign sk₀ M rnd) (some first.sig) := by
  obtain ⟨r, g, -, h⟩ := gives_signMuF echo sk₀ (same 64) rnd
  have e := (h (full _)).1
  rw [passes] at e
  unfold Fips.sign
  rw [if_neg hM]
  refine gives_bind _ (hash_gives ..) ?_
  rw [sk_parts.2.2, show stream echo .shake256 (same 64 ++ _) 64 = same 64 from again 32 ..]
  rwa [← some_of sig_bytes.1 e]
theorem spec_reply {M : Bytes} (hM : M ≠ []) (q : Bool) (sk rnd : Bytes) : Signer.reply (signO echo q false sk M rnd) =
    ((passesO echo sk (stream echo .shake256 ((sk.drop 64).take 64 ++ M) 64) rnd).getLast?.elim [] (·.sig), []) := by
  unfold signO
  rw [if_neg Bool.false_ne_true]
  rw [if_neg hM]
  unfold signMuO
  rw [if_neg (full _), Signer.Spec.events]
  generalize passesO .. = l
  obtain ⟨m, e⟩ := reveals_of (l := l.flatMap (·.shows q)) fun e he => by
    obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 he
    exact shows_reveals p q e hp
  rw [e]
  exact reply_after (_ :: m) ..
theorem one_sig (p : Pass) : [p].getLast?.elim [] (·.sig) = p.sig := rfl
theorem spec_signs {M : Bytes} (hM : M ≠ []) (q : Bool) (rnd : Bytes) : Signer.reply (signO echo q false sk₀ M rnd) = (first.sig, []) := by
  rw [spec_reply hM, sk_parts.2.2, show stream echo .shake256 (same 64 ++ _) 64 = same 64 from again 32 .., passes, one_sig]
theorem zeros (m : Nat) {x : Bytes} (h : 32 + m + x.length ≠ 34) (n : Nat) :
    stream echo .shake256 (.replicate (32 + m) 0 ++ x) n = .replicate n 0 := stream_const 0 (fun _ => funext fun i => by
  have : i.val % 32 < 32 + m := by omega
  show (if _ then _ else _) = _
  rw [if_neg (by simpa using h), List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using this), List.getElem?_replicate, if_pos this]
  rfl) n
attribute [local irreducible] maskO Pf.sib toq ballO high matVec failR hintOk hint in
/-- A mask from zeros is too long. -/
theorem long {O : Oracle} {s : Nat → Int} {ρ : Bytes} (A t μ κ) (h : ∀ x, x.length = 2 → stream O .shake256 (ρ ++ x) 640 = .replicate 640 0)
    (hs : ∀ j < 256, -2 ≤ s j ∧ s j ≤ 2) : (passO O A s t μ ρ κ).okZ = false := by
  unfold passO
  dsimp only
  generalize stream O .shake256 (μ ++ _) 64 = ct
  rw [Bool.not_eq_false']
  refine (or_tab ..).2 ⟨0, by decide, ?_⟩
  have b := small_product O ct (s := fun n => if n < 256 then s n else 0) (fun n => by split; exact hs _ ‹_›; decide) 0 0
  rw [show polysQ (fun n => if n < 256 then s n else 0) 0 = polysQ s 0 from ofInts_congr fun j hj => by dsimp only; rw [if_pos (by omega)]] at b
  unfold cent flat
  dsimp only
  rw [coef_add, ← rowY_eq _ _ _ (by decide), coef_ofInts _ (by decide), rowY, h _ rfl,
    show bitUnpack 20 524288 (.replicate 640 0) (0 % 256) = 524288 by decide +kernel]
  generalize coef _ _ = x at b ⊢
  simp only [Rounding.norm_eq, Rounding.modpm] at b
  unfold Sig.cmod
  split at b <;> split <;> omega
theorem refused (A t μ κ) : (passO echo A (unpacked 3 2 [] 128) t μ (.replicate 64 0) κ).sig = [] := by
  have := long (O := echo) (s := unpacked 3 2 [] 128) (ρ := .replicate 64 0) A t μ κ (fun x h => zeros 32 (by omega) _) fun n _ => by
    rw [unpacked, Fips.bitUnpack_eq]
    unfold bitUnpack simpleBitUnpack bytesToBits
    simp [bitsToInt]
  rw [Pass.sig, Pass.accepts, this]; simp
theorem last_of {f : Nat → Pass} (h : ∀ κ, (f κ).sig = []) (n κ : Nat) : (upToO Pass.stops f n κ).getLast?.elim [] (·.sig) = [] := by
  induction n generalizing κ with
  | zero => rfl
  | succ n ih =>
    rw [upToO]
    split
    · exact h κ
    · have := ih (κ + 7)
      generalize upToO .. = l at this ⊢
      cases l with
      | nil => exact h κ
      | cons => exact this
attribute [local irreducible] passO upToO in
theorem blank_signs {M : Bytes} (hM : M ≠ []) : Signer.reply (signO echo false false [] M (.replicate 32 0)) = ([], []) := by
  rw [spec_reply hM]
  unfold passesO
  rw [show stream echo .shake256 ((([] : Bytes).drop 32).take 32 ++ .replicate 32 0 ++ _) 64 = .replicate 64 0 from
    zeros 0 (by rw [length_stream]; decide) _]
  exact congrArg (·, []) (last_of (refused _ _ _) ..)
theorem empty_refused (O pk M) : Gives O (Fips.verify pk M []) (some false) := by
  rw [verify_eq, if_pos (by simp)]; rfl
theorem spec_key {ξ : Bytes} (h : ξ.length = 32) : Signer.reply (keygenO echo ξ) = (pk₀, sk₀) := by
  obtain ⟨l, e⟩ := keygenO_eq echo ξ
  rw [e, reply_after, key h]
  generalize pk₀ = a, sk₀ = b
  rfl

attribute [local irreducible] Fips.halves streamsS secret Problems.abar flat pkOf Fips.keyGen in
theorem short_key {O ξ pk sk} (h : Gives O (Fips.keyGen ξ) (some (pk, sk))) :
    ∀ j < 256, -2 ≤ unpacked 3 2 sk 128 j ∧ unpacked 3 2 sk 128 j ≤ 2 := fun j hj => by
  have e := h.unique (gives_keyGen O ξ)
  unfold keyO at e
  dsimp only at e
  have lx : (stream O .shake256 (ξ ++ [8, 7]) 128).length = 128 := length_stream ..
  generalize stream O .shake256 (ξ ++ [8, 7]) 128 = x at e lx
  have hb : -2 ≤ secret (streamsS O ((x.drop 32).take 64)) j ∧ secret (streamsS O ((x.drop 32).take 64)) j ≤ 2 := by
    unfold secret; exact halves_range ..
  split at e
  · cases e
  generalize secret _ = s at e hb
  rw [(Prod.mk.inj (Option.some.inj e)).2, skOf, List.append_assoc, ← Nat.zero_add j, show 0 + j = 256 * 0 + j from rfl,
    unpacked_packed _ (by simp only [List.length_append, List.length_take, List.length_drop, length_stream]; omega) (by decide) hj (by simp only [Nat.mul_zero, Nat.zero_add]; omega)]
  simpa using hb
theorem all_fail {f : Nat → Pass} (h : ∀ κ, (f κ).full = true ∧ (f κ).okZ = false) (n κ : Nat) :
    Signer.Spec.events false (upToO Pass.stops f n κ) = .replicate n (.reveal [0]) ++ [.reply [] []] := by
  have a : ∀ κ, (f κ).accepts = false := fun κ => by rw [Pass.accepts, (h κ).2]; simp
  unfold Signer.Spec.events
  rw [last_of fun κ => by rw [Pass.sig, a]; rfl]
  congr 1
  induction n generalizing κ with
  | zero => rfl
  | succ n ih => rw [upToO, if_neg (by rw [Pass.stops, (h κ).1, a]; decide), List.flatMap_cons, ih, Pass.shows, a, (h κ).1]; rfl
attribute [local irreducible] upToO maskO Pf.sib toq high matVec failZ failR hintOk hint Fips.keyGen in
theorem quiet {O ξ pk sk} (h : Gives O (Fips.keyGen ξ) (some (pk, sk))) (μ r : Bytes) : Signer.Spec.events false (passesO zero sk μ r) =
    .replicate 1024 (.reveal [0]) ++ [.reply [] []] := by
  have z : ∀ d x n, stream zero d x n = .replicate n 0 := fun _ _ n => stream_const 0 (fun _ => rfl) n
  unfold passesO
  refine all_fail (fun κ => ⟨?_, long _ _ _ _ (fun _ _ => z ..) (short_key h)⟩) ..
  unfold passO ballO
  dsimp only
  rw [z]
  decide +kernel
attribute [local irreducible] Fips.keyGen Signer.Spec.events Short in
theorem alike {O O' ξ ξ' pk pk' sk sk'} (h : Gives O (Fips.keyGen ξ) (some (pk, sk))) (h' : Gives O' (Fips.keyGen ξ') (some (pk', sk')))
    (e : sk.take 32 = sk'.take 32) (ext M r r') : signO zero false ext sk M r = signO zero false ext sk' M r' := by
  have : ∀ μ μ', signMuO zero false sk μ r = signMuO zero false sk' μ' r' := fun μ μ' => by unfold signMuO; rw [quiet h, quiet h', e]
  unfold signO
  rw [this M M, this _ (stream zero .shake256 ((sk'.drop 64).take 64 ++ M) 64)]

attribute [local irreducible] Fips.keyGen Fips.verify Fips.sign Fips.expandA Fips.sampleInBall MlDsa.hash ballO wOf
attribute [local irreducible] keyO in
theorem keys {ξ : Bytes} (h : ξ.length = 32) : Gives echo (Fips.keyGen ξ) (some (pk₀, sk₀)) := by rw [← key h]; exact gives_keyGen echo ξ
theorem verifies {M : Bytes} (hM : M ≠ []) : Gives echo (Fips.verify pk₀ M first.sig) (some true) :=
  fips_correct echo (same 32) pk₀ sk₀ M [] _ (keys rfl) (signs hM _)
theorem pk_some : pk₀ ≠ [] := fun e => by
  have := congrArg List.length e
  rw [pk₀, pkOf, Sig.Codec.length_pkEncode] at this; cases this
end MlDsa.Witness
