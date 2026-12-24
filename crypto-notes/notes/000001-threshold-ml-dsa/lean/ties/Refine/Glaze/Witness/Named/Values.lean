import Refine.Glaze.Witness.Named.File
import Refine.Glaze.Statement.Values
/-! # The hashes from the zero file to the challenge of the link, at row 1 -/
noncomputable section
namespace Refine.Glaze.Witness.Named
open Rust Fips204.Keccak Fips204.Twin
open Common (Bytes)
open Mldsa (read)

set_option maxRecDepth 100000
set_option Elab.async false
theorem soak_long (S T k : ℕ) (h : S / (256 ^ 136) ^ 2 = 0) : soakN 136 (2 + k + 1) (S + (256 ^ 136) ^ (2 + k) * T) 0 =
    soakN 136 1 T (soakN 136 k 0 (soakN 136 2 S 0)) := by
  have p : 0 < 256 ^ 136 := by positivity
  rw [soak_add (2 + k) 1, soak_add 2 k]
  generalize 256 ^ 136 = B at h p
  have s := (Nat.div_eq_zero_iff_lt (by positivity)).1 h
  have s' := s.trans_le (Nat.pow_le_pow_right p (Nat.le_add_right 2 k))
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt s', zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s', h,
    Nat.mod_eq_of_lt s]
theorem spins {k : ℕ} (hk : k = 4551) : soakN 136 k 0 s0 = soakN 136 51 0 s9 :=
  have two {a b n s t : ℕ} (h : soakN 136 500 0 n = s) (e : a = 500 + b) (r : soakN 136 b 0 s = t) : soakN 136 a 0 n = t := by
    rw [e, soak_zero h, r]
  two spin0 hk (b := 4051) (two spin1 (b := 3551) rfl (two spin2 (b := 3051) rfl (two spin3 (b := 2551) rfl (two spin4 (b := 2051) rfl
    (two spin5 (b := 1551) rfl (two spin6 (b := 1051) rfl (two spin7 (b := 551) rfl (two spin8 (b := 51) rfl rfl))))))))
theorem basis_zero {n : ℕ} (hn : n = 619072) : Centred.basis (.replicate 32 0) (.replicate n 0) = le 64 bd := by
  have e : headOf "glaze/basis" ++ strings [.replicate 32 0, .replicate n 0] = front ++ (.replicate n 0 ++ []) := by
    simp only [strings, front, List.flatMap_cons, List.flatMap_nil, encodeString, List.length_replicate, List.append_assoc,
      show 8 * n = 4952576 by omega]
  refine read_val 1 ⟨by decide +kernel, by omega, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 4551 := ⟨_, rfl⟩
  suffices ∀ F, (soakN 136 2 (num F) 0 = s0 ∧ num F / (256 ^ 136) ^ 2 = 0 ∧ len F = 175) →
      Fips204.Twin.stream 136 4 (F ++ (.replicate n 0 ++ [])) 1 / 256 ^ 0 % 256 ^ 64 = bd by rewrite [e]; exact this _ start
  intro F start
  rw [stream_num, (number_zeros ..).1, (number_zeros ..).2, start.2.2, show num [] = 0 from rfl, show len [] = 0 from rfl, mul_zero,
    Nat.add_zero (num F), show (175 + n + 0) / 136 = 2 + k by omega, show 136 - (175 + n + 0) % 136 - 1 = 96 by omega,
    show 175 + n + 0 = 136 * (2 + k) + 39 by omega, pow_add, pow_mul, mul_assoc, soak_long _ _ _ start.2.1, start.1, spins hk,
    pow_zero, Nat.div_one, show ∀ n, out 136 (1 - 1) n = n from fun _ => rfl]
  exact last

def record : Bytes := ([1, 65, 7200, 1475, 5, 7, 5, 11, 112500, 24000, 45000, 798, 1751, 11, 6, 4038, 6, 61183, 1893991312, 1041577954635,
  10320846189460] : List ℤ).flatMap (Centred.word 8)
def tag : Bytes := le 1 1 ++ le 64 322789045820156582405950912481439129855259233821551428016313012699622497611870841477357947075963422084288460206102284650107314543308908676248660704753340
def tr : Bytes := le 64 2535798117933025369678115539460355663081077852115177983964340413483654351163170572936976032038762318322994752519122059565790938724396196497209045343934944
def salt : Bytes := le 24 4670336109580231968897971127330128188356942597770544713850
def secret (i : ℕ) : Bytes := le 32 (if i = 0 then 5303511827711286255687003353379679368612130821345655145118343091352288181469 else 0)
def leaf : Bytes := le 48 26832372962085263116992308646663147008393523078059169134777946390622958479640185560108198403725058710350690734745569 ++ .replicate 16 0
def roots (i : ℕ) : Bytes := le 64 (if i = 0 then 8414910224207801084861322940018595682019524276060740199607768290788046205240769189260061208431924147603501070589399437532357007494317621063300895180191075 else 0)
def commit (i : ℕ) : Bytes := le 64 [12849431645840644474762351670443378355580737327489598512546681116447162730217582020581198707080357671140335295156027708058036364010321981138963509115532167,
  409546020348265416222109688581573401606595894724863612655662146943466346041636668887709318096533212316588692347844875632492577000167650974009998999331560,
  4449013839548335420139127561513652023855273594486018655581305283010541248676967078172970375766847742656457998421991233630615354380873118179240884387472568,
  4146029204926670760128658241653183012427432645718552443607944480611417365103220343791916187946197298067413902388966325785129104212978913340422513520060544,
  7636529060065555954581486076349169448035380738907166409443938575862936700071038882537126762589910441241789885367420938512620730797282445604049942733813795][i]!
def seed : Bytes := le 64 1194284697912691596539503749043177824872613437775076863200777776982565578677521343251994919725694383684015162197104270103078624951985900828699118397159065
theorem tag_eq : le 1 1 ++ digest cshake "glaze/steer-name" [record, le 64 bd, .replicate 64 0] = tag :=
  congrArg _ (read_val 1 (by rewrite [headOf, strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel))
theorem tr_eq : Fips204.real.h (.replicate 1952 0) 64 = tr := by
  rw [h_eq _ 1 _ (by omega)]
  exact (le_mod 64 _).symm.trans (congrArg _ (by decide +kernel))
theorem salt_eq : read flow 6216 24 = salt := by
  unfold flow Glaze.stream; exact read_val 47 (by rewrite [headOf, strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel)
theorem secret_eq : read flow 6240 32 = secret 0 := by
  unfold flow Glaze.stream; exact read_val 47 (by rewrite [headOf, strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel)
theorem leaf_eq : Argument.leafDigest cshake Argument.level192 (context (.replicate 32 0) 0 0) 0 (.replicate 1035 0) salt = leaf := by
  have z (n : ℕ) : Argument.elements (.replicate n 0) = .replicate (8 * n) 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, Argument.elements, List.flatMap_cons, ← Argument.elements, ih, Nat.mul_succ, add_comm, List.replicate_add]
      rfl
  refine congrArg (· ++ _) (read_val 1 ⟨by decide +kernel, by decide, ?_⟩)
  have re (a b c : Bytes) (n : ℕ) : a ++ (b ++ .replicate n 0 ++ c) = a ++ b ++ (.replicate n 0 ++ c) := by simp only [List.append_assoc]
  rewrite [z, List.length_replicate, re, stream_num, (number_zeros ..).1, (number_zeros ..).2,
    headOf, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]
  decide +kernel
theorem root_eq : node cshake (.replicate 64 0) leaf = roots 0 := read_val 1 (by
  rewrite [headOf, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel)
theorem commit_eq : ∀ i < 5, digest cshake "glaze/toss-commit" [.replicate 32 0, two i, secret i] = commit i := by
  intro i hi
  interval_cases i <;> exact read_val 1 (by rewrite [headOf, strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel)
theorem seed_eq : digest cshake "glaze/toss" (tr :: [tag] ++ [.replicate 32 0] ++
    (List.range 5).flatMap fun i => [two i, roots i, commit i, secret i]) = seed := read_val 1 (by rewrite [headOf, strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel)
theorem link_ends : ∃ x, linkChallenge cshake seed = some x := by
  have one (i v : ℕ) (h : read (stream cshake "glaze/link" [seed]) i 8 = le 8 v) (hv : v < 2 ^ 64 - 2 ^ 64 % Moulin.P) :
      below Moulin.P (stream cshake "glaze/link" [seed]) i = some (v % Moulin.P, i + 8) :=
    firstKept_first (by rw [h, number_le, Nat.mod_eq_of_lt (hv.trans_le (by norm_num)), if_pos hv])
  have e0 := one 0 11028783070881725898 (read_val 1 (by rewrite [headOf, strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel)) (by decide)
  have e1 := one 8 7629701528929203514 (read_val 1 (by rewrite [headOf, strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel)) (by decide)
  have e2 := one 16 4151578835606082980 (read_val 1 (by rewrite [headOf, strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel)) (by decide)
  have e3 := one 24 493685918965885591 (read_val 1 (by rewrite [headOf, strings, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel)) (by decide)
  simp only [linkChallenge, drawF, draws, Option.bind_eq_bind, Option.bind_some, e0, e1, e2, e3, Option.map_some, Option.pure_def, zero_add,
    Nat.reduceAdd]
  exact ⟨_, rfl⟩

end Refine.Glaze.Witness.Named
