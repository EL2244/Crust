import Refine.Glaze.Statement.Parts.Tables
import Refine.Glaze.Proof.Steer
import Refine.Glaze.Proof.Pack
import Fips204.Witness.Keccak
/-! # A pick and a signature on zero cells -/
noncomputable section
namespace Refine.Glaze
open Rust Fips204 Fips204.Twin Steering Classical
open Common (Bytes Fq q)
open Mldsa (par used ballLoop intProduct)
namespace Witness.Pick

def ct : Bytes := integerToBytes 28150385496754264644635296110638072027944916451903433959572717251113295713538342558109597805745256413810457386673133 48
def digit (i : ℕ) : ℤ := (1954486975464607074890183550501352535337499688998050848686671457882767947586800998478475857502676207658954828860340785819754374945616160136180858847778133 / 4 ^ i % 4 : ℕ) - 1
theorem hashed : real.h (List.replicate 64 0 ++ w1Encode (par .MlDsa65) (.replicate _ (.replicate _ 0))) 48 = ct := by
  have : List.replicate 64 0 ++ w1Encode (par .MlDsa65) (.replicate _ (.replicate _ 0)) = List.replicate 832 0 := by
    rewrite [Fips204.w1Encode_fun, Fips204.simpleBitPack_fun, Fips204.bitsToBytes_fun, Fips204.bitsToInteger_fun, Fips204.integerToBits_fun]
    decide +kernel
  rw [this, h_eq _ 1 _ (by omega)]; decide +kernel
theorem ball : (ballLoop real used 49 ct).1 = .ofFn fun i => digit i := by
  have a : hN ct 2 % 256 ^ 256 = 14367809196527429350910069482589330437033677963822707699122401687611797653184544601124717734362973302477478904139869870094158834427584393465578824713794420652686110270706263402340079442015958320249110965309057587891722681803738756288455834078584745221057989058199733109295137013479856520190482977990366161647797717298249758290874209626327260771586337458360866122391589791786081045770075630185680805890353121440467210331705763463841211872685786321171826550930282949370761833591066112357906123299868845280698585823647428195932929501608591486648438246089831788768011523823525277942705130715045695615920005287810029963187 := by decide +kernel
  have b (n : ℕ) (h : n ≤ 256) : real.h ct n = integerToBytes 14367809196527429350910069482589330437033677963822707699122401687611797653184544601124717734362973302477478904139869870094158834427584393465578824713794420652686110270706263402340079442015958320249110965309057587891722681803738756288455834078584745221057989058199733109295137013479856520190482977990366161647797717298249758290874209626327260771586337458360866122391589791786081045770075630185680805890353121440467210331705763463841211872685786321171826550930282949370761833591066112357906123299868845280698585823647428195932929501608591486648438246089831788768011523823525277942705130715045695615920005287810029963187 n := by
    rw [h_eq _ 2 _ (by omega), ← a]
    refine List.ext_getElem (by simp [integerToBytes]) fun i hi _ => Fin.ext ?_
    have : i < 256 := by simp [integerToBytes] at hi; omega
    simp only [integerToBytes, List.getElem_map, List.getElem_range, Fin.val_ofNat]
    rw [show 256 ^ 256 = 256 ^ i * 256 ^ (256 - i) by rw [← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
  unfold ballLoop
  rw [b 8 (by omega), show used.ball = 256 from rfl, b 256 le_rfl]
  refine Vector.toList_inj.1 ?_
  decide +kernel
theorem spread : 10 ^ 4 * (∑ k : Fin 256, (∑ e : Fin 256, (let a (i : Fin 256) := if i.val = 0 then digit 0 else -digit (256 - i.val)
    if e ≤ k then a (k - e) else -a (k - e)) * digit e) ^ 2 - 49 ^ 2) ≤ 4476 ^ 2 := by decide +kernel
theorem admits_of (S : Steering.Key) (g : ℕ → ℤ) (h : 10 ^ 4 * (∑ k : Fin 256, (∑ e : Fin 256,
    (let a (i : Fin 256) := if i.val = 0 then g 0 else -g (256 - i.val)
    if e ≤ k then a (k - e) else -a (k - e)) * g e) ^ 2 - S.P.tau ^ 2) ≤ S.spread ^ 2) : Admits S (.ofFn fun i => g i) := by
  have e (i : Fin 256) : (adjoint (.ofFn fun i => g i))[i] = if i.val = 0 then g 0 else -g (256 - i.val) := by
    rw [adjoint, Fin.getElem_fin, Vector.getElem_ofFn]
    dsimp only
    split
    · simp
    · rw [getElem!_pos _ _ (by omega), Vector.getElem_ofFn]
  unfold Admits
  rw [Steer.sum_toList]
  simpa only [intProduct, e, Fin.getElem_fin, Vector.getElem_ofFn] using h

abbrev zero : Rq := .replicate 256 0
theorem intt_zero : intt zero = zero := by
  have e : ntt zero = zero := get_ext (by rw [ntt_get]; funext i; simp [Ntt.ntt, Vector.get])
  have := intt_ntt zero; rwa [e] at this
theorem zeros (n i : ℕ) : (List.replicate n 0)[i]! = 0 := by
  by_cases h : i < n
  · rw [getElem!_pos _ _ (by simpa using h), List.getElem_replicate]
  · exact getElem!_neg _ _ (by simpa using h)
theorem signed (P : Params) (pk : Bytes) (t : (pkDecode P pk).2 = .replicate _ (.replicate _ 0)) (hb : highBits P 0 = 0)
    (room : 1 < P.gamma1 - P.beta) (pick : Pick) (hf : ∀ u ∈ pick.first, ∀ i : ℕ, u[i]! = 0) (h : ∀ r < P.k, pick.w1[r]! = .replicate _ 0) :
    (combine P (.replicate _ (.replicate _ zero)) pk none pick (.replicate 5 (pack 23 (.replicate (P.l * 256) 0)))).isSome := by
  have u : unpack 23 (P.l * 256) (pack 23 (.replicate (P.l * 256) 0)) = some (.replicate (P.l * 256) 0) := by
    have := unpack_pack 23 (.replicate (P.l * 256) 0) (by simp)
    rwa [List.length_replicate] at this
  have m : (List.replicate 5 (pack 23 (.replicate (P.l * 256) 0))).mapM (unpack 23 (P.l * 256)) =
      some (.replicate 5 (.replicate (P.l * 256) 0)) := by simp [List.replicate, u]
  have a (y c) : approximation P (.replicate _ (.replicate _ zero)) y c (.replicate _ (.replicate _ 0)) = .replicate _ zero := by
    ext r hr i hi
    simp [approximation, Fips204.sub, matrixVector, untransform, intt_zero, ringProduct, modq, toRq]
  have w : (Vector.ofFn fun r : Fin P.k => pick.w1[r.val]!) = .replicate _ (.replicate _ 0) := by
    ext1 r hr; rw [Vector.getElem_ofFn, Vector.getElem_replicate]; exact h r hr
  have hint : hintFor P (.replicate _ (.replicate _ 0)) (.replicate _ zero) = .replicate P.k (.replicate _ false) := by
    ext r hr i hi; simp [hintFor, hb]
  unfold combine
  rw [m, Option.bind_eq_bind, Option.bind_some, guard, if_pos (by simp)]
  show (Mldsa.assembleOn _ _ _ _ _ _ _).isSome
  unfold Mldsa.assembleOn
  rw [t, a, w]
  dsimp only
  rw [hint, if_pos]
  · rfl
  refine ⟨?_, ?_, by simp [weight, Vector.count_replicate]⟩
  · ext r hr i hi; simp [useHint]; exact (Fips204.highBits_form _ _).symm.trans hb
  · refine ((norm_le _ 1).2 fun j i => ?_).trans_lt room
    simp only [centre, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn, List.map_replicate, zeros, Option.elim]
    unfold Pick.shift
    split
    · rw [hf _ ‹_›]; decide +kernel
    · rw [offset]; split_ifs <;> decide +kernel
end Witness.Pick
open Witness.Pick

theorem picked : Picked := by
  let P := par .MlDsa65
  let A : Vector (Vector Rq P.l) P.k := .replicate _ (.replicate _ zero)
  let S := Steering.keyOf .MlDsa65 A [] 20250 8184
  refine ⟨A, [], pkEncode P (.replicate 32 0) (.replicate _ (.replicate _ 0)), .replicate 64 0, .replicate (S.P.k * 256) 0,
    .replicate 5 (pack 23 (.replicate (P.l * 256) 0)), List.length_replicate, ?_⟩
  have col (s r i) : S.col s r i = 0 := by
    show (((intt (A[r]!)[s]!)[i]!).val : ℤ) = 0
    have d (n : ℕ) {α : Type} [Inhabited α] (x : α) (e : x = default) (j : ℕ) : (Vector.replicate n x)[j]! = x := by
      by_cases j < n <;> simp [*]
    have : (A[r]!)[s]! = zero := (congrArg (·[s]!) (d _ (Vector.replicate P.l zero) rfl r)).trans (d _ zero rfl s)
    rw [this, intt_zero, d _ (0 : Fq) rfl]; rfl
  have mv (o k i) : moved S (image S (.replicate (S.P.k * 256) 0) 5) o k i = 20460 := by
    have c : S.cell = 8184 := rfl
    simp only [moved, turn, col, image, zeros, c, neg_zero, ite_self, mul_zero]
    decide +kernel
  have hi : (decompose S.P ((20460 : ℤ) : Fq)).1 = 0 := by decide +kernel
  rw [Steer.steer_eq S _ _ _ List.length_replicate rfl]
  simp only [mv, hi, zeros]
  generalize best S _ = o
  generalize (fun _ _ => (decompose S.P ((20460 : ℤ) : Fq)).2) = lo
  generalize hmu : List.replicate 64 (0 : Fin 256) = mu
  have w : w1 S (fun _ _ => 0) lo 0 = .replicate _ (.replicate _ 0) := by
    ext k hk i hi; simp [w1, move]
  have c : challenge S (commitment S mu (w1 S (fun _ _ => 0) lo 0)) = .ofFn fun i => digit i := by
    rw [w, challenge, commitment, List.take_left' (h_length _ _), ← hmu]
    have e : w1Encode S.P (.replicate _ (.replicate _ 0)) = w1Encode (par .MlDsa65) (.replicate _ (.replicate _ 0)) := rfl
    rw [e, show S.P.tau = 49 from rfl, show S.P.lambda / 4 = 48 by decide, hashed, ball]
  have first (n) : (Steer.passing S (fun _ _ => 0) lo mu (n + 1)).head? = some 0 := by
    rw [Steer.passing, List.range_succ_eq_map, List.filter_cons_of_pos (by rw [c]; exact decide_eq_true (admits_of S digit spread))]; rfl
  rw [if_pos trivial, first 63]
  refine ⟨_, rfl, signed P _ (by rw [(Steer.pk_back P _ List.length_replicate _ (by simp)).1]) (by decide +kernel) (by decide) _ nofun fun r hr => ?_⟩
  simp only [Steer.pickAt, w]
  rw [getElem!_pos _ _ (Vector.length_toList.symm ▸ hr)]; simp

end Refine.Glaze
