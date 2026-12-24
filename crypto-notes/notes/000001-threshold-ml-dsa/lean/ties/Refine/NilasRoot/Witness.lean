import Refine.NilasRoot.Main
import Refine.Nilas.Witness
/-!
# The premises of the tie can be met

Under oracles that take every vouch, the crate makes an approver from a list of two parties and an anchor from another key,
the model's test passes a certificate, and the approver forms both strings for it.
-/
noncomputable section
namespace Refine.NilasRoot
open Aeneas Aeneas.Std Result Common Rust nilas nilas_root Refine.Nilas Classical

/-- **A certificate passes** the model's test, for a list that some Rust value holds. -/
def Passes : Prop := ∃ O P L v c, ListHolds O 65 L v ∧ L.keys.Nodup ∧ P.T = L.t ∧ (tested O 65 P L c).isSome
/-- **An anchor** holds one of the model. -/
def Anchored : Prop := ∃ a m, HoldsAnchor a m
/-- **An honest approval.** The calls of the crate return an approver, an anchor and both strings. -/
def Approved : Prop := ∃ (X : nilas_root.Ext) (O : Oracles) (x key c : Slice U8) (p : Policy) (a : Approver)
  (root : x509.Anchor) (s t : alloc.vec.Vec U8), Runs X.toExt O ∧ @Approver.new X x p = ok (.Ok a) ∧
  @x509.Anchor.new X .MlDsa65 key = ok (.Ok root) ∧ @Approver.plain X a c 0#u64 = ok (.Ok s) ∧
  @Approver.x509 X a root c 0#u64 = ok (.Ok t)
def Witnesses : Prop := Passes ∧ Anchored ∧ Approved

namespace Witness
open Refine.Nilas.Witness

/-- Oracles that take every signature. -/
def yes : Oracles := { realOracles [] with keygen := fun _ _ => none, sign := fun _ _ _ _ => none, verify := fun _ _ _ _ => true }
theorem yes_runs : Runs (calls yes) yes := calls_run yes ⟨fun _ _ => nofun, fun _ _ _ _ => nofun⟩
/-- A certificate of the signers 1 and 2, in which all other bytes are zero. -/
def cert : Bytes := 2 :: 1 :: 2 :: .replicate 8587 0
theorem cert_length : cert.length = 8590 := by simp only [cert, List.length_cons, List.length_replicate]
theorem cert_drop (k : ℕ) : cert.drop (k + 3) = .replicate (8587 - k) 0 := by
  simp only [cert, List.drop_succ_cons, List.drop_replicate]
theorem cert_end : termsEnd cert 1955 = 1972 := by
  rw [termsEnd, List.getD_eq_getElem?_getD, show cert[1955 + 16]? = (cert.drop (1968 + 3))[0]? by rw [List.getElem?_drop],
    cert_drop, List.getElem?_replicate]
  rfl
theorem cert_terms : termsAt cert 1955 = ⟨0, 0, []⟩ := by
  have z : ∀ n, number ((List.replicate n 0).take 8) = 0 := fun n => by rw [List.take_replicate]; exact number_zeros [] _
  rw [termsAt, cert_end, cert_drop 1952, cert_drop 1960, z, z]
  rfl

theorem cert_passes {P : Nilas.Params} {L : Nilas.Committee Bytes} (hL : L.Ok) (h2 : L.t = 2) (hT : P.T = 2) :
    ∃ f, tested yes 65 P L cert = some f ∧ f.terms = ⟨0, 0, []⟩ ∧ f.rho 0 = 0 := by
  simp only [tested, vouchedOf, termsOf_drop, h2, Nat.reduceAdd, cert_length, cert_end, cert_terms]
  rw [if_pos ⟨by omega, rfl⟩, if_neg (by omega), Option.bind_some, if_pos (by simp [sigLen]), Option.bind_some]
  have t := test_cases (O := yes) (set := 65) (P := P) ⟨L, ((cert.drop 1).take 2).map Fin.val, fix 32 ((cert.drop 3).take 1952),
    fun i => .ofNat 1024 (field 10 (((cert.drop 3).take 1952).drop 32) i), ⟨0, 0, []⟩,
    (List.range 2).map fun j => (cert.drop (1955 + (1972 - 1955) + sigLen 65 * j)).take (sigLen 65)⟩ hL (h2.trans hT.symm)
    hT.symm hT.symm
  dsimp only at t ⊢
  split at t
  · exact ⟨_, ‹_›, t.2.2.2.2.2.2, by rw [t.2.2.2.2.1, cert_drop 0]; rfl⟩
  · have := hL.2.1
    obtain ⟨j, -, n⟩ := t (show Rising L.n [1, 2] from ⟨by simp, by simp; omega⟩) ⟨le_rfl, Nat.zero_le _, by simp⟩
    cases n

theorem approved (h : Claim) : Witnesses := by
  have big := max_ge
  obtain ⟨hs, -, hw, ha⟩ := h.2 yes
  let X : nilas_root.Ext := { toExt := calls yes }
  let x := (vecOf pairBytes).deref
  let c := (vecOf cert).deref
  let key := (vecOf (.replicate 1952 1)).deref
  have ex : bytes x.val = pairBytes := by rw [deref_val, vecOf_bytes (by rw [pairBytes_length]; omega)]
  have ec : bytes c.val = cert := by rw [deref_val, vecOf_bytes (by rw [cert_length]; omega)]
  have eo : bytes key.val = .replicate 1952 1 := by rw [deref_val, vecOf_bytes (by rw [List.length_replicate]; omega)]
  have ek : key.val.length = 1952 := by rw [← bytes_length, eo, List.length_replicate]
  obtain ⟨ra, e1, h1⟩ := WP.spec_imp_exists (hs X x ⟨0#u64, 0#u64, .new U8⟩ yes_runs)
  obtain ⟨rr, e2, h2⟩ := WP.spec_imp_exists (hw.1.1 X .MlDsa65 key yes_runs)
  rw [ex] at h1
  rcases ra with a | k
  swap
  · exact absurd pair_facts.2.1 h1.2
  rcases rr with root | k
  swap
  · exact absurd ek h2.2
  obtain ⟨-, hv, hp⟩ := h1
  rw [pair_facts.2.2] at hv
  obtain ⟨-, hk, m, hm, -⟩ := h2
  let P : Nilas.Params := paramsOf firstRow 2 (PMF.pure 0) (PMF.pure 0)
  obtain ⟨f, hf, hτ, hρ⟩ := cert_passes (P := P) hv.1 rfl rfl
  have := ha _ P _ X a c 0#u64 yes_runs hv (two_keys 1951) rfl (by rw [← bytes_length, ec, cert_length]; omega)
  have al : Allows a.policy f.terms (0#u64).val := by rw [hp, hτ]; simp [Allows]
  dsimp only at this hf
  rw [ec, hf] at this
  simp only [if_pos al] at this
  obtain ⟨_, e3, s, rfl, -⟩ := WP.spec_imp_exists this.1
  have w := this.2 root m hm
  have other : ¬ keyBytes f = bytes root.key.val := fun c => by
    rw [hk, eo] at c
    have := congrArg (·.head?) c
    simp [keyBytes, PK.encode_form, List.ofFn_succ, List.head?_replicate, hρ] at this
  simp only [if_neg other] at w
  rw [_root_.NilasRoot.X509.string, if_pos (by rw [hτ, keyBytes, encode_length]; simp)] at w
  obtain ⟨_, e4, t, rfl, -⟩ := WP.spec_imp_exists w
  exact ⟨⟨yes, P, _, _, cert, hv, two_keys 1951, rfl, by rw [hf]; rfl⟩, ⟨root, m, hm⟩, X, yes, x, key, c, _, a, root, s, t, yes_runs, e1, e2, e3, e4⟩

end Witness

theorem witnesses : Witnesses := Witness.approved refines

end Refine.NilasRoot
