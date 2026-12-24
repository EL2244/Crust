import Sylvanite.Proof.Math.Leak.QSharpKit
import Sylvanite.Proof.Math.Quantum.SharpClaims
/-!
Lemmas for the sharp quantum claims with leakage: bounds on the fresh real game of `T.SL L` for the adversaries `D i`,
and, for suite data, `enc_query`, `spareL` and `covers_query`.
-/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrfL
open Sylvanite.Comp hiding pure
open Quantum hiding hon
open Model Scheme Bridge Suite Suite.QPrf QPrf Leak Setting
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {kept : Kept C N} (κ : T.PrfKit) {M : Reg Bytes} {α : Type} [Nonempty (Fin (C.suite N).P.m)]
  {K b b' cc cv : ℕ} (ho : OuterL L T b) (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv) (hy : KeyHyp L T kept)
  (hX : ∀ u, (κ.X u).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  (eta : (C.suite N).η = Consts.cbdElt (C.suite N).P)

section
variable {D : ℕ → (T.qmodel M).Adv Srv (Srv.Ans Shown) Bool} {qH qL u qU qE qF qV qS qN l g U : ℕ}
  {p x : ℝ≥0∞} (hB : ∀ i, SrvBound (D i) qH (u + 1) qU qE qF qV qS qN)
  (hL : ∀ i, Lite wLite (D i) qL) (hO : ∀ i, OpenedL (u + 1) i (D i))
  (hH : ∀ i, (T.SL L).Hard (D i) (· = true) p)
  (hx : ∀ i, ExtractsK L T (standIn κ.π) (κ.X (u + 1)) (restL L T (D i)) x)
  (wl : qL + 1537 * qE + 4 * qF + 8 * qV + (3 * 2 ^ 10 + 93) * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ l)
  (wg : qH + 2 ^ 42 * (u + 1 + qU) + 2 ^ 10 * (qE + qS) + 2 ^ 4 * (qF + qV) + 2 ^ 9 ≤ g)
  (w : qH + 2 ^ 42 * (u + 1 + qU) + 2 ^ 11 * qE + 2 ^ 4 * (qF + qV) + (2 ^ 40 + 2 ^ 11) * qS
      + 2 ^ 8 * qN + 2 ^ 10 ≤ U)
include ho hB

include wg w in
theorem fresh_sharpL (i) : (T.SL L).fresh.real (D i) true ≤
    Pr ((typK L T).fresh.real (newKeys (u + 1) >>= restL L T (D i))) (· = true) +
      (Numbers.qmade ⟨K, b, b'⟩ qS g U + derived (u + 1) U + derived (u + 1) U) := by
  have a := ((ho.kdf M) (D i) _ _ (hB i).hash (hB i).key (· = true)).2
  have c := (near_fitL (k := ⟨K, b, b'⟩) ho (hB i) wg w (· = true)).1
  refine (pr_true_eq _).ge.trans (a.trans ((add_le_add c (kdf_derived (U := U) (by omega))).trans ?_))
  exact le_of_eq (add_assoc ..)

include h hy hX hL hO hH hx wl wg w

theorem last_le_sharpL : (T.SL L).fresh.real (D (u + 1)) true ≤ (rt (guessed p l) + x) ^ 2 +
    (Numbers.qmade ⟨K, b, b'⟩ qS g U + derived (u + 1) U + derived (u + 1) U) := by
  have := Nat.mul_le_mul_right qS ho.cores.main.2
  exact (fresh_sharpL ho hB wg w _).trans (add_le_add (idle_sharpK (d := standIn κ.π)
    (Pt := κ.points _) h hy (hX _) (κ.phys _) rfl rfl (standIn_decrypts T _) (by omega)
    (lightL (k := ⟨K, b, b'⟩) ho (hB _) (hL _)) (hx _) ((hO _).focused L) (hard_restL L (hB _).key (hH _))) le_rfl)

end

end Sylvanite.Final.QPrfL

namespace Sylvanite.Final.Data
open Nizk Quantum QPrfL

open Hash in
theorem enc_query {St Msg Leaf B} (w : Wire St Msg Leaf) (s n) (i : Fin 2 × Fin B) :
    wordAt (w.enc ⟨.inr (.query s n), i⟩) 0 = tag (w.dom + 6) 0 ∨
      wordAt (w.enc ⟨.inr (.query s n), i⟩) 0 = tag (w.dom + 63) 0 := by
  unfold Wire.enc
  cases y : w.str _
  exacts [.inr (wordAt_zero ..), .inl (w.str_tag y).1]

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes c k))
  {T : Setting C (proofs C.hashes c k)} {setup} (e : T.data setup = D)
  [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {kept} {κ : T.PrfKit} {n b b' cc cv : ℕ}
omit [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] in
theorem spareL {w p v} (s : (C.suite (proofs C.hashes c k)).cl.Spare w p v) :
    SpareL C (proofs C.hashes c k) w p v :=
  ⟨s, fun st K w y r t => s.prove st K w y t r⟩

omit [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] in
/-- When the proof bytes are `Consts.proofBytes h f`, `ofQuery` outweighs `passes g`: a string that encodes a query
stream has the query kind or the unused one. -/
theorem covers_query {h f} (e : T.E = Consts.proofBytes h f) (g) : Outweighs T (passes g) ofQuery := by
  rintro ⟨(q | q | q) | q, i⟩ r
  any_goals exact Nat.zero_le _
  rcases q with q | _ | ⟨s, n⟩
  iterate 2 exact Nat.zero_le _
  refine le_of_le_of_eq (b := 1) (by change (if _ then 1 else 0) ≤ 1; split <;> simp) (if_pos ?_).symm
  have : ∀ E : Consts.ProofBytes (proofs C.hashes c k), E = Consts.proofBytes h f → ∀ i,
      kindOf (E.cl.enc ⟨.inr (.query s n), i⟩) = 0x46 ∨ kindOf (E.cl.enc ⟨.inr (.query s n), i⟩) = 0x7f := by
    rintro _ rfl i
    exact (enc_query (C.clCodec c).toWire s n i).imp
      (fun z => kindOf_eq (i := 0) h.id (by norm_num) (by norm_num) (z.trans (C.tag_dom 0x40 6 0)))
      fun z => kindOf_eq (i := 0) h.id (by norm_num) (by norm_num) (z.trans (C.tag_dom 0x40 63 0))
  exact this _ e i

end Sylvanite.Final.Data
