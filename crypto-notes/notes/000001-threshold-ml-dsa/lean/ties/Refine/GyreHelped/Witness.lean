import Refine.GyreHelped.Proof.Sign
import Refine.GyreHelped.Proof.Exists
import Refine.GyreHelped.Proof.Hash
import Refine.GyreHelped.Witness.Encodings
import Fips204.Main
import Fips204.Witness.Main
/-! # The premises can be met, and a signer answers -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

/-- The lock field has `q^11` elements. -/
theorem lock_card : Fintype.card lock.F = q ^ 11 := card_F11
/-- A machine with words of 64 bits is wide. -/
theorem wide (h : System.Platform.numBits = 64) : Wide := ⟨by simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]⟩

/-- ExpandA ends within its bound on the seed of a published key. -/
theorem expands : ∃ (rho : Rho) (A : _), Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (ofFn rho) = some A := by
  obtain ⟨pk, sk, e, -⟩ := Fips204.Witness.keyGens.2.1
  replace e := (Fips204.Main.monotone _ _ _ [] [] [] []).1 _ Mldsa.used (by simp [Fips204.Bound.Le, Fips204.Bound.least, Mldsa.used]) _ e
  simp only [Fips204.keyGen, Fips204.keyGenInternal] at e
  obtain ⟨A, hA, -⟩ := Option.bind_eq_some_iff.1 e
  refine ⟨_, A, (congrArg _ (ofFn_fix 32 _ ?_)).trans hA⟩
  simp only [Fips204.part, Fips204.Xof.h, List.length_take, List.length_drop, List.length_ofFn]
  rfl

/-- Each setting whose matrix ExpandA gives, with a digest of 64 bytes, is held by the value that `Public.new` makes. -/
theorem exists_public [Wide] (P : Setting) (hk : P.kid.length = 64)
    (hA : ∃ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (ofFn P.a.1), Fips204.toMat A = P.a.2) : ∃ p, IsPublic p P := by
  obtain ⟨A, hA, eA⟩ := hA
  have h1 := P.signers
  have h2 := P.helpers
  obtain ⟨rho, e0⟩ := exists_array 32#usize (b := ofFn P.a.1) (by simp only [List.length_ofFn]; rfl)
  obtain ⟨t, e1⟩ := exists_words (small_ofFn P.t (by norm_num))
  obtain ⟨kid, e2⟩ := exists_array 64#usize hk
  obtain ⟨s, e3⟩ := exists_map (f := fun a : Usize => a.val) (l := [P.N, P.T, P.m, P.h, P.k, P.level]) (by simp [Small])
    fun y hy => exists_usize (by simp at hy; omega)
  obtain ⟨sh, e4⟩ : ∃ sh : Array Usize 6#usize, nats sh.val = [P.N, P.T, P.m, P.h, P.k, P.level] :=
    ⟨.from s.val (by simpa using congrArg List.length e3), by rw [Array.from_val]; exact e3⟩
  obtain ⟨r, -, hr⟩ := WP.spec_imp_exists (makesPublic rho t.deref kid sh)
  cases r with
  | none => exact absurd ⟨P, e0, by rwa [deref_val], e4, by rw [Option.mem_def.1 hA]; rfl⟩ hr
  | some p =>
    obtain ⟨P', hp, f0, f1, f2, f3⟩ := hr
    have g0 : P'.a.1 = P.a.1 := List.ofFn_injective (by rw [← hp.rho, f0, e0])
    obtain ⟨A', hA', -, eA'⟩ := hp.matrix
    rw [g0, Option.mem_def.1 hA, Option.mem_def, Option.some.injEq] at hA'
    have g1 : P'.a = P.a := Prod.ext g0 (by rw [← eA', ← hA', eA])
    have g2 : P'.t = P.t := List.ofFn_injective (hp.t.right_unique (by rwa [f1, deref_val]))
    have g3 : P'.kid = P.kid := by rw [← hp.kid, f2, e2]
    have g4 := hp.shape
    rw [← f3, e4] at g4
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := P
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := P'
    simp only [List.cons.injEq, and_true] at g1 g2 g3 g4
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := g4
    subst g1 g2 g3
    exact ⟨p, hp⟩

/-- Two holders who both sign, three helpers of whom one may be corrupt, and one lane. -/
abbrev least (a : Rho × Mat) : Setting := ⟨a, 0, List.replicate 64 0, 2, 2, 3, 1, 1, 1, by simp, by decide, by decide⟩
/-- A request for the first group, to both holders and from all helpers. -/
def asked : Request := ⟨[0], [0, 1], [List.replicate 64 0, List.replicate 64 1], 1, [0, 1, 2]⟩
theorem asked_fits : asked.Fits := by simp [asked, Request.Fits]
theorem asked_rules (a) : asked.Rules (least a) := by
  have v : (0 : Fq).val = 0 ∧ (1 : Fq).val = 1 ∧ (2 : Fq).val = 2 := ⟨rfl, rfl, rfl⟩
  have n (x y : Fq) (h : x.val ≠ y.val) : x ≠ y := fun e => h (e ▸ rfl)
  simp [Request.Rules, asked, v, n 0 1 (by simp [v]), n 0 2 (by simp [v]), n 1 2 (by simp [v])]

/-- **All premises hold together**, for any oracles, and the translated signer answers a request of round 1 with its share of `Ē`
under its pad. -/
theorem together [Wide] (O : Oracles) : ∃ (P : Setting) (p : key.Public) (r : Request) (sender : Sender P) (h : Handed P)
    (signer : Signer P) (session : Session P), (P.N, P.T, P.m, P.h, P.k, P.level) = (2, 2, 3, 1, 1, 1) ∧ Plays O.ext O ∧ IsPublic p P ∧
    r.Fits ∧ r.Rules P ∧ (∃ x, IsRequest x r) ∧ sender.groups ≠ [] ∧ (∃ x, IsSender x sender) ∧ (∃ x, IsHanded x h) ∧
    session.psi.isSome ∧ (∃ x, IsSession x session) ∧
    ∃ x a, IsSigner O x signer ∧ signer.held = [(a, .held)] ∧ ∃ (msg b : Slice U8) (v : alloc.vec.Vec U8) (x' : sign.Signer),
      @sign.Signer.round1 O.ext x p msg b = ok (.Ok v, x') ∧
      bytes v.val = wire (ofFn (send1 a.share fun c => signer.key.pad O a.S (firstLink O a.id (bytes msg.val)) c)) := by
  obtain ⟨rho, A, hA⟩ := expands
  let P := least (rho, Fips204.toMat A)
  obtain ⟨p, hp⟩ := exists_public P rfl ⟨A, hA, rfl⟩
  let z : Bytes := List.replicate 32 0
  let a : Attempt P := ⟨0, [0, 1], 0, 0⟩
  have ha : a.Formed := ⟨show ([0, 1] : List (Fin 2)).Nodup by decide, rfl, fun _ => show (0 : Fq).val < 1024 by decide⟩
  let s : Signer P := ⟨⟨0, 0, 0, 0, fun _ => z, fun _ => z⟩, [List.replicate 64 0], [(a, .held)], 0⟩
  obtain ⟨x, hx⟩ := exists_signer O s (fun _ => rfl) (fun _ => rfl) (by simp [s, Small])
    ⟨by simp [s, Small], by simpa [s, a] using ha⟩ (by simp [s])
  have small : Small (request1 (a.id, [])) := by simp [Small, request1, Name.bytes_length]
  obtain ⟨msg, hm⟩ := exists_slice (b := []) (by simp [Small])
  obtain ⟨b, hb⟩ := exists_slice small
  have run := ((((@signs _ O.ext O P p (plays_ext O) hp).2 x s hx).2.2.2 b (by rwa [Small, ← bytes_length, hb])).2.1 msg)
  have step : (s.round1 O (bytes msg.val) (bytes b.val)).1 =
      .ok (wire (ofFn (send1 a.share fun c => s.key.pad O a.S (firstLink O a.id []) c))) := by
    rw [hm, hb, Signer.round1, read_enc fun _ e => request1_injective e]
    have place : s.place a.id = 0 := by rw [Signer.place, List.findIdx_cons, decide_eq_true rfl, if_pos rfl]
    simp only [ne_eq, not_true_eq_false, if_false, place]
    rfl
  obtain ⟨⟨r, x'⟩, e, g, -⟩ := WP.spec_imp_exists run
  rw [step] at g
  refine ⟨P, p, asked, ⟨⟨0, 0, fun _ => z, fun _ => z⟩, List.replicate 64 0, [(⟨0, 0, 0, 0, fun _ => (false, 0)⟩, false)], P.kid⟩,
    ⟨0, asked, fun _ _ => (false, 0), fun _ _ => 0, [[], []]⟩, s,
    ⟨a, List.replicate 64 0, List.replicate 64 0, some 0, some 0⟩, rfl, plays_ext O, hp, asked_fits, asked_rules _,
    exists_request _ asked_fits, by simp, exists_sender _ (fun _ => rfl) (fun _ => rfl) rfl (by simp [Small]) rfl,
    exists_handed _ asked_fits (asked_rules _) (by simp [Small]), rfl, exists_session _ ha rfl rfl (by simp), x, a, hx, rfl, msg, b, ?_⟩
  cases r with
  | Ok v => exact ⟨v, x', e, hm ▸ g⟩
  | Err _ => exact g.elim
end Refine.GyreHelped.Witness
