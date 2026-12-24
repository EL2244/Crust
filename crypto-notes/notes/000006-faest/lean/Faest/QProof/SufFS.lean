import Faest.QProof.SufFSD
import Faest.QProof.RecG
import Faest.QProof.SufDup
/-! Soundness for strong forgeries. -/
namespace Faest
open Prog Ctx

theorem sf_split4 {m d : Nat} {α : Type} (p : QProg (RO m) m d α) {f g h i j : α → QProg (RO m) m d Bool}
    (hk : ∀ H a ψ, (f a).run H ψ b2r ≤
      (g a).run H ψ b2r + (h a).run H ψ b2r + (i a).run H ψ b2r + (j a).run H ψ b2r) :
    probQROM (p.bind f) ≤ probQROM (p.bind g) + probQROM (p.bind h) + probQROM (p.bind i) + probQROM (p.bind j) := by
  obtain ⟨n1, w1⟩ := probQROM_large (p.bind f)
  obtain ⟨n2, w2⟩ := probQROM_large (p.bind g)
  obtain ⟨n3, w3⟩ := probQROM_large (p.bind h)
  obtain ⟨n4, w4⟩ := probQROM_large (p.bind i)
  obtain ⟨n5, w5⟩ := probQROM_large (p.bind j)
  obtain ⟨L, _, hL⟩ := exists_covers (n1 + n2 + n3 + n4 + n5)
  rw [w1 L (hL.mono (by omega)), w2 L (hL.mono (by omega)), w3 L (hL.mono (by omega)),
    w4 L (hL.mono (by omega)), w5 L (hL.mono (by omega))]
  unfold E0
  rw [← Es_add, ← Es_add, ← Es_add]
  refine Es_mono fun H => ?_
  simp only [run_bind, ← runK_add]
  exact runK_mono H p (hk H) _

namespace Ctx
variable {C : Ctx}

open Classical in
noncomputable def sfGood (C : Ctx) (pk : PK C.P) (r : Bits × Bits) (st : QSt C) : Prog C.O Bool :=
  (C.finSuf pk r st.view).bind fun ok => (C.hash .H20 (C.z0 pk r.1) (2 * C.P.lam)).bind fun mu =>
  (C.hash .H4 (C.zH4 (Signature.read C.P r.2).ivpre mu) 128).bind fun iv => (C.uhash iv).bind fun uh =>
  .pure (ok && !(C.sprPick mu iv (Signature.read C.P r.2) st.view).isSome &&
    !decide (C.ambP (Signature.read C.P r.2) iv uh) && !C.dupProg st)

theorem sf_noCoin_fin (pk r v) : NoCoin (C.finSuf pk r v) :=
  (noCoin_verifyBits _ _ _).bind fun _ => (noCoin_hash _ _ _).bind fun _ => trivial

theorem sf_split {d} (B : QProg C.WSig C.P.M d (Bits × Bits)) (pk) :
    probQROM (C.G6 pk B (C.finSuf pk)) ≤
      probQROM ((C.simState pk B).bind fun r =>
        .ofProg (C.qrun (ask (S := C.O)) C.sfOv r.2 (C.sfGood pk r.1 r.2)))
      + probQROM ((C.simState pk B).bind fun r => .pure (C.dupProg r.2))
      + probQROM (C.G6 pk B (C.finSpr pk)) + probQROM (C.G6 pk B (C.finAmb C.finSuf pk)) := by
  refine sf_split4 (C.simState pk B) fun H ⟨r, st⟩ ψ => ?_
  have e : (QProg.pure (C.dupProg st) : QProg C.O C.P.M d Bool).run H ψ b2r = b2r (C.dupProg st) * qnorm ψ := rfl
  have u : ∀ H iv f, ev H (C.uhash iv) f = f (val H (C.uhash iv)) := fun H iv => ev_noCoin (noCoin_uhash iv) H
  simp only [e, run_ofProg, ev_qrun, sfGood, finSpr, finAmb, bind_eq, pure_eq, ev_bind, ev_hash, u,
    ev_noCoin (sf_noCoin_fin pk r st.view)]
  simp only [ev]
  generalize val _ (C.finSuf pk r st.view) = ok
  generalize C.dupProg st = dp
  generalize (C.sprPick _ _ _ _).isSome = sp
  unfold ambP
  generalize @decide (∃ _, _) (Classical.propDecidable _) = am
  have := qnorm_nonneg ψ
  cases ok <;> cases dp <;> cases sp <;> cases am <;> simp [b2r] <;> grind

theorem sf_allLog (hC : C.OK) (top) {d} (B : QProg C.WSig C.P.M d (Bits × Bits)) (pk) (H : Fn C.P.M) :
    (sfGame pk B (C.sfGood pk)).AllLogG H [] [] fun b c E => b = true → C.FS top pk H (eff E c) := by
  rw [sfGame, sfG_bind]
  refine sfG_mono (sfG_sim hC.params pk B ⟨fun _ h => (nomatch h), fun _ => by simp, fun _ h => (nomatch h),
    fun _ h => (nomatch h)⟩) ?_
  rintro ⟨⟨msg, s⟩, st⟩ c E hI
  refine sfG_mono (sfG_run st (all_of_forall (P := fun _ => True) (fun _ => trivial) _) E hI.log)
    fun b c' _ ⟨e, l, sb, _, hb⟩ h1 => ?_
  subst e h1
  have hb := hb ((sf_noCoin_fin ..).bind fun _ => (noCoin_hash _ _ _).bind fun _ =>
    (noCoin_hash _ _ _).bind fun _ => (noCoin_uhash _).bind fun _ => trivial)
  simp only [sfGood, finSuf, bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hb
  obtain ⟨ok, ⟨ok', v, mu0, m0, e⟩, mu, m1, iv, m4, uh, mu', ⟨⟨rfl, sp⟩, am⟩, dp⟩ := hb
  rw [m1] at m0; obtain rfl := Option.some.inj m0
  simp only [Bool.and_eq_true, List.all_eq_true] at e
  obtain ⟨rfl, nw⟩ := e
  unfold verifyBits at v
  split at v
  · simp at v
  rename_i σ ps
  have ts := Signature.parse_eq_some.1 ps
  subst ts
  rw [Signature.read_toBits] at m4 sp am
  refine sf_leaf hC top pk (hI.ext l sb) dp v m1 m4 mu' (fun r hr a b => ?_) (by simpa using sp) am
  have := nw _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  simp [a, b] at this

end Ctx

variable {C : Ctx} {q : Tag → Nat} {qs d : Nat} {rt : Rat → Rat} {pk : PK C.P}
  {B : QProg C.WSig C.P.M d (Bits × Bits)}

theorem suf_fs (hC : C.OK) (hB : C.QBnd B q qs) (hrt : IsRoot rt) (hpk : ∀ k, C.validKey pk k = false) :
    probQROM (C.G6 pk B (C.finSuf pk)) ≤ C.qEpsFSSuf rt q qs + probQROM (C.G6 pk B (C.finSpr pk))
      + probQROM (C.G6 pk B (C.finAmb C.finSuf pk)) := by
  obtain ⟨top, hcs⟩ := hC.cs
  let nb := C.fsN q qs .H1 + C.fsN q qs .H21 + C.fsN q qs .H22 + C.fsN q qs .H23
  let n := nb + 2 * qs
  let gt : Tag → Nat := fun t => ((if decide (Tag.H21 = t) then 1 else 0) + if decide (Tag.H22 = t) then 1 else 0) * qs
  have nn := fsDelta_nn (C := C) n
  have hs := hrt (qs * (C.fsDelta n .H21 + C.fsDelta n .H22))
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg (nn _) (nn _)))
  have key := recordG (tags := fsTags) (nb := nb) (by decide) (fs_recP hC hcs hpk n) nn
    (r := fun t => rt (5 * C.fsDelta n t)) (r0 := rt (n / 2 ^ C.P.M))
    (s := rt (qs * (C.fsDelta n .H21 + C.fsDelta n .H22)))
    (fun t _ => hrt _ (by have := nn t; grind))
    (hrt _ (step_div_nn Rat.natCast_nonneg (step_two_pow_pos _))) (sfGame pk B (C.sfGood pk)) (C.fsN q qs) gt
    (fun t ht => by
      have := sfGame_base hB pk t (fin := C.sfGood pk)
        (nf := (C.costVerify t + tg .H20 t) + (tg .H20 t + (tg .H4 t + tg .H0 t))) fun r v =>
        AtMost.bind ((atMost_verifyBits ..).bind fun _ => (atMost_hash ..).map _) fun _ =>
          (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ => (atMost_uhash _).map _
      refine this.mono ?_
      simp only [fsTags, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        simp [fsN, costVerify, qCostBody, costBody, costRec, tg, Nat.mul_add, Nat.add_mul] <;> omega)
    (fun t _ => sfGame_ghost hB pk (fun x => decide (x = t)) _)
    (by simpa [fsTags] using sfGame_ghost hB pk (fun x => !decide (x ∈ fsTags)) (C.sfGood pk))
    (by simp only [fsTags, List.map, List.sum_cons, List.sum_nil, nb]; omega)
    (by simp [fsTags, gt, n]; omega)
    ⟨hs.1, Rat.le_trans (by simp [fsTags, gt, lsum]; grind) hs.2⟩
    (sf_allLog hC top B pk)
  have e : (qs * qs : Nat) / 2 ^ C.P.ell + (qs * qs : Nat) / 2 ^ (8 * C.P.lam + 64) +
      (rt (qs * (C.fsDelta n .H21 + C.fsDelta n .H22)) +
      (lsum fsTags (fun t => (C.fsN q qs t : Rat) * rt (5 * C.fsDelta n t)) + rt (n / 2 ^ C.P.M))) ^ 2
      = C.qEpsFSSuf rt q qs := by
    simp only [fsTags, lsum, fsN, fsDelta, qEpsFSSuf, n, nb]
    congr 2
    grind
  have h1 := sf_split B pk
  rw [sfGame_prob] at h1
  have h2 := suf_dup (pk := pk) hC hB
  grind

end Faest
