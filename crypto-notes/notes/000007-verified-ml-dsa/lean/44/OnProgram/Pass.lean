import OnProgram.JointA
import OnProgram.Finish
/-! One attempt of the loop, in both forms. -/
namespace MlDsa.PCode
open MlDsa.Pf hiding sib
open MlDsa.Lang MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

/-- 0 for a rejected attempt, 1 for an accepted one, 2 if SampleInBall ran out. -/
def code (p : Pass) : Nat := if p.accepts then 1 else if p.full then 0 else 2
def Did (quick : Bool) (p : Pass) (r : Nat) (sig : Vec) (ms : Events) : Prop :=
  ms = p.shows quick ∧ r = code p ∧ (r = 1 → sig.toList = p.sig)
theorem bit_dec (q : Prop) [Decidable q] : bit q = (decide q).toNat := by by_cases h : q <;> simp [bit, h]
theorem bit_not (q : Prop) [Decidable q] : bit (¬ q) = (!decide q).toNat := by by_cases h : q <;> simp [bit, h]
theorem quiet_val (a b c d : Bool) : (!b).toNat ||| (!c).toNat ||| (!d).toNat ≤ 1 ∧ a.toNat ≤ 1 ∧
    (a.toNat &&& (1 - ((!b).toNat ||| (!c).toNat ||| (!d).toNat))) + 2 * (1 - a.toNat) =
      if (a && c && b && d) = true then 1 else if a = true then 0 else 2 := by cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem sig_head {sig ct : Vec} (hs : sig.size = 2420) (hc : ct.size = 32) : slice (splice sig 0 ct) 0 32 = ct :=
  slice_splice_same hc (by omega)
theorem on_of {f : Nat} {b : Bool} (e : f = b.toNat) (h : 1 - f = 1) : (!b) = true := by cases b <;> simp_all
theorem off_of {f : Nat} {b : Bool} (e : f = b.toNat) (h : ¬ 1 - f = 1) : (!b) = false ∧ 1 - f = 0 := by cases b <;> simp_all
section
variable {P : Pass} {r : Nat} {sig : Vec} {ms : Events}
theorem did_out (a : P.full = false) (hr : r = 2) (h : ms = [.reveal P.ct]) : Did true P r sig ms := by
  simp [Did, code, Pass.shows, Pass.accepts, *]
theorem did_low (a : P.full = true) (b : P.okR = false) (hr : r = 0) (h : ms = [.reveal P.ct, .reveal [0]]) : Did true P r sig ms := by
  simp [Did, code, Pass.shows, Pass.accepts, Pass.bit, *]
theorem did_long (a : P.full = true) (b : P.okR = true) (c : P.okZ = false) (hr : r = 0)
    (h : ms = [.reveal P.ct, .reveal [1], .reveal [0]]) : Did true P r sig ms := by
  simp [Did, code, Pass.shows, Pass.accepts, Pass.bit, *]
theorem did_hint (a : P.full = true) (b : P.okR = true) (c : P.okZ = true) (d : P.okH = false) (hr : r = 0)
    (h : ms = [.reveal P.ct, .reveal [1], .reveal [1], .reveal [0]]) : Did true P r sig ms := by
  simp [Did, code, Pass.shows, Pass.accepts, Pass.bit, *]
theorem did_all (a : P.full = true) (b : P.okR = true) (c : P.okZ = true) (d : P.okH = true) (hr : r = 1)
    (h : ms = [.reveal P.ct, .reveal [1], .reveal [1], .reveal [1]] ++ P.rest) (k : sig.toList = sigEncode P.ct (rows P.z) P.h) :
    Did true P r sig ms := by
  simp [Did, code, Pass.shows, Pass.accepts, Pass.bit, Pass.sig, *]
end

attribute [local irreducible] stream maskO sib toq matVec polysQ ballO high cent failZ failR hint packed jointOf
section
variable (sig A s t mu rho : Vec) (k : Nat) (M : Mat) (sv tv : Nat → Int) (hs : sig.size = 2420) (hA : IsA A M)
  (h1 : Hats s 4 (polysQ (jointOf sv))) (h0 : ∀ n, -11 ≤ sv n ∧ sv n ≤ 11) (h2 : Hats t 4 (polysQ tv)) (hm : mu.size = 64) (hr : rho.size = 64) (hk : k ≤ 8192)
include hs hA h1 h0 h2 hm hr hk
theorem quiet_pass.spec : quiet_pass.Shows O [k] [sig, A, s, t, mu, rho] fun r out ms =>
    Did false (passO O M sv tv mu.toList rho.toList k) r (out 0) ms := by
  have sA : A.size = 4096 := hA.size
  have ss : s.size = 1024 := h1.size
  have st : t.size = 1024 := h2.size
  vc_start
  vc_step 1
  obtain ⟨ec, cz, cw⟩ := h_commit_to
  vc_step 1
  obtain ⟨cc, ef⟩ := h_hidden_ball
  vc_call lows_joint.spec O _ _ _ _ _ sv _ cw size_zeros h1 h0 cc
  obtain ⟨e1, cr, lo⟩ := h_lows_joint
  vc_call answer_joint.spec O _ _ _ _ cz lo
  obtain ⟨e2, az⟩ := h_answer_joint
  vc_step 1
  obtain ⟨e3, ah⟩ := h_hinted
  unfold passO
  dsimp only
  rw [← ec]
  generalize hP : (⟨_, _, _, _, _, _, _⟩ : Pass) = P
  have ⟨f0, f1, f2, f3, f4, f5, f6⟩ : ct.toList = P.ct ∧ full = P.full.toNat ∧ f = (!P.okR).toNat ∧ g = (!P.okZ).toNat ∧
      e = (!P.okH).toNat ∧ (g = 0 → Bnd z (2 ^ 18) ∧ Is z 1024 fun n => (131072 - P.z n).toNat) ∧
      (Is h 1024 fun n => (P.h (n / 256) (n % 256)).toNat) ∧ (P.okH = true → weight P.h ≤ 80) := by
    subst hP
    exact ⟨rfl, ef.trans (bit_dec _), by rw [e1, Bool.not_not], by rw [e2, Bool.not_not], e3.trans (bit_not _), az, ah,
      fun a => (of_decide_eq_true a).2⟩
  have bc := Bnd.stream ec
  clear hP ec cz cw cc ef e1 cr lo e2 az e3 ah
  obtain ⟨v1, v2, v3⟩ := quiet_val P.full P.okR P.okZ P.okH
  rw [← f2, ← f3, ← f4] at v1 v3
  rw [← f1] at v2 v3
  vc_step 2
  have eu : u = code P := by rw [code, Pass.accepts, ← v3, hu]
  vc_split
  · have ac : P.accepts = true := Classical.byContradiction fun c => by rw [code, if_neg c] at eu; split at eu <;> omega
    have ac' := ac
    simp only [Pass.accepts, Bool.and_eq_true] at ac'
    have g0 : g = 0 := by rw [f3, ac'.1.1.2]; rfl
    vc_step 1
    vc_call finish.spec O _ _ _ P.z P.h (by rw [size_splice, hs]) (by rw [sig_head hs sz_ct]; exact fun _ => bc.mem) (f5 g0).1 (f5 g0).2 f6.1 (f6.2 ac'.2)
    vc
    refine ⟨?_, eu, fun _ => ?_⟩
    · rw [Pass.shows, if_pos ac, h_finish.1, Pass.rest, ← f0, show u = 1 by omega]; rfl
    · rw [h_finish.2, sig_head hs sz_ct, Pass.sig, if_pos ac, f0]
  · vc
    have ac : ¬ P.accepts = true := fun c => by rw [code, if_pos c] at eu; omega
    refine ⟨?_, eu, fun a => absurd a hc⟩
    rw [Pass.shows, if_neg ac, show u = if P.full = true then 0 else 2 by rw [code, if_neg ac] at eu; omega]
theorem quick_pass.spec : quick_pass.Shows O [k] [sig, A, s, t, mu, rho] fun r out ms =>
    Did true (passO O M sv tv mu.toList rho.toList k) r (out 0) ms := by
  have sA : A.size = 4096 := hA.size
  have ss : s.size = 1024 := h1.size
  have st : t.size = 1024 := h2.size
  vc_start
  vc_step 1
  obtain ⟨ec, cz, cw⟩ := h_commit_to
  vc_step 3
  obtain ⟨cc, ef⟩ := h_open_ball
  unfold passO
  dsimp only
  rw [← ec]
  vc_split
  · have a := decide_eq_true (bit_eq_one.1 (ef ▸ hc))
    vc_call lows_joint.spec O _ _ _ _ _ sv _ cw size_zeros h1 h0 cc
    obtain ⟨e1, cr, lo⟩ := h_lows_joint
    have l1 : f ≤ 1 := e1 ▸ Bool.toNat_le _
    vc_step 1
    vc_split
    · have b := on_of e1 hc
      have x1 := hc
      vc_call answer_joint.spec O _ _ _ _ cz lo
      obtain ⟨e2, az⟩ := h_answer_joint
      have l2 : f ≤ 1 := e2 ▸ Bool.toNat_le _
      vc_step 1
      vc_split
      · have c := on_of e2 hc
        have x2 := hc
        have az := az (by omega)
        vc_step 1
        obtain ⟨e3, ah⟩ := h_hinted
        have l3 : f ≤ 1 := e3 ▸ bit_le
        rw [bit_not] at e3
        vc_step 1
        vc_split
        · have d := (Bool.not_not _).symm.trans (on_of e3 hc)
          vc_call finish.spec O _ _ _ _ _ (by rw [size_splice, hs]) (by rw [sig_head hs sz_ct]; exact fun _ => (Bnd.stream ec).mem) az.1 az.2 ah (of_decide_eq_true d).2
          vc
          exact did_all a b c d hc (by rw [h_finish.1, x1, x2, hc]; rfl) (by rw [h_finish.2, sig_head hs sz_ct])
        · vc
          exact did_hint a b c ((Bool.not_not _).symm.trans (off_of e3 hc).1) (off_of e3 hc).2 (by rw [x1, x2, (off_of e3 hc).2]; rfl)
      · vc
        exact did_long a b (off_of e2 hc).1 (off_of e2 hc).2 (by rw [x1, (off_of e2 hc).2]; rfl)
    · vc
      exact did_low a (off_of e1 hc).1 (off_of e1 hc).2 (by rw [(off_of e1 hc).2]; rfl)
  · vc
    exact did_out (decide_eq_false fun x => hc (ef.trans (bit_pos x))) rfl rfl
end
end MlDsa.PCode
