import Frm.SigReuse
import Frm.SigTop
import Frm.ConOffKo
import Frm.InvAlg
namespace Frm.Sig
open Skel Skel.Prog Lean.Grind
open Frm.Mod (smul)
variable {K G In HX HY Pt : Type} [Field K] [Mod K G] (gen : Dist K) {u : List K} (hu : Inv.All u) (chal : HY → K) {g : G} (hg : g ≠ 0)
  {enc : G → G → In → HX} (he : ∀ y r r' m m', enc y r m = enc y r' m' → r = r' ∧ m = m')

/-- At most 2^65 openings and 2^128 calls of H in a group of order at least 2^(194 + b) lose at most 2^-b. -/
theorem loss_small {q qH N b : Nat} (h1 : q ≤ 2 ^ 65) (h2 : qH ≤ 2 ^ 128) (h3 : 2 ^ (194 + b) ≤ N) :
    ((q * (qH + 1 + q) : Nat) : Rat) * (N : Rat)⁻¹ ≤ ((2 ^ b : Nat) : Rat)⁻¹ := by
  have a : q * (qH + 1 + q) * 2 ^ b ≤ N := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans
    (Nat.mul_le_mul h1 (show _ ≤ 2 ^ 128 + 1 + 2 ^ 65 by omega)) (show _ ≤ 2 ^ 194 by decide))) (Nat.pow_add .. ▸ h3)
  have a : ((q * (qH + 1 + q) : Nat) : Rat) * ((2 ^ b : Nat) : Rat) ≤ N := by rw [← Rat.natCast_mul]; exact Rat.natCast_le_natCast.2 a
  have n0 : (N : Rat) ≠ 0 := fun e => by
    have := Rat.natCast_eq_zero_iff.1 e; have := Nat.two_pow_pos (194 + b); omega
  have t0 : ((2 ^ b : Nat) : Rat) ≠ 0 := fun e => by
    have := Rat.natCast_eq_zero_iff.1 e; have := Nat.two_pow_pos b; omega
  have c := Rat.mul_le_mul_of_nonneg_right a (Rat.mul_nonneg (inv_nonneg' (a := (N : Rat)) Rat.natCast_nonneg)
    (inv_nonneg' (a := ((2 ^ b : Nat) : Rat)) Rat.natCast_nonneg))
  generalize ((2 ^ b : Nat) : Rat) = t at *
  generalize ((q * (qH + 1 + q) : Nat) : Rat) = s at *
  have e1 := Rat.mul_inv_cancel _ n0; have e2 := Rat.mul_inv_cancel _ t0
  rwa [show s * t * ((N : Rat)⁻¹ * t⁻¹) = s * (N : Rat)⁻¹ * (t * t⁻¹) by grind, e2, Rat.mul_one, ← Rat.mul_assoc, e1, Rat.one_mul] at c

include hu hg he
/-- The premises of the lemma hold for Schnorr signatures in a group of any prime order, with p = 1 / |K|. -/
theorem schnorr_fit : (schnorr gen u chal g enc).Fit (u.length : Rat)⁻¹ :=
  fit_all (schnorr gen u chal g enc) hu.nodup hu.mem (fun a b (h : smul a g = smul b g) => by
    have : smul (a - b) g = 0 := by
      rw [show a - b = a + -1 * b by grind, Ev.smul_lin, h, Lss.add_neg]
    have := Inv.free hg this; grind) he

variable (P : Pol Pt) {uY : List HY} (n : Nat) {b : Nat} (hN : 2 ^ (194 + b) ≤ u.length)
include hN
/-- Form (a) of the lemma at these sizes. -/
theorem schnorr_seeded (hY : uY ≠ []) (T) (bH : Budget cH T (2 ^ 128)) (bS : Budget cS T (2 ^ 65)) :
    forge P true (schnorr gen u chal g enc).vf (idl (schnorr gen u chal g enc) (seeded (schnorr gen u chal g enc)) P uY even n) T ≤
      ko (schnorr gen u chal g enc) uY (toKo (schnorr gen u chal g enc) P uY n T) + ((2 ^ b : Nat) : Rat)⁻¹ :=
  Rat.le_trans (seeded_ko (schnorr_fit gen hu chal hg he) hY T bH bS) (Rat.add_le_add_left.2 (loss_small (Nat.le_refl _) (Nat.le_refl _) hN))
/-- Form (b) of the lemma at these sizes. -/
theorem schnorr_offset (T) (bH : Budget Con.oH T (2 ^ 128)) (bS : Budget Con.oS T (2 ^ 65)) :
    forge P true (schnorr gen u chal g enc).vf (Con.offs (schnorr gen u chal g enc) P uY) T ≤
      ko (schnorr gen u chal g enc) uY (Con.toKoO (schnorr gen u chal g enc) uY T) + ((2 ^ b : Nat) : Rat)⁻¹ :=
  Rat.le_trans (Con.offs_ko uY (schnorr_fit gen hu chal hg he) P T bH bS) (Rat.add_le_add_left.2 (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by decide)) (inv_nonneg' Rat.natCast_nonneg))
    (loss_small (q := 2 ^ 65) (qH := 2 ^ 128) (Nat.le_refl _) (Nat.le_refl _) hN)))
end Frm.Sig

namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt α : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

def opens (k : Y × X → Prog (Qy Pt In HX) (An Pt X Y In HY) α) (m : In) : Prog (Qy Pt In HX) (An Pt X Y In HY) α :=
  .ask (.inr (.inl (.opn 0 m))) fun a => match a with | .inr (.inl (.val (some v))) => k v | _ => Prog.fail
/-- Obtain a signature on m and present it for m'. -/
def moved (i : Pt) (m m' : In) : Prog (Qy Pt In HX) (An Pt X Y In HY) (Pt × In × Y × X) :=
  .ask (.inl (.approve (i, m, none))) fun _ => .ask (.inr (.inr (.inl (.give i)))) fun _ =>
  .ask (.inr (.inr (.inl (.new 1 [i])))) fun _ => .ask (.inr (.inr (.inl (.new 0 [i])))) fun a =>
  .ask (.inr (.inr (.inl (.hand 0 i)))) fun _ => .ask (.inr (.inr (.inl (.hand 1 i)))) fun _ =>
  .ask (.inr (.inl (.hold i 0))) fun _ => .ask (.inr (.inl (.hold i 1))) fun _ => .ask (.inr (.inl (.hold i 2))) fun _ =>
  .ask (.inr (.inl (.bind 0 m))) fun _ => opens (m := m) fun d => opens (m := m) fun z => match a with
    | .inr (.inr (.inl (some r))) => .ret (i, m', r + S.φ d.2, z.2)
    | _ => Prog.fail
/-- The seeded program runs to a valid signature, and if the input of H does not tell m from m', it is a forgery on m'. -/
theorem name_needed (P : Pol Pt) {i : Pt} {W : List Pt} (hi : P.cor i = false) (hW : P.ok W) (hiW : ∀ j ∈ W, P.cor j = false → j = i)
    (hP : ∀ V, P.ok V → ∃ l ∈ V, P.cor l = false) {m m' : In} (hm : m ≠ m') (he : ∀ y r, S.enc y r m' = S.enc y r m)
    (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) :
    forge P true S.vf (idl S (seeded S) P uY even 2) (moved S i m m') = S.gen.mass := by
  have s0 : P.Signed true [(i, m, none)] m := ⟨W, hW, fun j a b => .inl (by simp [hiW j a b])⟩
  have s2 : ¬ P.Signed true [(i, m, none)] m' := fun ⟨V, o, g⟩ => by
    obtain ⟨l, a, b⟩ := hP V o; have := g l a b; simp [Approved] at this; grind
  have ok : ∀ x k d c, S.φ (k + d + smul c x) = S.φ k + S.φ d + smul c (S.φ x) := fun x k d c => by rw [S.lin, phi_add]
  have a := mass_unif hX; have b := mass_unif hY
  simp [forge, game, moved, opens, note, via, Pr, Prog.out, idl, ideal, Res.sys, Proto.on, Res.par, oracle, exec, wrap, Prog.run, Prog.map,
    Prog.bind, src, iid, shown, even, seeded, inL, inR, HP.prog, read1, Prg.name, put, Cache.keep, Cache.val, pubs, ESt.Ready,
    lazy, look, s0, s2, hi, he, ok, viaHash, Sigma.vf, call, E_const, a, b]
  rw [mass_bind_supp a fun _ _ => (Unif.map_mass _ _).trans (mass_bind_supp a fun _ _ => (Unif.map_mass _ _).trans (mass_pure _)), Rat.mul_one]
end Frm.Sig
