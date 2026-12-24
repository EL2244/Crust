import MoulinProg.OTests1
/-! The tests of a phase. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {U : Setup} {P : SP} {pub hd : Vec} {t : Nat}

theorem rising_le' : ∀ (l : List Place) (b c : Nat), b ≤ c → l.Pairwise (· < ·) → (∀ x ∈ l, b ≤ x.val ∧ x.val < c) → l.length + b ≤ c
  | [], _, _, h, _, _ => by simpa using h
  | a :: l, b, c, _, hp, hb => by
    have h1 := hb a (List.mem_cons_self ..)
    have := rising_le' l (a.val + 1) c (by omega) (List.pairwise_cons.1 hp).2 fun x hx =>
      ⟨(List.pairwise_cons.1 hp).1 x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩
    simp only [List.length_cons]; omega
theorem side_batch (h : P.hd.kind = .batch) : (P.at U).G = (U.par P.hd).S ∧ (P.at U).f = (U.par P.hd).f := by simp [SP.at, h]
section
variable {R : Par} {i : Place} {r v x ix : Vec} {e : Place → List (Zp p)}
theorem side_facts (hp : Md p) (ok : R.Ok) (hs : R.places.Pairwise (· < ·)) : (R.places.drop 0).take R.S.length = R.S ∧ R.places.length ≤ 256 ∧
    R.S.length ≤ 128 ∧ 0 + R.S.length ≤ R.places.length ∧ Distinct (ptZ p) R.S :=
  ⟨by simp [Par.places], rising_le' _ 0 256 (by decide) hs fun x _ => ⟨Nat.zero_le _, x.isLt⟩,
    rising_le' _ 0 128 (by decide) ok.S_sorted fun x hx => ⟨Nat.zero_le _, ok.S_old x hx⟩, by simp [Par.places],
    distinct_pt hp (ok.S_sorted.imp fun h => Fin.ne_of_lt h) (.inl ok.S_old)⟩
theorem fits_S (hp : Md p) {base own len : Nat} (hh : Params R i hd) (ok : R.Ok) (hs : R.places.Pairwise (· < ·)) (hb : base ≤ 1032)
    (hi : ix.size = 1288) (bi : Bnd x 256) (si : x.size < 2 ^ 40) (he : Rows i R.S e len v x ix base 0 0 0 own) (hr : r.size = len) (hl : len < 2 ^ 30) :
    j_fits.Does O [base, 0, rd hd 7, 0, 0, 0, 0, own, rd hd 3, 0, p] [r, v, x, ix, hd] fun b out =>
      b = bit (FitAll (ptZ p) R.f R.S e 0 len) ∧ (out 0).size = len ∧ (b = 1 → IsV (out 0) len (valAt (ptZ p) R.S e)) := by
  obtain ⟨eS, l1, l2, l3, hG⟩ := side_facts hp ok hs
  have := fits_spec O hp (r := r) (v := v) (base := base) (own := own) (len := len) (e := e) (c := 0) (s1 := 0) (s2 := 0) (y := nat 0) (lo := 0) (g := R.f) hh l3 l1
    (by omega) hi bi si (by rw [eS]; exact he) (by rw [eS]; exact hG)
    (by decide) (by omega) hl (by have := ok.S_len; omega) l2
  rw [eS, val_nat (by rcases hp with h | h <;> omega), hr, Nat.zero_add] at this
  rw [hh.par.2.2.2.2.2.2.1, hh.par.2.2.1]
  refine this.mono fun b out z => ⟨z.1, z.2.1, fun hb => (z.2.2.2 hb).congr fun t _ => ?_⟩
  rw [Nat.zero_add]; rfl
end
section
variable {y : Got} {x ix v : Vec} {m key rc : Nat}
theorem rows_p (h : Located (echoPlan U P (m, 0) key rc) y x ix) :
    Rows P.i (P.at U).G (fun j => (y.1.x.com.ents j).p) m v x ix 8 0 0 0 0 := fun n hn => by
  have a := (h.fits.2.2.2.2.1 (P.at U).G[n]).1
  simp only [echoPlan, on, if_pos (List.getElem_mem hn)] at a
  refine ⟨Nat.le_of_eq a.1.symm, ?_⟩
  rw [if_neg (by omega), ite_self, Nat.add_zero, encZ_P]
  exact (h.parts _).1.1
end
theorem fitV_p {f n : Nat} {G : List Place} {e : Place → E2E.Vec} : FitV f G e (n, 0) ↔ FitAll (ptZ Fields.P) f G (fun j => (e j).p) 0 n :=
  ⟨And.left, fun h => ⟨h, nofun⟩⟩
theorem tab_get {α : Type} {n z : Nat} {g : Nat → α} {d : α} (h : z < n) : (tab n g).getD z d = g z := by
  simp [tab, List.getD_eq_getElem?_getD, h]
end Threshold.JPf
