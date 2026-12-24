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

variable {o : Ops} {U : Setup} {P : SP} {k : Key} {w : Nat → Fq} {pub hd : Vec} {t : Nat} {φ : RPhase}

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
theorem tests_spec (T : Tied O o) {V : List Nat} {a x ix : Vec} {y : Got} (c : PCtx U P k w pub hd) (h : Shown U P V pub)
    (hφ : P.phases[t]? = some φ ∧ φ.over = false ∧ φ.r < 3) (ha : a = zeros 10) (hl : Located (phasePlan U P φ) y x ix) :
    j_tests.Does O [entry t, data t, φ.r, phLen φ] [pub, a, hd, x, ix] fun r out =>
      (out 0).size = pub.size ∧ Bnd (out 0) 256 ∧ (out 1).size = 10 ∧
      if FitV (P.at U).f (P.at U).G y.1.x.com.ents (phLen φ, 0) then
        r = (if phEnds o U P k w φ y.1 then 2 else 1) ∧ (∀ n, n < phLen φ → rd (out 1) n = ((phOpen U P φ y.1).getD n 0).val) ∧
          if φ.r = 1 then Picked (data t) (phPicks o U P k w φ y.1) pub (out 0) ∧ ∀ l, phPicks o U P k w φ y.1 = some l → l.length = 2 * (nonces φ.I).length
          else out 0 = pub
      else r = 0 ∧ out 0 = pub := by
  have sz := c.size
  have bp := c.bnd
  obtain ⟨-, t21, r1, -, en⟩ := h.place c.small ⟨by omega, bp⟩ hφ.1
  have ph := h.phases.2 t φ hφ.1
  obtain ⟨-, hm, -, h2, -⟩ := ph.live hφ.2.1
  have n4 := en.shape.2.2.1
  have r3 := hφ.2.2
  have l8 : phLen φ ≤ 10 ∧ (φ.r = 1 → phLen φ = 10) := by
    unfold phLen; split
    · omega
    · have := (h2 (by omega)).1; omega
  obtain ⟨eG, ef⟩ := side_batch (U := U) c.batch.1
  have sh := c.par.size
  have bh := c.par.bnd
  have si := hl.size
  have dd : 19072 ≤ data t ∧ data t + 2048 ≤ 100992 := by unfold data; omega
  rw [show phasePlan U P φ = echoPlan U P (phLen φ, 0) (if φ.r = 1 then 48 else 0) 0 by unfold phasePlan phLen; split <;> rfl] at hl
  have rw' := fun v => rows_p (v := v) hl
  rw [eG] at rw'
  have sa : a.size = 10 := ha ▸ size_zeros
  have pk := fun z => picks_spec O T (a := z) (ψ := phOpen U P φ y.1) c en hm dd
  have eo : phOpen U P φ y.1 = tab (phLen φ) (valAt (ptZ Fields.P) (U.par P.hd).S fun j => (y.1.x.com.ents j).p) := by rw [phOpen, eG]; rfl
  clear ha
  generalize hm' : phLen φ = m at *
  vc_start
  vc_call fun z v h1 => fits_S O Md.P (r := z) (v := v) c.par c.ok c.sorted (by omega) si hl.bnd hl.small (rw' v) h1 (by omega)
  obtain ⟨f1, f2, f3⟩ := h_j_fits
  have fv : FitV (P.at U).f (P.at U).G y.1.x.com.ents (m, 0) ↔ ok = 1 := by rw [fitV_p, eG, ef, f1, bit_eq_one]
  have b1 : ok ≤ 1 := f1 ▸ bit_le
  have op : ok = 1 → ∀ n, n < m → rd (splice a 0 a') n = ((phOpen U P φ y.1).getD n 0).val := fun z n hn => by
    rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, (f3 z).get hn, eo, tab_get hn]
  vc_split
  · have m8 := l8.2 hc.2
    vc_call pk (splice a 0 a') (by rw [eo, m8]; simp [tab]) ⟨size_splice.trans sa, fun n hn => op hc.1 n (by omega)⟩
    obtain ⟨p1, p2, p3⟩ := h_j_picks
    have g1 : got ≤ 1 := p1 ▸ bit_le
    vc
    refine ⟨p2.size.1, p2.size.2, size_splice.trans sa, ?_⟩
    rw [if_pos (fv.2 hc.1), if_pos hc.2]
    refine ⟨?_, op hc.1, p2, p3⟩
    unfold phEnds phPicks
    cases e : picksW o k w φ.μ (phOpen U P φ y.1) φ.I with
    | none => rw [e, bit_neg (by simp)] at p1; rw [if_pos ⟨hc.2, rfl⟩]; omega
    | some l => rw [e, bit_pos (by simp)] at p1; rw [if_neg (by simp)]; omega
  · vc
    refine ⟨rfl, bp, size_splice.trans sa, ?_⟩
    by_cases fit : FitV (P.at U).f (P.at U).G y.1.x.com.ents (m, 0)
    · have r2 : φ.r ≠ 1 := fun z => hc ⟨fv.1 fit, z⟩
      rw [if_pos fit, if_neg fun z => r2 z.1, if_neg r2]
      exact ⟨fv.1 fit, op (fv.1 fit), rfl⟩
    · rw [if_neg fit]; exact ⟨by rw [fv] at fit; omega, rfl⟩
end Threshold.JPf
