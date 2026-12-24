import Model.AM.Proj
set_option exponentiation.threshold 400
namespace E2E.AD
open Lean.Grind MM Fields Classical
attribute [local irreducible] Pg.keygen Pg.keygenShape Par.out Par.conv Par.test Par.send Par.Form view

theorem big_P : 256 < 16291530649 := by omega
theorem big_q : 256 < 8380417 := by omega
theorem getD_tab {α : Type} (n : Nat) (g : Nat → α) (z : α) (i : Nat) : (tab n g).getD i z = if i < n then g i else z := by
  by_cases h : i < n <;> simp [tab, h]
attribute [local irreducible] tab
theorem vec_sec_p (a : Sec) (n : Nat) : a.vec.sec.p n = if n < 2944 then a.p n else 0 := by
  unfold Sec.vec Vec.sec; exact getD_tab 2944 a.p 0 n
theorem vec_sec_q (a : Sec) (n : Nat) : a.vec.sec.q n = if n < 1280 then a.q n else 0 := by
  unfold Sec.vec Vec.sec; exact getD_tab 1280 a.q 0 n
theorem fit_cOld {R : Par} (h : R.Ok) {p : Nat} [FermatPrime p] (hp : 256 < p) (G : List Id) (c : Zp p) :
    Fit placePt R.f G (fun j => c * ell placePt R.cOld (placePt j)) c :=
  ⟨fun x => c * ell placePt R.cOld x, ((ell_isPoly _ _).smul _).mono (by have := h.S_cor; omega), fun _ _ => rfl,
    by simp only [ell_zero (pt := (placePt : Id → Zp p)) (C := R.cOld) fun c _ => placePt_ne hp c]; grind⟩
theorem honS_facts {R : Par} (h : R.Ok) {p : Nat} [FermatPrime p] (hp : 256 < p) :
    Distinct (placePt : Id → Zp p) (R.hon R.S) ∧ R.f + 1 ≤ (R.hon R.S).length :=
  ⟨PE.distinct_sub h hp ((PE.S_nodup h).sublist List.filter_sublist) fun _ x => (PE.mem_hon.1 x).1,
   by have := PE.hon_len h (PE.S_nodup h) fun _ x => x; have := h.S_len; omega⟩
theorem oldOk_iff {R : Par} (h : R.Ok) (t : RunSt) : PR.OldOk R t ↔
    (∀ n, n < 2944 → Cons ptP R.f (R.hon R.S) fun j => (Par.keyAt t j).p n) ∧
      ∀ n, n < 1280 → Cons ptQ R.f (R.hon R.S) fun j => (Par.keyAt t j).q n := by
  have k : ∀ {p : Nat} [FermatPrime p] (_ : 256 < p) (key : Id → Zp p) (c : Zp p), c = interp placePt (R.hon R.S) key 0 →
      (Fit placePt R.f (R.hon R.S) (fun j => key j - c * ell placePt R.cOld (placePt j)) 0 ↔ Cons placePt R.f (R.hon R.S) key) := by
    intro p _ hp key c hc
    refine ⟨fun x => ((x.add (fit_cOld h hp _ c)).congr fun j _ => by grind).cons, fun x => ?_⟩
    obtain ⟨v, y⟩ := x.fit
    have e : v = c := (Fit.eq_interp (honS_facts h hp).1 (honS_facts h hp).2 y).trans hc.symm
    have := y.sub (fit_cOld h hp (R.hon R.S) c)
    rwa [e, show c - c = 0 by grind] at this
  have ep : ∀ n, n < 2944 → (R.kappa t).p n = interp ptP (R.hon R.S) (fun j => (Par.keyAt t j).p n) 0 := fun n hn => by
    unfold Par.kappa; rw [vec_sec_p, if_pos hn]; rfl
  have eq : ∀ n, n < 1280 → (R.kappa t).q n = interp ptQ (R.hon R.S) (fun j => (Par.keyAt t j).q n) 0 := fun n hn => by
    unfold Par.kappa; rw [vec_sec_q, if_pos hn]; rfl
  unfold PR.OldOk FitS PR.zk
  simp only [vec_sec_p, vec_sec_q]
  refine and_congr ⟨fun x n hn => ?_, fun x n => ?_⟩ ⟨fun x n hn => ?_, fun x n => ?_⟩
  · have := x n; simp only [if_pos hn] at this; exact (k big_P _ _ (ep n hn)).1 this
  · by_cases hn : n < 2944
    · simp only [if_pos hn]; exact (k big_P _ _ (ep n hn)).2 (x n hn)
    · simp only [if_neg hn]; exact Fit.const _ _ _ _
  · have := x n; simp only [if_pos hn] at this; exact (k big_q _ _ (eq n hn)).1 this
  · by_cases hn : n < 1280
    · simp only [if_pos hn]; exact (k big_q _ _ (eq n hn)).2 (x n hn)
    · simp only [if_neg hn]; exact Fit.const _ _ _ _

end E2E.AD
