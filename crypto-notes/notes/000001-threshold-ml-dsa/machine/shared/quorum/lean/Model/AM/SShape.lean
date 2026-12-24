import Model.AM.SBack
import Model.AM.All
namespace E2E.AD
open Lean.Grind MM Fields Classical E2E.AD.UB
open E2E.PE (mem_hon)

theorem mem_olds {j : Id} : j ∈ olds ↔ j.val < 128 := by simp [olds]
theorem supp_iff {R : Par} {cs : List Common} {a : Sec} : Supp R cs a ↔ (∀ n, offP R cs n → a.p n = 0) ∧ ∀ n, offQ R n → a.q n = 0 := by
  unfold Supp offP offQ; split
  · exact .rfl
  · exact ⟨fun s => ⟨fun n h => s.1 n h.1 h.2, s.2⟩, fun s => ⟨fun n a b => s.1 n ⟨a, b⟩, s.2⟩⟩
theorem supp_wc {R : Par} {D : Id → Bool} {cs : List Common} {a : Sec} : Supp (withC R D) cs a ↔ Supp R cs a := .rfl
theorem fit_last {p : Nat} [FermatPrime p] (hp : 256 < p) {R : Par} (h : R.Ok) (l : R.cOld.length = R.f) {s : Id → Zp p} {c : Zp p}
    (f : Fit placePt R.f olds s c) (z : ∀ j ∈ R.cOld, s j = 0) {j : Id} (hj : j ∈ olds) : s j = c * ell placePt R.cOld (placePt j) := by
  obtain ⟨g, g1, g2, g3⟩ := f
  obtain ⟨u, u1, u2, u3⟩ := fit_cOld h hp olds c
  have o : ∀ k ∈ R.cOld, k ∈ olds := fun k hk => mem_olds.2 (mem_cOld_iff.1 hk).1
  rw [g2 j hj, g1.eq_of_zero_pts u1 (placePt_distinct hp (cOld_nodup R) (.inl fun k hk => (mem_cOld_iff.1 hk).1))
    (fun c _ => placePt_ne hp c) (by omega) (g3.trans u3.symm) fun k hk => by
      rw [← g2 k (o k hk), ← u2 k (o k hk), z k hk]; simp only [ell_pt _ hk]; grind]
  exact (u2 j hj).symm
theorem hopShape : StShape := fun R x mv h k s => by
  refine ⟨fun i fl => ⟨?_, fun c hc => ?_, fun j => ?_⟩, fun l j hj => secx
    (fun n => fit_last big_P h l (s.fit.1 n) (fun c hc => by rw [s.zero c hc]; rfl) hj)
    fun n => fit_last big_q h l (s.fit.2 n) (fun c hc => by rw [s.zero c hc]; rfl) hj⟩
  · have key : ∀ {p : Nat} [FermatPrime p] (_ : 256 < p) (u : Id → Zp p) (c d : Zp p), Fit placePt R.f olds u c → Fit placePt R.f olds
        (fun j => u j - (d * ell placePt R.cOld (placePt j) - d * ell placePt (R.addC i).cOld (placePt j))) c := fun hp u c d f => by
      have := f.sub ((fit_cOld h hp olds d).sub (fit_cOld fl.2 hp olds d))
      rwa [show c - (d - d) = c by grind] at this
    exact ⟨fun n => key big_P _ _ _ (s.fit.1 n), fun n => key big_q _ _ _ (s.fit.2 n)⟩
  · rcases mem_cOld_addC.1 hc with m | ⟨rfl, m⟩
    · refine secx (fun n => ?_) fun n => ?_ <;>
        simp only [FixS.corruption, mAt, Sec.sub, Sec.at, s.zero c m, Sec.zero, ell_pt _ m, ell_addC_cor _ m] <;> grind
    · exact corruption_self x fl.1 m
  · have a := supp_iff.1 (s.supp j); have b := supp_iff.1 (s.supp i)
    exact supp_wc.2 (supp_iff.2 ⟨fun n o => by simp only [FixS.corruption, mAt, Sec.sub, Sec.at, over, a.1 n o, b.1 n o]; grind,
      fun n o => by simp only [FixS.corruption, mAt, Sec.sub, Sec.at, over, a.2 n o, b.2 n o]; grind⟩)
theorem pow_poly {F : Type} [Field F] (r : Nat) : IsPoly (r + 1) fun x : F => x ^ r := by
  induction r with
  | zero => exact (IsPoly.const 0 1).congr fun _ => Semiring.pow_zero _
  | succ r ih => exact (ih.mul (m := 1) IsPoly.id).congr fun _ => Semiring.pow_succ _ _
theorem zero1_fit {F : Type} [Field F] (pt : Id → F) {f : Nat} {C : List Id} (l : C.length ≤ f) (u : Nat → F) (G : List Id) :
    Fit pt f G (fun j => zero1 pt f C u (pt j)) 0 := by
  refine ⟨zero1 pt f C u, ?_, fun _ _ => rfl, by unfold zero1; grind⟩
  unfold zero1
  cases e : f - C.length with
  | zero => exact (IsPoly.zero _).congr fun y => by simp only [List.range_zero, lsum_nil]; grind
  | succ m =>
    exact (IsPoly.mul (m := m) (IsPoly.mul (n := 1) IsPoly.id (ell_isPoly pt C)) (IsPoly.lsum (g := fun r x => u r * x ^ r) fun r hr =>
      ((pow_poly r).smul _).mono (List.mem_range.1 hr))).mono (by omega)
theorem hopFix : StFix := fun R c0 a d u h s => by
  have key : ∀ {p : Nat} [FermatPrime p] (_ : 256 < p) (c : Zp p) (o : Prop) [Decidable o] (w : Nat → Zp p), Fit placePt R.f olds
      (fun j => c * ell placePt R.cOld (placePt j) + if o then 0 else zero1 placePt R.f R.cOld w (placePt j)) c := fun hp c o _ w => by
    have z : Fit placePt R.f olds (fun j => if o then 0 else zero1 placePt R.f R.cOld w (placePt j)) 0 := by
      split
      · exact Fit.const _ _ _ _
      · exact zero1_fit _ h.S_cor _ _
    have := (fit_cOld h hp olds c).add z
    rwa [Semiring.add_zero] at this
  have b := supp_iff.1 s
  refine ⟨⟨fun n => key big_P _ _ _, fun n => key big_q _ _ _⟩, fun c hc => ?_, fun j => supp_iff.2 ⟨fun n o => ?_, fun n o => ?_⟩⟩
  · refine secx (fun n => ?_) fun n => ?_ <;> simp only [fixS, zeroS, zero1, Sec.add, Sec.at, Sec.zero, ell_pt _ hc] <;> split <;> grind
  · have o : offP R c0 n := o
    simp only [fixS, zeroS, Sec.add, Sec.at, b.1 n o, if_pos o]; grind
  · simp only [fixS, zeroS, Sec.add, Sec.at, b.2 n o, if_pos o]; grind
theorem agree_tr {C : Id → Bool} {d : Strm} (hp : PE.Quiet C d.p) (hq : PE.Quiet C d.q) (ω : Om) {bk : Bx → Fin (2 ^ 128)}
    (hb : ∀ x, C x.1 = true → bk x = ω.2.2 x) : Agree C (PE.tr d (ω.1, ω.2.1, bk)) ω :=
  ⟨fun y c => by
    have c : C y.2.2.1 = true ∨ C y.2.2.2.1 = true ∨ 2 ^ 22 ≤ y.2.2.2.2.val := (Bool.or_eq_true_iff.1 c).imp id .inl
    simp only [PE.tr, PE.trF, hp _ _ _ _ c, hq _ _ _ _ c]; constructor <;> grind, hb⟩
theorem quietX : Quiet moves := fun R t x i hh v h fl c k st => by
  rw [moves_eq h k]
  split
  · rename_i kg
    have np : ¬ R.pk := PE.npk_of (by rw [kg]; decide)
    have G := MK.coreM R i t x.cs h fl.2 ⟨fl.1, .inl c⟩ k np (by unfold StructKB at st; rwa [if_neg np] at st)
    exact agree_tr (MK.amtK_quiet G _ _ _).1 (MK.amtK_quiet G _ _ _).2 v fun y c => by rw [MK.swK_cor h fl.2 c]
  · have e : R.kind = .batch := by cases e : R.kind <;> simp_all
    have X : MP.Ctx R i := ⟨h, fl.2, ⟨fl.1, .inl c⟩, ⟨e, (h.K_ok e).2⟩⟩
    exact agree_tr (MP.amt_quiet X _ _ _ _).1 (MP.amt_quiet X _ _ _ _).2 v (MK.swB_cor h fl.2 _)

end E2E.AD
