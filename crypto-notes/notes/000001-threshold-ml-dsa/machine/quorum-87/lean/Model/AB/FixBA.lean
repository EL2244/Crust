import Model.AB.FixA
/-! The views of a batch at its first pass. -/
namespace E2E.AB.FB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass lawK hk hidK hidB liveOf passOf)
open AW (QS AS kindOf StS Us Lt funZ setU setT)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Par.outAt tab

noncomputable def vw (b : LR) (c0 : List Common) (yk : Nat → Fq) (st : Nat → Nat) (C : List Id) (kn : Nat → Nat → Fq) : Views :=
  ⟨fun j => (b.vis c0 (visB b.R.K yk st) j).add (b.own j), fun _ => .zero, C, b.R.S, b.R.valid c0, liveOf b.R c0, b.R.inX, kn⟩
variable {b : LR} {c0 : List Common} {yk st C kn} (ok : b.R.Ok) (kb : b.R.kind = .batch)
theorem sub_add (a y : Sec) : a.add (y.sub a) = y :=
  PB.Alg.sec_ext (fun n => by simp only [Sec.add, Sec.sub]; grind) fun n => by simp only [Sec.add, Sec.sub]; grind
theorem own_low (j : Id) {n : Nat} (h : n < pv) : (b.own j).p n = 0 := by
  simp only [LR.own, Par.priv, privAt, if_pos h, ite_self]
theorem interp0 (H : List Id) (x : FP) : interp ptP H (fun _ => 0) x = 0 := MM.lsum_eq_zero fun _ _ => by grind
include kb in
theorem vis_high (y : Sec) (j : Id) {n : Nat} (h : pv ≤ n) (z : y.p n = 0) : (b.vis c0 y j).p n = 0 := by
  simp only [LR.vis, LR.ext, LR.a0, extS, secOf, Sec.add, Sec.sub, Sec.at, PB.Tr.out_high kb _ _ _ _ h, interp0, z]; grind
include kb in
theorem side_eq : b.side = b.R.hon b.R.S := by unfold LR.side; rw [if_neg (by rw [kb]; nofun)]
include ok in
theorem vis_fit (ft : FitS b.R.f olds (b.ext c0) (b.a0 c0)) (y : Sec) : FitS b.R.f olds (b.vis c0 y) y := by
  have := PB.Tr.FitS.add ft (PB.Tr.fitS_at ok.S_cor olds (y.sub (b.a0 c0)))
  rwa [sub_add] at this
theorem digit {m x l n : Nat} (w : Nat) (h : m = 8192 * w + 8192 * x + 60 * l + n) (hl : l < 128) (hn : n < 60) : m % 8192 / 60 = l := by
  rw [(PW.Fm.cut (m := m) (d := 8192) (r := n + 60 * l) (q := w + x) (by omega) (by omega)).1]; exact (PW.Fm.cut rfl hn).2
theorem a0' (a : FP) : a + 0 = a := by grind
include ok kb in
theorem vw_ok (ft : FitS b.R.f olds (b.ext c0) (b.a0 c0)) (p : C.Perm b.R.cOld) (xk d t) :
    (vw b c0 yk st C kn).Ok ⟨b.R.f, 32, b.side, xk, d, t⟩ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := PB.Tr.set_facts ok
  have lt : ∀ i ∈ b.side, i.val < 128 ∧ b.R.C i = false := fun i m => by
    rw [side_eq kb] at m; exact ⟨ok.S_old i (PB.Tr.mem_hon.1 m).1, (PB.Tr.mem_hon.1 m).2⟩
  have hi : ∀ i l m, l ∈ b.side → m % 8192 / 60 = l.val → ((vw b c0 yk st C kn).a i).p (pd + m) = 0 := fun i l m q e => by
    show (b.vis c0 _ i).p _ + (b.own i).p _ = 0
    rw [vis_high kb _ i (by unfold pv pd; omega) (if_neg (by unfold pd; omega))]
    simp only [LR.own, Par.priv, if_pos kb, Par.viewAt, PB.Tr.row_zero _ _ (lt l q).2 _ e]; grind
  refine ⟨⟨s1, p.nodup_iff.2 s2, fun i m => s3 i ?_, s4, p.length_eq ▸ s5, ?_⟩, ⟨List.nodup_range.sublist List.filter_sublist, fun x m => ?_⟩,
    PB.Tr.ins_facts b.R, fun n h1 h2 => ?_, fun i _ l q x n hx hn => ?_⟩
  · exact (List.mem_append.1 m).elim (List.mem_append_left _) fun m => List.mem_append_right _ (p.mem_iff.1 m)
  · show b.side = b.R.S.filter (· ∉ C)
    rw [side_eq kb, s6]; exact List.filter_congr fun i _ => by simp only [p.mem_iff]
  · exact ⟨List.mem_range.1 (List.mem_filter.1 m).1, (List.mem_filter.1 m).2⟩
  · have := (((vis_fit ok ft (visB b.R.K yk st)).1 n).subset (T := b.side) fun i m => mem_olds.2 (lt i m).1).congr
      (sh' := fun i => ((vw b c0 yk st C kn).a i).p n) fun i _ => (congrArg (_ + ·) (own_low i h2)).trans (a0' _)
    rwa [show (visB b.R.K yk st).p n = 0 from if_neg (by omega)] at this
  · have := (lt l q).1
    exact ⟨hi i l _ q (digit (x := x) 0 (by omega) this hn), hi i l _ q (digit (x := x) 32 (by omega) this hn)⟩
include ok kb in
theorem zero_eq (p : C.Perm b.R.cOld) (r : Raw) (j : Id) :
    AW.zeroAt b.R.f C (AW.mskB (vw b c0 yk st C kn)) (rawOf r) j = zeroS b.R c0 r j := by
  have K := (ok.K_ok kb).1
  have nk : ¬ b.R.kind = .keygen := by rw [kb]; nofun
  have m1 : ∀ n, (AW.mskB (vw b c0 yk st C kn)).1 n = true ↔ ¬ offP b.R c0 n := fun n => by
    unfold offP; rw [if_neg nk, K]
    simp only [AW.mskB, vw, liveOf, Bool.or_eq_true, decide_eq_true_eq]
    by_cases c1 : n < 3840
    · exact iff_of_true (.inl c1) fun z => by omega
    rw [or_iff_right c1, and_iff_right (by omega)]
    split
    · exact not_not.symm
    split
    · rw [decide_eq_true_eq]; exact not_not.symm
    · exact Option.isSome_iff_ne_none
  have m2 : ∀ n, (AW.mskB (vw b c0 yk st C kn)).2 n = true ↔ ¬ offQ b.R n := fun n => by
    unfold offQ; rw [if_neg nk, K]
    simp only [AW.mskB, decide_eq_true_eq]; omega
  refine PB.Alg.sec_ext (fun n => ?_) fun n => ?_ <;> simp only [AW.zeroAt, zeroS, m1, m2, ite_not, AW.zero1, zero1, ell_perm _ p, p.length_eq]
include ok in
theorem zero_fit (r : Raw) : FitS b.R.f olds (zeroS b.R c0 r) .zero := by
  refine ⟨fun n => ?_, fun n => ?_⟩ <;> simp only [zeroS] <;> split
  · exact Fit.const ..
  · exact ⟨_, AW.zero1_poly ptP ok.S_cor _, fun _ _ => rfl, by simp only [AW.zero1, Sec.zero]; grind⟩
  · exact Fit.const ..
  · exact ⟨_, AW.zero1_poly ptQ ok.S_cor _, fun _ _ => rfl, by simp only [AW.zero1, Sec.zero]; grind⟩
theorem ar1 {F : Type} [Field F] (e v a l o z h p : F) : e + (v - a) * l + o + z + h * l + p = e + (v + h - a) * l + z + (o + p) := by grind
include ok kb in
/-- The outputs on which funS works are those that the pass fixes. -/
theorem out_eq (p : C.Perm b.R.cOld) {k : FKey} {B : HBat} (hB : B.f = b.R.f ∧ B.K = b.R.K ∧ B.H = b.side) {V : Views} (r : Raw) (y : HR) (c : Id)
    (hV : V.a c = ((vw b c0 yk B.d.sh C kn).a c).add (zeroS b.R c0 r c) ∧ V.C = C ∧ V.live = liveOf b.R c0 ∧ V.ins = b.R.inX) :
    let s := fixed (b, y) c0 ((visB b.R.K yk B.d.sh).add (hidB k B.f B.K V.live V.ins B.xk B.d), fun _ => 0, B.lt) r
    V.out k B c = outV s c ∧ AW.low (V.out k B c) = s.2.O c := by
  intro s
  have e : V.out k B c = (s.2.O c).add (s.2.W c) := by
    refine PB.Alg.sec_ext (fun n => ?_) fun n => ?_ <;>
      simp only [s, Views.out, hV.1, hV.2.1, vw, fixed, if_pos kb, LR.vis, Sec.add, Sec.sub, Sec.at, ell_perm _ p, HBat.st, hB.2.2] <;> exact ar1 ..
  refine ⟨e.trans (if_neg (show ¬ b.R.kind = _ by rw [kb]; nofun)).symm, ?_⟩
  rw [e]
  refine PB.Alg.sec_ext (fun n => ?_) fun n => ?_
  · simp only [AW.low]; split
    · next h => simp only [s, fixed, if_pos kb, Sec.add, own_low c h, privAt, if_pos h]; grind
    · next h =>
      have h := Nat.le_of_not_lt h
      have i := (PB.Tr.ins_facts b.R).2 n h
      have x : ¬ n < 3840 ∧ xb ≤ n := by unfold pv at h; unfold xb; omega
      show 0 = (b.vis c0 _ c).p n + (zeroS b.R c0 r c).p n
      rw [vis_high kb _ c h (by simp only [Sec.add, visB, hidB, newB, hV.2.2.2, if_neg x.1, if_pos x.2, i]; grind),
        show (zeroS b.R c0 r c).p n = 0 from if_pos (by
          unfold offP; rw [if_neg (by rw [kb]; nofun), if_pos x.2, i]; exact ⟨by omega, nofun⟩), a0']
  · simp only [s, AW.low, fixed, if_pos kb, Sec.add, LR.own, Par.priv]; grind

end E2E.AB.FB
