import Honest.PEqs
import Honest.PCheck
import Honest.PForm
import Honest.KBase
/-! The outputs. -/
namespace E2E.Hon.P
open Lean.Grind MM Fields Classical E2E.PP
open MM.Index (rank cdiv)
open MM.Packed (outPoly Layout)
open MM.Packed.Lay
attribute [local instance] Semiring.natCast Ring.intCast
theorem supp_draw {α β : Type} [FinT α] {g : α → β} {d : Skel.Dist β} (e : Skel.Dist.Eqv ((unifT α).map g) d) (x : α) : d.Supp (g x) := by
  refine Classical.byContradiction fun n => ?_
  have z : d.E (fun y => if y = g x then 1 else 0) = 0 :=
    (Skel.Dist.E_congr_supp fun y hy => if_neg fun c : y = g x => n (c ▸ hy)).trans d.E_zero
  rw [← e, Skel.Dist.E_map] at z
  have m : x ∈ univ α := mem_univ x
  have p : (0 : Rat) < ((univ α).length : Rat)⁻¹ := Rat.inv_pos.2 (Rat.natCast_pos.2 (List.length_pos_of_mem m))
  have l := Skel.le_lsum_of_mem (u := (unifT α).atoms) (f := fun w => w.2 * if g w.1 = g x then 1 else 0)
    (fun w hw => Rat.mul_nonneg ((unifT α).nn w hw) (by split <;> decide)) (y := (x, ((univ α).length : Rat)⁻¹)) (List.mem_map.2 ⟨x, m, rfl⟩)
  have z' : Skel.lsum (unifT α).atoms (fun w => w.2 * if g w.1 = g x then 1 else 0) = 0 := z
  rw [z'] at l
  simp only [if_true, Rat.mul_one] at l
  exact absurd p (Rat.not_lt.2 l)
theorem fit_congr {F : Type} [Field F] {pt : Id → F} {d : Nat} {G : List Id} {s s' : Id → F} {v : F} (e : ∀ i ∈ G, s' i = s i)
    (h : Fit pt d G s v) : Fit pt d G s' v := h.imp fun _ x => ⟨x.1, fun i hi => (e i hi).trans (x.2.1 i hi), x.2.2⟩
theorem fit_sub {F : Type} [Field F] {pt : Id → F} {d : Nat} {G G' : List Id} {s : Id → F} {v : F} (e : G' ⊆ G)
    (h : Fit pt d G s v) : Fit pt d G' s v := h.imp fun _ x => ⟨x.1, fun i hi => x.2.1 i (e hi), x.2.2⟩

variable {R : Par} {A : Mat} {ω : Om} {key : Id → Vec} {sd : Side} (H : Hyp R sd)
include H
theorem tests (nr : ¬ RareP R A ω key sd) {r : Nat} (h17 : r < 17) : R.testP ((cs R A ω key sd).take r) ((cs R A ω key sd).getD r .nil) := by
  by_cases c9 : r = 9
  · subst c9; exact test9 H nr
  by_cases c : r = 10 ∨ r = 12 ∨ r = 14
  · exact test_coins H nr c
  by_cases c15 : r = 15
  · subst c15; exact test15 H nr (good H nr)
  have l : ((cs R A ω key sd).take r).length = r := by rw [List.length_take, (lens R A ω key sd).1]; omega
  unfold Par.testP
  simp only [l]
  exact ⟨fun e => absurd e c9, fun e => absurd (.inl e) c, fun e => absurd (.inr (.inl e)) c, fun e => absurd (.inr (.inr e)) c,
    fun e => absurd e c15⟩
theorem struct (nr : ¬ RareP R A ω key sd) : Struct R (st R A ω key sd) ((cs R A ω key sd).take 16) where
  len := by rw [List.length_take, (lens R A ω key sd).1]; rfl
  joined _ _ := ⟨J0, rfl⟩
  coms j _ := by rw [st_tr, ((lens R A ω key sd).2.2 j).2]
  tests r hr := by
    obtain ⟨j, hj⟩ : ∃ j, j ∈ R.S := List.exists_mem_of_length_pos (by have := H.ok.S_len; omega)
    have f := form (A := A) (ω := ω) (key := key) H (r := r) (by omega) (S_sub hj)
    rw [rep_at R A ω key sd (by omega)] at f
    rw [getD_take _ hr, List.take_take, Nat.min_eq_left (by omega)]
    exact ⟨tests H nr (by omega), f.2.1, f.1⟩
theorem shr_eq {i : Id} (hi : i ∈ R.S) : shr R A ω key sd i = R.outAt ω (st R A ω key sd) (cs R A ω key sd) i := by
  rw [outAt_eq H.pk, atW_eq H, atQ_eq H, ← ((lens R A ω key sd).2.2 i).2]
  unfold shr
  simp only [H.kb, stop_S H.pk hi, ← (defs (R := R) (A := A) (ω := ω) (key := key) (sd := sd)).2.2 i]
theorem val_eq (nr : ¬ RareP R A ω key sd) : FitS R.f R.S (shr R A ω key sd) (val R A ω key sd) ∧ val R A ω key sd = R.outP (cs R A ω key sd) (bW R A ω key sd) (uQ R A ω key sd) := by
  have o := out_fit H.ok H.pk (good (A := A) (ω := ω) (key := key) H nr)
  rw [H.hon_eq] at o
  have v : val R A ω key sd = R.outP (cs R A ω key sd) (bW R A ω key sd) (uQ R A ω key sd) := by
    rw [← o.2]
    exact sec_ext (funext fun n => lsum_congr fun i hi => by simp only [shr_eq H hi]) (funext fun n => lsum_congr fun i hi => by simp only [shr_eq H hi])
  rw [v]
  exact ⟨⟨fun n => fit_congr (fun i hi => by rw [shr_eq H hi]) (o.1.1 n), fun n => fit_congr (fun i hi => by rw [shr_eq H hi]) (o.1.2 n)⟩, rfl⟩
theorem wt_sum' {p : Nat} [FermatPrime p] (hp : 256 < p) {s : Id → Zp p} {v : Zp p} (f : Fit placePt R.f R.S s v) :
    lsum R.D (fun i => R.wt placePt i * s i) = v := by
  have d := (Snd.dists H.ok H.pk hp).2.2
  have l := (hon_sizes H.ok H.pk).2.2.2
  rw [H.hon_eq] at d l
  rw [← Share.wt_fit d (fit_sub (D_subS H.pk) f) l]
  exact lsum_congr fun i hi => by unfold Par.wt Share.wt; rw [if_pos hi]
theorem tell_eq {i : Id} (hi : i ∈ R.D) {N : Nat} (hN : N < 2816 * R.task.Kc) : ((hs R A ω key sd).getD 1 .nil i).tell.q.getD N 0 =
    R.rounded (vw ω i) i (R.xsP (vw ω i) i ((tr R A ω key sd i).take 1)) N - R.wt ptQ i * atQ R ω (st R A ω key sd) i N + padAt (vw ω i).s.q .round R.D i N := by
  have l : ((tr R A ω key sd i).take 1).length = 1 := by rw [List.length_take, ((lens R A ω key sd).2.2 i).1]; rfl
  rw [msg_at H (by omega), if_pos (S_sub (D_subS H.pk hi)), atQ_eq H, ← onQ_take R _ _ _ (Nat.le_refl 1)]
  generalize (tr R A ω key sd i).take 1 = u at l
  unfold Par.sendP
  simp only [l, hi, and_self, if_true, Nat.reduceEqDiff, if_false, Nat.reduceLeDiff]
  exact Snd.tab_getD _ _ hN
theorem xs_eq {i : Id} {N : Nat} (hN : N < 2816 * R.task.Kc) :
    R.xsP (vw ω i) i ((tr R A ω key sd i).take 1) (.inr N) = atW R ω (st R A ω key sd) i (R.xAt N) := by
  have a := Snd.xAt_lt R hN
  have b := Val.places R.task
  rw [atW_eq H]
  show R.onW _ _ _ _ = _
  unfold Par.onW
  have : Layout.srcWN R.task (R.xAt N) = some (R.xAt N) := if_pos (by omega)
  simp only [this, headD_take _ Reply.nil (Nat.le_refl 1)]
theorem rounded {c n : Nat} (hc : c < 32) (hn : n < 2816) : ∃ (X : Id → FP) (δ : FP),
    lsum R.D X + δ = (R.outP (cs R A ω key sd) (bW R A ω key sd) (uQ R A ω key sd)).p (E2E.base c + n) ∧
    (R.outP (cs R A ω key sd) (bW R A ω key sd) (uQ R A ω key sd)).q (2816 * c + n) + ypub R (cs R A ω key sd) (hs R A ω key sd) c n =
      lsum R.D (fun i => ((roundL n (X i).val (R.dither (vw ω i) (2816 * R.live (cs R A ω key sd) c + n)) : Int) : Fq)) + ((roundL n δ.val 0 : Int) : Fq) := by
  have K : R.K = 32 := (H.ok.K_ok H.kb).1
  have K' := (K_eq H.ok H.pk).1
  have κ := kap_eq H.ok H.pk
  have lv : R.live (cs R A ω key sd) c < R.task.Kc := (live_ok R (cs R A ω key sd)).1.lt c (by omega)
  generalize hv : R.live (cs R A ω key sd) c = v at lv
  have hN : 2816 * v + n < 2816 * R.task.Kc := by omega
  have d1 : (2816 * v + n) / 2816 = v := by omega
  have d2 : (2816 * v + n) % 2816 = n := by omega
  have hp : (R.task.crd c n).1 < R.task.b := R.task.crd_lt (by omega) hn
  have hg := R.task.crd_slot_lt c n
  have xa := Snd.xAt_lt R hN
  have pl := Val.places R.task
  refine ⟨fun i => R.addShare (vw ω i) i (R.xsP (vw ω i) i ((tr R A ω key sd i).take 1)) (2816 * v + n),
    op R A ω key sd 6 (R.task.crd c n).1 (R.task.crd c n).2, ?_, ?_⟩
  · have s : lsum R.D (fun i => R.addShare (vw ω i) i (R.xsP (vw ω i) i ((tr R A ω key sd i).take 1)) (2816 * v + n)) = bW R A ω key sd (R.xAt (2816 * v + n)) := by
      unfold Par.addShare
      rw [lsum_add, lsum_congr (g := fun i => R.wt ptP i * atW R ω (st R A ω key sd) i (R.xAt (2816 * v + n))) fun i _ => by rw [xs_eq H hN],
        wt_sum' H (by decide) (consW H (by omega)),
        lsum_congr (g := pad Fin.val R.D fun a b => stP ω .round a b (2816 * v + n)) fun i _ => (reads_p ω i).padAt _ _ _, pad_sum]
      grind
    have e1 : (E2E.base c + n - 2816) / 3710 = c := by unfold E2E.base; omega
    have e2 : (E2E.base c + n - 2816) % 3710 = n := by unfold E2E.base; omega
    have e3 : ¬ E2E.base c + n < 2816 := by unfold E2E.base; omega
    have e4 : ¬ xb ≤ E2E.base c + n := by unfold E2E.base xb; omega
    rw [s, ← b_ret H hp (κ ▸ hg)]
    simp only [Par.outP, e1, e2, e3, e4, if_false, show n < 3464 by omega, if_true, hn, show c < R.K by omega, _root_.not_true]
    simp only [Layout.ncA, Packed.Aff.fn, lsum_cons, lsum_nil]
    have m := R.task.xhat_match (R.live (cs R A ω key sd)) c hn
    rw [hv] at m
    have x : R.xAt (2816 * v + n) = R.task.un (R.task.n6 (R.lay (cs R A ω key sd)).live (R.task.crd c n).1) (R.task.crd c n).2 := by
      unfold Par.xAt; rw [d1, d2]; exact m.symm
    rw [x]; grind
  · have e1 : (2816 * c + n) / 2816 = c := by omega
    have e2 : (2816 * c + n) % 2816 = n := by omega
    have n2 : 2816 * v + n < R.task.n2 := by unfold Index.Task.n2; omega
    simp only [Par.outP, e1, e2, show c < R.K by omega, if_true, ypub, hv]
    rw [lsum_congr fun i hi => tell_eq H hi hN, lsum_add, lsum_sub, wt_sum' H (by decide) (consQ H n2),
      lsum_congr (g := pad Fin.val R.D fun a b => stQ ω .round a b (2816 * v + n)) fun i _ => (reads_q ω i).padAt _ _ _, pad_sum]
    simp only [Par.rounded, d2]
    grind
theorem good16 (nr : ¬ RareP R A ω key sd) : Good R ω (st R A ω key sd) ((cs R A ω key sd).take 16) :=
  have g := good (A := A) (ω := ω) (key := key) H nr
  ⟨g.consS, g.consW, g.consQ, by have := g.rel; unfold TrueOn at this ⊢; rwa [lay_take R _ (by omega)]⟩
theorem out_at (nr : ¬ RareP R A ω key sd) (φ : ΦB R.K R.f) : OutB R A ω key sd (drawB R.K R.f (B.free R (st R A ω key sd) ((cs R A ω key sd).take 16) ω φ)) := by
  obtain ⟨W⟩ := valSpec H.ok H.pk _ _ (struct (A := A) (ω := ω) (key := key) H nr)
  have g' := good16 (A := A) (ω := ω) (key := key) H nr
  have e := B.free_p H.ok H.pk W g' (φ := φ) (fun _ => 0) (fun _ => 0)
  rw [candP_take R _ (by omega), outP_take R _ (by omega)] at e
  have v := val_eq (A := A) (ω := ω) (key := key) H nr
  generalize hd : B.free R (st R A ω key sd) ((cs R A ω key sd).take 16) ω φ = ψ at e ⊢
  unfold OutB
  simp only [← (defs (R := R) (A := A) (ω := ω) (key := key) (sd := sd)).1, ← (defs (R := R) (A := A) (ω := ω) (key := key) (sd := sd)).2.1]
  refine ⟨v.1, supp_draw (lawB R.K R.f H.ok.f_pos H.ok.f_le) ψ, fun n => by rw [v.2, ← e]; rfl, fun c hc n hn => ?_⟩
  obtain ⟨X, δ, a, b⟩ := rounded (A := A) (ω := ω) (key := key) H hc hn
  refine ⟨X, δ, ?_, by rw [v.2]; exact b⟩
  have K : R.K = 32 := (H.ok.K_ok H.kb).1
  have e1 : (E2E.base c + n - 2816) / 3710 = c := by unfold E2E.base; omega
  have e2 : (E2E.base c + n - 2816) % 3710 = n := by unfold E2E.base; omega
  have e3 : ¬ E2E.base c + n < 2816 := by unfold E2E.base; omega
  have e4 : ¬ xb ≤ E2E.base c + n := by unfold E2E.base xb; omega
  rw [a, ← e]
  simp only [newB, e1, e2, e3, e4, if_false, show n < 3464 by omega, if_true, hn, show c < R.K by omega, _root_.not_true]
omit H in
def φ0 (K f : Nat) : ΦB K f := ((fun _ _ => false, fun _ _ => false), fun _ _ => false, fun _ _ => 0, (fun _ => 0, fun _ => 0), fun _ _ _ => 0, fun _ _ _ _ => 0)
end E2E.Hon.P
