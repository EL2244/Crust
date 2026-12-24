import Honest.PMain
import Honest.Rare
/-! The rare events of a batch, read on the streams. -/
namespace E2E.Hon.P
open Lean.Grind MM Fields Classical E2E.PP
open MM.Packed (outPoly Layout)
open MM.Packed.Lay
attribute [local instance] Semiring.natCast Ring.intCast
theorem lane_eq (ω : Om) (i j : Id) (l : Lab) (n : Nat) : lane ω.1 i l i j n = sP ω l i j n := by
  unfold lane; rw [vw_p, if_neg fun x => x.1 rfl]; rfl
theorem dealt_eq (R : Par) (ω : Om) (n g : Nat) : dealt0 R ω.1 n g = d0 R ω n (slP g) ∧ dealt1 R ω.1 n = d1 R ω n 0 := by
  simp only [dealt0, dealt1, d0, d1, outPoly, lane_eq, and_self]
variable {R : Par} {A : Mat} {ω : Om} {key : Id → Vec} {sd : Side} (H : Hyp R sd)
include H
theorem sq_true {u g : Nat} (hu : u < R.task.R) (hg : g < R.kap) :
    op R A ω key sd 3 u g = dealt0 R ω.1 (isrc R.task u) g * dealt0 R ω.1 (isrc R.task u) g := by
  have o := opened_true (A := A) (ω := ω) (key := key) H (n := 3) (j := u) (Nat.le_refl 3) (by omega) hu hg
  have b : isrc R.task u < Packed.Lay.base R.task := (Layout.idx Layout.PM_pos (b_pos R.task) hu).2.2.1
  rw [open3, tz H (n := 3) hu ⟨by omega, by omega, by omega⟩, a_dealt H b hg] at o
  rw [o, (dealt_eq R ω _ g).1]; grind
theorem coin_true {r e x : Nat} (hr : (r = 10 ∧ e = 1 ∧ x = 1) ∨ (r = 14 ∧ e = 3 ∧ x = 0)) : R.pCoin (cs R A ω key sd) r x = eltP R ω.1 e := by
  have bw := Layout.baseW_eq (T := R.task)
  have d := (Snd.dists H.ok H.pk (p := 16291530649) (by decide)).2.2
  have l := (hon_sizes H.ok H.pk).2.2.2
  rw [H.hon_eq] at d l
  unfold Par.pCoin eltP eltAt
  refine XP.ofCoords_congr fun k hk => ?_
  have k8 : k < 12 := Setting.dimP ▸ hk
  have lt : Layout.iel R.task e k < baseW R.task := by unfold Layout.iel; omega
  have s : Layout.srcWN R.task (Layout.iel R.task e k) = some (Layout.iel R.task e k) := if_pos lt
  simp only [Nat.zero_add, s, Option.getD_some]
  rw [(dealt_eq R ω _ 0).2, ← b_dealt (A := A) (key := key) H lt,
    (fit_sub (D_subS H.pk) (consW (A := A) (ω := ω) (key := key) H (n := Layout.iel R.task e k) (by omega))).eq_interp d l]
  refine lsum_congr fun i hi => congrArg _ ?_
  have h17 : r < 17 := by omega
  obtain ⟨L, eL, hL⟩ : ∃ L, R.lst r = some L ∧ L.snd = R.D := by
    rw [lst_eq H.pk]; rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl, rfl⟩
  have t : ((tr R A ω key sd i).take r).length = r := by rw [List.length_take, ((lens R A ω key sd).2.2 i).1]; omega
  dsimp only
  rw [own H h17 eL (hL ▸ hi), send_ent, t, onW_take R _ _ _ (by omega), atW_eq H]
  unfold entOf
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [hi, Nat.reduceEqDiff, if_false, if_true, _root_.not_true]
    rw [Nat.mul_one, Snd.getD_right _ _ _ (by simp [tab]), Snd.tab_getD _ _ k8]
  · simp only [hi, Nat.reduceEqDiff, if_false, if_true, _root_.not_true]
    rw [Nat.mul_zero, Nat.zero_add, Snd.tab_getD _ _ k8]
theorem few (nf : ¬ FewP R ω.1) : ¬ RareP R A ω key sd := by
  unfold RareP
  simp only [← (defs (R := R) (A := A) (ω := ω) (key := key) (sd := sd)).1, ← (defs (R := R) (A := A) (ω := ω) (key := key) (sd := sd)).2.1]
  rintro (⟨u, g, hu, hg, e⟩ | e | ⟨j, a, b, e⟩)
  · have s := sq_true (A := A) (ω := ω) (key := key) H hu hg
    refine nf (.inl ⟨u, g, hu, hg, ?_⟩)
    have z : dealt0 R ω.1 (isrc R.task u) g * dealt0 R ω.1 (isrc R.task u) g = 0 := s ▸ e
    show dealt0 R ω.1 (isrc R.task u) g = 0
    generalize dealt0 R ω.1 (isrc R.task u) g = y at z
    grind
  · exact nf (.inr (.inl (coin_true H (.inl ⟨rfl, rfl, rfl⟩) ▸ e)))
  · exact nf (.inr (.inr ⟨j, a, b, (coin_true H (.inr ⟨rfl, rfl, rfl⟩)).symm.trans e⟩))
theorem sig_eq {n g : Nat} (hn : n < R.task.R) (hg : g < R.kap) :
    B.sigW R (st R A ω key sd) ω n g = bitOf (dealt0 R ω.1 (R.task.wd * R.task.nmx + n) g) := by
  have b : isrc R.task n < Packed.Lay.base R.task := (Layout.idx Layout.PM_pos (b_pos R.task) hn).2.2.1
  have e1 := a_dealt (A := A) (ω := ω) (key := key) H b hg
  have e2 := (a_root (A := A) (ω := ω) (key := key) H hn hg).2
  rw [sq_true H hn hg] at e2
  rw [← (dealt_eq R ω _ g).1] at e1
  unfold B.sigW signOf bitOf
  rw [show secS R ω (st R A ω key sd) = aS R A ω key sd from rfl, e1, e2]; rfl
theorem drawn (nr : ¬ RareP R A ω key sd) (φ : ΦB R.K R.f) :
    Drawn R ω.1 (cs R A ω key sd) (drawB R.K R.f (B.free R (st R A ω key sd) ((cs R A ω key sd).take 16) ω φ)) := by
  obtain ⟨W⟩ := valSpec H.ok H.pk _ _ (struct (A := A) (ω := ω) (key := key) H nr)
  have g := good16 (A := A) (ω := ω) (key := key) H nr
  have pl := Val.places R.task
  obtain ⟨z1, z2, z3, z4⟩ := B.part_sizes
  have sg := fun {n g : Nat} => sig_eq (A := A) (ω := ω) (key := key) H (n := n) (g := g)
  have RR : 5600 * R.task.c ≤ R.task.R := by unfold Index.Task.R; omega
  have co : ∀ {t u : Nat}, t < 80 → u < 356 → coinOf R (B.sigW R (st R A ω key sd) ω) (t / R.kap) (t % R.kap) u =
      coinOf R (fun n h => bitOf (dealt0 R ω.1 (R.task.wd * R.task.nmx + n) h)) (t / R.kap) (t % R.kap) u := fun ht hu =>
    have p := B.att_place H.ok H.pk ht
    sg (B.coin_lt p.2.2 hu) p.2.1
  have cr : ∀ {t s : Nat}, t < 80 → s < 2 → candR R (B.sigW R (st R A ω key sd) ω) (2 * (t / R.kap) + s) (t % R.kap) =
      candR R (fun n h => bitOf (dealt0 R ω.1 (R.task.wd * R.task.nmx + n) h)) (2 * (t / R.kap) + s) (t % R.kap) := fun {t s} ht hs => by
    unfold candR Index.wordR
    rw [show (2 * (t / R.kap) + s) / 2 = t / R.kap by omega, show (2 * (t / R.kap) + s) % 2 = s by omega]
    exact Sig.Circ.numN_congr fun j hj => co ht (by unfold Index.oR Index.oA; omega)
  have ce : R.cand (cs R A ω key sd) = R.candP ((cs R A ω key sd).take 16) := (candP_take R _ (by omega)).symm
  unfold Drawn
  dsimp only
  rw [ce]
  generalize (cs R A ω key sd).take 16 = c0 at W g ⊢
  refine ⟨fun n hn => ?_, ?_, fun t => ⟨⟨fun c => ?_, fun c => ?_⟩, fun c => ?_⟩, fun n hn => ?_⟩
  · simp only [drawB, B.ofFin_ltB _ _ hn, B.free]
    rw [B.fp_val, (dealt_eq R ω _ 0).2]; exact b_dealt H (by omega)
  · refine Prod.ext (B.partOf_congr _ fun j e hj he => ?_) (B.partOf_congr _ fun j e hj he => ?_)
    · have v : B.Vs (false, j, e) := show j < 57344 ∧ e < 9 by omega
      have l := B.npl_lt H.ok H.pk v
      exact (B.free_sg v).trans (sg (by omega) l.2)
    · have v : B.Vs (true, j, e) := show j < 65536 ∧ e < 14 by omega
      have l := B.npl_lt H.ok H.pk v
      exact (B.free_sg v).trans (sg (by omega) l.2)
  · have hx := (B.cand_spec c).1
    exact ⟨hx, fun s hs => cr hx hs ▸ B.cand_lt H.ok H.pk W g c hs⟩
  · have p := B.att_place H.ok H.pk c.1
    have b : ∀ s, s < 2 → R.opened c0 (2 * (t / R.kap) + s) (t % R.kap) = 1 := fun s hs => by
      rw [W.bits _ _ g.rel _ (by omega) _ p.2.1]
      exact Sig.iv_true (by have := c.2 s hs; rw [← cr c.1 hs] at this; exact this)
    unfold Par.candP
    dsimp only
    rw [if_pos ⟨c.1, b 0 (by omega), b 1 (by omega)⟩]; rfl
  · have hx := (B.cand_spec c).1
    simp only [drawB, hx, dif_pos]
    refine B.kitOf_congr (fun u hu hm => ?_) fun s hs => ?_
    · rw [B.tab2_lt _ hx hu, B.free_nz, if_neg hm]; exact co hx hu
    · rw [B.ofFin_ltB _ _ hs, B.free_r, if_pos c, Fin.val_ofNat, ← cr hx hs]
      exact Nat.mod_eq_of_lt (B.cand_lt H.ok H.pk W g c hs)
  · have l := B.ext_lt H.ok H.pk hn
    obtain ⟨a, b⟩ := PE.inX_lt hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le a
    rw [Nat.add_sub_cancel_left] at b ⊢
    have e : (drawB R.K R.f (B.free R (st R A ω key sd) c0 ω φ)).ex m = ((B.free R (st R A ω key sd) c0 ω φ).2.2.2.1.2 ⟨m, b⟩).val :=
      congrArg Fin.val (B.ofFin_ltB _ _ b)
    rw [e, B.free_ex, if_pos hn, B.fp_val, (dealt_eq R ω _ 0).2]; exact b_dealt H (Nat.lt_of_lt_of_le l pl.2.2.1)
end E2E.Hon.P
theorem E2E.Hon.trueP : E2E.Hon.TrueP := fun R A ω key sd h kb w0 w1 nf =>
  have H : P.Hyp R sd := ⟨h, kb, w0, w1⟩
  have nr := P.few (A := A) (key := key) H nf
  ⟨P.passes H nr, _, P.out_at H nr (P.φ0 _ _), (P.defs (R := R) (A := A) (ω := ω) (key := key) (sd := sd)).1 ▸ P.drawn H nr _⟩
