import MoulinBinary.WideF
import Small.VecTop
/-! The lowering with words in one access is sound. -/
namespace Small.Wide
open Threshold Threshold.Processor
open Lang Ir

variable (C : Cfg) (names : List Nat)
theorem lowE_wide : lowE (C.wide names) = lowE C.bare := by
  funext x ix e n
  induction e generalizing ix n <;> simp only [lowE, *] <;> rfl
theorem lowS_wide : lowS (C.wide names) = lowS C.bare := by
  funext x y n; simp only [lowS, lowE_wide]; rfl
theorem lowT_wide : lowT (C.wide names) = lowT C.bare := by
  funext x c n; unfold lowT; rw [lowE_wide]
theorem lowArgs_wide : lowArgs (C.wide names) = lowArgs C.bare := by
  funext x es vs n
  induction es generalizing vs n with
  | nil => rfl
  | cons e es ih => cases vs <;> simp only [lowArgs, lowE_wide, ih]
theorem lowArrs_wide : lowArrs (C.wide names) = lowArrs C.bare := by
  funext x ys as n
  induction ys generalizing as n with
  | nil => cases as <;> rfl
  | cons y ys ih => cases as <;> simp only [lowArrs, lowS_wide, ih]
/-- In the body of an entry, lowW is lowC. -/
theorem lowW_eq (c : Stmt) :
    ∀ x n, lowC (C.wide names) c x n = lowW C.bare (C.lanes names).vec c false x n := by
  induction c with
  | seq a b iha ihb => intro x n; simp only [lowC, lowW, iha, ihb]
  | ite c a b iha ihb => intro x n; simp only [lowC, lowW, iha, ihb, lowT_wide]
  | «for» i lo hi b ih => intro x n; simp only [lowC, lowW, ih, lowE_wide]
  | call g b res dst args arrs ih =>
    intro x n
    simp only [lowC, lowW, both, plain, folds, Bool.false_and, Bool.or_false, ih, Bool.false_eq_true, if_false, Option.none_or, Option.bind_eq_bind, Option.bind_assoc,
      Option.pure_def, Option.bind_some, lowE_wide, lowArgs_wide, lowArrs_wide]
    rfl
  | _ => intro x n; simp only [lowC, lowW, lowE_wide, lowS_wide, lowArrs_wide] <;> rfl
variable {C names}
theorem world_of {P tbl L} {c : Call} (O : Oracle) {m : State} {ins} (hL : Linked (C.wide names) P tbl c.I L)
    (hr : c.Ready m ins) : World (c.globe C.bare O P tbl [] m) (C.lanes names).vec L := by
  have tab : ∀ p ∈ L, ∀ T ∈ p.tables, (c.globe C.bare O P tbl [] m).tab T := fun p hp T hT => tabAt_of hr (hL.tables p hp T hT)
  refine ⟨globe_ok (C := C.bare) (fun _ _ _ h => by cases h) O ⟨hL.outs, nofun, nofun, nofun⟩ hr, lanes_sound C names, fun p hp =>
    ⟨⟨fun q hq => ⟨(hL.calls p hp q hq).1, fun e => ?_⟩, hL.hooks p hp, fun e he T hT => tab p hp T ?_, fun _ => hL.outs⟩, fun T hT => tab p hp T ?_⟩⟩
  · obtain ⟨f, i, a, b, k⟩ := (hL.calls p hp q hq).2 e
    cases a
    exact ⟨i, b, k⟩
  · exact List.mem_flatMap.2 ⟨e, List.mem_cons_of_mem _ he, hT⟩
  · exact List.mem_flatMap.2 ⟨_, List.mem_cons_self, hT⟩
/-- Part L (`Lowers`) holds for the code with words in one access. -/
theorem _root_.Small.wide_lowers (C : Cfg) (names : List Nat) : Lowers (C.wide names) := by
  intro P tbl L p q f y n ps me c O m ins hs ⟨sc, hc⟩ hh hL hq hy hk hm hr hn
  have hW := world_of O hL hr
  have hG := hW.ok
  obtain ⟨fits, r, big⟩ := big_entry hc O c.durable ins hn
  simp only [Proc.shape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := hs
  rw [← hh] at s1 s2 s3 fits big hy
  simp only [lowFn, ← hh, hy, s4, lowE, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.exists, Prod.mk.injEq, Nat.two_pow_pos, if_true] at hq
  obtain ⟨b, f', hb, rfl, rfl⟩ := hq
  simp only [ranked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at hk
  obtain ⟨bl, m1, a1, l1, l2⟩ := entry_mem (C := C.bare) (P := P) (tbl := tbl) (L := []) O hr
    ⟨ps, .seq (if y.scr < y.frame then .zero y.scr (y.frame - y.scr) else .skip) (.seq b .skip), .lit 0, y.scr, y.frame⟩ s1 s2 s3 fits
  obtain ⟨-, -, -, s1, bl', e1, d1, r1, sc1, -⟩ := enter_sound (d := ⟨c.P.code, c.P.io, c.P.work, c.P.arr, c.lens, c.durable⟩)
    (enter := run (c.env O P) me.deep) hG hy (show c.P.work + y.frame ≤ c.P.work + c.work by have := hk.1; omega) ⟨rfl, rfl, rfl⟩ m1 a1
    (by rw [l1, ← passed_eq]; rfl) fun _ => l2
  have fit : Fit (c.globe C.bare O P tbl [] m) me.deep (c.P.work + y.frame) b := fun g hg => by
    obtain ⟨i, hi, x1, x2⟩ := hk.2 g (List.mem_append_right _ (List.mem_append_left _ hg))
    exact ⟨i, hi, show _ ≤ c.P.work + c.work by omega, x2⟩
  have d0 : s1.done = 0 := d1
  obtain ⟨u, z, s2, e2, nl, k⟩ := claimW hW p.body false y n b f' (lowW_eq C names _ y n ▸ hb) (hW.procs p List.mem_cons_self).1 me.deep _ bl' _ _ s1 _ r fit r1 sc1 (by rw [d0]; exact big)
  rw [d0] at k
  rcases r with _ | ⟨m', k'⟩
  · obtain ⟨rfl, -, k⟩ := k
    exact ⟨u, true, s2, exec_seq e1 (exec_exit e2), nl, k _⟩
  · obtain ⟨rfl, -, -, -, k⟩ := k
    exact ⟨u, false, s2, (exec_seq e1 (exec_seq e2 exec_skip)).trans (by simp), nl, k _⟩

end Small.Wide
