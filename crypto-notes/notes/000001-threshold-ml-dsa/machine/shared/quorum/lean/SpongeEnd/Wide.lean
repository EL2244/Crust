import MoulinBinary.Wide
import Sponge.FullLowA
/-! The lowering with words in one access, for any sound code V in lanes. -/
namespace Small.Wide
open Threshold Threshold.Processor
open Lang Ir

variable (C : Cfg) (V : Proc → Option (Fn × (Dyn → Processor.K Unit)))
def over : Cfg := { C with vec := fun p => some (own C.bare V p) }
theorem over_like : (over C V).both = C.bare.both ∧ (over C V).tab = C.bare.tab := ⟨rfl, rfl⟩
/-- In the body of an entry, lowW is lowC. -/
theorem lowW_over (c : Stmt) :
    ∀ x n, lowC (over C V) c x n = lowW C.bare V c false x n := by
  induction c with
  | seq a b iha ihb => intro x n; simp only [lowC, lowW, iha, ihb]
  | ite c a b iha ihb => intro x n; simp only [lowC, lowW, iha, ihb, lowT_5 (over_like C V)]
  | «for» i lo hi b ih => intro x n; simp only [lowC, lowW, ih, lowE_5 (over_like C V)]
  | call g b res dst args arrs ih =>
    intro x n
    simp only [lowC, lowW, both, plain, folds, Bool.false_and, Bool.or_false, ih, Bool.false_eq_true, if_false, Option.none_or, Option.bind_eq_bind, Option.bind_assoc,
      Option.pure_def, Option.bind_some, lowE_5 (over_like C V), lowArgs_5 (over_like C V), lowArrs_5 (over_like C V)]
    rfl
  | _ => intro x n; simp only [lowC, lowW, lowE_5 (over_like C V), lowS_5 (over_like C V), lowArrs_5 (over_like C V)] <;> rfl
variable {C V} (hV : ∀ p q g, V p = some (q, g) → VecOk C.bare p q g ∨ MapOk p q g)
include hV
theorem world_over {P tbl L} {c : Call} (O : Oracle) {m : State} {ins} (hL : Linked (over C V) P tbl c.I L)
    (hr : c.Ready m ins) : World (c.globe C.bare O P tbl [] m) V L := by
  have tab : ∀ p ∈ L, ∀ T ∈ p.tables, (c.globe C.bare O P tbl [] m).tab T := fun p hp T hT => tabAt_of hr (hL.tables p hp T hT)
  refine ⟨globe_ok (C := C.bare) (fun _ _ _ h => by cases h) O ⟨hL.outs, nofun, nofun, nofun⟩ hr, hV, fun p hp =>
    ⟨⟨fun q hq => ⟨(hL.calls p hp q hq).1, fun e => ?_⟩, hL.hooks p hp, fun e he T hT => tab p hp T ?_, fun _ => hL.outs⟩, fun T hT => tab p hp T ?_⟩⟩
  · obtain ⟨f, i, a, b, k⟩ := (hL.calls p hp q hq).2 e
    cases a
    exact ⟨i, b, k⟩
  · exact List.mem_flatMap.2 ⟨e, List.mem_cons_of_mem _ he, hT⟩
  · exact List.mem_flatMap.2 ⟨_, List.mem_cons_self, hT⟩
theorem over_lowers : Lowers (over C V) := by
  intro P tbl L p q f y n ps me c O m ins hs ⟨sc, hc⟩ hh hL hq hy hk hm hr hn
  have hW := world_over hV O hL hr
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
  obtain ⟨u, z, s2, e2, nl, k⟩ := claimW hW p.body false y n b f' (lowW_over C V _ y n ▸ hb) (hW.procs p List.mem_cons_self).1 me.deep _ bl' _ _ s1 _ r fit r1 sc1 (by rw [d0]; exact big)
  rw [d0] at k
  rcases r with _ | ⟨m', k'⟩
  · obtain ⟨rfl, -, k⟩ := k
    exact ⟨u, true, s2, exec_seq e1 (exec_exit e2), nl, k _⟩
  · obtain ⟨rfl, -, -, -, k⟩ := k
    exact ⟨u, false, s2, (exec_seq e1 (exec_seq e2 exec_skip)).trans (by simp), nl, k _⟩

end Small.Wide
