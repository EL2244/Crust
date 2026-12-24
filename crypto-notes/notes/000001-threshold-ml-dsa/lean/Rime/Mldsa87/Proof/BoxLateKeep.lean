import Rime.Mldsa87.Proof.BoxLateStep
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Box.Late
open Classical Finset Function Shared.Games _root_.Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn κ : Type} [Fintype Cn] [Nonempty Cn] {C' : PieceSet (Gs ρ W)} {O : Opener ρ Cn}
  {G : (z : Deep ρ W) → z.Ans}
def Common : Call ρ W → Prop | .commit .. | .ask .. | .askOff .. => False | _ => True
theorem inv_of {m m' : Mid ρ W} (ok : Inv O m) (hA : m'.k.A = m.k.A) (hb : m'.book = m.book) (hx : m'.x = m.x)
    (hs : ∀ j, (m.shares j).isSome → (m'.shares j).isSome) : Inv O m' where
  ok := by rw [hb]; exact ok.ok
  lead n i S e l := by rw [hA, hx]; rw [hb] at e; exact ok.lead n i S e l
  plain n i S e l := by rw [hx]; rw [hb] at e; exact ok.plain n i S e l
  loaded n e j hj := hs j (ok.loaded n (by rwa [hb] at e) j hj)
  quiet n e := by rw [hb]; rw [hx] at e; exact ok.quiet n e
  blank n e := by rw [hx]; rw [hb] at e; exact ok.blank n e
theorem planAt_none {m : Mid ρ W} (ok : m.book.Ok) (h : ∀ n, m.book.toks n = none) : planAt O G m = fun _ => pure none :=
  planAt_quiet fun n => ok.said_none fun k => by have := ok.asked n k; rw [h n] at this; cases this
theorem load_cases (s : Front ρ W κ) (i : Fin ρ.n) (E : Pieces ρ W) :
    (s.load C' i E).2.shares = s.shares ∨ (i ∉ W.C ∧ s.shares i = none) := by
  unfold Front.load; split
  · split_ifs <;> first | exact .inl rfl | exact .inr (by assumption)
  · exact .inl rfl
variable (C' G) in
abbrev after (x : Call ρ W) (m : Mid ρ W) : Mid ρ W := put (Hop.eval G (common C' x m)).2 m.x
theorem common_keeps (x : Call ρ W) (hx : Common x) {m : Mid ρ W} (ok : Inv O m) :
    Inv O (after C' G x m) ∧ bodyAt O (after C' G x m) = bodyAt O m ∧ planAt O G (after C' G x m) = planAt O G m := by
  generalize hm' : after C' G x m = m'
  have ex : m'.x = m.x := hm' ▸ rfl
  cases x with
  | commit | ask | askOff => exact hx.elim
  | f y | gm h => subst hm'; exact ⟨ok, rfl, rfl⟩
  | ct tk mu =>
    have e : m' = m := by rw [← hm']; simp only [after, common, eval_map]; rfl
    rw [e]; exact ⟨ok, rfl, rfl⟩
  | digits tk mu k =>
    have e : m' = m := by rw [← hm']; simp only [after, common, eval_map]; rfl
    rw [e]; exact ⟨ok, rfl, rfl⟩
  | offset tk mu k =>
    have e : m' = m := by rw [← hm']; simp only [after, common, eval_map]; rfl
    rw [e]; exact ⟨ok, rfl, rfl⟩
  | tries => subst hm'; exact ⟨inv_of ok rfl rfl rfl fun _ h => h, rfl, rfl⟩
  | deal img =>
    have e : m'.k = m.k ∧ m'.book = m.book ∧ m'.shares = m.shares := by
      rw [← hm']; simp only [after, put, common, eval_pure, Front.deal]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    exact ⟨inv_of ok (by rw [e.1]) e.2.1 ex fun j h => by rw [e.2.2]; exact h,
      bodyAt_congr (by rw [e.1]) (by rw [ex]) (by rw [e.2.1]) (by rw [ex]),
      planAt_congr (by rw [e.1]) (by rw [ex]) (by rw [e.2.1]) (by rw [e.2.1]) (by rw [ex]) e.2.2⟩
  | load i E =>
    have e : m'.k = m.k ∧ m'.book = m.book ∧ m'.x = m.x := by
      refine and_assoc.1 ⟨?_, ex⟩
      rw [← hm']; simp only [after, put, common, eval_pure, Front.load]; split
      · split_ifs <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    have sh : m'.shares = (m.load C' i E).2.shares := by rw [← hm']; rfl
    refine ⟨inv_of ok (by rw [e.1]) e.2.1 e.2.2 fun j h => by rw [sh, load_shares j h]; exact h, ?_, ?_⟩
    · exact bodyAt_congr (by rw [e.1]) (by rw [e.2.2]) (by rw [e.2.1]) (by rw [e.2.2])
    · by_cases t : ∃ n, (m.book.toks n).isSome
      · obtain ⟨n, hn⟩ := t
        have same : m'.shares = m.shares := by
          rw [sh]
          rcases load_cases (C' := C') m i E with c | c
          · exact c
          · have := ok.loaded n hn i c.1; rw [c.2] at this; cases this
        exact planAt_congr (by rw [e.1]) (by rw [e.2.2]) (by rw [e.2.1]) (by rw [e.2.1]) (by rw [e.2.2]) same
      · push_neg at t
        have t' (n) : m.book.toks n = none := Option.not_isSome_iff_eq_none.1 (by simpa using t n)
        rw [planAt_none ok.ok t', planAt_none (by rw [e.2.1]; exact ok.ok) fun n => by rw [e.2.1]; exact t' n]
  | activate tk total lists =>
    subst hm'
    have e : (after C' G (.activate tk total lists) m).k = m.k ∧ (after C' G (.activate tk total lists) m).book =
        (m.book.activate tk total lists).2 ∧ (after C' G (.activate tk total lists) m).x = m.x ∧
        (after C' G (.activate tk total lists) m).shares = m.shares := ⟨rfl, rfl, rfl, rfl⟩
    have o := ok.ok.activate tk total lists
    refine ⟨⟨by rw [e.2.1]; exact o, fun n i S h l => ?_, fun n i S h l => ?_, fun n h j hj => ?_, fun n h => ?_,
      fun n h => ?_⟩, ?_, ?_⟩
    · rw [e.2.1, activate_toks] at h; exact ok.lead n i S h l
    · rw [e.2.1, activate_toks] at h; exact ok.plain n i S h l
    · rw [e.2.1, activate_toks] at h; exact ok.loaded n h j hj
    · rw [e.2.1, activate_said]; exact ok.quiet n h
    · rw [e.2.1, activate_toks] at h; exact ok.blank n h
    · exact bodyAt_congr rfl rfl (by rw [e.2.1, activate_asked]) rfl
    · show planOn O m.k.A G (m.book.activate tk total lists).2.slots (m.book.activate tk total lists).2.said m.x.2 m.x.1.bares
        m.shares = planOn O m.k.A G m.book.slots m.book.said m.x.2 m.x.1.bares m.shares
      rw [activate_said]
      funext c
      unfold planOn
      by_cases sl : (m.book.activate tk total lists).2.slots c.1 = m.book.slots c.1
      · rw [sl]
      · have ct : c.1 = tk := by_contra fun k => sl (activate_slots c.1 (.inl k))
        have none : m.book.slots tk = none := by
          by_contra k; exact sl (activate_slots c.1 (.inr (Option.ne_none_iff_isSome.1 k)))
        have nb : ¬ Begun m.book.said (.inl c) := fun ⟨n, f, h⟩ => by
          obtain ⟨a, j, hs, -⟩ := ok.ok.onto n c.1 c.2 f h; rw [ct, none] at hs; cases hs
        rw [ct, none, Option.elim_none]
        cases (m.book.activate tk total lists).2.slots tk with
        | none => rw [Option.elim_none]
        | some a => rw [Option.elim_some, if_neg fun k => nb k.2]
end Rime.Mldsa87.Box.Late
