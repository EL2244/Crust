import Adaptive.JShed
import SpongeJoin.LJReplay
import SpongeJoin.LJBridge
/-! What depends on ML-KEM or on the pad in Adaptive/JShed, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
variable [Kit]
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {pad : Tbl} {Ω : Pt → Big} {w w' : World Lang.Store}
  {x : Shade} {h0 : ∀ d, (x.W0 d).Fit} {z : ZA K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {v : Nat}

theorem onto_red {W U} {s : Shadow} (h : ∀ j < s.cnt, ∃ f, some (j, f) ∈ s.ix) (c : Cmd XQ) :
    SK.All (fun r => ∀ j < r.2.cnt, ∃ f, some (j, f) ∈ r.2.ix) (red code room W U E pad s c) := by
  cases c with
  | xof p => exact SK.All.bind' _ fun _ => h
  | make p =>
    simp only [red]; split
    · exact fun a => by cases a <;> first | exact fun b => b.elim | exact SK.All.bind' _ fun _ => h
    · exact h
  | claim p ek =>
    simp only [red]; split
    · exact SK.All.bind' _ fun _ => h
    · exact h
  | start p e other x y inp coins =>
    simp only [red]; split
    · split
      · exact SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => onto_push h _ _
      · exact h
    · exact h
  | call n e inp msg =>
    simp only [red]; split
    · split
      · exact SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => onto_set h _ _
      · exact h
    · exact h
  | copy n kg =>
    simp only [red]; split
    · split
      · exact SK.All.bind' _ fun _ => onto_push h _ _
      · exact h
    · exact h
  | hear p inp =>
    simp only [red]; split
    · exact SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => h
    · exact h
theorem Rel.shed {W : Num → Com} {U R s t p} (r : Rel U E W Ω R w s t b gs fs u) (hp : Honest W p) : Rel U E W Ω R (w.shed p) (s.shed p) t b gs fs u := by
  unfold Shadow.shed World.shed
  by_cases c : ∀ P ∈ w.procs, P.who.1 ≠ p.1 ∧ P.task.other ≠ p.1
  case neg => rw [if_neg c, if_neg fun z => c ((unread_shadow r.shadow.2.2.2 p).1 z)]; exact r
  rw [if_pos c, if_pos ((unread_shadow r.shadow.2.2.2 p).2 c)]
  refine ⟨⟨by dsimp only; rw [r.shadow.1], fun q => ?_, r.shadow.2.2⟩, r.flag, r.good, fun q e a y => ?_, fun q a => ?_, r.files, r.disk, r.size,
    fun n Q a => ?_, r.inj, r.keys, r.log, r.counts⟩
  · dsimp only
    by_cases e : q = p
    · subst e; rw [st_upd_eq, st_upd_eq]; rfl
    · rw [st_upd_ne _ _ e, st_upd_ne _ _ e]; exact r.shadow.2.1 q
  · dsimp only at y ⊢
    by_cases n : q = p
    · subst n; rw [st_upd_eq] at y; cases y
    · rw [st_upd_ne _ _ n] at y ⊢; exact r.made q e a y
  · dsimp only
    rw [st_upd_ne _ _ fun n : q = p => a (n ▸ hp)]; exact r.claimed q a
  · obtain ⟨hq, k⟩ := r.procs n Q a
    refine ⟨hq, ?_⟩
    split at k
    · exact k
    · obtain ⟨y, g1, g2⟩ := k
      exact ⟨y, g1, g2.stay (.refl b) rfl (fun _ m => m) (fun _ _ _ m => m) (fun _ m => m) fun _ m => m⟩
theorem RelA.unread (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) {d : Num} (c : ∀ P ∈ w.procs, P.who.1 ≠ d ∧ P.task.other ≠ d) : Unread z.s d.val := by
  intro P m
  obtain ⟨j, a⟩ := List.getElem?_of_mem m
  obtain ⟨f, k⟩ := h.onto j (h.rel.size.2.2 ▸ st_lt_of_get a)
  obtain ⟨n, e⟩ := List.getElem?_of_mem k
  have q := List.getElem?_eq_getElem (h.rel.size.2.1 ▸ st_lt_of_get e : n < w.procs.length)
  have e' : x.s.ix.getD n none = some (j, f) := by rw [List.getD_eq_getElem?_getD, e]; rfl
  obtain ⟨hq, l⟩ := h.rel.procs n _ q
  split at l
  · rw [l.1] at e'; cases e'
  · obtain ⟨y, l1, l2⟩ := l
    cases l1.symm.trans e'
    obtain ⟨rp, r1, r2⟩ := l2.box
    cases r1.symm.trans a
    have F := (facts h0 hq l2.started).run
    have g := run_nums _ (c _ (List.mem_of_getElem? q))
    rw [r2.same.2.1, (st_after_keeps _ _ l2.started.inv).2.1, ← F.2.1, ← F.2.2.1]
    exact ⟨fun n => g.1 (Fin.ext n), fun n => g.2 (Fin.ext n)⟩
end Threshold.Moulin.Ora
