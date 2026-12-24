import Adaptive.JReplay
import Adaptive.JBridge
/-! A key that no process has read is struck. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {w w' : World Lang.Store}
  {x : Shade} {h0 : ∀ d, (x.W0 d).Fit} {z : ZA K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {v : Nat}

section
variable {σ : Type} {y : World σ} {p q : Id}
theorem shed_rest (y : World σ) (p : Id) : (y.shed p).files = y.files ∧ (y.shed p).procs = y.procs ∧ (y.shed p).begun = y.begun ∧ (y.shed p).flag = y.flag := by
  unfold World.shed; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem shed_ne (h : q ≠ p) : (y.shed p).ek q = y.ek q ∧ (y.shed p).secret q = y.secret q := by
  unfold World.shed; split
  · exact ⟨st_upd_ne _ _ h, st_upd_ne _ _ h⟩
  · exact ⟨rfl, rfl⟩
theorem shed_self (y : World σ) (p : Id) : (y.shed p).ek p = none ∧ (y.shed p).secret p = [] ∧ (∀ P ∈ y.procs, P.who.1 ≠ p.1 ∧ P.task.other ≠ p.1) ∨
    y.shed p = y ∧ ¬ ∀ P ∈ y.procs, P.who.1 ≠ p.1 ∧ P.task.other ≠ p.1 := by
  unfold World.shed; split
  · next c => exact .inl ⟨st_upd_eq .., st_upd_eq .., c⟩
  · next c => exact .inr ⟨rfl, c⟩
end
theorem unread_shadow {s : Shadow} (h : s.w.procs = w.procs.map blankP) (p : Id) :
    (∀ P ∈ s.w.procs, P.who.1 ≠ p.1 ∧ P.task.other ≠ p.1) ↔ ∀ P ∈ w.procs, P.who.1 ≠ p.1 ∧ P.task.other ≠ p.1 := by
  rw [h]; exact List.forall_mem_map
theorem onto_push {α : Type} {l : List (Option (Nat × Face))} {n : Nat} (h : ∀ j < n, ∃ f, some (j, f) ∈ l) (t : Option α) (g : α → Face) :
    ∀ j < n + t.toList.length, ∃ f, some (j, f) ∈ l ++ [t.map fun y => (n, g y)] := fun j c => by
  by_cases e : j < n
  · exact (h j e).imp fun _ m => List.mem_append_left _ m
  · cases t with
    | none => exact absurd c e
    | some y =>
      obtain rfl : j = n := by simp only [Option.toList_some, List.length_cons, List.length_nil] at c; omega
      exact ⟨g y, List.mem_append_right _ List.mem_cons_self⟩
theorem onto_set {l : List (Option (Nat × Face))} {n : Nat} (h : ∀ j < n, ∃ f, some (j, f) ∈ l) (k : Nat) (g : Nat × Face → Face) :
    ∀ j < n, ∃ f, some (j, f) ∈ l.set k ((l.getD k none).map fun y => (y.1, g y)) := fun j c => by
  obtain ⟨f, m⟩ := h j c
  obtain ⟨i, a⟩ := List.getElem?_of_mem m
  by_cases e : k = i
  · subst e
    rw [List.getD_eq_getElem?_getD, a]
    exact ⟨_, List.mem_set (st_lt_of_get a) _⟩
  · exact ⟨f, List.mem_of_getElem? ((List.getElem?_set_ne e).trans a)⟩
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
theorem redo_bare {X σ : Type} {m : Machine X σ} {O p sec} : ∀ {l v}, Gives O (redoAll m p sec l) v → v.procs = [] → v.files = []
  | [], _, h, _ => by cases h; rfl
  | a :: l, v, h, e => by
    obtain ⟨y, h1, h2⟩ := Gives.bind_iff.1 h
    cases a with
    | start c i j =>
      obtain ⟨r, g, rfl⟩ := gives_map_inv h2
      obtain ⟨ev, -, rfl⟩ := gives_map_inv g
      simp at e
    | call j c =>
      rw [redo] at h2
      split at h2
      · next P a =>
        obtain ⟨r, g, rfl⟩ := gives_map_inv h2
        obtain ⟨ev, -, rfl⟩ := gives_map_inv g
        have : y.procs = [] := by simpa using e
        rw [this] at a; cases a
      · cases h2; exact redo_bare h1 e
    | copy j => cases h2; exact redo_bare (v := y) h1 (List.append_eq_nil_iff.1 e).1
theorem Again.bare {X σ : Type} {m : Machine X σ} {O p} {y : World σ} {l} (a : Again m O p y l) (h : ∀ P ∈ y.procs, P.who ≠ p) : ∀ f ∈ y.files, f.1 ≠ p := by
  obtain ⟨v, a1, a2, a3⟩ := a
  rw [(List.filter_eq_nil_iff (l := y.procs)).2 fun P k => by simpa using h P k] at a3
  rw [redo_bare a1 (List.map_eq_nil_iff.1 a3)] at a2
  exact fun f k => by simpa using List.filter_eq_nil_iff.1 a2.symm f k
theorem run_nums {σ : Type} (Q : Proc σ) {d : Num} (c : Q.who.1 ≠ d ∧ Q.task.other ≠ d) : Q.run.2.1 ≠ d ∧ Q.run.2.2.1 ≠ d := by
  unfold Proc.run; split
  · exact c
  · exact c.symm
  · exact ⟨c.1, c.1⟩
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
end Threshold.Moulin
