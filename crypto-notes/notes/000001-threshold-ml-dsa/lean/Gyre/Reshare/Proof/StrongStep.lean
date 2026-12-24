import Gyre.Reshare.Proof.StrongTied
import Gyre.Reshare.Proof.Hook
import Gyre.Reshare.Proof.KeyIs
import Gyre.Reshare.Proof.Carry
/-! # One move of the middle game and of the late reduction -/
noncomputable section
namespace Gyre.Reshare.Strong
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party View Event Coins Plan Suite Note Twin gyre gyreGood keyVec opensFrom Valid)
open Gyre.Engine.Strong (fed publicPart pieces accepted result views fulls entries results Late Two' lateHost keyOf askView serve_views
  dOf set_facts flat_views views_short openAt_get openAt_opened openAt_length opensFrom_eq third_length twin_trans front_three range_getD)
open Gyre.Online.Released (Entry openAt)
open Gyre.Engine (leaves_self)
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat} {k : KeyDraw}
attribute [local irreducible] accepted Engine.Strong.third publicPart skeleton moved result node

theorem answer_free {σ : Type} (Γ : Suite) (hook hook' : Hook p Empty (fun _ => Unit) σ) (ω : Coins p) (mv : Move p)
    (h : ∀ n, mv ≠ .release n) (x) : answer Γ H E hook ω mv x = answer Γ H E hook' ω mv x := by
  obtain ⟨s, z⟩ := x
  cases mv
  case release n => exact absurd rfl (h n)
  case hash => rfl
  case pad => rfl
  case start => rfl
  case receive => rfl
  all_goals
    unfold answer
    dsimp only
    generalize s.procs[Move.proc _]? = o
    rcases o with _ | ⟨j, tk, ms, V, hl, ow⟩
    · rfl
    rcases ms with _ | M
    · rfl
    first
    | (dsimp only; done)
    | (dsimp only
       rw [Option.elim_some, Option.elim_some]
       unfold step
       first
       | (dsimp only; done)
       | (dsimp only
          generalize node Γ H E ω s (tk, M) j V = y
          obtain ⟨c, locked⟩ := y
          first | rfl | (cases c <;> first | rfl | (rcases V with _ | ⟨e, V⟩ <;> first | rfl | (cases e <;> rfl)))))
theorem twin_free {σ σ' : Type} (Γ : Suite) (hook : Hook p Empty (fun _ => Unit) σ) (hook' : Hook p Empty (fun _ => Unit) σ')
    (ω : Coins p) (mv : Move p) (h : ∀ n, mv ≠ .release n) (s z z') :
    Twin (fun y y' => y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ y.2.2 = z ∧ y'.2.2 = z')
      (answer Γ H E hook ω mv (s, z)) (answer Γ H E hook' ω mv (s, z')) := by
  rw [answer_free Γ hook (fun _ _ _ _ _ v z => pure (v, z)) ω mv h, answer_free Γ hook' (fun _ _ _ _ _ v z => pure (v, z)) ω mv h]
  have := answer_same (hook := (fun _ _ _ _ _ v z => pure (v, z) : Hook p Empty (fun _ => Unit) σ))
    (hook' := (fun _ _ _ _ _ v z => pure (v, z) : Hook p Empty (fun _ => Unit) σ')) (z := z) (z' := z') Γ H E ω mv s
  generalize answer Γ H E _ ω mv (s, z) = a, answer Γ H E _ ω mv (s, z') = a' at this
  induction this with
  | ret v s => exact .ret ⟨rfl, rfl, rfl, rfl⟩
  | ask x _ ih => exact .ask ih
  | give => exact .ret ⟨rfl, rfl, rfl, rfl⟩
theorem tied_fn {g N s s' s₁ z zl sid j V note v} (δ : ℕ → Draw) (ω : Coins p) (h : Tied (p := p) H E g s z zl)
    (hb : s'.born = s.born) (hs : Extends s s₁) (hf : ∃ a, (sid, V, a) ∈ s₁.first)
    (hkey : ∀ name w B, sid.1.kind = .sign name w B → Descends g s name →
      (keyOnly name).rho = k.2.2 ∧ (keyOnly name).t = image (E k.2.2) k.key ∧ ∃ j, (s.stored j name).isSome)
    (hn : note ≠ [] → (skeleton gyre H E sid V).1.front.1 = 3 ∧ (skeleton gyre H E sid V).1.front.2.2 = note) :
    (eagerFn H E gyreGood g N k δ ω s' sid j V note v z).1 = (lateFn H E k g N δ ω s' sid j V note v zl).1 ∧
      Tied H E g s₁ (eagerFn H E gyreGood g N k δ ω s' sid j V note v z).2 (lateFn H E k g N δ ω s' sid j V note v zl).2 := by
  unfold lateFn
  cases e : zl.1.2.find? fun y => y.1 = sid ∧ y.2.1 = V with
  | some y =>
    have h1 := List.find?_some e
    simp only [decide_eq_true_eq] at h1
    obtain ⟨sid', V', n⟩ := y
    obtain ⟨rfl, rfl⟩ := h1
    have mem := List.mem_of_find?_eq_some e
    obtain ⟨name, w, B, rows, M, V₀, o₁, o₂, i, x, rfl, -, r₃, -, -, -, r₇, -, -, y, y₂, -⟩ := h.known _ _ _ mem
    obtain ⟨a, ha⟩ := hf
    have z' : sideAfter H E gyreGood N k δ (⟨.sign name w B, rows⟩, M) V' note z = z := if_pos (.inr (.inl y₂))
    have o : (openAt n zl.2).1 = x.shown.2 := by unfold openAt; rw [r₇]; rfl
    unfold eagerFn
    dsimp only
    rw [hb, if_neg (not_or.2 ⟨not_not.2 r₃.1, not_not.2 r₃.2⟩), z', o, ← y]
    exact ⟨rfl, (h.mono hs).open mem ha⟩
  | none =>
    have hm : ∀ i, (sid, V, i) ∉ zl.1.2 := fun i x => by simpa using List.find?_eq_none.1 e _ x
    unfold eagerFn
    rcases sid with ⟨⟨_ | ⟨name, w, B⟩ | _, rows⟩, M⟩
    rotate_left 2
    · exact ⟨rfl, h.mono hs⟩
    · exact ⟨rfl, h.mono hs⟩
    dsimp only
    rw [hb]
    split
    · exact ⟨rfl, h.mono hs⟩
    rename_i hg'
    have hg : Descends g s name := ⟨not_not.1 (not_or.1 hg').1, not_not.1 (not_or.1 hg').2⟩
    obtain ⟨h₁, h₂, h₃⟩ := hkey name w B rfl hg
    have r := h.rest _ _ hm
    unfold sideAfter
    by_cases hc : note = [] ∨ Has z.1.1 (⟨.sign name w B, rows⟩, M) V ∨ N < z.1.2 + note.length
    · rw [if_pos (show note = [] ∨ (∃ o, (((⟨.sign name w B, rows⟩, M) : Sid p), V, o) ∈ z.1.1) ∨ _ from hc), if_pos (by rwa [← r.2, h.count.1])]
      exact ⟨congrArg _ r.1, h.mono hs⟩
    · rw [if_neg (show ¬ (note = [] ∨ (∃ o, (((⟨.sign name w B, rows⟩, M) : Sid p), V, o) ∈ z.1.1) ∨ _) from hc),
        if_neg (by rwa [← r.2, h.count.1]), opensFrom_eq]
      obtain ⟨n₁, n₂⟩ := hn fun x => hc (.inl x)
      have := h.begin (k := k) δ hm (fun x => hc (.inr (.inl x))) h₁ h₂ hg h₃ n₁ n₂ ((note.map (·.2)).reverse ++ z.2.2)
      exact ⟨congrArg _ this.1, this.2.mono hs⟩
def hostLate (H : Bytes → Out) (E : Rho → Mat) (g : ℕ) {N : ℕ} (ω : Coins p) (k : KeyDraw) (δ : Fin N → Draw) :=
  answer gyre H E (eagerLate H E k g N (fun j => if h : j < N then δ ⟨j, h⟩ else gyreGood.inh.some) ω) ω
theorem mark_first (s : State p) (sid V k) : ∃ a, (sid, V, a) ∈ (s.mark sid V k).first := by
  unfold State.mark; dsimp only; split
  · assumption
  · exact ⟨_, List.mem_cons_self⟩
theorem twin_late {g N π ω₁ ω₂ s s' z zl} {δ : Fin N → Draw} (hL : Linked gyreGood H E π ω₁ ω₂ k δ)
    (hh : Hopeful gyre H E g N π ω₁ s) (hb : Beside (Γ := gyre) H E g ω₁ ω₂ s s' z) (h : Tied H E g s z zl) (mv : Move p) :
    Twin (fun y y' => y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ ∀ s₁, Extends s s₁ → s₁.first = y.2.1.first → Tied H E g s₁ y.2.2 y'.2.2)
      (hostMiddle gyre H E gyreGood g ω₂ k δ mv (s', z)) (hostLate H E g ω₂ k δ mv (s', zl)) := by
  by_cases hm : ∀ n, mv ≠ .release n
  · refine (twin_free gyre _ _ ω₂ mv hm s' z zl).with_leaves (leaves_self _) ?_
    rintro a b - ⟨e₁, e₂, e₃, e₄⟩
    exact ⟨e₁, e₂, fun s₁ hs _ => by rw [e₃, e₄]; exact h.mono hs⟩
  push Not at hm
  obtain ⟨n, rfl⟩ := hm
  unfold hostMiddle hostLate
  rw [answer_release gyre H E (eager_eq H E gyreGood g N k _ ω₂), answer_release gyre H E (late_eq H E k g N _ ω₂)]
  refine .ret ?_
  have e : s' = _ := hb.state
  have ep : s'.procs = s.procs := by rw [e]
  have eb : s'.born = s.born := by rw [e]; rfl
  unfold releaseOut
  cases hx : s'.procs[n]? with
  | none => exact ⟨rfl, rfl, fun _ hs _ => h.mono hs⟩
  | some x =>
    dsimp only
    cases hM : x.members with
    | none => exact ⟨rfl, rfl, fun _ hs _ => h.mono hs⟩
    | some M =>
      dsimp only
      split
      swap
      · exact ⟨rfl, rfl, fun _ hs _ => h.mono hs⟩
      split
      · exact ⟨rfl, rfl, fun _ hs _ => h.mono hs⟩
      cases hl : (node gyre H E ω₂ s' (x.task, M) x.party x.view).2
      · exact ⟨rfl, rfl, fun _ hs _ => h.mono hs⟩
      have K := skel (p := p) (H := H) (E := E) gyreGood
      have key : ∀ name w B, ((x.task, M) : Sid p).1.kind = .sign name w B → Descends g s name →
          (keyOnly name).rho = k.2.2 ∧ (keyOnly name).t = image (E k.2.2) k.key ∧ ∃ j, (s.stored j name).isSome := fun name w B ht hg =>
        have st := (hh.inv gyreGood).holds x (List.mem_of_getElem? (ep ▸ hx)) name (by
          have ht : x.task.kind = _ := ht
          simp [Task.name, ht])
        have := (keyIs p gyre gyreGood H E g N π ω₁ ω₂ k δ s name hL hh hg _ st).1
        ⟨congrArg Prod.fst this, congrArg Prod.snd this, _, st⟩
      have all := fun s₁ hs hf => tied_fn (N := N) (s' := s') (s₁ := s₁) (sid := (x.task, M)) (j := x.party) (V := x.view)
        (note := (node gyre H E ω₂ s' (x.task, M) x.party x.view).1.front.2.2)
        (v := (node gyre H E ω₂ s' (x.task, M) x.party x.view).1.front.2.1)
        (fun j => if h : j < N then δ ⟨j, h⟩ else gyreGood.inh.some) ω₂ h eb hs hf key fun hn =>
          ⟨(K.kind ω₂ s' _ x.party _).trans (front_three hn), K.note ω₂ s' _ x.party _⟩
      have one := (all (s.mark (x.task, M) x.view 0) (extends_mark ..) (mark_first ..)).1
      simp only [if_true]
      refine ⟨one, congrArg _ one, fun s₁ hs hf => (all s₁ hs ?_).2⟩
      rw [hf]
      exact mark_first (if _ = 4 then s'.next n x .told else s') _ _ _
end Gyre.Reshare.Strong
