import Aggregate.Outer.Proof.Cells.Accept
import Aggregate.Outer.Statement.KeyLists
open Aggregate.Iop.Fields

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Classical Finset Aggregate.Iop.Chains Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.Decode

namespace Aggregate.Iop.KeyLists

section Local
variable {T : Sorts} (G : Game T) {D L : DB (Cell T) T.Val}

theorem reads_tree1 (hL : ∀ c p, c.label = .pos p → p.tree = 1 → L c = D c) {ch : Chain T}
    {c : Cell T} (h : G.Reads D ch c) :
    (c ∈ ch.cells ∨ ∃ p, c.label = .pos p ∧ p.tree = 1) → G.Reads L ch c := by
  induction h with
  | own h => exact fun _ => .own h
  | @down c' c u h' hf hD hfield ih =>
    rintro (hc | ⟨p, hp, h1⟩)
    · exact .own hc
    · refine .down (ih ?_) hf ((hL c p hp h1).trans hD) hfield
      rw [hp] at hfield
      cases c' with
      | leaf t x row => simp [Game.field] at hfield
      | keys l => simp [Game.field] at hfield
      | node p' a b =>
        right
        refine ⟨p', rfl, ?_⟩
        by_contra hne
        simp only [Game.field] at hfield
        rw [if_neg fun h => hne (h.1.trans h1)] at hfield
        cases hfield
      | round cl i k m =>
        left
        cases h' with
        | own h => exact h
        | down _ hf' _ _ => exact hf'.elim

theorem flat_tree1 (hL : ∀ c p, c.label = .pos p → p.tree = 1 → L c = D c) (ch : Chain T) :
    (G.flat L ch).words 1 = (G.flat D ch).words 1 := by
  funext x
  have e : (fun row => G.Reads L ch (.leaf 1 x row)) = fun row => G.Reads D ch (.leaf 1 x row) :=
    funext fun row => propext ⟨fun h => reads_tree1 G (fun c p a b => (hL c p a b).symm) h
      (.inr ⟨_, rfl, rfl⟩), fun h => reads_tree1 G hL h (.inr ⟨_, rfl, rfl⟩)⟩
  have key : ∀ p p' : T.Row → Prop, p = p' → ∀ (A : Prop) (i : Decidable (A ∧ ∃ row, p row))
      (i' : Decidable (A ∧ ∃ row, p' row)), @dite _ _ i (fun h => h.2.choose) (fun _ => G.fill) =
        @dite _ _ i' (fun h => h.2.choose) fun _ => G.fill := by
    rintro p _ rfl A i i'
    congr
  exact key _ _ e _ _ _

end Local

variable {Nw : ℕ} (F : Fixed Nw) (X : Form Nw)

theorem sys_eq {id : Fin 110 → Word} {a : Seen X} (h : Tested F X id a) (l : Words Nw) :
    (reading F X).sys a.cls l a.run.chain.start.msg = sysOf F a.cls (a.stmt F) := by
  have e := h.2.2.2.2.1
  simp only [Build.sys, wordBuild, sysOf, e]

theorem miss_lost (hE : ExtOk F X) {id : Fin 110 → Word} {a : Seen X} (h : Tested F X id a)
    {R D L : DB (Cell (sorts (wordSorts Nw) K)) (Fin 110 → Word)} {com : Words Nw}
    (hlog : a.log.Within R) (hid : R (.keys com) = some id) (hD : R.Within D)
    (hL : ∀ c p, c.label = .pos p → p.tree = 1 → L c = D c)
    (hno : ¬ (a.com = com ∧ ∃ w ∈ F.ext a.cls a.com a.run.chain.start.msg (firstWord F X a L),
      (sysOf F a.cls (a.stmt F)).Witness w)) :
    Lost (wordGame Nw F.e F.e4 F.Ms X.len) (reading F X).check cm R D ∨
      (oracle F X).system.sys.ST D := by
  by_cases hc : a.com = com
  · left
    refine ⟨a.run, Game.Accepted.mono_acc hlog h.2.2.2.2.2.1, fun kd hkd W hH => hno ⟨hc, ?_⟩⟩
    obtain ⟨⟨lv, hlv, hW⟩, hw⟩ := hH
    rw [← sys_eq F X h a.com]
    refine hE a.cls a.com _ _ kd hkd lv hlv (fun x t ht => if_neg (not_lt.2 ht)) ⟨W, ?_, ?_⟩
    · unfold firstWord
      rw [flat_tree1 _ hL]
      exact hW
    · exact hw
  · right
    obtain ⟨u, hu, hcv⟩ := h.1
    exact ⟨.keys a.com, .keys com, u, id, fun e => hc (Cell.keys.inj e), hD _ _ (hlog _ _ hu),
      hD _ _ hid, rfl, congrArg Sum.inr hcv⟩

end Aggregate.Iop.KeyLists
