import RobustTables.Witness.BothBlame
import RobustTables.Witness.BothLimits
import RobustTables.Proof.Passes.Foul.BudgetGiven

/-! # Blame with the run on messages: where the premise on room fails -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Rows
open RobustTools (Quad Claim Checks)
set_option linter.unusedSectionVars false
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Cramped
/-- A record of the shape that `Roomy` reads. -/
def shaped (J : X.Joint) (b : Name) : J.Record :=
  ⟨⟨default, default, []⟩, (List.range (Course.Sight.rounds J.R b)).map fun n => (⟨default, default, List.replicate n (.level 0, (0, 0), 0)⟩, default), none⟩
theorem shaped_len (b : Name) : (shaped J b).said.map (·.1.said.length) = List.range (Course.Sight.rounds J.R b) := by
  simp [shaped, List.map_map, comp_def]
theorem shaped_first (ok : J.R.Ok) (b : Name) : ∃ y ∈ (shaped J b).said, y.1.said = [] :=
  ⟨_, List.mem_map.2 ⟨0, List.mem_range.2 (rounds_le ok b).1, rfl⟩, rfl⟩
/-- A message of round 1 has `256 · 2,816` products for each attempt of the batch. -/
theorem all_products (ok : J.R.Ok) {b : Name} {j : p.Party} (hj : j ∈ X.crew b) {u : J.R.Sight} (new : u.said = []) (m : J.R.Msg) :
    256 * ((X.attempts b).length * 2816) ≤ (((univ.toList.filter fun x => decide (j ∈ (u.frame b x).P)).map (onElement b j u m)).map (·.prods.length)).sum := by
  let f (x : J.R.Pos) := (onElement b j u m x).prods.length
  let P (x : J.R.Pos) : Bool := decide (j ∈ (u.frame b x).P)
  have e : ((univ.toList.filter P).map f).sum = ∑ x ∈ univ.filter (P · = true), f x := by
    rw [← List.sum_toFinset f ((nodup_toList _).filter _)]
    congr 1; ext x; simp
  rw [List.map_map]
  refine le_of_le_of_eq ?_ e.symm
  have cnt (l : List Name) : ∑ g : Fin J.R.most, (l.filter fun a => decide (J.R.group a = g)).length = l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have : ∀ g : Fin J.R.most, ((a :: l).filter fun a => decide (J.R.group a = g)).length =
          (l.filter fun a => decide (J.R.group a = g)).length + if J.R.group a = g then 1 else 0 := fun g => by
        by_cases c : J.R.group a = g <;> simp [List.filter_cons, c]
      simp only [this, sum_add_distrib, ih, sum_ite_eq, mem_univ, if_true, List.length_cons]
  have left : ∑ x : Fin J.R.most × Fin 256, f (.inl x) = 256 * ((X.attempts b).length * 2816) := by
    obtain ⟨c, hc, one⟩ : ∃ c : Fin J.R.most → ℕ, ∑ g, c g = (X.attempts b).length ∧ ∀ x : Fin J.R.most × Fin 256, f (.inl x) = c x.1 * 2816 :=
      ⟨_, cnt _, fun x => Limits.row_products b j u m x⟩
    rw [sum_congr rfl fun x _ => one x, Fintype.sum_prod_type, Finset.sum_comm]
    dsimp only
    rw [Finset.sum_const, ← Finset.sum_mul, hc]
    simp
  rw [← left, sum_filter]
  rw [Fintype.sum_sum_type]
  refine le_trans (sum_le_sum fun x _ => ?_) (Nat.le_add_right ..)
  split_ifs with c
  · exact le_rfl
  · rw [show f (.inl x) = _ from Limits.row_products b j u m x]
    have : (X.attempts b).filter (fun a => decide (J.R.group a = x.1)) = [] := List.filter_eq_nil_iff.2 fun a ha k => c (by
      have w := ((ok.layout b).2 a ha).2.1
      have k : J.R.group a = x.1 := by simpa using k
      simp [P, Course.Sight.frame, new, ← k, w, hj])
    simp [this]
/-- The books hold no attempt and no list, and no attempt was given. -/
def Bare (B : Books p) : Prop := B.attempts = [] ∧ B.lists = [] ∧ B.given = []
open Passes.Giving in
/-- A rule that names no batch with an attempt starts no list and gives no attempt, on all answers. -/
theorem bare_session (k : Public) (Q : ℕ) (next : Books p → Turn p) (none' : ∀ B b a, next B = .batch b a → X.attempts b = []) (n : ℕ) {B : Books p} (i : Bare B) :
    Leaves Bare (session (X := X) k Q next n B) := by
  induction n generalizing B with
  | zero => exact i
  | succ n ih =>
    rw [Luck.Whole.session_succ]
    refine leaves_bind ?_ fun _ => ih
    unfold Luck.Whole.turn
    split
    · next a =>
      revert a
      cases e : next B with
      | batch b size =>
        refine fun a => leaves_map (prepare_short k.1.2 b size) fun r s => ?_
        cases r with
        | error x => exact i
        | ok x =>
          have := s x rfl
          rw [none' B b size e] at this
          obtain rfl : x = [] := List.length_eq_zero_iff.1 (by simpa using this)
          exact ⟨by simpa [Books.afterBatch] using i.1, i.2.1, by simpa [Books.afterBatch, Books.given] using i.2.2⟩
      | list l plan =>
        intro a
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ a.2.2.2.2.1
        obtain ⟨y, hy, -⟩ := (a.2.2.2.2.2.2.2.1 x hx).2
        rw [i.1] at hy; cases hy
      | rest => exact fun _ => i
    · exact i
end Cramped
open Cramped

/-- **At six levels or fewer, `Room` fails** for each rule that names a batch with an attempt on any books. -/
theorem no_room {ε} (xo : X.Ok ε) (ok : J.Ok C) (deep : J.Y.deep ≤ 6) {next : Books p → Turn p} {B b k a} (h : next B = .batch b k) (ha : a ∈ X.attempts b) :
    ¬ J.Room C next := fun room => by
  obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #(X.crew b) by have := xo.crews b; have := xo.holders.2.1; omega)
  obtain ⟨y, hy, new⟩ := shaped_first ok.course b
  exact (unjoined_refused ok.course ha hj _ hy new deep).1 (room B b k h j _ (shaped_len b))
/-- **At eight levels or fewer, `Room` fails** for each rule that names a batch with 24 attempts or more on any books. -/
theorem no_room_eight {ε} (xo : X.Ok ε) (ok : J.Ok C) (deep : J.Y.deep ≤ 8) {next : Books p → Turn p} {B b k} (h : next B = .batch b k) (many : 24 ≤ (X.attempts b).length) :
    ¬ J.Room C next := fun room => by
  obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #(X.crew b) by have := xo.crews b; have := xo.holders.2.1; omega)
  obtain ⟨y, hy, new⟩ := shaped_first ok.course b
  obtain ⟨valid, -, depth, -⟩ := room B b k h j _ (shaped_len b)
  have len : 256 * ((X.attempts b).length * 2816) ≤ (onRun b j (shaped J b) .word).products.length := by
    obtain ⟨l, l', e⟩ := List.append_of_mem hy
    have := all_products ok.course hj new y.2
    rw [Rowing.length_products]
    simp only [onRun, e, List.flatMap_append, List.flatMap_cons, List.map_append, List.sum_append, List.map_map, comp_def, List.length_map] at this ⊢
    omega
  generalize onRun b j (shaped J b) = S at valid depth len
  have np : ¬ (S .word).Plain := fun h => by rw [Claim.Plain] at h; rw [h] at len; simp at len; simp [len] at many
  have hv := (valid .word).2
  rw [if_neg np] at hv
  have hl : (S .word).blocks.length ≤ 8 := (le_sup (f := fun c => (S c).blocks.length) (mem_univ Ring.word)).trans (depth.trans deep)
  have h1 : (S .word).blocks.prod ≤ 8 ^ (S .word).blocks.length := List.prod_le_pow_card _ _ fun x hx => (hv.1 x hx).2
  have h2 : 8 ^ (S .word).blocks.length ≤ 8 ^ 8 := Nat.pow_le_pow_right (by decide) hl
  have h3 := hv.2
  omega
open Passes.Giving in
/-- **At six levels or fewer, each case of `BothProgress` and `BothFoul` is a session with no list and no given attempt,** on all answers to all calls. -/
theorem small_caps_no_list {ε} (xo : X.Ok ε) (ok : J.Ok C) (deep : J.Y.deep ≤ 6) {next : Books p → Turn p} (room : J.Room C next) (Z : J.Cheats C) (Q n : ℕ) :
    Leaves (fun r => r.1.lists = [] ∧ r.1.given = []) (together Z Q next n) := by
  have none' : ∀ B b a, next B = .batch b a → X.attempts b = [] := fun B b k e => by
    by_contra c
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ c
    exact no_room xo ok deep e ha room
  refine leaves_serve (P := fun B : Books p => B.lists = [] ∧ B.given = []) ?_ _
  refine Passes.Giving.leaves_bind (Passes.Giving.leaves_true _) fun k _ => ?_
  cases k with
  | none => exact ⟨rfl, rfl⟩
  | some k => exact leaves_mono (bare_session k Q next none' n ⟨rfl, rfl, rfl⟩) fun _ e => e.2
/-- **The rule of the witnesses needs nine levels.** It names a batch of 36 attempts on the empty books. -/
theorem no_room_rule {ε} (xo : X.Ok ε) (h : Laid X) (ok : J.Ok C) (deep : J.Y.deep ≤ 8) {k : ℕ} (one : 1 ≤ k) (msg : Books p → Bytes) : ¬ J.Room C (rule X k msg) :=
  no_room_eight (B := {}) (b := fresh X {}) (k := 1) xo ok deep (if_neg fun c => by have := c.1; simp [serving] at this; omega) (by simp [h.attempts])
/-- **A batch with no fold and no corrupt preparer leaves nobody corrupt,** since all holders prepare it. -/
theorem pass_alone {U : Finset p.Party} {ε} (fine : X.Fine C U ε) (ok : J.R.Ok) {n : Name} (free : ∀ j ∈ X.crew n, j ∉ C) (flat : J.R.blocks n = none) : C = ∅ := by
  have := ok.blocks n
  rw [flat] at this
  have all : X.crew n = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) (by rw [Fintype.card_fin, fine.ok.holders.1]; exact this))
  exact eq_empty_of_forall_notMem fun j hj => free j (all ▸ mem_univ j) hj

end RobustTables.Witness
