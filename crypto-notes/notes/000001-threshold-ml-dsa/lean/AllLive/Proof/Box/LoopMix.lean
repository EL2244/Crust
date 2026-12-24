import AllLive.Proof.Box.RejectCharge
import Rime.Proof.Box.LoopBase
/-! # Sums drawn ahead: a state with no sums stands for a mixture of states that hold them -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call Content Plan)
open Rime.Core (avg_mul avg_mono avg_comm)
open scoped ENNReal

section General
variable {Q α β σ τ : Type} {R : Q → Type}
/-- The left host runs on `e t`, and the right host on a state drawn from `κ t`. -/
theorem val_le_mix {h h' : (x : Q) → σ → PMF (R x × σ)} {fin fin' : α → σ → ℝ≥0∞} (e : τ → σ) (κ : τ → PMF σ) (wt : σ → ℝ≥0∞)
    (Inv : σ → Prop) (keep : ∀ x s, Inv s → ∀ y ∈ (h x s).support, Inv y.2)
    (last : ∀ a t, Inv (e t) → fin a (e t) ≤ wt (e t) * avg (κ t) (fin' a))
    (step : ∀ x t (F F' : R x × σ → ℝ≥0∞), Inv (e t) → (∀ y t', F (y, e t') ≤ wt (e t') * avg (κ t') fun u => F' (y, u)) →
      avg (h x (e t)) F ≤ wt (e t) * avg (κ t) fun u => avg (h' x u) F') (p : Prog Q R α) :
    ∀ t, Inv (e t) → val h fin p (e t) ≤ wt (e t) * avg (κ t) (val h' fin' p) := by
  induction p with
  | ret a => intro t ht; rw [funext (val_ret h' fin' a), val_ret]; exact last a t ht
  | draw q k ih =>
    intro t ht
    rw [funext (val_draw h' fin' q k), val_draw, avg_comm (κ t) q fun u b => val h' fin' (k b) u, ← avg_mul]; exact avg_mono fun b => ih b t ht
  | ask x k ih =>
    intro t ht
    rw [funext (val_ask h' fin' x k), val_ask]
    refine le_trans (avg_le_avg fun y hy => ?_) (step x t (fun y => if Inv y.2 then val h fin (k y.1) y.2 else 0) _ ht fun y t' => ?_)
    · rw [if_pos (keep x _ ht y hy)]
    · dsimp only; split_ifs with i
      exacts [ih y t' i, zero_le]
def mixList (f : α → PMF α) : List α → PMF (List α)
  | [] => .pure []
  | a :: l => (f a).bind fun b => (mixList f l).map (b :: ·)
theorem avg_mixList_set (f : α → PMF α) {l : List α} {m : ℕ} (hm : m < l.length) (c : α) (Φ : List α → ℝ≥0∞) :
    avg (mixList f (l.set m c)) Φ = avg (f c) fun u => avg (mixList f l) fun l' => Φ (l'.set m u) := by
  induction l generalizing m Φ with
  | nil => cases hm
  | cons a l ih =>
    cases m with
    | zero => simp only [List.set_cons_zero, mixList, Rime.Core.avg_bind', Rime.Core.avg_map, avg_const]
    | succ m =>
      simp only [List.set_cons_succ, mixList, Rime.Core.avg_bind', Rime.Core.avg_map, ih (Nat.lt_of_succ_lt_succ hm)]
      exact avg_comm _ _ _
theorem avg_mixList_append (f : α → PMF α) (l : List α) {c : α} (hc : f c = .pure c) (Φ : List α → ℝ≥0∞) :
    avg (mixList f (l ++ [c])) Φ = avg (mixList f l) fun l' => Φ (l' ++ [c]) := by
  induction l generalizing Φ with
  | nil => simp only [List.nil_append, mixList, hc, PMF.pure_bind, PMF.pure_map, avg_pure]
  | cons a l ih => simp only [List.cons_append, mixList, Rime.Core.avg_bind', Rime.Core.avg_map, ih]
theorem mixList_map {f : α → PMF α} {g : α → β} (h : ∀ a, ∀ b ∈ (f a).support, g b = g a) {l l' : List α}
    (hl : l' ∈ (mixList f l).support) : l'.map g = l.map g := by
  induction l generalizing l' with
  | nil => rw [(PMF.mem_support_pure_iff _ _).1 hl]
  | cons a l ih =>
    obtain ⟨b, hb, hl⟩ := (PMF.mem_support_bind_iff _ _ _).1 hl
    obtain ⟨l₀, h₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hl
    rw [List.map_cons, List.map_cons, h a b hb, ih h₀]
end General

variable {r : Row} (C : Finset r.Party)
abbrev Sums (r : Row) := Fin r.K → Option (Vec 5 Fq)
def withSums (c : Content r) (z : Sums r) : Content r := { c with plan := c.plan.map fun p k => { p k with sum := z k } }
def bare (p : Plan r) : Plan r := ⟨p.pick, if p.pick.isSome then p.bits else fun _ => false, none⟩
def erase (c : Content r) : Content r := { c with plan := c.plan.map fun p k => bare (p k) }
def eraseAll (s : Inner.State r) : Inner.State r := { s with contents := s.contents.map erase }
variable (A : Mat) (star : Vec 6 Fq) (rest : Pair)
def sumLaw (w : r.Party → Vec 6 Fq) (p : Plan r) : PMF (Option (Vec 5 Fq)) :=
  p.pick.elim (.pure none) fun y => if ∀ j ∉ C, p.bits j then (idealSum r C A y.c w star rest).map some else .pure none
def sumsLaw (c : Content r) : PMF (Sums r) :=
  c.plan.elim (.pure fun _ => none) fun p => each r.K fun k => sumLaw C A star rest (fun j => (c.w j).elim 0 (· k)) (p k)
/-- The sums of a session are drawn again, unless all honest parties were asked to respond. -/
def redraw (c : Content r) : PMF (Content r) := if Done C c then .pure c else (sumsLaw C A star rest c).map (withSums c)
def mix (t : Inner.State r) : PMF (Inner.State r) :=
  (mixList (redraw C t.A t.star t.rest) t.contents).map fun l => { t with contents := l }
variable {C A star rest} {c u : Content r} {t σ : Inner.State r} {m : ℕ}
theorem erase_withSums (z) : erase (withSums c z) = erase c := by
  simp only [erase, withSums, Option.map_map]; rfl
theorem erase_redraw (h : u ∈ (redraw C A star rest c).support) : erase u = erase c := by
  unfold redraw at h; split_ifs at h
  · rw [(PMF.mem_support_pure_iff _ _).1 h]
  · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact erase_withSums z
theorem eq_of_erase (h : erase u = erase c) (n : c.plan = none) : u = c := by
  cases u; cases c; simp only [erase, Content.mk.injEq] at h n ⊢
  subst n; simpa using h
theorem redraw_none (n : c.plan = none) : redraw C A star rest c = .pure c := by
  unfold redraw; split_ifs
  · rfl
  · simp only [sumsLaw, n, Option.elim, PMF.pure_map]; congr 1; exact eq_of_erase (erase_withSums _) n
theorem mem_mix (h : σ ∈ (mix C t).support) : ∃ l, l.map erase = t.contents.map erase ∧ σ = { t with contents := l } := by
  obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨l, mixList_map (fun _ _ => erase_redraw) hl, rfl⟩
theorem avg_mix_put (hc : t.contents[m]? = some c) (c' : Content r) (set : Inner.Cover) (Φ : Inner.State r → ℝ≥0∞) :
    avg (mix C { put t m c' with set := set }) Φ =
      avg (redraw C t.A t.star t.rest c') fun u => avg (mix C t) fun σ => Φ { put σ m u with set := set } := by
  simp only [mix, Rime.Core.avg_map]
  exact avg_mixList_set _ (List.getElem?_eq_some_iff.1 hc).1 c' _
theorem avg_mix_self (hc : t.contents[m]? = some c) (Φ : Inner.State r → ℝ≥0∞) :
    avg (mix C t) Φ = avg (redraw C t.A t.star t.rest c) fun u => avg (mix C t) fun σ => Φ (put σ m u) := by
  have e : ({ put t m c with set := t.set } : Inner.State r) = t := by
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 hc
    simp only [put, ← e, List.set_getElem_self]
  conv_lhs => rw [← e, avg_mix_put hc]
  refine congrArg _ (funext fun u => le_antisymm (avg_le_avg fun σ h => ?_) (avg_le_avg fun σ h => ?_)) <;>
    obtain ⟨l, -, rfl⟩ := mem_mix h <;> exact le_rfl
theorem get_erase {l l' : List (Content r)} (h : l.map erase = l'.map erase) (m : ℕ) : l[m]?.map erase = l'[m]?.map erase := by
  rw [← List.getElem?_map, h, List.getElem?_map]
theorem eraseAll_put (c' : Content r) (set) : eraseAll { put t m c' with set := set } = { put (eraseAll t) m (erase c') with set := set } := by
  simp only [eraseAll, put, List.map_set]
theorem room_erase {qs} {l : List (Content r)} {i} : Inner.Room qs (l.map erase) i ↔ Inner.Room qs l i := by
  simp only [Inner.Room, List.countP_map]; rfl

/-! ## The completions that are left -/
def completed (s : Inner.State r) : ℕ := (s.contents.map fun c => if c.plan.isSome then 1 else 0).sum
theorem completed_put {s : Inner.State r} (hc : s.contents[m]? = some c) (c' : Content r) (set) :
    completed { put s m c' with set := set } + (if c.plan.isSome then 1 else 0) = completed s + if c'.plan.isSome then 1 else 0 :=
  sum_set (fun c : Content r => if c.plan.isSome then 1 else 0) hc c'
theorem completed_le {qs S d} {s : Inner.State r} (h : Inv C qs S d s) {i} (hi : i ∉ C) : completed s ≤ binds s.contents i := by
  refine List.sum_le_sum fun c hc => ?_
  split_ifs with p q
  · rfl
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 p; exact absurd (((h.fine c hc).plan p hp).2.1 i hi) q
  · exact Nat.zero_le _
  · rfl
end AllLive.Proof.Steps
