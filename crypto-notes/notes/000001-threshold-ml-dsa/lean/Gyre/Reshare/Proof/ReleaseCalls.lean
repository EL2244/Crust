import Gyre.Reshare.Proof.ReleaseHook
import Gyre.Reshare.Proof.Formed
import Gyre.Reshare.Proof.Lift
/-! # The list of calls as first releases are added -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Header Event View Members Plan Statement Coins Suite Note Ext opensOf Twin opensFrom keyVec
  serve_notes chain consumed addCalls nodup_eraseDups)
open Gyre.Engine (fold_prefix fold_length fold_count)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s t : State p} {g : ℕ}

theorem born_earlier (e : Extends s t) {sid} (h : sid ∈ s.born) (hg : t.born[g]? = some sid) : s.born[g]? = some sid := by
  obtain ⟨a, ha⟩ := List.getElem?_of_mem h
  have nd : t.born.Nodup := nodup_eraseDups _
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 (e.born_get ha)
  obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 hg
  obtain rfl := (List.Nodup.getElem_inj_iff nd).1 (h4.trans h6.symm)
  exact ha
theorem excused_on (e : Extends s t) {name m} (h : s.Excused name m) : t.Excused name m := by
  obtain ⟨n, w, B, r, M, V, a, b, c, h⟩ := h
  exact ⟨n, w, B, r, M, V, a, b, c, h.trans (Nat.add_le_add_left (card_le_card fun j hj =>
    mem_filter.2 ⟨mem_univ _, e.said.subset (mem_filter.1 hj).2⟩) _)⟩
theorem calls_fold_eq (g : ℕ) (s : State p) : calls g s = (s.first.reverse.filter fun x => OnLine g s x.1).foldl addCalls [] := by
  unfold calls; congr
theorem calls_count {sid : Sid p} (hs : OnLine g s sid) :
    ((calls g s).filter (·.1 = sid)).length = ((s.first.filter (·.1 = sid)).map (·.2.2)).sum := by
  rw [calls_fold_eq, fold_count, List.filter_filter, ← List.sum_reverse ((s.first.filter _).map _), ← List.map_reverse,
    ← List.filter_reverse]
  simp only [List.filter_nil, List.length_nil, zero_add]
  congr 2
  exact List.filter_congr fun y _ => by by_cases h : y.1 = sid <;> simp [h, hs]

section Back
variable (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) (e : Extends s t)
include G B hL e
theorem descends_disk {j n v} (h : (j, n, v) ∈ s.disk) : Descends g t n ↔ Descends g s n :=
  ⟨fun a => ⟨born_earlier e (B.key_spec G hL h a.2).2.2.1 a.1, a.2⟩, e.descends⟩
theorem onLine_member {sid j x} (hx : s.member sid j = some x) : OnLine g t sid ↔ OnLine g s sid := by
  refine ⟨fun ⟨n, a, b⟩ => ⟨n, a, ?_⟩, e.onLine⟩
  obtain ⟨v, hv⟩ := B.holds' hx a
  exact (descends_disk G B hL e (stored_mem hv)).1 b
theorem onLine_first {y} (hy : y ∈ s.first) : OnLine g t y.1 ↔ OnLine g s y.1 := by
  obtain ⟨-, -, j, v, h⟩ := B.first.2 y.1 y.2.1 y.2.2 hy
  obtain ⟨x, hx, -⟩ := B.said _ _ _ h
  exact onLine_member G B hL e hx
theorem filter_onLine : (s.first.reverse.filter fun x => OnLine g t x.1) = s.first.reverse.filter fun x => OnLine g s x.1 :=
  List.filter_congr fun y hy => by simp [onLine_first G B hL e (List.mem_reverse.1 hy)]
theorem calls_prefix : calls g s <+: calls g t := by
  obtain ⟨X, hX⟩ := e.first
  rw [calls_fold_eq, calls_fold_eq, ← hX, List.reverse_append, List.filter_append, List.foldl_append, filter_onLine G B hL e]
  exact fold_prefix _ _
theorem calls_cons {y} (h : t.first = y :: s.first) :
    calls g t = if OnLine g t y.1 then addCalls (calls g s) y else calls g s := by
  rw [calls_fold_eq, calls_fold_eq, h, List.reverse_cons, List.filter_append, List.foldl_append, filter_onLine G B hL e]
  by_cases hs : OnLine g t y.1 <;> simp [hs]
theorem calls_same (h : t.first = s.first) : calls g t = calls g s := by
  rw [calls_fold_eq, calls_fold_eq, h, filter_onLine G B hL e]
end Back

/-- The disk of the middle game. -/
def midDisk (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g : ℕ) (ω₂ : Coins p) (s : State p)
    (x : Party p × Name p × Vec 5 Fq) : Party p × Name p × Vec 5 Fq :=
  (x.1, x.2.1, if Descends g s x.2.1 then fun i => (keyPoly Γ H E ω₂ x.2.1 i).eval (x.2.1.com.point x.1) else x.2.2)
variable {ω₂ : Coins p} {s' t' : State p} {z : Side p}
theorem Beside.state' (h : Beside (Γ := Γ) H E g ω ω₂ s s' z) : s' = { s with disk := s.disk.map (midDisk Γ H E g ω₂ s) } := h.state
theorem midDisk_keep (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) (e : Extends s t) (hd : t.disk = s.disk) :
    t.disk.map (midDisk Γ H E g ω₂ s) = t.disk.map (midDisk Γ H E g ω₂ t) := by
  rw [hd]
  refine List.map_congr_left fun x hx => ?_
  simp only [midDisk, descends_disk (g := g) G B hL e (j := x.1) (n := x.2.1) (v := x.2.2) hx]
/-- A change that stores nothing and begins no set under the planted key leaves the side state valid. -/
theorem Beside.still (G : Γ.Good) (h : Beside (Γ := Γ) H E g ω ω₂ s s' z) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s)
    (e : Extends s t) (ht : t' = { t with disk := t.disk.map (midDisk Γ H E g ω₂ t) })
    (hf : t.first = s.first ∨ ∃ y, t.first = y :: s.first ∧ (y.2.2 = 0 ∨ ¬ OnLine g t y.1)) :
    Beside (Γ := Γ) H E g ω ω₂ t t' z := by
  have hc : calls g t = calls g s := by
    rcases hf with hf | ⟨y, hf, hy⟩
    · exact calls_same G B hL e hf
    · rw [calls_cons G B hL e hf]
      rcases hy with hy | hy
      · simp [addCalls, hy]
      · rw [if_neg hy]
  refine ⟨ht, hc ▸ h.count, fun y => (h.cache y).trans ⟨?_, ?_⟩, fun m hm => ?_⟩
  · rintro ⟨sid, V, k, c, h1, h2, h3⟩
    exact ⟨sid, V, k, c, e.onLine h1, e.first.subset h2, h3⟩
  · rintro ⟨sid, V, k, c, h1, h2, h3, h4⟩
    have : (sid, V, k) ∈ s.first := by
      rcases hf with hf | ⟨y, hf, hy⟩
      · exact hf ▸ h2
      · rw [hf] at h2
        rcases List.mem_cons.1 h2 with rfl | h2
        · exact hy.elim (fun a => absurd a h3) fun a => absurd h1 a
        · exact h2
    exact ⟨sid, V, k, c, (onLine_first G B hL e this).1 h1, this, h3, h4⟩
  · obtain ⟨name, h1, ⟨i, h2⟩, h3⟩ := h.log m hm
    exact ⟨name, e.descends h1, ⟨i, e.isSome h2⟩, excused_on e h3⟩

variable {n : ℕ} {x : Proc p} {sid : Sid p} {kind : ℕ} {locked : Bool} {k : ℕ} {y : List Fq}
theorem released_extends (hx : s.procs[n]? = some x) (hh : x.halted = false) : Extends s (s.released n x sid kind locked k y) := by
  unfold State.released
  have e1 : Extends s (if kind = 4 then s.next n x .told else s) := by
    split; exacts [extends_next hx hh _, .refl _]
  refine (e1.trans ?_).trans (extends_say ..)
  cases locked; exacts [.refl _, extends_mark ..]
theorem released_disk : (s.released n x sid kind locked k y).disk = s.disk := by
  unfold State.released; dsimp only; split <;> split <;> rfl
theorem released_first : (s.released n x sid kind locked k y).first =
    if locked ∧ ¬ ∃ k, (sid, x.view, k) ∈ s.first then (sid, x.view, k) :: s.first else s.first := by
  unfold State.released
  cases locked <;> by_cases h : kind = 4 <;> by_cases h' : ∃ k, (sid, x.view, k) ∈ s.first <;>
    simp only [h, State.say, State.mark, State.next] <;> simp [h']
theorem released_map (f : Party p × Name p × Vec 5 Fq → Party p × Name p × Vec 5 Fq) :
    ({ s with disk := s.disk.map f } : State p).released n x sid kind locked k y =
      { s.released n x sid kind locked k y with disk := (s.released n x sid kind locked k y).disk.map f } := by
  unfold State.released
  cases locked <;> by_cases h : kind = 4 <;> simp only [h] <;> rfl
end Gyre.Reshare
