import Rime.Counted.Proof.Library.Programs.BoxLeast
import Rime.Counted.Proof.Library.ShapeSetLedger
import Rime.Counted.Proof.Samplers.Stub
import Rime.Counted.Proof.Signing.Rep
open Cost Rime.Encoding
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b j k m m' m'' n N : ℕ} {ρ : Row} {W : World ρ.n}

class Capped {n : ℕ} (W : World n) : Prop where out : W.qS < 2 ^ 256
instance evQs {W : World n} [h : Capped W] : Ev E v W.qS (sized 257) (cst 256 W.qS) 257 :=
  (ev_cst le_rfl h.out).as fun _ g => sized_num.2 ⟨g.1, Nat.succ_le_succ (Nat.size_le.2 h.out)⟩
theorem capped {x φ} (h : Lends E x φ) : Capped x.W := ⟨by have := h.caps; omega⟩
theorem small_fin (h : n ≤ N) : _root_.Cost.Small (Fin n) (wd N) := ⟨fun i => (index i h).ok.2⟩
instance (priority := 1200) [h : Fact (ρ ∈ Rime.rows)] : _root_.Cost.Small (Fin ρ.n) (wd 5) := small_fin (row_facts ρ h.out).1
instance (priority := 1200) [h : Fact (ρ ∈ Rime.rows)] : _root_.Cost.Small (Fin ρ.K) (wd 244) := small_fin (row_facts ρ h.out).2.2.2.1
instance (priority := 1200) evK [Fact (ρ ∈ Rime.rows)] : Ev E v ρ.K (upto 244) (cst 8 ρ.K) 9 := upTries.ev

instance evHidden {x : Caps} [h : Fact (x.ρ ∈ Rime.rows)] : Ev E v x.U (sized 6) (cst 5 (setNo x.U.1)) 6 :=
  have l : setNo x.U.1 ≤ 31 := Nat.le_of_lt_succ ((setNo_lt _).trans_le (Nat.pow_le_pow_right two_pos (row_facts _ h.out).1))
  (ev_cst l (by decide)).as fun _ g => ⟨g.1, g.1 ▸ Small.out (α := Sets _ _) x.U⟩
instance evCard {T : Finset (Fin n)} [Chosen T] {r} [h : Ev E v #{j | j ∈ T} r c m] : Ev E v #T r c m := by simpa using h

def ctr (j : ℕ) : _root_.Cost.Rep ℕ := fun x w => w = num x ∧ x ≤ 244 * j ∧ j ≤ 2 ^ 290
theorem ctr_lt {x : ℕ} (h : ctr j x w) : x + 244 < 2 ^ 300 := by have := h.2.1; have := h.2.2; omega
theorem ctr_sized {x : ℕ} (h : ctr j x w) : sized 301 x w := sized_num.2 ⟨h.1, Nat.succ_le_succ (Nat.size_le.2 (by have := ctr_lt h; omega))⟩
instance (priority := 450) {x : ℕ} [h : Ev E v x (ctr j) c m] : Ev E v x (sized 301) c m := h.as fun _ => ctr_sized
instance : _root_.Cost.Sub (ctr j) (sized 301) := ⟨fun _ _ => ctr_sized⟩
section
variable [f : Fact (j < 2 ^ 290)]
instance : Blank (ctr j) 0 := ⟨rfl, Nat.zero_le _, f.out.le⟩
instance : _root_.Cost.Sub (ctr j) (ctr (j + 1)) := ⟨fun _ _ h => ⟨h.1, by have := h.2.1; omega, f.out⟩⟩
instance : _root_.Cost.Sub (upto 0) (ctr j) := ⟨fun _ _ h => ⟨h.1, h.2.trans (Nat.zero_le _), f.out.le⟩⟩
instance (priority := 1100) {x y : ℕ} [h : Ev E v x (ctr j) c m] [h' : Ev E v y (upto a) c' m'] [l : Library.Programs.Le a 244] :
    Ev E v (x + y) (ctr (j + 1)) (ap .add c c') (m + m' + 312) :=
  (h.op .add h' (k := 310) fun _ _ g g' => by
    have := (sized_num.1 (ctr_sized g)).2; have := (Nat.size_le_size (g'.2.trans l.out)).trans (show Nat.size 244 ≤ 8 by decide)
    obtain ⟨rfl, g, -⟩ := g; obtain ⟨rfl, g'⟩ := g'; have := l.out
    exact ⟨⟨rfl, by omega, f.out⟩, by simp only [Op.run, Val.nat]; omega⟩).le (by omega)
end

section
variable {f : α → β} {l : List α} {y : α} {i : ℕ}
theorem ledger_set (h : ∀ z ∈ l[i]?, f y = f z) : ledgerParts f (l.set i y) = if i < l.length then
    (l.length, Function.update (ledgerParts f l).2.1 i (some y), (ledgerParts f l).2.2) else ledgerParts f l := by
  split_ifs with e
  · refine Prod.ext (by simp [ledgerParts]) (Prod.ext (funext fun k => ?_) (funext fun x => ?_))
    · simp only [ledgerParts, Function.update_apply, List.getElem?_set]
      by_cases g : i = k
      · simp [← g, e]
      · simp [g, Ne.symm g]
    · have (l : List α) : firstAt f l x = (l.map f).findIdx? (· = x) := by rw [List.findIdx?_map]; rfl
      simp only [ledgerParts, this, List.map_set]
      rw [h l[i] (by simp [e]), show f l[i] = (l.map f)[i]'(by simpa using e) by simp, List.set_getElem_self]
  · rw [List.set_eq_of_length_le (by omega)]
class Keeps (f : α → β) (l : List α) (i : ℕ) (y : α) : Prop where out : ∀ z ∈ l[i]?, f y = f z
instance {x : β} : Keeps (fun _ => x) l i y := ⟨fun _ _ => rfl⟩
instance (priority := 850) evSet {σ ρ} [Ev E v l (via (ledgerParts f) σ) c' m'] [k : Keeps f l i y] [h : Ev E v (if i < (ledgerParts f l).1 then
      ((ledgerParts f l).1, Function.update (ledgerParts f l).2.1 i (some y), (ledgerParts f l).2.2) else ledgerParts f l) ρ c m] :
    Ev E v (l.set i y) (via (ledgerParts f) ρ) c m := h.as fun _ g => by unfold via; rw [ledger_set k.out]; exact g
abbrev shelf [Data β] (f : α → β) (r : _root_.Cost.Rep α) (j : ℕ) : _root_.Cost.Rep (List α) :=
  via (ledgerParts f) (both (ctr j) (both (table (maybe r)) (table (maybe (ctr j)))))
theorem find_eq [DecidableEq β] (x : β) : l.findIdx (fun z => f z = x) = ((ledgerParts f l).2.2 x).getD (ledgerParts f l).1 := by
  simp only [ledgerParts, firstAt, List.findIdx_eq_getD_findIdx?]; congr!
end
end Rime.Counted.Sums
