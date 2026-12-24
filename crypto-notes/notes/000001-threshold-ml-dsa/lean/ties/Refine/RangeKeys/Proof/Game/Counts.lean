import Refine.RangeKeys.Statement
import Refine.Nilas.Proof.Game.Top
import Common.Tools.Calls
/-! # The calls and moves of the reduction -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

open Refine.Nilas.Code (leaves_serve)
open Prog.Calls
variable {Y : Setting}
abbrev hashy : Full.Move Y.G (eight Y.sam) → Bool := Full.Move.isHash
theorem move_hash (x : Full.Move Y.G (eight Y.sam)) : (move x).Calls hashy (hashy x).toNat := call x
theorem move_other (x : Full.Move Y.G (eight Y.sam)) : (move x).Calls (!hashy ·) (!hashy x).toNat := call x
theorem ask_hash (κ l) (x : _root_.RangeKeys.Ask Y.G) : (ask κ l x).Calls hashy 0 := call_zero rfl 0
theorem ask_other (κ l) (x : _root_.RangeKeys.Ask Y.G) : (ask κ l x).Calls (!hashy ·) 1 := call_one _
theorem get_hash (z : Open Y) : z.get.Calls hashy 1 := by cases z <;> exact call_one _
theorem get_other (z : Open Y) : z.get.Calls (!hashy ·) 0 := by cases z <;> exact call_zero rfl 0
theorem fetch_calls (T : Table Y.sam) (zs : List (Open Y)) : (fetch T zs).Calls hashy zs.length ∧ (fetch T zs).Calls (!hashy ·) 0 := by
  induction zs generalizing T with
  | nil => exact ⟨pure _ _, pure _ _⟩
  | cons z zs ih =>
    refine ⟨bind_le (get_hash z).map (fun _ => (ih _).1) (by simp; omega), bind_le (get_other z).map (fun _ => (ih _).2) (by simp)⟩
theorem commits_length (κ : Fin Y.U) (lots : List (ℕ × ℕ)) (ops : Bytes) : (commits κ lots ops).length ≤ Y.f + 1 :=
  (List.length_filterMap_le _ _).trans (by simp)
theorem goods_length (V : ℕ → Verdict) : (goods (G := Y.G) V).length ≤ Y.n :=
  (List.length_filterMap_le _ _).trans (by simp)
theorem forM_calls {α : Type} {o : Full.Move Y.G (eight Y.sam) → Bool} (l : List α) (f : α → Below Y PUnit) {a : ℕ}
    (h : ∀ x, (f x).Calls o a) : (l.forM f).Calls o (l.length * a) := by
  induction l with
  | nil => exact pure _ _
  | cons x l ih => exact bind_le (h x) (fun _ => ih) (by simp [Nat.succ_mul]; omega)

/-- At most h calls of hashes and n other moves on each path. -/
def Few {α : Type} (p : Below Y α) (h n : ℕ) : Prop := p.Calls hashy h ∧ p.Calls (!hashy ·) n
namespace Few
variable {α β : Type}
theorem mono {p : Below Y α} {h n h' n'} (f : Few p h n) (a : h ≤ h') (b : n ≤ n') : Few p h' n' := ⟨f.1.mono a, f.2.mono b⟩
theorem ret (v : α) (h n : ℕ) : Few (Pure.pure v : Below Y α) h n := ⟨pure _ _, pure _ _⟩
theorem bind {p : Below Y α} {f : α → Below Y β} {h n h' n' H N} (hp : Few p h n) (hf : ∀ x, Few (f x) h' n') (a : h + h' ≤ H)
    (b : n + n' ≤ N) : Few (p >>= f) H N := ⟨bind_le hp.1 (fun x => (hf x).1) a, bind_le hp.2 (fun x => (hf x).2) b⟩
theorem map {p : Below Y α} {f : α → β} {h n} (hp : Few p h n) : Few (f <$> p) h n := ⟨hp.1.map, hp.2.map⟩
theorem ask' (κ l) (x : _root_.RangeKeys.Ask Y.G) : Few (ask κ l x) 0 1 := ⟨ask_hash κ l x, ask_other κ l x⟩
theorem move' (x : Full.Move Y.G (eight Y.sam)) (h : hashy x = false) : Few (move x) 0 1 :=
  ⟨call_zero h 0, call_one _⟩
theorem fetch' (T : Table Y.sam) (zs : List (Open Y)) : Few (fetch T zs) zs.length 0 := fetch_calls T zs
theorem ite' {c : Prop} [Decidable c] {p p' : Below Y α} {h n} (a : Few p h n) (b : Few p' h n) : Few (if c then p else p') h n := by
  split <;> assumption
theorem dite' {c : Prop} [Decidable c] {p : c → Below Y α} {p' : ¬ c → Below Y α} {h n} (a : ∀ x, Few (p x) h n) (b : ∀ x, Few (p' x) h n) :
    Few (if x : c then p x else p' x) h n := by
  split
  · exact a _
  · exact b _
end Few
theorem acts_calls (g : Group) (κ : Fin Y.U) (l : Fin Y.n) (x : Local) (c : Call) :
    Few (acts (Y := Y) g κ l x c) (Y.f + 3) (Y.n + 4) := by
  have cm := fun lots ops => commits_length (Y := Y) κ lots ops
  unfold acts
  dsimp only
  split
  · refine Few.bind (h := 0) (n := Y.n) ⟨?_, ?_⟩ (fun _ => Few.ret _ 0 0) (by omega) (by omega)
    · exact (forM_calls _ _ fun e => Prog.Calls.ite (ask_hash κ l _).map (ask_hash κ l _).map).mono (by simp)
    · refine (forM_calls _ _ fun e => Prog.Calls.ite (ask_other κ l _).map (ask_other κ l _).map).mono ?_
      simpa using goods_length _
  · exact Few.dite' (fun _ => ((Few.ask' κ l _).map).mono (by omega) (by omega)) fun _ => Few.ret _ _ _
  · refine Few.bind (Few.ask' κ l _) (fun v => ?_) (h' := 0) (n' := 1) (by omega) (by omega)
    split
    · exact Few.bind (Few.move' _ rfl) (fun _ => by split <;> exact Few.ret _ 0 0) (by omega) le_rfl
    · exact Few.ret _ 0 1
  · exact Few.dite' (fun _ => ((Few.ask' κ l _).map).mono (by omega) (by omega)) fun _ => Few.ret _ _ _
  · refine Few.bind (Few.ask' κ l _) (fun v => ?_) (h' := 0) (n' := 0) (by omega) (by omega)
    split <;> exact Few.ret _ 0 0
  · refine Few.bind (Few.fetch' _ _) (fun T => ?_) (h' := 2) (n' := 1) (Nat.add_le_add_right (cm _ _) 2) (by omega)
    split
    · exact Few.bind (Few.fetch' _ _) (fun _ => (Few.ask' κ l _).map) (by simp) le_rfl
    · exact Few.ret _ _ _
  · refine Few.bind (Few.fetch' _ _) (fun T => ?_) (h' := 0) (n' := 1) (by simp) (by omega)
    split
    · exact Few.ite' ((Few.ask' κ l _).map) (Few.ret _ _ _)
    · exact Few.ret _ _ _
  · refine Few.bind (Few.ask' κ l _) (fun v => ?_) (h' := 0) (n' := 0) (by omega) (by omega)
    split <;> exact Few.ret _ 0 0
  · refine Few.bind (Few.fetch' _ _) (fun T => ?_) (h' := 2) (n' := 1) (Nat.add_le_add_right (cm _ _) 2) (by omega)
    refine Few.bind (Few.fetch' _ _) (fun T => ?_) (h' := 1) (n' := 1) (by simp) le_rfl
    refine Few.bind (Few.fetch' _ _) (fun T => ?_) (h' := 0) (n' := 1) (by simp) le_rfl
    split
    · exact Few.bind (Few.ask' κ l _) (fun _ => Few.ret _ 0 0) le_rfl le_rfl
    · exact Few.ite' ((Few.ask' κ l _).map) (Few.ret _ _ _)
  · exact Few.ret _ _ _

theorem deals_calls (g : Group) (κ : Fin Y.U) (l : Fin Y.n) (R : Fresh Y) (x : Joined) (req : Bytes) :
    Few (deals g κ l R x req) 0 4 := by
  unfold deals
  dsimp only
  split
  · exact Few.ret _ _ _
  refine Few.bind (Few.ask' κ l _) (fun _ => ?_) (h' := 0) (n' := 3) le_rfl le_rfl
  split
  swap
  · exact Few.ret _ _ _
  refine Few.bind (Few.move' _ rfl) (fun _ => ?_) (h' := 0) (n' := 2) le_rfl le_rfl
  split
  swap
  · exact Few.ret _ _ _
  refine Few.bind (Few.move' _ rfl) (fun _ => ?_) (h' := 0) (n' := 1) le_rfl le_rfl
  split
  swap
  · exact Few.ret _ _ _
  refine Few.bind (Few.ask' κ l _) (fun _ => ?_) (h' := 0) (n' := 0) le_rfl le_rfl
  split <;> exact Few.ret _ _ _
theorem serves_calls (g : Group) (κ : Fin Y.U) (l : Fin Y.n) (R : Fresh Y) (pub : Bytes) (x : Local) (c : Ask) :
    Few (serves g κ l R pub x c) (Y.f + 3) (Y.n + 4) := by
  unfold serves
  split
  · exact (deals_calls ..).mono (by omega) (by omega)
  · exact (acts_calls ..).map
theorem signed_calls {σ : Type} (l : Fin Y.n) (c : Ask) (r : Told × (Fin Y.n → Vals)) (u u₀ : σ) :
    Few (signed (fun m => move (.base (.sign l m))) c r u u₀) 0 1 := by
  unfold signed
  split
  · exact Few.bind (Few.move' _ rfl) (fun _ => by split <;> exact Few.ret _ 0 0) le_rfl le_rfl
  · exact Few.ret _ _ _
theorem relay_calls (a : Rho × Mat) (pub) (x : Move Y) (L : Hall Y Local) :
    Few (relay a pub x L) (x.isPoint.toNat + (Y.f + 3) * x.isSent.toNat) ((Y.n + 5) * x.isSent.toNat) := by
  cases x with
  | point z => exact ⟨(get_hash z).map, (get_other z).map⟩
  | sign i m => exact Few.ite' ((Few.move' _ rfl).map.mono (Nat.zero_le _) (by simp [Move.isSent])) (Few.ret _ _ _)
  | guess x => exact Few.ret _ _ _
  | ask κ l c =>
    simp only [Move.isPoint, Move.isSent, Bool.toNat_false, Bool.toNat_true, zero_add, mul_one]
    refine Few.ite' (Few.ret _ _ _) ⟨fun R => ?_, fun R => ?_⟩
    · exact (Few.bind (serves_calls ..) (fun _ => Few.ite' (Few.ret _ _ _) (signed_calls ..)) le_rfl le_rfl).1
    · exact (Few.bind (serves_calls ..) (fun _ => Few.ite' (Few.ret _ _ _) (signed_calls ..)) le_rfl le_rfl).2

theorem counts {Y : Setting} (E) (A : Adversary Y) {k n m : ℕ} (h : Bounded A k n m) :
    _root_.RangeKeys.Full.Asks (toFull E A) ((Y.n + 5) * n) m ∧ ∀ i, Law.Calls Full.Move.isHash (toFull E A i) (k + (Y.f + 3) * n) := by
  refine ⟨⟨fun i => ?_, fun i => leaves_serve _ _ (fun r l => by simpa [Output.read] using l) _ (h i).2.2 _⟩, fun i => ?_⟩
  · exact (Prog.Calls.serve (fun x s => (relay_calls i.1 i.2 x s).2) (h i).2.1 ⟨fun _ _ => .idle, [], fun _ => none⟩).map.law
  · have := serve_sum (o' := hashy) (Finset.univ : Finset Bool) (fun b (x : Move Y) => if b then x.isPoint else x.isSent)
      (fun b => if b then 1 else Y.f + 3) (h := relay i.1 i.2) (fun x s => by simpa using (relay_calls i.1 i.2 x s).1)
      (p := A i) (m := fun b => if b then k else n) (fun b _ => by cases b; exacts [(h i).2.1, (h i).1])
      ⟨fun _ _ => .idle, [], fun _ => none⟩
    simp only [if_true, Bool.false_eq_true, if_false, one_mul, Fintype.sum_bool] at this
    exact this.map.law

end Refine.RangeKeys.Code
