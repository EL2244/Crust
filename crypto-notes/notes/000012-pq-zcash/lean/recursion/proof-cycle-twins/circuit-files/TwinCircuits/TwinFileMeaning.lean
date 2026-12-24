import TwinCircuits.TwinFile
import RecursiveGate.Interface
/-! What the twin-file tests mean: a twin table is a table with true blocks whose glue rows are those of the fixed file, read on any values at the gates' outputs. -/
namespace TwinCircuits.FileTests
open TowerField RecursiveVerifier RecursiveVerifier.ProductDecider LedgerRules.BackendDecider List
open CompiledCircuits hiding Rg
variable {ν : ℕ → ℕ} {b b' k : ByteArray} {v z : ℕ → K}
theorem allM_ok {f} (h : allM b f = true) {q} (l : q < 32) (r) : f q r (Gm b q r) = true ∨ nr b (offs b) q ≤ r := by
  simp only [allM, LedgerRules.BackendDecider.par, Array.all_eq_true_iff_forall_mem, Array.forall_mem_map, Array.mem_range, Task.spawn, id, Nat.all_eq_finRange_all, all_eq_true] at h
  refine (Nat.lt_or_ge _ _).imp_left fun u => ?_
  have := h (4 * q + r % 4) (by omega) ⟨r / 4, by rw [show (4 * q + r % 4) / 4 = q by omega]; omega⟩ (mem_finRange _)
  dsimp only at this; rw [Gm, if_pos l]; rwa [show (4 * q + r % 4) / 4 = q by omega, show 4 * (r / 4) + (4 * q + r % 4) % 4 = r by omega] at this
theorem Gm_nil {q r} (u : nr b (offs b) q ≤ r) : Gm b q r = [] := by unfold nr nc at u; unfold Gm matC; dsimp only; rw [if_neg (c := r < _) (by omega), if_neg (c := r - _ < _) (by omega), ite_self]
theorem lcv_cg : ∀ {l : Lc}, (∀ e ∈ l, v (ν e.1) = z e.1) → lcv v (l.map fun e => (ν e.1, e.2)) = lcv z l
  | [], _ => rfl
  | e :: _, h => by rw [map_cons, lcv, lcv, lcv_cg fun _ m => h _ (.tail _ m), h e (.head _)]
theorem dot_cg {A B C D : ℕ → Lc} (a : ∀ i, lcv v (A i) = lcv z (C i)) (c : ∀ i, lcv v (B i) = lcv z (D i)) : ∀ l : List ℕ, dotv v (l.map fun i => (A i, B i)) = dotv z (l.map fun i => (C i, D i))
  | [] => rfl
  | _ :: l => by simp only [map_cons, dotv, a, c, dot_cg a c l]
/-- the third part of RowsW -/
def Gl (n : ℕ) (b : ByteArray) (v : ℕ → K) : Prop := ∀ r < n, fmul (lcv v (Gm b 0 r)) (lcv v (Gm b 1 r)) = lcv v (Gm b 2 r) ∧ lcv v (Gm b 3 r) = T.zero ∧ dotv v ((range 8).map fun i => (Gm b (16 + i) r, Gm b (24 + i) r)) = lcv v (Gm b 8 r)
theorem mark_mem {cap c} {l : List ℕ} (h : (mark cap l).get! c = 1) : c ∈ l := by
  suffices ∀ (l : List ℕ) (m : ByteArray), (l.foldl (·.set! · 1) m).get! c = 1 → c ∈ l ∨ m.get! c = 1 from (this l _ h).resolve_right fun e => by
    simp only [ByteArray.get!, getElem!_def, Array.getElem?_replicate] at e; split_ifs at e <;> cases e
  intro l; induction l with
  | nil => exact fun _ => .inr
  | cons a l i => exact fun ⟨m⟩ e => (i _ e).elim (.inl ∘ .tail _) fun e => (Classical.em (a = c)).imp (fun n : a = c => n ▸ .head _) fun n => (Array.getElem!_set!_ne _ _ _ _ n).symm.trans e
theorem ev_cg : ∀ {l : List ℕ}, (∀ y ∈ l, v (y % 256) = z (y % 256)) → Bits.ev v l = Bits.ev z l
  | [], _ => rfl
  | y :: _, h => by rw [Bits.ev, Bits.ev, ev_cg fun _ m => h _ (.tail _ m), Bits.col, h y (.head _)]; rfl
variable (t : isTwin ν b b' = true)
include t
theorem twin_Gm (q r) : Gm b' q r = (Gm b q r).map fun e => (ν e.1, e.2) := by
  simp only [isTwin, Bool.and_eq_true, decide_eq_true_eq] at t; obtain ⟨⟨-, o, a, c⟩, t⟩ := t
  by_cases l : q < 32; swap; · simp only [Gm, l, if_false, map_nil]
  obtain u | u := allM_ok t l r; · rw [Gm, if_pos l]; exact of_decide_eq_true u
  have e : ∀ j < 64, wd b (offs b')[j]! = wd b' (offs b')[j]! := fun j p => by
    have s : j < (offs b').size := by simp [offs]; omega
    simpa only [Array.getElem?_map, Array.getElem?_eq_getElem s, Option.map_some, Option.some.injEq, getElem!_pos (offs b') j s] using congrArg (·[j]?) c
  rw [Gm_nil u, Gm_nil (by rwa [nr, nc, o, e _ (by omega), e _ (by omega), map_inj_left.1 a 4 (by decide)] at u)]; rfl
theorem twin_cg (h : ∀ q r, ∀ e ∈ Gm b q r, v (ν e.1) = z e.1) (n) : Gl n b' v ↔ Gl n b z := by
  have e := fun q r => (congrArg (lcv v) (twin_Gm t q r)).trans (lcv_cg (h q r))
  exact forall₂_congr fun r _ => by rw [e, e, e, e, e, dot_cg (fun _ => e _ r) fun _ => e _ r]
/-- the glue rows of the twin are those of the fixed file, read through ν -/
theorem twin_iff (n) : Gl n b' v ↔ Gl n b (v ∘ ν) := twin_cg t (fun _ _ _ _ => rfl) n
variable {R : RecursiveGate.Rg} {i xb cap s var x} (f : freeOk ν b xb cap s var R.k (R.sh i).isRight.toNat = true)
include f
/-- Outputs are free: v has the public words and true blocks (G is not read), z meets the fixed file's glue rows and differs from v at most at the words r: a twin table holds z's outputs in the words u and v elsewhere -/
theorem free_set {G} (p : RowsW (R.s i) (R.kl i) G x v) (g : Gl (2 ^ ((R.s i).nb + 2)) b z) (e : ∀ c ∉ (mvs xb s var).map (·.1), z c = v c) :
    ∃ y, RowsW (R.s i) (R.kl i) (Gm b') x y ∧ (∀ m ∈ mvs xb s var, y m.1 = v m.1 ∧ y m.2 = z m.1) ∧ ∀ c ∉ (mvs xb s var).map (·.2), y c = v c := by
  simp only [freeOk, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, mem_range] at f
  obtain ⟨⟨⟨a, u, -⟩, h⟩, o⟩ := f
  generalize mvs xb s var = l at *; generalize Std.HashMap.ofList (l.map (·.swap)) = M at *
  have d : ∀ {c}, c % 256 < 193 + (R.sh i).isRight.toNat → c ∉ l.map (·.2) := fun p m => by obtain ⟨y, n, e⟩ := mem_map.1 m; have := (a y n).1; omega
  refine ⟨fun c => if c ∈ l.map (·.2) then z (M.getD c c) else v c, ⟨fun j n => (if_neg (d (by omega))).trans (p.1 j n), fun j n r c => ?_, (twin_cg t (fun q r y m => ?_) _).2 g⟩,
    fun y m => ⟨if_neg (d (by have := (a y m).1; omega)), (if_pos (mem_map_of_mem m)).trans (by rw [(a y m).2.2])⟩, fun _ n => if_neg n⟩
  · have : ∀ q < 3, Bits.ev (RowChecker.blk (fun c => if c ∈ l.map (·.2) then z (M.getD c c) else v c) j) (R.kl i q r) = Bits.ev (RowChecker.blk v j) (R.kl i q r) := fun q n => ev_cg fun y m => if_neg (d (by
      suffices y % 256 < 193 + (R.sh i).isRight.toNat by omega
      refine o q n r c y ?_; unfold RecursiveGate.Rg.kl at m; cases w : R.sh i <;> rw [w] at m
      · simp only [Sum.elim_inl, kr, pm, n, c, show q < 6 by omega, and_self, if_true] at m; exact m
      · by_cases x : r / 128 % 8 < 6; exacts [kw_eq ⟨n, c, x⟩ ▸ m, by rw [Sum.elim_inr, RecursiveVerifier.kw, if_neg (by omega)] at m; cases m]))
    rw [this 0 (by omega), this 1 (by omega), this 2 (by omega)]; exact p.2.1 j n r c
  by_cases n : y.1 ∈ l.map (·.1)
  · obtain ⟨x, n, c⟩ := mem_map.1 n; rw [← c, (a x n).2.1]; exact (if_pos (mem_map_of_mem n)).trans (by rw [(a x n).2.2])
  have c : q < 32 := by_contra fun c => by rw [Gm, if_neg c] at m; cases m
  have := all_eq_true.1 ((allM_ok h c r).resolve_right fun c => by rw [Gm_nil c] at m; cases m) y m
  rw [if_neg (mt mark_mem n), decide_eq_true_eq] at this; rw [this.1, this.2, e _ n, ite_self]
/-- a table of the fixed file moves to a table of the twin with u = r -/
theorem move (p : RowsW (R.s i) (R.kl i) (Gm b) x v) : ∃ y, RowsW (R.s i) (R.kl i) (Gm b') x y ∧ (∀ m ∈ mvs xb s var, y m.2 = y m.1) ∧ ∀ c ∉ (mvs xb s var).map (·.2), y c = v c :=
  (free_set t f p p.2.2 fun _ _ => rfl).imp fun _ y => ⟨y.1, fun m n => (y.2.1 m n).2.trans (y.2.1 m n).1.symm, y.2.2⟩
/-- and back -/
theorem back (p : RowsW (R.s i) (R.kl i) (Gm b') x v) (e : ∀ m ∈ mvs xb s var, v m.2 = v m.1) : RowsW (R.s i) (R.kl i) (Gm b) x v := by
  simp only [freeOk, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at f
  refine ⟨p.1, p.2.1, (twin_cg t (fun q r y m => ?_) _).1 p.2.2⟩
  by_cases n : y.1 ∈ (mvs xb s var).map (·.1)
  · obtain ⟨x, n, c⟩ := mem_map.1 n; rw [← c, (f.1.1.1 x n).2.1, e x n]
  have c : q < 32 := by_contra fun c => by rw [Gm, if_neg c] at m; cases m
  have := all_eq_true.1 ((allM_ok f.1.2 c r).resolve_right fun c => by rw [Gm_nil c] at m; cases m) y m
  rw [if_neg (mt mark_mem n), decide_eq_true_eq] at this; rw [this.1]
#print axioms twin_iff
#print axioms free_set
#print axioms move
#print axioms back
end TwinCircuits.FileTests
