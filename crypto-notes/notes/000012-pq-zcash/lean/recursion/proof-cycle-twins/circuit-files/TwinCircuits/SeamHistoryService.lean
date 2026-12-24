import TwinCircuits.HistorySlots
import TwinCircuits.PointFunction
/-! The end with history and service: g's files are the fixed files with the outputs of proof calls (ν) and of tagged one-block calls (μ) moved; all these outputs are free. -/
namespace TwinCircuits.FileTests
open TowerField RecursiveVerifier RecursiveVerifier.ProductDecider LedgerRules.BackendDecider List
open CompiledCircuits hiding Rg
variable (κ : ℕ → ℕ) (b : ByteArray) (cap : ℕ) (n : ℕ → ℕ)
/-- κ is one to one (ι back) onto aux words that no row reads -/
def auxOk2 : Bool := let M := Std.HashMap.ofList (((range (256 * cap)).filter fun c => κ c ≠ c).map fun c => (κ c, c)); let ι := fun c => M.getD c c
  ((range (256 * cap)).all fun c => κ c = c ∨ 193 ≤ κ c % 256 ∧ ι (κ c) = c) && allM b fun _ _ l => l.all fun e => e.1 < 256 * cap ∧ (κ e.1 = e.1 → ι e.1 = e.1)
def Moved (j : ℕ) : Prop := ∀ i < 4, κ (256 * j + 184 + i) ≠ 256 * j + 184 + i
instance (j) : Decidable (Moved κ j) := by unfold Moved; infer_instance
/-- no row reads counter, control word or digest of block j -/
def Idle (j : ℕ) : Prop := ∀ r ∈ tableC b, ∀ c ∈ cols r, c / 256 = j → 167 < c % 256 ∧ (c % 256 < 184 ∨ 187 < c % 256)
/-- a block has its digest moved, or the counter n j < 257, or is idle (n: advice) -/
def restOk : Bool := let T := tableC b; let x := index T
  ((range cap).all fun j => n j < 257 → let r := toRow (eqR (vr (256 * j + 166)) (ck (.ofNat 64 (n j)))); T[x.find r]? = some r) && T.all fun r => (cols r).all fun c => n (c / 256) < 257 ∨ 167 < c % 256 ∧ (c % 256 < 184 ∨ 187 < c % 256) ∨ Moved κ (c / 256)
variable {κ b cap n} {v z : ℕ → K}
theorem rest (h : restOk κ b cap n = true) (g : (glueC b).Sat z) (one : z 168 = 1#64) {j} (l : j < cap) : Moved κ j ∨ (∀ f, ¬ CompiledCircuits.MaskedVerifierText.Slice (z (256 * j + 166)) f) ∨ Idle b j := by
  simp only [restOk, Bool.and_eq_true, all_eq_true, mem_range, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
  refine or_iff_not_imp_left.2 fun m => (Nat.lt_or_ge (n j) 257).imp (fun u f s => ?_) fun u r a c e q => ((h.2 r a c e).resolve_left (by rw [q]; omega)).resolve_right (q ▸ m)
  have := (holds_eq ..).1 ((holds_toRow _).1 (tableC_holds g _ (Array.mem_of_getElem? (h.1 j l u))))
  have s := RecursiveGate.Gt.apart s; rw [ev_vr, ev_ck one] at this; rw [this, BitVec.toNat_ofNat] at s; omega
theorem freeCompose {ν μ b1 b2 s kl G x} (t : isTwin ν b b1 = true) (u : isTwin μ b1 b2 = true) (f : auxOk2 (μ ∘ ν) b cap = true) (k : ∀ q < 3, ∀ r < 16384, ∀ y ∈ kl q r, y % 256 < 193)
    (p : RowsW s kl G x v) (g : Gl (2 ^ (s.nb + 2)) b z) (e : ∀ c, μ (ν c) = c → z c = v c) : ∃ y, RowsW s kl (Gm b2) x y ∧ (∀ c < 256 * cap, μ (ν c) ≠ c → y (μ (ν c)) = z c) ∧ ∀ c, c % 256 < 193 → y c = v c := by
  unfold auxOk2 at f; generalize Std.HashMap.ofList (α := ℕ) (β := ℕ) _ = M at f; simp only [Bool.and_eq_true, all_eq_true, mem_range, decide_eq_true_eq, Function.comp] at f
  let y := fun c => if c % 256 < 193 ∨ M.getD c c = c then v c else z (M.getD c c)
  have a : ∀ c < 256 * cap, μ (ν c) ≠ c → y (μ (ν c)) = z c := fun c l n => by have := (f.1 c l).resolve_left n; simp only [y, this.2]; exact if_neg (by omega)
  have d : ∀ c, c % 256 < 193 → y c = v c := fun c l => if_pos (.inl l)
  refine ⟨y, ⟨fun j l => (d _ (by omega)).trans (p.1 j l), fun j l r c => ?_, (twin_iff u _).2 ((twin_cg t (fun q r w m => ?_) _).2 g)⟩, a, d⟩
  · have : ∀ q < 3, Bits.ev (RowChecker.blk y j) (kl q r) = Bits.ev (RowChecker.blk v j) (kl q r) := fun q n => ev_cg fun w m => d _ (by have := k q n r c w m; omega)
    rw [this 0 (by omega), this 1 (by omega), this 2 (by omega)]; exact p.2.1 j l r c
  have c : q < 32 := by_contra fun c => by rw [Gm, if_neg c] at m; cases m
  have := of_decide_eq_true (all_eq_true.1 ((allM_ok f.2 c r).resolve_right fun c => by rw [Gm_nil c] at m; cases m) w m)
  by_cases n : μ (ν w.1) = w.1; swap; exact a _ this.1 n
  exact (congrArg y n).trans ((if_pos (.inr (this.2 n))).trans (e _ n).symm)
end TwinCircuits.FileTests
namespace RecursiveGate.Gt
open TowerProofs RecursiveVerifier RecursiveVerifier.ProductDecider CompiledCircuits TwinCircuits.FileTests
variable (g : Gt) (kg : Bool) (H : List ℕ) (P Q b : ℕ → ByteArray) (ν μ n : ℕ → ℕ → ℕ) (J : ℕ → ByteArray)
/-- The test. H = ids with a history or service slot, P = the fixed files; advice: Q = P moved by μ, b = P moved by ν, ν, μ, n, J -/
def twinOfH : Bool := g.twinOf kg (fun i => if i ∈ H then Q i else P i) ν J && H.all fun i => (i ∈ g.R.ids && g.hisOk i (b i) (μ i)) && (isTwin (μ i) (P i) (Q i) && isTwin (ν i) (P i) (b i)) && (auxOk2 (μ i ∘ ν i) (P i) (g.cap i) && restOk (μ i) (b i) (g.cap i) (n i))
/-- on H: Q, b and g's file are P read through μ, ν and both; with true blocks, any values at all moved words that meet P's glue have a table; a block whose digest stays is off the slice or idle -/
def TwinH : Prop := g.Twin kg (fun i => if i ∈ H then Q i else P i) ν ∧ ∀ i ∈ H, let W := RowsW (g.R.s i) (g.R.kl i); let κ := μ i ∘ ν i; g.hisOk i (b i) (μ i) = true ∧
  (∀ m v, (Gl m (Q i) v ↔ Gl m (P i) (v ∘ μ i)) ∧ (Gl m (b i) v ↔ Gl m (P i) (v ∘ ν i)) ∧ (Gl m (g.R.C i) v ↔ Gl m (P i) (v ∘ κ))) ∧
  (∀ G x v z, W G x v → Gl (2 ^ ((g.R.s i).nb + 2)) (P i) z → (∀ c, κ c = c → z c = v c) → ∃ y, W (Gm (g.R.C i)) x y ∧ (∀ c < 256 * g.cap i, κ c ≠ c → y (κ c) = z c) ∧ ∀ c, c % 256 < 193 → y c = v c) ∧
  ∀ z, (glueC (b i)).Sat z → z 168 = 1#64 → ∀ j < g.cap i, Moved (μ i) j ∨ (∀ f, ¬ CompiledCircuits.MaskedVerifierText.Slice (z (256 * j + 166)) f) ∨ Idle (b i) j
variable {g kg H P Q b ν μ n J} (t : g.okT kg = true) (f : g.twinOfH kg H P Q b ν μ n J = true)
include t f
attribute [local irreducible] isTwin auxOk2 restOk twinOf histOk auxOk cOkF shOf GenericNodeText.txt
theorem twinH_of : g.TwinH kg H P Q b ν μ := by
  simp only [twinOfH, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at f
  refine ⟨(twinEnd t f.1).1, fun i m => ?_⟩; obtain ⟨⟨⟨l, k⟩, a, c⟩, d, e⟩ := f.2 i m; have u := k
  simp only [hisOk, Bool.and_eq_true, Bool.not_eq_true'] at u; obtain ⟨⟨⟨w, -⟩, -⟩, ⟨u, -⟩, -⟩ := u
  refine ⟨k, fun _ _ => ⟨twin_iff a _, twin_iff c _, (twin_iff u _).trans (twin_iff c _)⟩, fun _ _ _ _ => freeCompose (ν := ν i) (μ := μ i) c u d fun q p r o y j => ?_, fun _ x y _ => rest e x y⟩
  have z := (spTwin t f.1 l).1.2; obtain ⟨s, h, rfl, v⟩ := rowT t l; obtain ⟨-, -, -, N, x, -⟩ := okR_root (spT t).1 h (v ▸ w); replace x : g.R.sh s.id = _ := x
  simp only [freeOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, x] at z
  rw [Rg.kl, x] at j; simp only [Sum.elim_inl, kr, ProductDecider.pm, p, o, show q < 6 by omega, and_self, if_true] at j; exact z.2 q p r o y j
theorem endHistory {c : CompiledCircuits.Cfg} (h : c.ts = 1) (k) : g.TwinH kg H P Q b ν μ ∧ (∀ q, type_of% (twinH h t k q)) ∧ type_of% (@stayH g) ∧ type_of% @RecursiveGate.one_O := ⟨twinH_of t f, twinH h t k, @stayH g, RecursiveGate.one_O⟩
#print axioms endHistory
end RecursiveGate.Gt
