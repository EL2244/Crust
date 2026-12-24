import TwinCircuits.TwinFileMeaning
import TwinCircuits.RegistryOneTest
/-! The twin's system against the fixed files: tables of the fixed files are the twin's tables whose extra words hold what the blocks give. -/
namespace RecursiveGate.Gt
open TowerField RecursiveVerifier RecursiveVerifier.ProductDecider RecursiveVerifier.NodeText LedgerRules.BackendDecider TwinCircuits TwinCircuits.FileTests List
open CompiledCircuits hiding Rg
variable (g : Gt) (kg : Bool) (P : ℕ → ByteArray) (ν : ℕ → ℕ → ℕ) (J : ℕ → ByteArray)
def oneF (R : Rg) (i : ℕ) : Bool := let s := (GenericNodeText.txt (tvT kg) R g.X i).2; let v := (g.a i s).var; let x := if g.wd i then g.xb i else fun _ => false
  (isTwin (ν i) (P i) (R.C i) && freeOk (ν i) (P i) x (g.cap i) s v g.k (g.wd i).toNat) && (innerOk (R.C i) x (g.cap i) s v kg (J i) && wholeOk s)
/-- The test: g's files are the twins of the files P; ν, J are advice -/
def twinOf : Bool := let t := (g.S.toList.map (·.e)).eraseDups.map fun a => (a, shOf a); let R := Rg.of g.key g.k g.S g.kids (memo t shOf); R.ids.all (g.oneF kg P ν J R)
theorem col_v {var t w c X} (h : col var t ≠ 0) : t.v ⟨fun j => CompiledCircuits.ev w (var j), c, X⟩ = w (col var t) := by
  unfold col at *; split at h; swap; · cases h rfl
  next a e => unfold vn at a e; split at a; swap; · cases a
              exact (congrArg (CompiledCircuits.ev w) e).trans (ev_vr ..)
theorem zip_iff {ρ} : ∀ {r u : List Tm}, r.length = u.length → (vk ρ u = vk ρ r ↔ ∀ x ∈ r.zip u, x.2.v ρ = x.1.v ρ)
  | [], [], _ => by simp [vk]
  | _ :: _, _ :: _, l => by rw [zip_cons_cons, forall_mem_cons, ← zip_iff (Nat.succ.inj l)]; exact cons_eq_cons
theorem same_iff {s : NodeText.S} {ρ} (k : s.z.all gOk = true) (l : ∀ y ∈ gts s, y.1.length = y.2.1.length) : (∀ p ∈ TwinCircuits.pairs ρ s, p.u = p.r) ↔ ∀ y ∈ gts s, ∀ x ∈ y.1.zip y.2.1, x.2.v ρ = x.1.v ρ := by
  simp only [TwinCircuits.pairs, gts, forall_mem_filterMap] at l ⊢
  refine forall₂_congr fun t m => ?_; replace l := l t m; replace k := all_eq_true.1 k t m
  split at l
  · simp only [gOk, Bool.and_eq_true] at k; simp only [Option.some.injEq, forall_eq', Pr.of, ev_args k.1.1.1.2, vk, ← map_take, ← map_drop] at l ⊢; exact zip_iff l
  next n => split; exacts [(n _ _ rfl).elim, by simp]
theorem rd_raw {d : Bool} {xb ct y p j} : let b := if d then xb else fun _ => false; let w := if d then CarryBlocks.rdW xb ct y else y
    p % 256 < 188 → 180 ≤ raw b p % 256 → 193 ≤ j % 256 → j % 256 < 240 → w p = y (raw b p) ∧ w j = y j := by
  cases d; · exact fun _ _ _ _ => by simp [raw]
  simp only [if_true, raw]; refine fun a c e f => ⟨?_, CarryBlocks.rdW_same (by omega)⟩; split_ifs at c ⊢ with h
  · rw [CarryBlocks.rdW, CarryBlocks.rdB, if_neg (by omega), if_neg (by omega), if_pos h.1, if_pos h.2, RowChecker.blk, ← Nat.add_assoc, Nat.div_add_mod]
  · exact CarryBlocks.rdW_same ⟨by omega, by omega, fun x => by have := not_and.1 h x; omega⟩
variable {g kg P ν J} (t : g.okT kg = true) (f : g.twinOf kg P ν J = true) {i} (m : i ∈ g.R.ids) {x : List K}
include t f m
attribute [local irreducible] isTwin innerOk wholeOk GenericNodeText.txt shOf gts
/-- extra words of the twin of id i -/
theorem spTwin : let s := (GenericNodeText.txt (tvT kg) g.R g.X i).2; let v := (g.a i s).var; let b := if g.wd i then g.xb i else fun _ => false
    (isTwin (ν i) (P i) (g.R.C i) = true ∧ freeOk (ν i) (P i) b (g.cap i) s v g.R.k (g.R.sh i).isRight.toNat = true) ∧ ∀ y, (∀ p ∈ g.prs kg i (g.nar i y), p.u = p.r) ↔ ∀ c ∈ mvs b s v, y c.2 = y c.1 := by
  intro s v b; simp only [twinOf, memo_eq, all_eq_true] at f; obtain ⟨a, c⟩ := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (f i m)).1
  obtain ⟨o, -, d⟩ := spT t; have u : (g.R.sh i).isRight = g.wd i := by obtain ⟨s, n, rfl⟩ := ids_mem.1 m; rw [wd, spec_mem (regOk_sp (okB_sp (okR_b o)).1).2.2.2 n]; exact (okB_id (okR_b o) n).1.2.2.2.2.1
  refine ⟨⟨a, u ▸ c⟩, fun y => ?_⟩
  replace c : freeOk _ _ b _ s v _ _ = true := c
  simp only [freeOk, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at c; obtain ⟨⟨⟨c, l, -, -, e⟩, -⟩, -⟩ := c
  simp only [mvs, forall_mem_flatMap, forall_mem_map] at c ⊢
  refine (same_iff (tests (Bool.and_eq_true_iff.1 (d i m)).1).2.1.1.1 fun y n => (e y n).1).trans (forall₄_congr fun z n r q => ?_)
  have c := (c z n r q).1; have := rd_raw (ct := g.ct i) (y := y) ((e z n).2 _ (of_mem_zip q).1) c.1 (j := col v r.2) (by omega) (by omega)
  rw [GenericNodeText.env, col_v (var := v) (by omega), col_v (var := v) fun o => by simp [o, raw] at c, nar, this.1, this.2]
/-- a table of the fixed file gives a table of the twin with u = r; it differs at extra words only -/
theorem moveT {v} (p : RowsW (g.R.s i) (g.R.kl i) (Gm (P i)) x v) : ∃ y, RowsW (g.R.s i) (g.R.kl i) (Gm (g.R.C i)) x y ∧ (∀ p ∈ g.prs kg i (g.nar i y), p.u = p.r) ∧ ∀ c, c % 256 < 193 → y c = v c :=
  have ⟨⟨a, b⟩, c⟩ := spTwin t f m; (move a b p).imp fun y h => ⟨h.1, (c y).2 h.2.1, fun z l => h.2.2 z fun n => by
    obtain ⟨u, n, rfl⟩ := mem_map.1 n; simp only [freeOk, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at b; have := (b.1.1.1 u ‹_›).1; omega⟩
/-- a table of the twin with u = r is a table of the fixed file -/
theorem backT {y} (p : RowsW (g.R.s i) (g.R.kl i) (Gm (g.R.C i)) x y) (e : ∀ p ∈ g.prs kg i (g.nar i y), p.u = p.r) : RowsW (g.R.s i) (g.R.kl i) (Gm (P i)) x y :=
  have ⟨⟨a, b⟩, c⟩ := spTwin t f m; back a b p ((c y).1 e)
#print axioms moveT
#print axioms backT
end RecursiveGate.Gt
