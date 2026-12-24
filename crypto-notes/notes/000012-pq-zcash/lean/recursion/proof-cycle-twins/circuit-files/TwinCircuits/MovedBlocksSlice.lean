import TwinCircuits.SeamHistoryService
import LedgerRules.GlueRowsToSteps
/-! Moved blocks lie on the slice in every table with the rows: values of bits, control words and the top of counters are followed through the rows. -/
namespace TwinCircuits.FileTests
open TowerField List LedgerRules.BackendDecider
open CompiledCircuits hiding Rg
/-- column ↦ mask, values under the mask -/
abbrev Fc := Std.HashMap ℕ (K × List K)
def op (f : K → K → K) (a b : List K) : List K := (a.flatMap fun x => b.map (f x)).eraseDups
def ab (Φ : Fc) (m : K) : Kv → Option (List K)
  | [] => some [0]
  | e :: l => Φ[e.1]?.bind fun x => if x.1 = .allOnes 64 ∨ e.2 = 1#64 ∧ x.1 = m then (ab Φ m l).map (op (kmul e.2 · &&& m ^^^ ·) x.2) else none
inductive St | bit | two (a b : K) | lin (m : K) (g : Kv) | mul (a b g : Kv) | mu2 (a b t d g : Kv)
def St.rows (c : ℕ) : St → List Rq
  | bit => [([(vr c, vr c)], vr c)] | two a b => [([(add (ck a) (vr c), add (ck b) (vr c))], [])] | lin _ g => [eqR (vr c) g]
  | mul a b g => [([(a, b)], add (vr c) g)] | mu2 a b t d g => [([(a, b)], t), ([(d, t)], add (vr c) g)]
def St.val (Φ : Fc) : St → Option (K × List K) := let o := BitVec.allOnes 64; let v := ab Φ o; fun
  | bit => some (o, [0#64, 1#64]) | two a b => some (o, [a, b]) | lin m g => (ab Φ m g).map (m, ·)
  | mul a b g => (v a).bind fun a => (v b).bind fun b => (v g).map fun g => (o, op (· ^^^ ·) (op kmul a b) g)
  | mu2 a b _ d g => (v a).bind fun a => (v b).bind fun b => (v d).bind fun d => (v g).map fun g => (o, op (· ^^^ ·) (op kmul d (op kmul a b)) g)
def step (has : Rq → Bool) (Φ : Fc) (s : ℕ × St) : Fc := if (s.2.rows s.1).all has then (s.2.val Φ).elim Φ (Φ.insert s.1) else Φ
def f0 : Fc := Std.HashMap.emptyWithCapacity.insert 168 (.allOnes 64, [1#64])
/-- upper half moved -/
def Hi (μ : ℕ → ℕ) (j : ℕ) : Bool := (range' (256 * j + 180) 4).all fun c => μ c ≠ c
/-- ds, l: advice -/
def sliceOk (μ : ℕ → ℕ) (b : ByteArray) (cap : ℕ) (ds : List Dv) (l : List (ℕ × St)) : Bool := let T := more (tableC b) ds; let x := index T; let Φ := l.foldl (step fun q => let r := toRow q; T[x.find r]? = some r) f0
  (range cap).all fun j => ((range' (256 * j + 180) 8).all fun c => μ c = c) || (Moved μ j ∧ ab Φ 0xfffe000000000000 (vr (256 * j + 166)) = some [0x0332000000000000] ∧ ab Φ 0x810000ff000000ff (vr (256 * j + 167)) = some [if Hi μ j then 0x8100001b00000040 else 0x0100001b00000040])
variable {w : ℕ → K} {Φ : Fc}
theorem op_mem {f a b x y} (p : x ∈ a) (q : y ∈ b) : f x y ∈ op f a b := mem_eraseDups.2 (mem_flatMap.2 ⟨x, p, mem_map_of_mem q⟩)
def Inv (w : ℕ → K) (Φ : Fc) : Prop := ∀ c x, Φ[c]? = some x → w c &&& x.1 ∈ x.2
theorem ab_ok (h : Inv w Φ) {m} : ∀ {l S}, ab Φ m l = some S → CompiledCircuits.ev w l &&& m ∈ S
  | [], _, e => by cases e; exact mem_singleton.2 BitVec.zero_and
  | e :: l, _, u => by
    simp only [ab, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at u; obtain ⟨x, a, b, S, c, rfl⟩ := u
    have := op_mem (f := (kmul e.2 · &&& m ^^^ ·)) (h _ _ a) (ab_ok h c); rw [ev_cons, CarryBlocks.xa]; obtain b | ⟨b, rfl⟩ := b
    · rwa [b, BitVec.and_allOnes] at this
    · simpa only [b, one_kmul, BitVec.and_assoc, BitVec.and_self] using this
theorem ins (h : Inv w Φ) {c x} (u : w c &&& x.1 ∈ x.2) : Inv w (Φ.insert c x) := fun d y e => by
  rw [Std.HashMap.getElem?_insert] at e; split at e; swap; exact h d y e
  next n => cases e; exact beq_iff_eq.1 n ▸ u
theorem step_ok (one : w 168 = 1#64) {has} (k : ∀ q, has q = true → Holds w q) (h : Inv w Φ) (s) : Inv w (step has Φ s) := by
  obtain ⟨c, s⟩ := s; unfold step; split; swap; exact h
  next r =>
  cases e : s.val Φ; exact h
  have v := fun {l S} u => BitVec.and_allOnes (x := CompiledCircuits.ev w l) ▸ ab_ok h (S := S) u; have z : ∀ {a b c : K}, a = b ^^^ c → b = a ^^^ c := fun e => by rw [e, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  refine ins h ?_; replace r := fun q m => k q (all_eq_true.1 r q m)
  cases s <;> simp only [St.rows, St.val, forall_mem_cons, holds_mul, holds_eq, ev_add, ev_vr, ev_ck one, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at r e
  · subst e; simpa only [BitVec.and_allOnes, mem_cons, not_mem_nil, or_false] using (kmul_idem _).1 r.1
  · subst e; simpa only [BitVec.and_allOnes, mem_cons, not_mem_nil, or_false, BitVec.xor_eq_zero_iff, eq_comm (a := w c)] using (kmul_eq_zero ..).1 r.1
  · obtain ⟨_, a, rfl⟩ := e; exact r.1 ▸ ab_ok h a
  · obtain ⟨_, a, _, b, _, g, rfl⟩ := e; rw [BitVec.and_allOnes, z r.1]; exact op_mem (f := (· ^^^ ·)) (op_mem (v a) (v b)) (v g)
  · obtain ⟨_, a, _, b, _, d, _, g, rfl⟩ := e; rw [BitVec.and_allOnes, z r.2.1, ← r.1]; exact op_mem (f := (· ^^^ ·)) (op_mem (v d) (op_mem (v a) (v b))) (v g)
/-- a block keeps all its outputs, or has its digest moved, is switched on, lies on the slice, and has its upper half moved if it gives one -/
theorem slice {μ b cap ds l} (t : sliceOk μ b cap ds l = true) (g : (glueC b).Sat w) (one : w 168 = 1#64) {j} (n : j < cap) : let z := RowChecker.blk w j
    (∀ i < 8, μ (256 * j + 180 + i) = 256 * j + 180 + i) ∨ Moved μ j ∧ (z 167).getLsbD 56 = true ∧ CompiledCircuits.MaskedVerifierText.Slice (z 166) (z 167 &&& 0xff000000ff) ∧ (z 167).getLsbD 63 = Hi μ j := by
  simp only [sliceOk, all_eq_true, mem_range, Bool.or_eq_true, decide_eq_true_eq] at t
  refine (t j n).imp (fun h i a => h _ (mem_range'_1.2 (by omega))) fun ⟨a, p, q⟩ => ⟨a, ?_⟩
  have i := foldlRecOn l (step fun q => let r := toRow q; (more (tableC b) ds)[(index (more (tableC b) ds)).find r]? = some r) (motive := Inv w) (b := f0) (ins (fun _ _ e => by simp at e) (by simp [one]))
    fun Φ h s _ => step_ok one (fun q e => (holds_toRow q).1 (more_holds one (tableC_holds g) _ (Array.mem_of_getElem? (of_decide_eq_true e)))) h s
  have p := mem_singleton.1 (ab_ok i p); have q := mem_singleton.1 (ab_ok i q); rw [ev_vr] at p q; unfold RowChecker.blk; generalize w (256 * j + 166) = u, w (256 * j + 167) = c, Hi μ j = y at *
  have e : ∀ i, (0x810000ff000000ff : K).getLsbD i = true → c.getLsbD i = _ := fun i o => (by rw [BitVec.getLsbD_and, o, Bool.and_true] : _ = (c &&& _).getLsbD i).trans (congrArg (·.getLsbD i) q)
  refine ⟨(e 56 rfl).trans (by cases y <;> rfl), ⟨?_, ?_⟩, (e 63 rfl).trans (by cases y <;> rfl)⟩
  · rw [show (0xff000000ff : K) = 0x810000ff000000ff &&& 0xff000000ff from rfl, ← BitVec.and_assoc, q]; cases y <;> rfl
  have := congrArg (·.toNat / 2 ^ 49) p; simp only [BitVec.toNat_and, Nat.and_div_two_pow] at this
  rwa [show (0xfffe000000000000 : K).toNat / 2 ^ 49 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by have := u.isLt; omega)] at this
#print axioms slice
end TwinCircuits.FileTests
