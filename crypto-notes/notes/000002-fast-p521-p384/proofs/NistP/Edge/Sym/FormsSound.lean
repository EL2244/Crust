import NistP.Edge.Sym.Forms
import NistP.Edge.Sym.WideSound
/-!
# The rules hold
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

variable {F : Calls}

theorem below1 {x : List W} {a} (h : Below x [a]) : ∃ u, x = [u] ∧ u.toNat ≤ a := by
  match x, h with
  | [u], h => exact ⟨u, rfl, h.1⟩
theorem below2 {x : List W} {a b} (h : Below x [a, b]) : ∃ u v, x = [u, v] ∧ u.toNat ≤ a ∧ v.toNat ≤ b := by
  match x, h with
  | [u, v], h => exact ⟨u, v, rfl, h.1, h.2.1⟩
theorem below3 {x : List W} {a b c} (h : Below x [a, b, c]) :
    ∃ u v w, x = [u, v, w] ∧ u.toNat ≤ a ∧ v.toNat ≤ b ∧ w.toNat ≤ c := by
  match x, h with
  | [u, v, w], h => exact ⟨u, v, w, rfl, h.1, h.2.1, h.2.2.1⟩

theorem isZero_ok (name : String) : (isZeroRule name).Ok F := fun x h => by
  obtain ⟨u, rfl, _⟩ := below1 h
  refine ⟨?_, le_top _, trivial⟩
  show [((u ^^^ BitVec.allOnes 64) &&& (u - 1)).sshiftRight 63] = [0 - Isa.Op.eval .eqz u 0 0]
  rw [BitVec.xor_allOnes, C.is_zero_ok]

theorem borrow_ltu (u v : W) : Isa.Op.eval (.borrow 64) u v 0 = Isa.Op.eval .ltu u v 0 := by
  simp only [Isa.Op.eval, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt]; rfl

theorem isLess'_ok (name : String) : (isLessRule' name).Ok F := fun x h => by
  obtain ⟨u, v, rfl, _⟩ := below2 h
  refine ⟨?_, le_top _, trivial⟩
  show [0 - Isa.Op.eval (.borrow 64) u v 0] = [0 - Isa.Op.eval .ltu u v 0]
  rw [borrow_ltu]

theorem isLess_ok (name : String) : (isLessRule name).Ok F := fun x h => by
  obtain ⟨u, v, rfl, _⟩ := below2 h
  refine ⟨?_, le_top _, trivial⟩
  show [0 - 0 - (Isa.Op.eval (.borrow 64) u v 0 &&& 1)] = [0 - Isa.Op.eval .ltu u v 0]
  rw [borrow_ltu, Isa.Op.eval]
  cases decide (u.toNat < v.toNat) <;> rfl

theorem choose_ok (name : String) : (chooseRule name).Ok F := fun x h => by
  obtain ⟨m, a, b, rfl, _⟩ := below3 h
  refine ⟨?_, le_top _, trivial⟩
  show [b ^^^ (m &&& (a ^^^ b))] = [Isa.Op.eval (.tern 202) m a b]
  rw [C.choose_ok]

theorem bitMask_ok (name : String) : (bitMaskRule name).Ok F := fun x h => by
  obtain ⟨u, i, rfl, _, hi⟩ := below2 h
  refine ⟨?_, le_top _, trivial⟩
  show [(Isa.Op.eval .shl u (63 - i) 0).sshiftRight 63] = [0 - (Isa.Op.eval .shr u i 0 &&& 1)]
  have e : ((63 : W) - i).toNat = 63 - i.toNat := by rw [BitVec.toNat_sub]; show (2 ^ 64 - i.toNat + 63) % 2 ^ 64 = _; omega
  have b : (u >>> i.toNat) &&& 1 = W.ofBool (u.getLsbD i.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.getLsbD, Nat.testBit, Nat.one_and_eq_mod_two]
    rw [show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (u.toNat >>> i.toNat) with k | k <;> simp [k, W.ofBool]
  rw [Isa.Op.eval, Isa.Op.eval, e, if_pos (by omega), if_pos (by omega), b, C.ofBool_neg, C.top_mask, BitVec.getLsbD_shiftLeft]
  simp [show 63 - (63 - i.toNat) = i.toNat by omega]

theorem zeros_ok (name : String) (p : Isa.Op) (hp : p = .tzcnt ∨ p = .lzcnt) : (zerosRule name p).Ok F := fun x h => by
  obtain ⟨u, rfl, _⟩ := below1 h
  show [Isa.Op.eval .mux u (p.eval u 0 0) 64] = [p.eval u 0 0] ∧ (p.eval u 0 0).toNat ≤ 64 ∧ True
  rw [ev_mux]
  by_cases z : u = 0
  · subst z
    rcases hp with rfl | rfl <;> decide
  · rw [if_pos z]
    rcases hp with rfl | rfl
    · exact ⟨rfl, Nat.le_succ_of_le (ctz_bv (t := ⟨64, false, true⟩) rfl z 0 0 0).2, trivial⟩
    · exact ⟨rfl, Nat.le_succ_of_le (clz_bv (t := ⟨64, false, true⟩) rfl z 0 0 0).2, trivial⟩

theorem smul_ok (name : String) : (smulRule name).Ok F := fun x h => by
  obtain ⟨u, v, rfl, hu, hv⟩ := below2 h
  refine ⟨?_, le_top _, le_top _, trivial⟩
  show [u * v, Isa.Op.eval .umulh u v 0] = [u * v, Isa.Op.eval .smulh u v 0]
  rw [Isa.Op.eval, Isa.Op.eval, BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega),
    Nat.shiftRight_eq_div_pow, ← BitVec.ofInt_natCast]
  rfl

/-! ## Sums and differences with a carry, in two steps -/

theorem bit_cases {c : W} (h : c.toNat ≤ 1) : c = 0 ∨ c = 1 := by bv_omega

theorem carry_two (a b c : W) (h : c.toNat ≤ 1) : ∃ p q : Bool, (p && q) = false ∧ Isa.Op.eval (.carry 64) a b 0 = .ofBool p ∧
    Isa.Op.eval (.carry 64) (a + b) c 0 = .ofBool q ∧ Isa.Op.eval (.carry 64) a b c = .ofBool (p || q) := by
  have := a.isLt; have := b.isLt
  refine ⟨_, _, ?_, rfl, rfl, congrArg W.ofBool ?_⟩ <;> rw [BitVec.toNat_add, show (0 : W).toNat = 0 from rfl]
  · rw [← Bool.decide_and, decide_eq_false_iff_not]; omega
  · rw [← Bool.decide_or, decide_eq_decide]; omega

theorem borrow_two (a b c : W) (h : c.toNat ≤ 1) : ∃ p q : Bool, (p && q) = false ∧ Isa.Op.eval (.borrow 64) a b 0 = .ofBool p ∧
    Isa.Op.eval (.borrow 64) (a - b) c 0 = .ofBool q ∧ Isa.Op.eval (.borrow 64) a b c = .ofBool (p || q) := by
  have := a.isLt; have := b.isLt
  refine ⟨_, _, ?_, rfl, rfl, congrArg W.ofBool ?_⟩ <;> rw [BitVec.toNat_sub, show (0 : W).toNat = 0 from rfl]
  · rw [← Bool.decide_and, decide_eq_false_iff_not]; omega
  · rw [← Bool.decide_or, decide_eq_decide]; omega

theorem flag_le (b : Bool) : (W.ofBool b).toNat ≤ 1 := by cases b <;> decide

local notation "E" => Isa.Op.eval

/-- `raw` takes the carry by `i`, adds in two steps and joins the two carries by `k`. -/
theorem sum_ok {raw : Fn} (i : W → W) (k : W → W → W) (hi : i 0 = 0 ∧ i 1 = 1)
    (hk : ∀ p q, (p && q) = false → k (.ofBool p) (.ofBool q) = .ofBool (p || q))
    (he : ∀ a b c, raw.eval F [a, b, c] = [E .add (E .add a b 0) (i c) 0, k (E (.carry 64) a b 0) (E (.carry 64) (E .add a b 0) (i c) 0)])
    (x : List W) (h : Below x [top, top, 1]) : raw.eval F x = sumNice.eval F x ∧ Below (sumNice.eval F x) [top, 1] := by
  obtain ⟨a, b, c, rfl, _, _, hc⟩ := below3 h
  refine ⟨?_, le_top _, flag_le _, trivial⟩
  obtain ⟨p, q, e, e1, e2, e3⟩ := carry_two a b c hc
  have : i c = c ∧ c &&& 1 = c := by rcases bit_cases hc with rfl | rfl <;> simp only [hi, true_and] <;> rfl
  show _ = [a + b + (c &&& 1), E (.carry 64) a b c]
  rw [he, e3, ← hk p q e, ← e1, ← e2, this.1, this.2]; rfl

theorem diff_ok {raw : Fn} (i : W → W) (k : W → W → W) (hi : i 0 = 0 ∧ i 1 = 1)
    (hk : ∀ p q, (p && q) = false → k (.ofBool p) (.ofBool q) = .ofBool (p || q))
    (he : ∀ a b c, raw.eval F [a, b, c] = [E .sub (E .sub a b 0) (i c) 0, k (E (.borrow 64) a b 0) (E (.borrow 64) (E .sub a b 0) (i c) 0)])
    (x : List W) (h : Below x [top, top, 1]) : raw.eval F x = diffNice.eval F x ∧ Below (diffNice.eval F x) [top, 1] := by
  obtain ⟨a, b, c, rfl, _, _, hc⟩ := below3 h
  refine ⟨?_, le_top _, flag_le _, trivial⟩
  obtain ⟨p, q, e, e1, e2, e3⟩ := borrow_two a b c hc
  have : i c = c ∧ c &&& 1 = c := by rcases bit_cases hc with rfl | rfl <;> simp only [hi, true_and] <;> rfl
  show _ = [a - b - (c &&& 1), E (.borrow 64) a b c]
  rw [he, e3, ← hk p q e, ← e1, ← e2, this.1, this.2]; rfl

private def byte (c : W) : W := E (.ext 0 8) c 0 0
private def flag (c : W) : W := E .shr (E .add (byte c) 255 0) 8 0
private def up (p q : W) : W := E .adc (E .adc 0 0 p) 0 q
private def down (p q : W) : W := E .sbb (E .sbb 0 0 p) 0 q

private def nonzero (c : W) : W := E .shr (E .add c 255 0) 8 0
private def wideUp (c : W) : W := E .adc 0 0 (E (.carry 64) c 255 0)
private def wideFlag (c : W) : W := E .or (nonzero c) (E .shl (wideUp c) 56 0) 0

local macro "steps" : term => `(fun _ _ _ => by
  simp [lastRule, subBoth, carryRule, addX86, subX86, addLong, subLong, addPlain, subPlain, sumRaw, diffRaw, pairRule, addRust, subRust, addOver, subOver, flagIn, truth, wideFlag, wideUp, nonzero, carryIn, twoSteps, Form.o, Form.c, Fn.eval,
    Fn.nodes, Stmt.exec, Atom.eval, List.range, List.range.loop, byte, flag, up, down])

theorem cRules_ok : ∀ u ∈ cRules, u.Ok F := by
  simp only [cRules, List.forall_mem_cons]
  exact ⟨smul_ok _, isZero_ok _, isLess_ok _, choose_ok _, bitMask_ok _, zeros_ok _ _ (.inl rfl), zeros_ok _ _ (.inr rfl),
    sum_ok flag (fun p q => byte (up p q)) (by decide +kernel) (by decide +kernel) steps,
    diff_ok flag (fun p q => E .shr (down p q) 63 0) (by decide +kernel) (by decide +kernel) steps,
    sum_ok byte (fun p q => byte (E .or (E .adc 0 0 p) (E .adc 0 0 q) 0)) (by decide +kernel) (by decide +kernel) steps,
    diff_ok byte (fun p q => E .shr (E .or (E .sbb 0 0 p) (E .sbb 0 0 q) 0) 63 0) (by decide +kernel) (by decide +kernel) steps,
    sum_ok byte (fun p q => byte (up p q)) (by decide +kernel) (by decide +kernel) steps,
    diff_ok byte (fun p q => E .and (down p q) 1 0) (by decide +kernel) (by decide +kernel) steps, nofun⟩

theorem goRules_ok : ∀ u ∈ goRules, u.Ok F := by
  simp only [goRules, List.forall_mem_cons]
  exact ⟨isZero_ok _, isLess'_ok _, choose_ok _, bitMask_ok _, zeros_ok _ _ (.inl rfl), zeros_ok _ _ (.inr rfl),
    sum_ok id up ⟨rfl, rfl⟩ (by decide +kernel) steps,
    diff_ok id (fun p q => E .and (down p q) 1 0) ⟨rfl, rfl⟩ (by decide +kernel) steps, nofun⟩

theorem smallRules_ok : ∀ u ∈ smallRules, u.Ok F := by
  simp only [smallRules, List.forall_mem_cons]
  exact ⟨sum_ok flag (fun p q => byte (up p q)) (by decide +kernel) (by decide +kernel) steps,
    diff_ok flag (fun p q => E .shr (down p q) 63 0) (by decide +kernel) (by decide +kernel) steps,
    sum_ok id (fun p q => E .or (E .adc 0 0 p) (E .adc 0 0 q) 0) ⟨rfl, rfl⟩ (by decide +kernel) steps,
    diff_ok id (fun p q => E .shr (E .or (E .sbb 0 0 p) (E .sbb 0 0 q) 0) 63 0) ⟨rfl, rfl⟩ (by decide +kernel) steps,
    sum_ok id up ⟨rfl, rfl⟩ (by decide +kernel) steps,
    diff_ok id (fun p q => E .and (down p q) 1 0) ⟨rfl, rfl⟩ (by decide +kernel) steps, nofun⟩

theorem rust_ok {add : Bool} {raw raw' : Fn} {name} (h : (pairRule name add raw').Ok F)
    (e : ∀ a b c, c = 0 ∨ c = 1 → raw.eval F [a, b, c] = raw'.eval F [a, b, c]) : (pairRule name add raw).Ok F := fun x k => by
  obtain ⟨a, b, c, rfl, _, _, hc⟩ := below3 k
  exact ⟨(e a b c (bit_cases hc)).trans (h _ k).1, (h _ k).2⟩

theorem rustRules_ok : ∀ u ∈ rustRules, u.Ok F := by
  simp only [rustRules, List.forall_mem_cons]
  refine ⟨isZero_ok _, isLess_ok _, choose_ok _, bitMask_ok _, zeros_ok _ _ (.inl rfl), zeros_ok _ _ (.inr rfl),
    rust_ok (raw' := ⟨3, twoSteps true 2 ++ truth 8, [.n 6, .n 10]⟩)
      (sum_ok id (fun p q => nonzero (up p q)) ⟨rfl, rfl⟩ (by decide +kernel) steps) ?_,
    rust_ok (raw' := ⟨3, twoSteps false 2 ++ [Form.o .shr (.n 8) (Form.c 63)] ++ truth 9, [.n 6, .n 11]⟩)
      (diff_ok id (fun p q => nonzero (E .shr (down p q) 63 0)) ⟨rfl, rfl⟩ (by decide +kernel) steps) ?_,
    sum_ok id (fun p q => E .or (E .adc 0 0 p) (E .adc 0 0 q) 0) ⟨rfl, rfl⟩ (by decide +kernel) steps,
    diff_ok id (fun p q => E .or (E .shr (E .sbb 0 0 p) 63 0) (E .shr (E .sbb 0 0 q) 63 0) 0) ⟨rfl, rfl⟩ (by decide +kernel) steps, nofun⟩
  all_goals
    rintro a b c (rfl | rfl) <;>
    simp [addRust, subRust, flagIn, truth, twoSteps, Form.o, Form.c, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, List.range, List.range.loop] <;>
    exact ⟨rfl, rfl⟩

end NistP.Edge.Sym
