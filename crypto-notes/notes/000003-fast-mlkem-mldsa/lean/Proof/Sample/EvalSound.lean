import Proof.Sample.Eval
import Proof.Sample.ExecSound
/-! # Soundness of partial evaluation -/
namespace PQ.Sample
open Isa Isa.Core X86 Sym
variable {σ : Nat → W}

def Vals.Ok (σ : Nat → W) (v : Vals) : Prop := ∀ i l, v.get i = some l → catEval σ l = σ i

theorem Vals.Ok.set {v : Vals} (h : v.Ok σ) {i l} (e : catEval σ l = σ i) : Vals.Ok σ (v.set i l) := by
  intro j k hj
  rw [Trie.get_set] at hj
  split at hj
  · cases hj; subst j; exact e
  · exact h j k hj

theorem ok_nil : Vals.Ok σ .nil := fun _ _ h => by simp at h

theorem look_sound {v : Vals} (h : v.Ok σ) (a : Atom) : catEval σ (look v a) = a.eval σ := by
  cases a with
  | c w => exact catEval_whole _
  | n i =>
    simp only [look]
    cases e : v.get i with
    | none => exact catEval_whole _
    | some l => exact h i l e

theorem look_bit {v : Vals} (h : v.Ok σ) (a : Atom) (i : Nat) : bit σ (fit (look v a) 64) i = (a.eval σ).getLsbD i := by
  rw [bit_fit, ← catEval_bit, look_sound h]

theorem through_bit {v : Vals} (h : v.Ok σ) : ∀ (l : List Slice) (i : Nat), bit σ (through v l) i = bit σ l i
  | [], _ => rfl
  | s :: r, i => by
    simp only [through, bit_append, total_fit, bit_fit, bit_skip, bit, through_bit h r]
    split
    · rename_i c; simp [c, ← catEval_bit, look_sound h]
    · rfl

theorem catEval_norm (l : List Slice) : catEval σ (norm l) = catEval σ l := catEval_congr fun i _ => bit_norm l i
theorem catEval_fit (l : List Slice) : catEval σ (fit l 64) = catEval σ l := catEval_congr fun i h => by simp [bit_fit, h]

theorem ternOwn_bit {imm i : Nat} : ∀ (f at_ : Nat) (a b c : List Slice),
    (∀ j, at_ + j < 64 → (σ i).getLsbD (at_ + j) = ternAt imm (bit σ a j) (bit σ b j) (bit σ c j)) →
    ∀ j, at_ + j < 64 → bit σ (ternOwn imm i f at_ a b c) j = (σ i).getLsbD (at_ + j) := by
  have own : ∀ at_ j, at_ + j < 64 → bit σ [⟨.n i, at_, 64 - at_⟩] j = (σ i).getLsbD (at_ + j) := fun at_ j h => by
    simp only [bit, Atom.eval]; rw [ite_eq_left (by omega)]
  intro f
  induction f with
  | zero => intro at_ a b c _ j h; exact own at_ j h
  | succ f ih =>
    intro at_ a b c H j h
    match a, b, c with
    | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => exact own at_ j h
    | a :: ra, b :: rb, c :: rc =>
      simp only [ternOwn]
      generalize hm : min (64 - at_) (min a.run (min b.run c.run)) = m
      cases e : Nat.beq m 0
      case true => exact own at_ j h
      have := run_le a; have := run_le b; have := run_le c
      have len : ((ternChunk true imm m a b c).getD ⟨.n i, at_, m⟩).len = m := by
        cases k : ternChunk true imm m a b c with
        | none => rfl
        | some s => exact (ternChunk_sound (σ := σ) k (by omega)).1
      simp only [Bool.cond_false, bit, len]
      split
      · rename_i lt
        cases k : ternChunk true imm m a b c with
        | none => rfl
        | some s =>
          rw [Option.getD_some, (ternChunk_sound k (by omega)).2 j lt, H j h]
          simp only [bit]
          rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      · rw [ih (at_ + m) _ _ _ (fun k hk => ?_) (j - m) (by omega)]
        · congr 1; omega
        · rw [bit_skip, bit_skip, bit_skip, ← H (m + k) (by omega)]; congr 1; omega

theorem bitwise_bit {o : Op} {imm} (h : bitwise o = some imm) (a b c : W) (j : Nat) (hj : j < 64) :
    (o.eval a b c).getLsbD j = ternAt imm (a.getLsbD j) (b.getLsbD j) (c.getLsbD j) := by
  cases o <;> simp only [bitwise, Option.some.injEq, reduceCtorEq] at h <;> subst h
  case tern => exact tern_bit _ _ _ _ _ hj
  all_goals
    simp only [Op.eval, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
    cases a.getLsbD j <;> cases b.getLsbD j <;> cases c.getLsbD j <;> rfl

theorem sext_low (a : W) (w j : Nat) (hj : j < w) (h64 : j < 64) : (Op.eval (.sext w) a 0 0).getLsbD j = a.getLsbD j := by
  have key : (Op.eval (.sext w) a 0 0).toNat % 2 ^ min w 64 = a.toNat % 2 ^ min w 64 := by
    have d1 : 2 ^ min w 64 ∣ 2 ^ w := Nat.pow_dvd_pow 2 (Nat.min_le_left ..)
    have d2 : 2 ^ min w 64 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (Nat.min_le_right ..)
    apply Int.ofNat.inj
    show ((_ : Nat) : Int) = ((_ : Nat) : Int)
    have i1 : ((2 ^ min w 64 : Nat) : Int) ∣ ((2 ^ w : Nat) : Int) := Int.natCast_dvd_natCast.2 d1
    have i2 : ((2 ^ min w 64 : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := Int.natCast_dvd_natCast.2 d2
    simp only [Op.eval, BitVec.toNat_ofInt, Int.natCast_emod]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.emod_emod_of_dvd _ i2]
    unfold W.sval
    simp only []
    split
    · rw [Int.natCast_emod, Int.emod_emod_of_dvd _ i1]
    · rw [Int.sub_emod, Int.emod_eq_zero_of_dvd i1, Int.sub_zero, Int.emod_emod, Int.natCast_emod, Int.emod_emod_of_dvd _ i1]
  have := congrArg (·.testBit j) key
  simpa [Nat.testBit_mod_two_pow, show j < min w 64 by omega, BitVec.testBit_toNat] using this

theorem ownOp_sound {i : Nat} {o : Op} {x : List Slice} {b c : W} (h : σ i = o.eval (catEval σ x) b c) :
    catEval σ (ownOp i x o) = σ i := by
  unfold ownOp
  split
  · rename_i w
    cases e : Nat.ble w 64
    · exact catEval_whole _
    refine catEval_ext fun j hj => ?_
    have hw : w ≤ 64 := by simpa using e
    simp only [Bool.cond_true, bit_append, total_fit, bit_fit, bit, Atom.eval]
    split
    · rename_i k
      rw [h, show Op.eval (.sext w) (catEval σ x) b c = Op.eval (.sext w) (catEval σ x) 0 0 from rfl, sext_low _ _ _ k hj]
      rw [catEval_bit]; simp [k, hj]
    · rw [ite_eq_left (by omega)]; congr 1; omega
  · cases e : o.isLazy
    · exact catEval_whole _
    · exact flag_bit e h

theorem simpOp_sound {i : Nat} {o : Op} {x y z : List Slice}
    (h : σ i = o.eval (catEval σ x) (catEval σ y) (catEval σ z)) : catEval σ (simpOp i o x y z) = σ i := by
  unfold simpOp
  split
  · rename_i l e; rw [h]; exact simp_val e
  · exact ownOp_sound h

theorem muxOp_sound {i : Nat} {o : Op} {x y z : List Slice}
    (h : σ i = o.eval (catEval σ x) (catEval σ y) (catEval σ z)) : catEval σ (muxOp i x y z o) = σ i := by
  unfold muxOp
  split
  · split
    · rename_i u hu
      rw [h, const?_sound hu]
      cases e : Nat.beq u.toNat 0
      · have : u ≠ 0 := fun c => by subst c; cases e
        simp only [Op.eval, this, ite_false, Bool.cond_false]
      · simp [Op.eval, toNat_zero e]
    · exact simpOp_sound h
  · exact simpOp_sound h

theorem evalOp_sound {i : Nat} {o : Op} {x y z : List Slice}
    (h : σ i = o.eval (catEval σ x) (catEval σ y) (catEval σ z)) : catEval σ (evalOp i o x y z) = σ i := by
  unfold evalOp
  split
  · rename_i u v w h1 h2 h3
    rw [catEval_whole, h, const?_sound h1, const?_sound h2, const?_sound h3]; rfl
  · split
    · rename_i imm hb
      refine catEval_ext fun j hj => ?_
      have := ternOwn_bit (σ := σ) (imm := imm) (i := i) 70 0 (fit x 64) (fit y 64) (fit z 64) (fun k hk => by
        simp only [Nat.zero_add] at hk ⊢
        rw [h, bitwise_bit hb _ _ _ _ hk]; simp [bit_fit, catEval_bit]) j (by omega)
      simpa using this
    · exact muxOp_sound h

structure Text.Ok (x : Text) (β : Nat → W) (m0 : Mem) (σ : Nat → W) : Prop where
  sat : ∀ i s, x.defs.get i = some s → s.Sat (reads β m0) σ i
  mem : ∀ cx : Ctx, cx.β = β → SMem.Rel cx x.g.rs m0 x.m m0

theorem defsOf_mem : ∀ {l : List (Nat × Stmt)} {i s}, (defsOf l).get i = some s → (i, s) ∈ l
  | [], _, _, h => by simp [defsOf] at h
  | e :: r, i, s, h => by
    rw [defsOf, Trie.get_set] at h
    split at h
    · cases h; subst i; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (defsOf_mem h)

theorem constWords_get {cx : Ctx} : ∀ {l ws}, constWords l = some ws → ∀ k w, (l.getD k (.c 0)).Is cx w → ws.getD k 0 = w
  | [], _, h, _, _, e => by cases h; exact e.symm
  | .c v :: r, _, h, k, w, e => by
    obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    cases k with
    | zero => exact e.symm
    | succ k => exact constWords_get ht k w e

theorem tableWords_sound {x : Text} {β m0} (X : x.Ok β m0 σ) {size b o ws} (h : tableWords x size b o = some ws) (k : Nat) :
    ws.getD k 0 = m0.word (β b + o) size k := by
  unfold tableWords at h
  cases a : accOk x.g.rs b o.toNat size false <;> rw [a] at h
  · cases h
  simp only [Bool.cond_true] at h
  split at h
  case h_2 => cases h
  rename_i l B e
  cases n : B.rev.isEmpty <;> rw [n] at h
  · cases h
  let cx : Ctx := ⟨⟨fun _ => none, fun _ => 0⟩, β, σ, σ⟩
  have := SMem.load_sound (F := reads β m0) (X.mem cx rfl) a e (fun e he => by rw [List.isEmpty_iff.1 n] at he; cases he) k
  rw [addr_toNat] at this
  exact constWords_get h k _ this

theorem setWords_ok : ∀ {ws : List W} {v : Vals} {i}, v.Ok σ → (∀ k, k < ws.length → σ (i + k) = ws.getD k 0) → (setWords v i ws).Ok σ
  | [], _, _, h, _ => h
  | w :: r, v, i, h, e => setWords_ok (ws := r) (v := v.set i (whole (.c w))) (i := i + 1)
      (h.set (by rw [catEval_whole]; exact (e 0 (by simp)).symm)) fun k hk => by
      have := e (k + 1) (by simpa using hk)
      rw [show i + 1 + k = i + (k + 1) by omega]; simpa using this

theorem plain?_sound {l : List Slice} {u : W} (h : plain? l = some u) : catEval σ l = u := by
  unfold plain? at h
  split at h
  · cases h; rfl
  · rename_i v lo len
    cases c : (Nat.beq lo 0 && Nat.beq len 64) <;> rw [c] at h <;> cases h
    simp only [Bool.and_eq_true, Nat.beq_eq] at c
    rw [c.1, c.2]; exact catEval_whole (.c u)
  · cases h

theorem settle_sound (l : List Slice) : catEval σ (settle l) = catEval σ l := by
  unfold settle
  split
  · rename_i u h; rw [catEval_whole, const?_sound h]; rfl
  · rfl

theorem evalFast_sound {v : Vals} (h : v.Ok σ) {i o a b c} (e : σ i = Op.eval o (a.eval σ) (b.eval σ) (c.eval σ)) :
    catEval σ (evalFast v i o a b c) = σ i := by
  have slow : catEval σ (evalSlow v i o a b c) = σ i := by
    rw [evalSlow, catEval_norm]
    refine evalOp_sound (e.trans (Op.reads_sound ?_ ?_ ?_)) <;> rw [catEval_norm, low_sound, look_sound h]
  unfold evalFast
  split
  · exact slow
  rename_i x hx
  split
  · exact slow
  rename_i y hy
  split
  · exact slow
  rename_i z hz
  rw [catEval_whole, e, ← look_sound h a, ← look_sound h b, ← look_sound h c, plain?_sound hx, plain?_sound hy, plain?_sound hz]; rfl

theorem evalNode_ok {x : Text} {β m0} (X : x.Ok β m0 σ) {v : Vals} (h : v.Ok σ) (i : Nat) : (evalNode x v i).Ok σ := by
  unfold evalNode
  split
  · rename_i o a b c e
    exact h.set (evalFast_sound h (X.sat i _ e))
  · rename_i l e
    refine h.set ?_
    rw [settle_sound, catEval_norm, catEval_fit, X.sat i _ e]
    exact catEval_congr fun j _ => through_bit h l j
  · rename_i a alts e
    split
    · rename_i k hk
      refine h.set ?_
      rw [look_sound h, X.sat i _ e, ← look_sound h a, const?_sound hk]
    · exact h
  · rename_i f a n e
    split
    case h_2 => exact h
    rename_i k hk
    simp only []
    have hs : f % 256 < 256 := Nat.mod_lt _ (by decide)
    generalize f % 256 = size at *
    generalize f / 256 % 65536 - 1 = b at *
    generalize BitVec.ofNat 64 (f / 2 ^ 24) = off at *
    cases c : (Nat.beq f (tableId size b off) && Nat.blt b 65535 && Nat.beq n ((size + 7) / 8))
    · exact h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at c
    obtain ⟨⟨rfl, hb⟩, rfl⟩ := c
    simp only [Bool.cond_true]
    split
    case h_2 => exact h
    rename_i ws hw
    cases c : Nat.beq ws.length ((size + 7) / 8)
    · exact h
    refine setWords_ok h fun j hj => ?_
    have hj' : j < (size + 7) / 8 := Nat.eq_of_beq_eq_true c ▸ hj
    rw [X.sat i _ e j hj', tableWords_sound X hw]
    simp only [List.map_cons, List.map_nil, reads_table _ _ _ hs hb, ← look_sound h a, const?_sound hk, BitVec.add_assoc]
    simp [List.getD_eq_getElem?_getD, hj']
  · exact h

theorem evalAll_ok {x : Text} {β m0} (X : x.Ok β m0 σ) : ∀ (l : List Nat) {v : Vals}, v.Ok σ → (evalAll x l v).Ok σ
  | [], _, h => h
  | i :: r, _, h => evalAll_ok X r (evalNode_ok X h i)

end PQ.Sample
