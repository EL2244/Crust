import NistP.Kernel.Three
import NistP.Kernel.EitherSound
namespace NistP.Word.Lanes
open Isa Isa.Sym

/-! ## Lanes with logic of three operands -/

def twoW (b0 b1 b2 b3 : Bool) (X Y : W) : W :=
  match b0, b1, b2, b3 with
  | false, false, false, false => 0
  | true, false, false, false => ~~~(X ||| Y)
  | false, true, false, false => (~~~X) &&& Y
  | true, true, false, false => ~~~X
  | false, false, true, false => X &&& (~~~Y)
  | true, false, true, false => ~~~Y
  | false, true, true, false => X ^^^ Y
  | true, true, true, false => ~~~(X &&& Y)
  | false, false, false, true => X &&& Y
  | true, false, false, true => ~~~(X ^^^ Y)
  | false, true, false, true => Y
  | true, true, false, true => (~~~X) ||| Y
  | false, false, true, true => X
  | true, false, true, true => X ||| (~~~Y)
  | false, true, true, true => X ||| Y
  | true, true, true, true => BitVec.allOnes 64

theorem twoW_bit (b0 b1 b2 b3 : Bool) (X Y : W) {i : Nat} (hi : i < 64) :
    (twoW b0 b1 b2 b3 X Y).getLsbD i = if X.getLsbD i then (if Y.getLsbD i then b3 else b2) else (if Y.getLsbD i then b1 else b0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp only [twoW, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and] <;>
    cases X.getLsbD i <;> cases Y.getLsbD i <;> simp

theorem ternBit_bit (t k : Nat) (m : W) (i : Nat) : (ternBit t k m).getLsbD i = (t.testBit k && m.getLsbD i) := by
  unfold ternBit; cases t.testBit k <;> simp

theorem tern_two (t : Nat) (a b c : W) : Op.eval (.tern t) a b c =
    (c &&& twoW (t.testBit 1) (t.testBit 3) (t.testBit 5) (t.testBit 7) a b) ||| (~~~c &&& twoW (t.testBit 0) (t.testBit 2) (t.testBit 4) (t.testBit 6) a b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Op.eval, ternBit_bit, twoW_bit _ _ _ _ _ _ hi, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> simp

section
variable {S : Shape} {c : Nat} {x : Nat → Bool} {τ : Nat → W} (h : S.Ok) (hc : c < S.n)
include h hc

theorem notL_rel {need X u} (hx : Rel S x c need X u) : Rel S x c need (S.notL X) (~~~u) := by
  rw [← BitVec.xor_allOnes]
  exact xorL_rel h hc hx (const_rel (w := BitVec.allOnes 64) h hc)

theorem twoL_rel {need X Y u v} (b0 b1 b2 b3 : Bool) (hx : Rel S x c need X u) (hy : Rel S x c need Y v) :
    Rel S x c need (S.twoL b0 b1 b2 b3 X Y) (twoW b0 b1 b2 b3 u v) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp only [Shape.twoL, twoW] <;>
    first
    | exact const_rel (w := 0) h hc
    | exact const_rel (w := BitVec.allOnes 64) h hc
    | repeat first | assumption | apply notL_rel h hc | apply andL_rel h hc | apply orL_rel h hc | apply xorL_rel h hc

variable {ev : Ev} (hev : EvOk S x c τ ev)
include hev

theorem three_gives {t : Nat} {a b d : Atom} {need : Nat} :
    Gives S x c τ need True (Op.eval (.tern t) (a.eval τ) (b.eval τ) (d.eval τ)) (three S ev t a b d need) := fun M hM => by
  have r1 := hev a need M hM
  unfold three
  generalize ev a need M = p at r1
  obtain ⟨X, M1⟩ := p
  dsimp only
  have r2 := hev b need M1 r1.1
  generalize ev b need M1 = q at r2
  obtain ⟨Y, M2⟩ := q
  dsimp only
  have r3 := hev d need M2 r2.1
  generalize ev d need M2 = q at r3
  obtain ⟨Z, M3⟩ := q
  simp only [force_eq, Shape.ternL, tern_two]
  exact ⟨r3.1, fun _ => orL_rel h hc (andL_rel h hc r3.2 (twoL_rel h hc _ _ _ _ r1.2 r2.2))
    (andL_rel h hc (notL_rel h hc r3.2) (twoL_rel h hc _ _ _ _ r1.2 r2.2))⟩

theorem stmtT_gives {F : Calls} {i need : Nat} {s : Stmt} (hs : s.Sat F τ i) :
    Gives S x c τ need True (τ i) (fun M => stmtT S ev i need M s) := by
  unfold stmtT
  split
  · rename_i t a b d
    have e : τ i = Op.eval (.tern t) (a.eval τ) (b.eval τ) (d.eval τ) := hs
    exact keep_gives (need' := need) h hc hev (by rw [e]; exact three_gives h hc hev) (.inl rfl)
  · exact stmtL_gives h hc hev hs

end

section
variable {S : Shape} (h : S.Ok) {c : Nat} (hc : c < S.n) {F : Calls} {xs : List W} {P : Prep} {τ : Nat → W}
  {bits : List Bits} {vals : Trie Nat}
  (hv : (vals.get c).getD 0 = catNat (xs.getD · 0) (bits.map (·.slice))) (hb : bits.all (fun s => Nat.ble s.len 64) = true)
  (ht : ∀ i s, P.stmts.get i = some s → s.Sat F τ i) (hi : ∀ i, i < P.nIn → τ i = xs.getD i 0)
include h hc hv hb ht hi

theorem evT_ok : ∀ d, EvOk S (inBit xs) c τ (evT S P bits vals d)
  | 0 => fun _ _ M hM => ⟨hM, unknown_rel h hc⟩
  | d + 1 => by
    have ih := evT_ok d
    have node : ∀ i need M, MemoOk S (inBit xs) c τ M →
        MemoOk S (inBit xs) c τ (nodeT S P bits vals (evT S P bits vals d) i need M).2 ∧
          Rel S (inBit xs) c need (nodeT S P bits vals (evT S P bits vals d) i need M).1 (τ i) := fun i need M hM => by
      unfold nodeT
      cases e : Nat.blt i P.nIn
      · rw [cond_false]
        cases g : P.stmts.get i with
        | none => exact ⟨hM, unknown_rel h hc⟩
        | some s =>
          dsimp only
          have := stmtT_gives h hc ih (need := need) (ht i s g) M hM
          exact ⟨this.1, this.2 trivial⟩
      · rw [cond_true, force_eq]
        have r := inputL_rel h hc hv hb i
        rw [← hi i (by simpa [Nat.blt_eq] using e)] at r
        obtain ⟨m, r'⟩ := keep_ok (M := M) (r := (inputL S bits vals i, M)) hM r
        exact ⟨m, r'.all⟩
    intro a need M hM
    cases a with
    | c v =>
      show MemoOk S (inBit xs) c τ (stepT S P bits vals (evT S P bits vals d) (.c v) need M).2 ∧
        Rel S (inBit xs) c need (stepT S P bits vals (evT S P bits vals d) (.c v) need M).1 (v)
      rw [stepT.eq_def]; dsimp only; rw [force_eq]
      exact ⟨hM, const_rel h hc⟩
    | n i =>
      show MemoOk S (inBit xs) c τ (stepT S P bits vals (evT S P bits vals d) (.n i) need M).2 ∧
        Rel S (inBit xs) c need (stepT S P bits vals (evT S P bits vals d) (.n i) need M).1 (τ i)
      rw [stepT.eq_def]
      dsimp only
      cases g : M.get i with
      | none => exact node i need M hM
      | some p =>
        obtain ⟨nd, X⟩ := p
        dsimp only
        cases e : Nat.beq (need &&& nd) need
        · simp only [cond_false]
          obtain ⟨m, r⟩ := node i (need ||| nd) M hM
          exact ⟨m, r.mono fun j _ k => by rw [Nat.testBit_or, k]; rfl⟩
        · simp only [cond_true]
          refine ⟨hM, (hM i nd X g).mono fun j _ k => ?_⟩
          have e := Nat.eq_of_beq_eq_true e
          rw [← e, Nat.testBit_and] at k
          simp at k; exact k.2

end

theorem constT_sound {f : Fn} {P : Prep} (hp : prep f = some P) {bits : List Bits} {outs : List Nat}
    {T : Nat → List W → Bool} (e : constT P bits outs T = true) (F : Calls) (xs : List W) :
    T (catNat (xs.getD · 0) (bits.map (·.slice))) (outs.map ((f.eval F xs).getD · 0)) = true := by
  obtain ⟨ht, hi, -, ho⟩ := prep_ok hp F xs
  unfold constT at e
  simp only [Bool.and_eq_true] at e
  obtain ⟨hb, ha⟩ := e
  generalize hc : catNat (xs.getD · 0) (bits.map (·.slice)) = c
  have cl : c < 2 ^ bitsLen bits := hc ▸ catNat_lt _ bits
  have h := Shape.of_ok 0 (2 ^ bitsLen bits)
  have hv : ((Trie.ofList (List.range (2 ^ bitsLen bits))).get c).getD 0 = catNat (xs.getD · 0) (bits.map (·.slice)) := by
    rw [Trie.get_ofList, List.getElem?_range cl, hc]; rfl
  have hev := evT_ok h cl hv hb ht hi depth
  obtain ⟨-, rs⟩ := allL_ok hev (outs.map P.out) .nil (fun _ _ _ k => by simp at k)
  have k := allBelow_spec ha c cl
  rw [Option.any_eq_true] at k
  obtain ⟨ws, g, pw⟩ := k
  rw [constsAt_eq h cl rs g] at pw
  have : outs.map ((f.eval F xs).getD · 0) = (outs.map P.out).map (·.eval (f.nodes F.fn xs)) := by
    simp only [List.map_map]
    exact List.map_congr_left fun j _ => by
      simp only [Function.comp, ho, Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases f.outs[j]? <;> rfl
  rw [this]; exact pw


theorem cat_bits (σ : Nat → W) (a : Atom) (j : Nat) : ∀ n, catNat σ (List.replicate n ⟨a, j, 1⟩) = ((a.eval σ).toNat >>> j % 2) * (2 ^ n - 1)
  | 0 => by simp [catNat]
  | n + 1 => by
    rw [List.replicate_succ, catNat, cat_bits σ a j n]
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    rcases Nat.mod_two_eq_zero_or_one ((a.eval σ).toNat >>> j) with h | h <;> simp only [Nat.pow_one, h] <;> omega

theorem sext_bits (x : W) : BitVec.ofInt 64 (x.sval 8) = BitVec.ofNat 64 (x.toNat >>> 0 % 2 ^ 8 + 2 ^ 8 * ((x.toNat >>> 7 % 2) * (2 ^ 56 - 1))) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat, W.sval, Nat.shiftRight_eq_div_pow]
  split <;> omega

theorem exec_signBits (fn v) (s : Stmt) : Stmt.exec fn v (signBits s) = Stmt.exec fn v s := by
  unfold signBits
  split
  · exact exec_signCopies fn v _
  · simp only [Stmt.exec, catEval, catNat, cat_bits, Op.eval]
    rw [sext_bits]
  · rfl

theorem unsign_eval (F : Calls) (f : Fn) (x : List W) : (unsign f).eval F x = f.eval F x := by
  simp only [Fn.eval, Fn.nodes, unsign, List.foldl_map, exec_signBits]

end NistP.Word.Lanes
