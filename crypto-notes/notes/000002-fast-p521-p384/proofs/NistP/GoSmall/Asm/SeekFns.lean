import NistP.GoSmall.Asm.Space
import NistP.GoSmall.Check.Scan
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
/-! # The small functions of Check/Scan.lean -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

def none' : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
def scanCalls : Calls := ⟨fun i => (scanFns.getD i default).eval none', fun _ _ => True⟩

theorem fold_get {i g} : ∀ (l : List (Fn × Nat)) (t : Trie Fn), (l.foldl (fun t e => t.set e.2 e.1) t).get i = some g → t.get i = some g ∨ (g, i) ∈ l
  | [], _, h => .inl h
  | e :: l, t, h => (fold_get l _ h).elim (fun h => by
      rw [Trie.get_set] at h
      split at h
      · cases h; subst_vars; exact .inr (.head _)
      · exact .inl h) fun h => .inr (.tail _ h)

theorem scan_inlines : Inlines scanCalls scanTable := fun i g h x => by
  have := List.mem_zipIdx_iff_getElem?.1 ((fold_get _ _ h).resolve_left (by simp))
  simp only [scanCalls, List.getD_eq_getElem?_getD, show scanFns[i]? = some g from this, Option.getD_some]
  exact noAsserts_eval (List.all_eq_true.1 (by decide : scanFns.all noAsserts) g (List.mem_of_getElem? this)) _ _ x

theorem callsOne_sound {f o i args} (h : callsOne f o i args = true) (x : List W) :
    (f.eval scanCalls x).getD o 0 = ((scanFns.getD i default).eval none' (args.map (·.eval (x.getD · 0)))).getD 0 0 := by
  rw [callsOne, Bool.and_eq_true] at h
  have e := sameFn_sound scan_inlines h.2 x
  rw [pick_eval] at e
  have s := (Fn.nodes_sat scanCalls ⟨f.nIn, [.app i args 1], [.n f.nIn]⟩ x (by simpa [wfBody, Stmt.atoms] using h.1)).1 0 Nat.one_pos
  rw [show (f.eval scanCalls x).getD o 0 = _ from (List.cons.inj e).1]
  refine s.trans (congrArg (fun l => ((scanFns.getD i default).eval none' l).getD 0 0) (List.map_congr_left fun a ha => ?_))
  have := List.all_eq_true.1 h.1 a ha
  cases a with
  | c => rfl
  | n k => exact Fn.nodes_in _ _ _ k (by simpa [Atom.lt] using this)

theorem pick_fn (y r : W) (t : Nat → W) : (pickFn.eval none' (y :: r :: (List.range 8).map t)).getD 0 0 = if y.toNat < 8 then t (r.toNat % 8) else r := by
  show Op.eval .mux (W.ofBool (y.toNat < 8)) ((((List.range 8).map fun i => Atom.n (2 + i)).getD (BitVec.ofNat 64 (r.toNat >>> 0 % 2 ^ 3 + 2 ^ 3 * 0)).toNat (.c 0)).eval _) r = _
  have : r.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [show (BitVec.ofNat 64 (r.toNat >>> 0 % 2 ^ 3 + 2 ^ 3 * 0)).toNat = r.toNat % 8 by simp; omega]
  generalize r.toNat % 8 = k at *
  by_cases c : y.toNat < 8 <;> simp only [c, Op.eval, W.ofBool, decide_true, decide_false, if_true, if_false] <;> [skip; rfl]
  rw [if_neg (by decide)]
  interval_cases k <;> rfl

theorem sign_fn (j) (k r b : W) : ((signFn j).eval none' [k, r, b]).getD 0 0 = if k.toNat >>> j % 2 = 1 then b - r else r := by
  show Op.eval .mux (BitVec.ofNat 64 (k.toNat >>> j % 2 ^ 1 + 2 ^ 1 * 0)) (b - r) r = _
  rcases Nat.mod_two_eq_zero_or_one (k.toNat >>> j) with e | e <;> simp [Op.eval, e]

theorem index_fn (j) (v : W) : ((indexFn j).eval none' [v]).getD 0 0 = .ofNat 64 (v.toNat >>> (16 * j) % 2 ^ 16 % 2 ^ 15 / 2) := by
  show BitVec.ofNat 64 (v.toNat >>> (16 * j + 1) % 2 ^ 14 + 2 ^ 14 * 0) = _
  rw [Nat.shiftRight_add]; congr 1; simp only [Nat.shiftRight_eq_div_pow]; omega

def oddBit (v : W) (j : Nat) : W := Op.eval .xor (Op.eval .eqz (BitVec.ofNat 64 ((0 : W).toNat >>> 0 % 2 ^ 63 + 2 ^ 63 * (v.toNat >>> (16 * j) % 2 ^ 1 + 2 ^ 1 * 0))) 0 0) 1 0
theorem oddBit_eq (v j) : (oddBit v j).toNat >>> 0 % 2 ^ 1 = v.toNat >>> (16 * j) % 2 := by
  unfold oddBit
  rcases Nat.mod_two_eq_zero_or_one (v.toNat >>> (16 * j)) with e | e <;> rw [Nat.pow_one, e] <;> decide

theorem odd_fn {m j} (hm : m ≤ 4) (hj : j < m) (v : W) : (((oddFn m).eval none' [v]).getD 0 0).toNat >>> j % 2 = v.toNat >>> (16 * j) % 2 := by
  have e : ((oddFn m).eval none' [v]).getD 0 0 = .ofNat 64 ((List.range m).foldr (fun j n => (oddBit v j).toNat >>> 0 % 2 ^ 1 + 2 ^ 1 * n) 0) := by interval_cases m <;> rfl
  have b (j) : v.toNat >>> (16 * j) % 2 < 2 := Nat.mod_lt _ (by decide)
  have := b 0; have := b 1; have := b 2; have := b 3
  rw [e]; clear e b
  interval_cases m <;> interval_cases j <;> simp only [List.range_succ, List.range_zero, List.foldr, List.nil_append, List.cons_append, oddBit_eq, BitVec.toNat_ofNat] <;>
    generalize v.toNat >>> (16 * 0) % 2 = a at * <;> generalize v.toNat >>> (16 * 1) % 2 = b at * <;> generalize v.toNat >>> (16 * 2) % 2 = c at * <;>
    generalize v.toNat >>> (16 * 3) % 2 = d at * <;> interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> rfl

theorem kept_sound {env p β} {c : Contract} {x y s s' l} (P : c.Post env p β x y s s') (pre : ∀ l v, (Place.reg l, v) ∈ c.pre → v.Is env β x [] (s.reg l)) (h : kept c l = true) :
    s'.reg l = s.reg l := by
  simp only [kept, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with h | ⟨⟨_, v⟩, m, ⟨rfl, k⟩, q⟩
  · exact free_reg P h
  · have a := pre l v m; have b := P.places _ q
    cases v <;> first | exact Eq.trans b a.symm | simp [closed] at k

theorem digit_word (m : Mem) (δ : W) (t j : Nat) (hj : j < 4) : (word m (δ + .ofNat 64 (8 * t)) 0).toNat >>> (16 * j) % 2 ^ 16 =
    (m (δ + .ofNat 64 (2 * (4 * t + j)))).toNat + 256 * (m (δ + .ofNat 64 (2 * (4 * t + j) + 1))).toNat := by
  have a := byte_word m (δ + .ofNat 64 (8 * t)) 0 (2 * j) (by omega)
  have b := byte_word m (δ + .ofNat 64 (8 * t)) 0 (2 * j + 1) (by omega)
  rw [plus, show 8 * t + (8 * 0 + 2 * j) = 2 * (4 * t + j) by omega] at a
  rw [plus, show 8 * t + (8 * 0 + (2 * j + 1)) = 2 * (4 * t + j) + 1 by omega] at b
  rw [← a, ← b]
  simp only [byteOf, show 2 * j / 8 = 0 by omega, show (2 * j + 1) / 8 = 0 by omega, show 8 * (2 * j % 8) = 16 * j by omega, show 8 * ((2 * j + 1) % 8) = 16 * j + 8 by omega,
    List.getD_cons_zero, BitVec.toNat_ofNat, Nat.shiftRight_add]
  simp only [Nat.shiftRight_eq_div_pow]; omega

theorem digitAt_eq (m : Mem) (δ : W) (j : Nat) : digitAt m δ j = (m (δ + .ofNat 64 (2 * j))).toNat + 256 * (m (δ + .ofNat 64 (2 * j + 1))).toNat := by
  have := (m (δ + .ofNat 64 (2 * j))).isLt; have := (m (δ + .ofNat 64 (2 * j + 1))).isLt
  simp only [digitAt, Mem.word, Mem.readNat, show min 8 (2 - 8 * 0) = 2 from rfl, BitVec.toNat_ofNat, Nat.mul_zero, BitVec.add_zero, show ∀ a : W, a + 1 = a + .ofNat 64 1 from fun _ => rfl, plus]
  omega

theorem Room.Changed.trim {R : Room} {Q Q' m m'} (h : R.Changed Q m m') (k : ∀ i, Q i → Q' i ∨ Asm.word m' R.w i = Asm.word m R.w i) : R.Changed Q' m m' := fun a => by
  rcases h a with e | e | ⟨i, q, o, ho, rfl⟩
  exacts [.inl e, .inr (.inl e), (k i q).elim (fun c => .inr (.inr ⟨i, c, o, ho, rfl⟩)) fun c => .inl (by rw [plus, ← byte_word m' _ _ _ ho, ← byte_word m _ _ _ ho, c])]

end NistP.GoSmall.Asm
