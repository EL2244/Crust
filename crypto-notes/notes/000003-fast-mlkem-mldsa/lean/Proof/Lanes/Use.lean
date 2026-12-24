import Proof.Lanes.Claim
import Proof.Routine.Means
import Proof.Math.DsaPack
/-! # From a claim on lanes to the contract (`Meaning`) of a routine -/
namespace PQ.Lanes
open Isa Isa.Core Isa.X86 PQ.Math.Dsa
open Spec.Keccak (little)

/-! ## Values for the variables -/

def Line.vars : Line → List Nat
  | .lin a _ _ => a.terms.map (·.2)
  | .mul a b => [a, b]
  | .red a => [a]
  | .fn _ args => args
  | .any vs => vs

/-- Each line refers to earlier variables only. -/
def ordered : Nat → List Line → Bool
  | _, [] => true
  | i, l :: r => l.vars.all (Nat.blt · i) && ordered (i + 1) r

theorem sumTerms_congr {ν ν' : Nat → Int} : ∀ {l : List (Int × Nat)}, (∀ v ∈ l.map (·.2), ν v = ν' v) → sumTerms ν l = sumTerms ν' l
  | [], _ => rfl
  | t :: r, h => by
    rw [sumTerms, sumTerms, h t.2 (by simp), sumTerms_congr fun v hv => h v (by simp only [List.map_cons, List.mem_cons]; exact .inr hv)]

theorem Line.eval_congr {q small} {ν ν' : Nat → Int} {l : Line} (h : ∀ v ∈ l.vars, ν v = ν' v) : l.eval q small ν = l.eval q small ν' := by
  cases l with
  | lin a _ _ => simp only [eval, Lin.eval, sumTerms_congr h]
  | mul a b => simp only [eval, h a (by simp [vars]), h b (by simp [vars])]
  | red a => simp only [eval, h a (by simp [vars])]
  | fn g args => exact congrArg (Small.eval _) (List.map_congr_left h)
  | any vs =>
    have : vs.all (ν · == 0) = vs.all (ν' · == 0) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact ⟨fun a v hv => h v hv ▸ a v hv, fun a v hv => h v hv ▸ a v hv⟩
    simp only [eval, this]

/-- The lines define the variables from `base` on. -/
def Def (q : Nat) (small : List (List Step)) (ν : Nat → Int) (base : Nat) (ls : List Line) : Prop :=
  ∀ i l, ls[i]? = some l → ν (base + i) = l.eval q small ν

theorem exists_def (q small) : ∀ (ls : List Line) (base : Nat) (ν₀ : Nat → Int), ordered base ls = true →
    ∃ ν, (∀ v < base, ν v = ν₀ v) ∧ Def q small ν base ls
  | [], _, ν₀, _ => ⟨ν₀, fun _ _ => rfl, fun _ _ h => by simp at h⟩
  | l :: r, base, ν₀, h => by
    simp only [ordered, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
    obtain ⟨ν, a, d⟩ := exists_def q small r (base + 1) (fun v => if v = base then l.eval q small ν₀ else ν₀ v) h.2
    have a' : ∀ v < base, ν v = ν₀ v := fun v hv => by rw [a v (by omega), ite_eq_right (by omega)]
    refine ⟨ν, a', fun i l' e => ?_⟩
    cases i with
    | zero =>
      obtain rfl : l = l' := by simpa using e
      rw [Nat.add_zero, a base (by omega), ite_eq_left rfl]
      exact Line.eval_congr fun v hv => (a' v (h.1 v hv)).symm
    | succ i => rw [← Nat.add_assoc, Nat.add_right_comm]; exact d i l' (by simpa using e)

variable {q : Nat} {small : List (List Step)} {ν : Nat → Int} {base : Nat}

theorem Def.left {a b} (h : Def q small ν base (a ++ b)) : Def q small ν base a := fun i l e =>
  h i l (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e)

theorem Def.right {a b n} (h : Def q small ν base (a ++ b)) (hn : a.length = n) : Def q small ν (base + n) b := fun i l e => by
  rw [Nat.add_assoc]
  exact h (n + i) l (by rw [List.getElem?_append_right (by omega), show n + i - a.length = i by omega]; exact e)

/-- `n` lines, given as a function of their index. -/
def block (n : Nat) (g : Nat → Line) : List Line := (List.range n).map g

@[simp] theorem length_block (n g) : (block n g).length = n := by simp [block]

theorem Def.at {n g} (h : Def q small ν base (block n g)) {i : Nat} (hi : i < n) : ν (base + i) = (g i).eval q small ν :=
  h i _ (by simp [block, hi])

theorem sumTerms_append (a b : List (Int × Nat)) : sumTerms ν (a ++ b) = sumTerms ν a + sumTerms ν b := by
  induction a with
  | nil => simp [sumTerms]
  | cons t r ih => simp only [List.cons_append, sumTerms, ih, Int.add_assoc]

/-! ## Fields and bytes -/

/-- Field `i` of `c` bits, counted from word `w`; `c` divides 64. -/
def piece (w c i : Nat) (signed := false) : Field := ⟨w + c * i / 64, c * i % 64, c, signed⟩

theorem bytesOf_eq (ws : List W) (n : Nat) : bytesOf ws n = wordBytes ws n := rfl

theorem getD_drop (x : List W) (w k : Nat) : (x.drop w).getD k 0 = x.getD (w + k) 0 := by simp

theorem digit_bytes (x : List W) (w n c i : Nat) (hc : c * i % 64 + c ≤ 64) (hi : c * (i + 1) ≤ 8 * n) :
    digit c (little (bytesOf (x.drop w) n)) i = (x.getD (w + c * i / 64) 0).toNat >>> (c * i % 64) % 2 ^ c := by
  rw [bytesOf_eq, little_wordBytes, digit_mod hi, digit, ← getD_drop, Nat.shiftRight_eq_div_pow, ← field_value _ hc, Nat.div_add_mod]

theorem piece_of (x : List W) (w n c i : Nat) (hc : c * i % 64 + c ≤ 64) (hi : c * (i + 1) ≤ 8 * n) :
    (piece w c i).of x = digit c (little (bytesOf (x.drop w) n)) i := by
  rw [digit_bytes x w n c i hc hi]; simp [piece, Field.of, bits]

/-! ## Packed results -/

theorem join_blocks (c n : Nat) (f : Nat → Nat) (m : Nat) : join c ((List.range (n * m)).map f) =
    join (c * n) ((List.range m).map fun t => join c ((List.range n).map fun j => f (n * t + j))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, List.range_add, List.range_succ, List.map_append, List.map_append, join_append, join_append, ih]
    simp [join, Nat.mul_assoc, Function.comp_def]

theorem sumTerms_join (d base : Nat) (F : Nat → Nat) (n : Nat) (h : ∀ j < n, ν (base + j) = F j) :
    sumTerms ν ((List.range n).map fun j => (((2 ^ (d * j) : Nat) : Int), base + j)) = join d ((List.range n).map F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, sumTerms_append, join_append, ih fun j hj => h j (by omega)]
    simp [sumTerms, join, h n (by omega)]

theorem sumFields_join (y : List W) (w n : Nat) :
    sumFields y ((List.range n).map fun j => (((2 ^ (64 * j) : Nat) : Int), (⟨w + j, 0, 64, false⟩ : Field))) =
      join 64 ((List.range n).map fun j => (y.getD (w + j) 0).toNat) := by
  have app : ∀ a b, sumFields y (a ++ b) = sumFields y a + sumFields y b := fun a b => by
    induction a with
    | nil => simp [sumFields]
    | cons t r ih => simp only [List.cons_append, sumFields, ih, Int.add_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, app, join_append, ih]
    simp [sumFields, join, Field.of, bits, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- From word `w` on, `4 d` words hold the 256 variables from `base` on, `d` bits each. -/
def packed (w d base : Nat) : List Fact := (List.range 4).map fun t =>
  .same ((List.range d).map fun j => (((2 ^ (64 * j) : Nat) : Int), ⟨w + d * t + j, 0, 64, false⟩))
    ⟨0, (List.range 64).map fun j => (((2 ^ (d * j) : Nat) : Int), base + 64 * t + j)⟩

theorem value_take (ws : List W) (n : Nat) : value ws % 2 ^ (64 * n) = join 64 ((List.range n).map fun j => (ws.getD j 0).toNat) := by
  rw [← join_digits, digits]; simp only [← digit_value]

theorem packed_holds {w d : Nat} {y : List W} {F : Nat → Nat} (hF : ∀ i < 256, ν (base + i) = F i)
    (h : ∀ p ∈ packed w d base, p.Holds q ν y) :
    little (bytesOf (y.drop w) (32 * d)) = join d ((List.range 256).map F) := by
  rw [bytesOf_eq, little_wordBytes, show 8 * (32 * d) = 64 * (d * 4) by omega, value_take, join_blocks, join_blocks d 64 F 4, Nat.mul_comm d 64]
  refine congrArg _ (List.map_congr_left fun t ht => ?_)
  have t4 := List.mem_range.1 ht
  have := h _ (List.mem_map.2 ⟨t, ht, rfl⟩)
  simp only [Fact.Holds, Lin.eval, sumFields_join, Int.zero_add] at this
  rw [sumTerms_join d (base + 64 * t) (fun j => F (64 * t + j)) 64 fun j hj => by rw [Nat.add_assoc, hF _ (by omega)]] at this
  simp only [getD_drop, ← Nat.add_assoc]
  exact Int.ofNat_inj.1 this

@[simp] theorem length_bytesOf (y : List W) (n : Nat) : (bytesOf y n).length = n := by simp [bytesOf]

/-- The first word of string `j`. -/
def start (l : List Nat) (j : Nat) : Nat := ((l.take j).map fun n => (n + 7) / 8).sum

theorem cut_at : ∀ (l : List Nat) (x : List W) (j : Nat), j < l.length → (cut l x)[j]! = bytesOf (x.drop (start l j)) l[j]!
  | n :: r, x, 0, _ => by simp [cut, start]
  | n :: r, x, j + 1, h => by
    have := cut_at r (x.drop ((n + 7) / 8)) j (by simpa using h)
    simp only [List.drop_drop] at this
    simpa [cut, start] using this

@[simp] theorem length_cut : ∀ (l : List Nat) (x : List W), (cut l x).length = l.length
  | [], _ => rfl
  | _ :: r, _ => by simp [cut, length_cut r]

theorem cut_congr : ∀ (l : List Nat) (x y : List W), (∀ k < start l l.length, x.getD k 0 = y.getD k 0) → cut l x = cut l y
  | [], _, _, _ => rfl
  | n :: r, x, y, h => by
    have e : start (n :: r) (n :: r).length = (n + 7) / 8 + start r r.length := by simp [start]
    rw [cut, cut, cut_congr r _ (y.drop ((n + 7) / 8)) fun k hk => by rw [getD_drop, getD_drop, h _ (by omega)]]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    rw [byteOf, byteOf, h _ (by omega)]

/-- The claim implies the contract. -/
def Claim.Gives (C : Claim) (μ : Meaning) : Prop :=
  ∀ x, μ.pre (cut μ.sig.inSizes x) → ∃ ν, C.Pre ν x ∧ ∀ y, C.Post ν y → μ.post (cut μ.sig.inSizes x) (cut μ.sig.outSizes y)

theorem Claim.Gives.use {C : Claim} {μ : Meaning} {f : Fn} (g : C.Gives μ) (m : C.Met f)
    (s : start μ.sig.inSizes μ.sig.inSizes.length ≤ μ.sig.size) (F : Calls) (x : List W)
    (h : μ.pre (cut μ.sig.inSizes (μ.sig.words x))) :
    f.Pre F x ∧ μ.post (cut μ.sig.inSizes (μ.sig.words x)) (cut μ.sig.outSizes (f.eval F x)) := by
  have e : cut μ.sig.inSizes (μ.sig.words x) = cut μ.sig.inSizes x := cut_congr _ _ _ fun k hk => by
    have : k < μ.sig.size := by omega
    simp [Sig.words, this]
  rw [e] at h ⊢
  obtain ⟨ν, p, k⟩ := g x h
  exact ⟨(m F ν x p).1, k _ (m F ν x p).2⟩

/-- Values for all variables from those of the free ones. -/
theorem Claim.values (C : Claim) (o : ordered C.free C.lines = true) (ν₀ : Nat → Int) :
    ∃ ν, (∀ v < C.free, ν v = ν₀ v) ∧ C.Defines ν ∧ Def C.q C.small ν C.free C.lines :=
  let ⟨ν, a, d⟩ := exists_def C.q C.small C.lines C.free ν₀ o
  ⟨ν, a, d, d⟩

end PQ.Lanes
