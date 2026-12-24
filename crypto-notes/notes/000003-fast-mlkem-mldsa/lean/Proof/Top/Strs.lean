import Proof.Top.Tree
/-! # Strings of pieces: parts, normal forms, and the bytes that fit them -/
namespace PQ.Top
open Spec (Byte)

def Piece.take (k : Nat) : Piece → Piece
  | .const v _ => .const (v % 256 ^ k) k
  | .seg s => .seg ⟨s.a, s.lo, k⟩
  | _ => .junk k

def Piece.drop (k : Nat) : Piece → Piece
  | .const v n => .const (v >>> (8 * k)) (n - k)
  | .seg s => .seg ⟨s.a, s.lo + k, s.n - k⟩
  | p => .junk (p.len - k)

def Str.take : Str → Nat → Str
  | [], _ => []
  | p :: r, k => bif Nat.ble p.len k then p :: Str.take r (k - p.len) else [p.take k]

def Str.drop : Str → Nat → Str
  | [], _ => []
  | p :: r, k => bif Nat.ble p.len k then Str.drop r (k - p.len) else p.drop k :: r

def Str.part (l : Str) (o n : Nat) : Str := (l.drop o).take n

/-- Puts a piece in front of a string in normal form. -/
def Str.push (p : Piece) (r : Str) : Str :=
  bif Nat.beq p.len 0 then r else
  match p, r with
  | .const v n, .const w m :: r => .const (v % 256 ^ n + 256 ^ n * w) (n + m) :: r
  | .const v n, r => .const (v % 256 ^ n) n :: r
  | .seg s, .seg t :: r =>
    bif Nat.beq s.a t.a && Nat.beq (s.lo + s.n) t.lo then .seg ⟨s.a, s.lo, s.n + t.n⟩ :: r else .seg s :: .seg t :: r
  | .seg s, r => .seg s :: r
  | p, .junk m :: r => .junk (p.len + m) :: r
  | p, r => .junk p.len :: r

def Str.norm : Str → Str
  | [] => []
  | p :: r => Str.push p (Str.norm r)

def Str.solid : Str → Bool
  | [] => true
  | .const .. :: r | .seg _ :: r => Str.solid r
  | _ => false

def Str.below (k : Nat) : Str → Bool
  | [] => true
  | .seg s :: r => Nat.blt s.a k && Str.below k r
  | _ :: r => Str.below k r

/-! ## The known value of each byte -/

def Piece.opt (τ : List Bytes) (p : Piece) : List (Option Byte) := (List.range p.len).map (p.byte τ)
def Str.opt (τ : List Bytes) (l : Str) : List (Option Byte) := l.flatMap (Piece.opt τ)

variable {τ ρ : List Bytes}

@[simp] theorem Piece.length_opt (p : Piece) : (p.opt τ).length = p.len := by simp [opt]
@[simp] theorem Str.opt_nil : Str.opt τ [] = [] := rfl
@[simp] theorem Str.opt_cons (p : Piece) (r : Str) : Str.opt τ (p :: r) = p.opt τ ++ Str.opt τ r := rfl
theorem Str.opt_append (a b : Str) : Str.opt τ (a ++ b) = Str.opt τ a ++ Str.opt τ b := List.flatMap_append
@[simp] theorem Str.length_opt : ∀ l : Str, (l.opt τ).length = l.len
  | [] => rfl
  | p :: r => by simp [len, length_opt r]

theorem Str.byte_eq : ∀ (l : Str) (i : Nat), l.byte τ i = (l.opt τ)[i]?.join
  | [], _ => rfl
  | p :: r, i => by
    rw [byte, opt_cons]; split
    · rw [List.getElem?_append_left (by simpa)]; simp [Piece.opt, *]
    · rw [List.getElem?_append_right (by simp; omega), byte_eq r]; simp

theorem byte_mod (v k i : Nat) (h : i < k) : BitVec.ofNat 8 ((v % 256 ^ k) >>> (8 * i)) = BitVec.ofNat 8 (v >>> (8 * i)) := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  rw [decide_eq_true (show 8 * i + j < 8 * k by omega), Bool.true_and]

theorem byte_high (v w n i : Nat) : BitVec.ofNat 8 ((v % 256 ^ n + 256 ^ n * w) >>> (8 * (n + i))) = BitVec.ofNat 8 (w >>> (8 * i)) := by
  have : 0 < 256 ^ n := Nat.pow_pos (by decide)
  rw [Nat.mul_add, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ (8 * n), Nat.pow_mul, Nat.add_mul_div_left _ _ this,
    Nat.div_eq_of_lt (Nat.mod_lt _ this), Nat.zero_add]

theorem Piece.opt_take (p : Piece) {k : Nat} (h : k ≤ p.len) : (p.take k).opt τ = (p.opt τ).take k := by
  rw [opt, opt, ← List.map_take, List.take_range, Nat.min_eq_left h]
  cases p <;> refine List.map_congr_left fun i hi => ?_ <;> try rfl
  exact congrArg some (byte_mod _ _ _ (List.mem_range.1 hi))

theorem Piece.opt_drop (p : Piece) (k : Nat) : (p.drop k).opt τ = (p.opt τ).drop k := by
  refine List.ext_getElem (by cases p <;> simp [drop, len]) fun i h1 h2 => ?_
  cases p <;> simp [opt, drop, byte, Nat.mul_add, Nat.shiftRight_add, Nat.add_assoc]

theorem Str.opt_take : ∀ (l : Str) (k : Nat), (l.take k).opt τ = (l.opt τ).take k
  | [], _ => by simp [take]
  | p :: r, k => by
    rw [take]
    cases h : Nat.ble p.len k
    · have : k < p.len := by simpa [← Nat.not_le, ← Nat.ble_eq] using h
      simp [Piece.opt_take p (Nat.le_of_lt this), List.take_append_of_le_length, Nat.le_of_lt this]
    · have : p.len ≤ k := Nat.ble_eq ▸ h
      simp [opt_take r, List.take_append, List.take_of_length_le, this]

theorem Str.opt_drop : ∀ (l : Str) (k : Nat), (l.drop k).opt τ = (l.opt τ).drop k
  | [], _ => by simp [drop]
  | p :: r, k => by
    rw [drop]
    cases h : Nat.ble p.len k
    · have : k < p.len := by simpa [← Nat.not_le, ← Nat.ble_eq] using h
      simp [Piece.opt_drop p, List.drop_append_of_le_length, Nat.le_of_lt this]
    · have : p.len ≤ k := Nat.ble_eq ▸ h
      simp [opt_drop r, List.drop_append, List.drop_of_length_le, this]

theorem opt_junk (p : Piece) (h : ∀ i, p.byte τ i = none) : p.opt τ = List.replicate p.len none := by
  refine List.ext_getElem (by simp) fun i _ _ => by simp [Piece.opt, h]

theorem Str.opt_push (p : Piece) (r : Str) : (Str.push p r).opt τ = p.opt τ ++ r.opt τ := by
  unfold push
  cases z : Nat.beq p.len 0
  case true => simp [Piece.opt, Nat.eq_of_beq_eq_true z]
  simp only [Bool.cond_false]
  split
  · rename_i v n w m r
    simp only [opt_cons, ← List.append_assoc, Piece.opt, Piece.len, List.range_add, List.map_append, List.map_map]
    congr 2
    · refine List.map_congr_left fun i hi => congrArg some ?_
      rw [← byte_mod _ n _ (List.mem_range.1 hi), Nat.add_mul_mod_self_left, Nat.mod_mod, byte_mod _ n _ (List.mem_range.1 hi)]
    · exact List.map_congr_left fun i _ => congrArg some (byte_high ..)
  · exact congrArg (· ++ _) (List.map_congr_left fun i hi => congrArg some (byte_mod _ _ _ (List.mem_range.1 hi)))
  · rename_i s t r
    cases c : Nat.beq s.a t.a && Nat.beq (s.lo + s.n) t.lo
    · rfl
    · simp only [Bool.and_eq_true, Nat.beq_eq] at c
      simp only [Bool.cond_true, opt_cons, ← List.append_assoc, Piece.opt, Piece.len, List.range_add, List.map_append, List.map_map]
      congr 2
      exact List.map_congr_left fun i _ => by simp [Piece.byte, c.1, ← c.2, Nat.add_assoc]
  · rfl
  · rename_i m r h1 h2
    have : ∀ i, p.byte τ i = none := fun i => by cases p <;> first | rfl | exact (h1 _ _ rfl).elim | exact (h2 _ rfl).elim
    simp only [opt_cons, ← List.append_assoc]
    rw [opt_junk p this, opt_junk (.junk m) fun _ => rfl, opt_junk (.junk _) fun _ => rfl, List.replicate_append_replicate]; rfl
  · have : ∀ i, p.byte τ i = none := fun i => by cases p <;> first | rfl | simp_all
    rw [opt_cons, opt_junk p this, opt_junk (.junk _) fun _ => rfl]; rfl

theorem Str.opt_norm : ∀ l : Str, l.norm.opt τ = l.opt τ
  | [] => rfl
  | p :: r => by rw [norm, opt_push, opt_norm r]; rfl

theorem Str.opt_mono : ∀ {l : Str}, l.below τ.length = true → l.opt (τ ++ ρ) = l.opt τ
  | [], _ => rfl
  | p :: r, h => by
    cases p <;> simp only [below, Bool.and_eq_true, Nat.blt_eq] at h <;> simp only [opt_cons]
    case seg s =>
      rw [opt_mono h.2]
      exact congrArg (· ++ _) (List.map_congr_left fun i _ => by simp [Piece.byte, List.getElem?_append_left h.1])
    all_goals rw [opt_mono h]; rfl

theorem Str.bytes_eq (l : Str) : l.bytes τ = (l.opt τ).map (·.getD 0) :=
  List.ext_getElem (by simp [bytes]) fun i h1 h2 => by
    have : i < (l.opt τ).length := by simpa using h2
    simp [bytes, byte_eq, List.getElem?_eq_getElem this]

theorem Str.opt_solid : ∀ {l : Str}, l.solid = true → l.opt τ = (l.bytes τ).map some
  | l, h => by
    have : ∀ {l : Str}, l.solid = true → ∀ x ∈ l.opt τ, x.isSome := by
      intro l; induction l with
      | nil => simp
      | cons p r ih =>
        intro h x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
          cases p <;> first | rfl | cases h
        · exact ih (by cases p <;> first | exact h | cases h) x hx
    rw [bytes_eq, List.map_map]
    exact (List.map_id _).symm.trans (List.map_congr_left fun x hx => by
      obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (this h x hx); rfl)

@[simp] theorem Str.length_bytes (l : Str) : (l.bytes τ).length = l.len := by simp [bytes]
theorem Str.bytes_mono {l : Str} (h : l.below τ.length = true) : l.bytes (τ ++ ρ) = l.bytes τ := by
  rw [bytes_eq, bytes_eq, opt_mono h]
theorem Str.nat_mono {l : Str} (h : l.below τ.length = true) : l.nat (τ ++ ρ) = l.nat τ := by rw [nat, nat, bytes_mono h]
theorem Str.below_le {k k' : Nat} (hk : k ≤ k') : ∀ {l : Str}, l.below k = true → l.below k' = true
  | [], _ => rfl
  | p :: r, h => by
    cases p <;> simp only [below, Bool.and_eq_true, Nat.blt_eq] at h ⊢
    case seg s => exact ⟨by omega, below_le hk h.2⟩
    all_goals exact below_le hk h

/-! ## Bytes that fit -/

def Fit (o : List (Option Byte)) (b : Bytes) : Prop := b.length = o.length ∧ ∀ (i : Nat) x, o[i]? = some (some x) → b[i]? = some x

theorem Fit.append {o o' b b'} (h : Fit o b) (k : Fit o' b') : Fit (o ++ o') (b ++ b') := by
  refine ⟨by simp [h.1, k.1], fun i x e => ?_⟩
  by_cases c : i < o.length
  · rw [List.getElem?_append_left c] at e; rw [List.getElem?_append_left (h.1 ▸ c)]; exact h.2 i x e
  · rw [List.getElem?_append_right (by omega)] at e; rw [List.getElem?_append_right (by have := h.1; omega), h.1]; exact k.2 _ x e

theorem Fit.take {o b} (h : Fit o b) (k : Nat) : Fit (o.take k) (b.take k) :=
  ⟨by simp [h.1], fun i x e => by
    rw [List.getElem?_take] at e ⊢; split at e
    · rw [ite_eq_left ‹_›]; exact h.2 i x e
    · cases e⟩

theorem Fit.drop {o b} (h : Fit o b) (k : Nat) : Fit (o.drop k) (b.drop k) :=
  ⟨by simp [h.1], fun i x e => by rw [List.getElem?_drop] at e ⊢; exact h.2 _ x e⟩

theorem Fit.some {a b : Bytes} : Fit (a.map some) b ↔ b = a := by
  refine ⟨fun h => List.ext_getElem (by simpa using h.1) fun i h1 h2 => ?_, fun h => h ▸ ⟨by simp, fun i x e => by simpa using e⟩⟩
  have := h.2 i a[i] (by simp [h2])
  simpa [h1] using this

theorem Fit.none {b : Bytes} : Fit (List.replicate b.length none) b :=
  ⟨by simp, fun i x e => by rw [List.getElem?_replicate] at e; split at e <;> cases e⟩

/-- The bytes `b` fit the string `l`, which names strings of `τ` only. -/
structure Mt (τ : List Bytes) (l : Str) (b : Bytes) : Prop where
  below : l.below τ.length = true
  fit : Fit (l.opt τ) b

theorem Mt.mono {l b} (h : Mt τ l b) (ρ) : Mt (τ ++ ρ) l b :=
  ⟨Str.below_le (by simp) h.below, Str.opt_mono h.below ▸ h.fit⟩
theorem Mt.length {l b} (h : Mt τ l b) : b.length = l.len := h.fit.1.trans (Str.length_opt l)
theorem Mt.eq {l b} (h : Mt τ l b) (s : l.solid = true) : b = l.bytes τ := Fit.some.1 (Str.opt_solid s ▸ h.fit)
theorem Mt.of {l : Str} (h : l.below τ.length = true) (s : l.solid = true) : Mt τ l (l.bytes τ) :=
  ⟨h, Str.opt_solid s ▸ Fit.some.2 rfl⟩
theorem Mt.nil : Mt τ [] [] := ⟨rfl, rfl, fun _ _ e => by simp at e⟩
theorem Mt.junk {b : Bytes} {n} (h : b.length = n) : Mt τ [.junk n] b :=
  ⟨rfl, by subst h; simp only [Str.opt_cons, Str.opt_nil, List.append_nil]; rw [opt_junk _ fun _ => rfl]; exact Fit.none⟩

theorem Str.below_append {k} : ∀ {a b : Str}, (a ++ b).below k = (a.below k && b.below k)
  | [], _ => rfl
  | p :: r, _ => by cases p <;> simp [below, below_append, Bool.and_assoc]
theorem Str.below_take {k} : ∀ {l : Str} (n), l.below k = true → (l.take n).below k = true
  | [], _, _ => rfl
  | p :: r, n, h => by
    rw [take]; cases Nat.ble p.len n <;> cases p <;> simp_all [below, Piece.take, below_take]
theorem Str.below_drop {k} : ∀ {l : Str} (n), l.below k = true → (l.drop n).below k = true
  | [], _, _ => rfl
  | p :: r, n, h => by
    rw [drop]; cases Nat.ble p.len n <;> cases p <;> simp_all [below, Piece.drop, below_drop]
theorem Str.below_push {k} {p : Piece} {r : Str} (h : Str.below k (p :: r) = true) : (Str.push p r).below k = true := by
  unfold push
  cases Nat.beq p.len 0
  case true => cases p <;> simp_all [below]
  simp only [Bool.cond_false]
  split
  any_goals simp_all [below]
  · split <;> simp_all [below]
  all_goals cases p <;> simp_all [below]
theorem Str.below_norm {k} : ∀ {l : Str}, l.below k = true → l.norm.below k = true
  | [], _ => rfl
  | p :: r, h => below_push (by cases p <;> simp_all [below, below_norm])

theorem Mt.append {l l' b b'} (h : Mt τ l b) (k : Mt τ l' b') : Mt τ (l ++ l') (b ++ b') :=
  ⟨by simp [Str.below_append, h.below, k.below], Str.opt_append .. ▸ h.fit.append k.fit⟩
theorem Mt.take {l b} (h : Mt τ l b) (n) : Mt τ (l.take n) (b.take n) := ⟨Str.below_take n h.below, Str.opt_take .. ▸ h.fit.take n⟩
theorem Mt.drop {l b} (h : Mt τ l b) (n) : Mt τ (l.drop n) (b.drop n) := ⟨Str.below_drop n h.below, Str.opt_drop .. ▸ h.fit.drop n⟩
theorem Mt.part {l b} (h : Mt τ l b) (o n) : Mt τ (l.part o n) ((b.drop o).take n) := (h.drop o).take n
theorem Mt.norm {l b} (h : Mt τ l b) : Mt τ l.norm b := ⟨Str.below_norm h.below, Str.opt_norm l ▸ h.fit⟩

theorem Mt.seg {a n : Nat} (h : a < τ.length) (hn : (τ.getD a []).length = n) : Mt τ [.seg ⟨a, 0, n⟩] (τ.getD a []) := by
  refine ⟨by simp [Str.below, h], by simpa [Piece.len] using hn, fun i x e => ?_⟩
  simp only [Str.opt_cons, Str.opt_nil, List.append_nil, Piece.opt, List.getElem?_map, Option.map_eq_some_iff, Piece.byte, Piece.len] at e
  obtain ⟨j, hj, e⟩ := e
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  simp only [List.length_range, List.getElem_range] at hi e
  rw [← Option.some.inj e, Nat.zero_add, List.getD_eq_getElem?_getD (l := τ.getD a []), List.getElem?_eq_getElem (by omega)]; rfl

theorem Mt.const (v n : Nat) : Mt τ [.const v n] ((List.range n).map fun i => BitVec.ofNat 8 (v >>> (8 * i))) :=
  ⟨rfl, by
    have : Str.opt τ [.const v n] = ((List.range n).map fun i => BitVec.ofNat 8 (v >>> (8 * i))).map some := by
      simp [Piece.opt, Piece.len, Piece.byte]
    exact this ▸ Fit.some.2 rfl⟩

def Mts (τ : List Bytes) : List Str → List Bytes → Prop
  | [], [] => True
  | l :: r, b :: c => Mt τ l b ∧ Mts τ r c
  | _, _ => False

theorem Mts.mono : ∀ {l b}, Mts τ l b → ∀ ρ, Mts (τ ++ ρ) l b
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, ρ => ⟨h.1.mono ρ, h.2.mono ρ⟩

end PQ.Top
