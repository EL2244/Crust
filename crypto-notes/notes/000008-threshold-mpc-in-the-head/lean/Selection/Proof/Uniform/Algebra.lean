import Faest.Proof.AvgReg
import Faest.Proof.ProbBasic
import Selection.Proof.Mqom.Field
import Selection.Proof.Uniform.Defs
/-! The base field, uniform points and systems, and the map that packs entries. -/
namespace Selection.Mqom.Uniform
open Faest Faest.Enum
open Faest.Prog hiding pure bind
variable {P : Params} {α β : Type}

/-- A map is regular if each translation of the target comes from an injection of the source. -/
theorem reg_of_shifts [Enum α] [Enum β] [Nonempty α] [Nonempty β] {f : α → β} (add : β → β → β)
    (hadd : ∀ b d d', add b d = add b d' → d = d')
    (h : ∀ d, ∃ sh : α → α, (∀ a a', sh a = sh a' → a = a') ∧ ∀ a, f (sh a) = add (f a) d) : Reg f := fun g => by
  have e d : avg (fun a => g (f a)) = avg fun a => g (add (f a) d) := by
    obtain ⟨sh, hi, hf⟩ := h d
    rw [← avg_inj sh hi]; simp only [hf]
  rw [← avg_const (α := β) (avg _), avg_congr e, avg_comm]
  exact (avg_congr fun a => avg_inj _ (hadd _) g).trans (avg_const _)

theorem sameLaw_of_reg [Enum α] [Enum β] {p : Prog Sig.empty α} {q : Prog Sig.empty β} (hp : IsUnif p) (hq : IsUnif q)
    {f : α → β} (hf : Reg f) : SameLaw (p.bind fun a => .pure (f a)) q := fun g => by
  rw [expect_bind, hp, hq, ← hf g]; rfl

theorem isUnif_map [Enum α] [Enum β] {p : Prog Sig.empty α} (hp : IsUnif p) {f : α → β} (hf : Reg f) :
    IsUnif (p.bind fun a => .pure (f a)) := fun g => by
  rw [expect_bind, hp, ← hf g]; rfl

/-! ## Enumerations -/

instance enumBase : Enum (Base P) := ⟨(elems : List (BitVec P.base)).map Base.mk,
  nodup_map_of_inj nodup fun _ _ h => by cases h; rfl, fun a => List.mem_map.2 ⟨a.val, complete _, rfl⟩⟩
instance enumL : Enum (L P) := ⟨(elems : List (BitVec P.b)).map L.mk,
  nodup_map_of_inj nodup fun _ _ h => by cases h; rfl, fun a => List.mem_map.2 ⟨a.val, complete _, rfl⟩⟩
instance enumSystem : Enum (System P) :=
  ⟨(elems : List (Vector (Vector (Point P) P.n) P.n × Vector (Point P) P.n)).map fun p => ⟨p.1, p.2⟩,
    nodup_map_of_inj nodup fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl,
    fun a => List.mem_map.2 ⟨(a.A, a.b), complete _, rfl⟩⟩

instance : Nonempty (Base P) := ⟨0⟩
instance : Nonempty (System P) := ⟨⟨0, 0⟩⟩

theorem card_Base : card (Base P) = 2 ^ P.base := (List.length_map _).trans (card_bitVec _)
theorem card_L : card (L P) = 2 ^ P.b := (List.length_map _).trans (card_bitVec _)
theorem card_vector_of [Enum α] {c : Nat} (h : card α = c) (m : Nat) : card (Vector α m) = c ^ m := h ▸ card_vector m
theorem card_point : card (Point P) = 2 ^ (128 + P.tail) :=
  (card_vector_of card_Base P.n).trans (by cases P <;> decide +kernel)

theorem isUnif_point : IsUnif (point : Prog Sig.empty (Point P)) :=
  (isUnif_map (isUnif_bits _) (Reg.of_bij (e := Base.mk) (fun _ _ h => by cases h; rfl) fun b => ⟨b.val, rfl⟩)).vec P.n

theorem isUnif_system : IsUnif (system : Prog Sig.empty (System P)) := fun g => by
  have := Reg.of_bij (e := fun p : Vector (Vector (Point P) P.n) P.n × Vector (Point P) P.n => (⟨p.1, p.2⟩ : System P))
    (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl) (fun a => ⟨(a.A, a.b), rfl⟩) g
  rw [← this, avg_prod, ← ((isUnif_point.vec P.n).vec P.n) _]
  refine (expect_bind _ _ _).trans (congrArg _ (funext fun A => ?_))
  rw [← isUnif_point.vec P.n]
  exact expect_bind _ _ _

theorem isUnif_block : IsUnif (block : Prog Sig.empty K) := isUnif_map (isUnif_bits 128) Reg.gf_mk

/-! ## The embedding of the small field -/

def up (a : Base P) : L P := lift a.val

theorem up_add (a b : Base P) : (up (a + b) : L P) = up a + up b := lift_xor _ _
theorem up_mul (a b : Base P) : (up (a * b) : L P) = up a * up b := (lift_mul _ _).symm
theorem up_zero : (up 0 : L P) = 0 := by cases P <;> decide
theorem up_inj {a b : Base P} (h : (up a : L P) = up b) : a = b := by
  have : ∀ x y : BitVec P.base, (lift x : L P) = lift y → x = y := by cases P <;> decide +kernel
  exact congrArg Base.mk (this _ _ h)
theorem up_sum (l : List α) (f : α → Base P) : (up (l.map f).sum : L P) = (l.map fun a => up (f a)).sum := by
  induction l with
  | nil => exact up_zero
  | cons a l ih => simp only [List.map_cons, List.sum_cons, up_add, ih]

theorem Base.add_self (a : Base P) : a + a = 0 := up_inj (by rw [up_add, up_zero, L.add_self])
theorem Base.add_zero (a : Base P) : a + 0 = a := up_inj (by rw [up_add, up_zero, L.add_zero])
theorem Base.add_left_cancel {a b c : Base P} (h : a + b = a + c) : b = c := by
  have := congrArg (up) h
  simp only [up_add] at this; exact up_inj (by grind)
theorem Base.add_right_cancel {a b c : Base P} (h : a + c = b + c) : a = b := by
  have := congrArg (up) h
  simp only [up_add] at this; exact up_inj (by grind)
theorem Base.exists_mul {a : Base P} (h : a ≠ 0) (d : Base P) : ∃ r, r * a = d := by
  have : ∀ x y : BitVec P.base, x ≠ 0 → ∃ r : BitVec P.base, (⟨r⟩ * ⟨x⟩ : Base P) = ⟨y⟩ := by
    cases P <;> decide +kernel
  obtain ⟨r, hr⟩ := this a.val d.val fun e => h (congrArg Base.mk e)
  exact ⟨_, hr⟩

/-! ## Packing -/

theorem packed_add (i : Nat) (f g : Fin P.n → Base P) : (packed i fun e => f e + g e : L P) = packed i f + packed i g := by
  simp only [packed, ← sum_map_add]; congr 2; funext k
  rw [← L.add_mul]; refine congrArg (· * _) ?_
  split
  · exact up_add ..
  · exact (L.add_self _).symm

theorem packed_mul (i : Nat) (a : Base P) (f : Fin P.n → Base P) : (packed i fun e => a * f e : L P) = up a * packed i f := by
  simp only [packed, ← sum_map_mul]; congr 2; funext k
  rw [← L.mul_assoc]; refine congrArg (· * _) ?_
  split
  · exact up_mul ..
  · exact (L.mul_zero _).symm

theorem packed_mul' (i : Nat) (a : Base P) (f : Fin P.n → Base P) : (packed i fun e => f e * a : L P) = packed i f * up a := by
  rw [L.mul_comm, ← packed_mul]; congr 1; funext e; exact up_inj (by simp only [up_mul, L.mul_comm])

theorem packed_zero (i : Nat) : (packed i fun _ => 0 : L P) = 0 := by
  have := packed_add (P := P) i (fun _ => 0) fun _ => 0
  rwa [L.add_self, Base.add_self] at this

theorem packed_sum (i : Nat) (l : List α) (f : α → Fin P.n → Base P) :
    (packed i fun e => (l.map (f · e)).sum : L P) = (l.map fun a => packed i (f a)).sum := by
  induction l with
  | nil => exact packed_zero i
  | cons a l ih => simp only [List.map_cons, List.sum_cons, packed_add, ih]

theorem bit_sum {l : List Nat} (hl : l.Nodup) (t : Nat → L P) (j : Nat) {k : Nat}
    (h : ∀ k' ∈ l, k' ≠ k → (t k').val.getLsbD j = false) :
    (l.map t).sum.val.getLsbD j = (decide (k ∈ l) && (t k).val.getLsbD j) := by
  induction l with
  | nil => simp [show ([] : List (L P)).sum = 0 from rfl]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.sum_cons, L.val_add, BitVec.getLsbD_xor, ih hl fun k' hk' => h k' (.tail _ hk')]
    by_cases e : a = k
    · subst e; simp [ha]
    · simp [h a (.head _) e, Ne.symm e]

theorem independent_bits (hμ : P.mu = 16)
    (H : ∀ x : BitVec P.base, ∀ k < 16, ∀ j < 16, (lift x * basis k : L P).val.getLsbD j = (x != 0 && j == k))
    (g : Nat → BitVec P.base) (h : ((List.range P.mu).map fun k => (lift (g k) * basis k : L P)).sum = 0) {k : Nat}
    (hk : k < P.mu) : g k = 0 := by
  rw [hμ] at h hk
  have := bit_sum List.nodup_range (fun k => (lift (g k) * basis k : L P)) k (k := k) fun k' hk' hn => by
    rw [H _ _ (List.mem_range.1 hk') _ hk]; simp [Ne.symm hn]
  rw [h, H _ _ hk _ hk] at this
  simpa [hk] using this

theorem independent (g : Nat → BitVec P.base)
    (h : ((List.range P.mu).map fun k => (lift (g k) * basis k : L P)).sum = 0) {k : Nat} (hk : k < P.mu) : g k = 0 := by
  cases P with
  | fast =>
    have : ∀ a b : BitVec Params.fast.base, (lift a * ⟨1⟩ + (lift b * ⟨2⟩ + 0) : L .fast) = 0 → a = 0 ∧ b = 0 := by decide +kernel
    obtain ⟨h0, h1⟩ := this _ _ h
    match k, hk with
    | 0, _ => exact h0
    | 1, _ => exact h1
  | short =>
    let u (a b : BitVec Params.short.base) : L .short := lift a * ⟨1⟩ + lift b * ⟨2⟩
    let v (a b : BitVec Params.short.base) : L .short := lift a * ⟨0x100⟩ + (lift b * ⟨0x200⟩ + 0)
    have H : ∀ a b, L.hi (u a b).val = 0 ∧ L.lo (v a b).val = 0 ∧ (L.lo (u a b).val = 0 → a = 0 ∧ b = 0) ∧
      (L.hi (v a b).val = 0 → a = 0 ∧ b = 0) := by decide +kernel
    have key a b c d (e : u a b + v c d = 0) : (a = 0 ∧ b = 0) ∧ c = 0 ∧ d = 0 := by
      have e : u a b = v c d := by grind
      exact ⟨(H a b).2.2.1 (e ▸ (H c d).2.1), (H c d).2.2.2 (e ▸ (H a b).1)⟩
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := key _ _ _ _ ((L.add_assoc ..).trans h)
    match k, hk with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
  | shorterCt => exact independent_bits rfl (by decide +kernel) g h hk
  | shorterOt => exact independent_bits rfl (by decide +kernel) g h hk

theorem eq_zero_of_packed {i : Nat} {f : Fin P.n → Base P} (h : (packed i f : L P) = 0) {k : Nat} (hk : k < P.mu)
    (hn : i * P.mu + k < P.n) : f ⟨_, hn⟩ = 0 := by
  have := independent (fun k => if h : i * P.mu + k < P.n then (f ⟨_, h⟩).val else 0) (by
    rw [← h, packed]; congr 2; funext k; congr 1
    split
    · rfl
    · exact up_zero) hk
  rw [dite_eq_left hn] at this
  exact congrArg Base.mk this

theorem packInjective : PackInjective := fun P y y' h => by
  refine Vector.ext fun e he => ?_
  have hμ : 0 < P.mu := by cases P <;> decide
  have hm : P.n = P.mu * P.m := by cases P <;> decide
  have hi : e / P.mu < P.m := Nat.div_lt_of_lt_mul (hm ▸ he)
  have h1 := congrArg (·[e / P.mu]) h
  simp only [packAll, Vector.getElem_ofFn] at h1
  have h2 := eq_zero_of_packed (P := P) (f := fun c => y[c] + y'[c]) (by rw [packed_add, h1, L.add_self])
    (Nat.mod_lt e hμ) (by rwa [Nat.div_add_mod'])
  simp only [Nat.div_add_mod', Fin.getElem_fin] at h2
  exact Base.add_right_cancel (h2.trans (Base.add_self _).symm)

theorem packAll_onto (z : Vector (L P) P.m) : ∃ y, packAll P y = z :=
  surj_of_inj_card (by rw [card_point, card_vector, card_L]; cases P <;> decide +kernel) (packInjective P) z

/-! ## Points from two blocks -/

theorem unpack_bit (w : Vector K 2) (c : Nat) (hc : c < P.n) (k : Nat) (hk : k < P.base) :
    (unpack (P := P) w)[c].val.getLsbD k =
      (if P.base * c < 128 then w[0] else w[1]).val.getLsbD (P.base * c % 128 + k) := by
  simp [unpack, hk]

theorem unpack_add (w r : Vector K 2) : unpack (P := P) (w + r) = unpack w + unpack r := by
  refine Vector.ext fun c hc => ?_
  simp only [unpack, Vector.getElem_add, Vector.getElem_ofFn]
  split <;> exact congrArg Base.mk (extract_xor ..)

theorem positions (c k : Nat) (hc : c < P.n) (hk : k < P.base) : let i := P.base * c % 128 + k
    i < 128 ∧ i % P.base = k ∧ (P.base * c < 128 → i / P.base = c) ∧ (¬P.base * c < 128 → (128 + i) / P.base = c) := by
  revert hc hk
  rcases sizes (P := P) with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> rw [a, b] <;> omega

theorem unpack_onto (d : Point P) : ∃ r, unpack r = d := by
  refine ⟨#v[d.head, ⟨bvOfFn 128 fun i => (d.getD ((128 + i) / P.base) 0).val.getLsbD (i % P.base)⟩],
    Vector.ext fun c hc => congrArg Base.mk (bv_ext fun k hk => (unpack_bit _ c hc k hk).trans ?_)⟩
  obtain ⟨h1, h2, h3, h4⟩ := positions c k hc hk
  split
  · show d.head.val.getLsbD _ = _
    rw [Point.head, getLsbD_bvOfFn, h2, h3 ‹_›]; simp [Vector.getD, h1, hc]
  · show (bvOfFn ..).getLsbD _ = _
    rw [getLsbD_bvOfFn, h2, h4 ‹_›]; simp [Vector.getD, h1, hc]

theorem reg_unpack : Reg (unpack (P := P)) := by
  refine reg_of_shifts (· + ·) (fun b d d' h => Vector.ext fun i hi => Base.add_left_cancel (a := b[i])
    (by simpa using congrArg (·[i]) h)) fun d => ?_
  obtain ⟨r, rfl⟩ := unpack_onto d
  refine ⟨(· + r), fun a a' h => Vector.ext fun i hi => ?_, fun a => unpack_add a r⟩
  have := congrArg (·[i]) h
  simp only [Vector.getElem_add] at this; grind

theorem head_positions (i : Nat) (hi : i < 128) : i / P.base < P.n ∧ i % P.base < P.base ∧
    P.base * (i / P.base) < 128 ∧ P.base * (i / P.base) % 128 + i % P.base = i := by
  rcases sizes (P := P) with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> rw [a, b] <;> omega

theorem head_unpack (w : Vector K 2) : (unpack (P := P) w).head = w[0] := GF.ext <| bv_ext fun i hi => by
  obtain ⟨h1, h2, h3, h4⟩ := head_positions (P := P) i hi
  have := unpack_bit (P := P) w _ h1 _ h2
  rw [ite_eq_left h3, h4] at this
  rw [Point.head, getLsbD_bvOfFn, ← this]
  simp [Vector.getD, hi, h1]

theorem pointUniform : PointUniform := fun _ =>
  ⟨sameLaw_of_reg (isUnif_block.vec 2) isUnif_point reg_unpack, head_unpack⟩

end Selection.Mqom.Uniform
