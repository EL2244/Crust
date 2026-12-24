import Proof.Top.Sponge
import Proof.Top.CheckSound
import Proof.Lanes.Use
/-! # The rules for the Keccak routines are sound -/
namespace PQ.Top
open Isa (W bytesOf)
open Isa.Sym PQ.Keccak
open Spec.Keccak (little lanes permute absorbBlock State)
open Math.Dsa (eq_of_little)
variable [Perm]

def b8 (w : W) : Bytes := word w.toNat
omit [Perm] in
theorem stateBytes_eq (a : State) : stateBytes a = ((List.range 25).map fun i => b8 (a.getD i 0)).flatten := rfl

omit [Perm] in
@[simp] theorem length_b8 (w : W) : (b8 w).length = 8 := by simp [b8, word]
omit [Perm] in
theorem little_b8 (w : W) : little (b8 w) = w.toNat := little_of_word w.isLt

omit [Perm] in
theorem length_flatten8 {l : List Bytes} (h : ∀ x ∈ l, x.length = 8) : l.flatten.length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a r ih => simp [h a (by simp), ih fun x hx => h x (by simp [hx])]; omega

omit [Perm] in
theorem part_flatten8 : ∀ {l : List Bytes} (_ : ∀ x ∈ l, x.length = 8) (i : Nat), (l.flatten.drop (8 * i)).take 8 = l.getD i []
  | [], _, _ => by simp
  | a :: r, h, 0 => by simp [h a (by simp)]
  | a :: r, h, i + 1 => by
    have := h a (by simp)
    rw [List.flatten_cons, List.drop_append, List.drop_of_length_le (by omega), show 8 * (i + 1) - a.length = 8 * i by omega,
      List.nil_append, part_flatten8 (fun x hx => h x (by simp [hx]))]; rfl

omit [Perm] in
@[simp] theorem length_stateBytes (a : State) : (stateBytes a).length = 200 := by
  rw [stateBytes_eq, length_flatten8 (by simp)]; simp

omit [Perm] in
/-- The lanes of words, followed by zeros. -/
theorem lanes_words (f : Nat → W) {r : Nat} (k : Nat) :
    lanes (((List.range r).map fun i => b8 (f i)).flatten ++ List.replicate (8 * k) 0) =
      (List.range 25).map fun i => if i < r then f i else 0 := by
  have z : List.replicate (8 * k) (0 : Spec.Byte) = (List.replicate k (b8 0)).flatten := by
    rw [show b8 0 = List.replicate 8 0 by decide, List.flatten_replicate_replicate, Nat.mul_comm]
  rw [z, ← List.flatten_append]
  refine List.map_congr_left fun i _ => ?_
  rw [part_flatten8 fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; simp
    · rw [List.eq_of_mem_replicate hx]; simp]
  by_cases c : i < r
  · simp [c, List.getElem?_append_left, little_b8]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.getElem?_replicate, ite_eq_right c]
    split <;> rfl

omit [Perm] in
theorem lanes_stateBytes {a : State} (h : a.length = 25) : lanes (stateBytes a) = a := by
  have := lanes_words (a.getD · 0) (r := 25) 0
  simp only [Nat.mul_zero, List.replicate_zero, List.append_nil] at this
  rw [stateBytes_eq, this]
  exact List.ext_getElem (by simp [h]) fun i h1 h2 => by simp [h ▸ h2, h2]

theorem length_permute (a : State) : (permute a).length = 25 := by
  simp [permute, Spec.Keccak.roundConstants, Perm.length]
omit [Perm] in
theorem length_lanes (b : Bytes) : (lanes b).length = 25 := by simp [lanes]
theorem length_repeat {a : State} (h : a.length = 25) : ∀ n, (Nat.repeat permute n a).length = 25
  | 0 => h
  | _ + 1 => length_permute _

theorem length_foldl {a : State} (h : a.length = 25) : ∀ l : List W, (l.foldl Perm.round a).length = 25
  | [] => h
  | _ :: r => length_foldl (Perm.length ..) r
omit [Perm] in
theorem length_rotated {a : State} (h : a.length = 25) (f r) : (rotated f r a).length = 25 := by unfold rotated; split <;> simp [h]
theorem length_rounds {a : State} (h : a.length = 25) (r r') : (rounds r r' a).length = 25 :=
  length_rotated (length_foldl (length_rotated h ..) _) ..

omit [Perm] in
theorem rotated_back {a : State} (h : a.length = 25) (r) : rotated BitVec.rotateLeft r (rotated BitVec.rotateRight r a) = a := by
  unfold rotated; split
  · rfl
  · refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
    have : i < 25 := h ▸ h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this,
      Option.map_some, Option.getD_some, List.getElem?_eq_getElem h2]
    generalize owed[i]?.getD 0 = k
    refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
    have := Nat.mod_lt k (by decide : 0 < 64)
    simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, Bool.cond_eq_ite, decide_eq_true_eq]
    repeat' split
    all_goals first | omega | (simp only [hj, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; congr 1; omega) | skip
    all_goals (rw [decide_eq_true (by omega)]; simp only [hj, decide_true, Bool.true_and]; congr 1; omega)

theorem rounds_join {a : State} (h : a.length = 25) {r r'} (le : r ≤ r') : rounds r r' (rounds 0 r a) = rounds 0 r' a := by
  simp only [rounds]
  rw [rotated_back (length_foldl (length_rotated h ..) _), ← List.foldl_append, List.drop_zero, List.drop_zero]
  congr 2
  conv => rhs; rw [← List.take_append_drop r (List.take r' _), List.take_take, Nat.min_eq_left le]

theorem rounds_all (a : State) : rounds 0 24 a = permute a := by
  simp only [rounds, rotated, true_or, or_true, ite_true, List.drop_zero, permute]; rfl

attribute [local irreducible] permute

def Num.val (τ : List Bytes) (n : Num) : Nat := n.c + (n.ghost.map fun g => (τ.getD g []).length).getD 0

def KN.val (τ : List Bytes) : KN → State
  | .perm a b => absorbBlock (lanes (a.bytes τ)) (b.bytes τ)
  | .after k n => Nat.repeat permute (n.val τ) (lanes (τ.getD k []))
  | .part a b r => rounds 0 r (List.zipWith (· ^^^ ·) (lanes (a.bytes τ)) (lanes (b.bytes τ)))

variable {X : Type} {τ ρ : List Bytes}

omit [Perm] in
theorem Num.le {n : Num} {k k'} (h : k ≤ k') (b : n.below k = true) : n.below k' = true := by
  obtain ⟨_ | g, _⟩ := n <;> simp_all [below]; omega
omit [Perm] in
theorem Num.mono {n : Num} (ρ) (b : n.below τ.length = true) : n.val (τ ++ ρ) = n.val τ := by
  obtain ⟨_ | g, _⟩ := n
  · rfl
  · simp only [val, Option.map_some, getD_old (show g < τ.length by simpa [below] using b)]

theorem KN.length (n : KN) : (n.val τ).length = 25 := by
  cases n
  · rw [val, absorbBlock]; exact length_permute _
  · rw [val]; exact length_repeat (length_lanes _) _
  · rw [val]; exact length_rounds (by simp [length_lanes]) ..

/-- The terms of a scheme, extended by Keccak states. -/
def Sem.sponge (D : Sem X) : Sem (KN ⊕ X) where
  below | .inl n => n.below | .inr x => D.below x
  Sat | .inl n, τ, b => b = stateBytes (n.val τ) | .inr x, τ, b => D.Sat x τ b
  le {n _ _} h b := by
    rcases n with (_ | _ | _) | x
    · simp only [KN.below, Bool.and_eq_true] at b ⊢; exact ⟨Str.below_le h b.1, Str.below_le h b.2⟩
    · simp only [KN.below, Bool.and_eq_true, Nat.blt_eq] at b ⊢; exact ⟨by omega, Num.le h b.2⟩
    · simp only [KN.below, Bool.and_eq_true] at b ⊢; exact ⟨Str.below_le h b.1, Str.below_le h b.2⟩
    · exact D.le h b
  mono {n _} ρ _ b := by
    rcases n with (_ | _ | _) | x
    · simp only [KN.below, Bool.and_eq_true] at b; simp only [KN.val, Str.bytes_mono b.1, Str.bytes_mono b.2]
    · simp only [KN.below, Bool.and_eq_true, Nat.blt_eq] at b; simp only [KN.val, Num.mono ρ b.2, getD_old b.1]
    · simp only [KN.below, Bool.and_eq_true] at b; simp only [KN.val, Str.bytes_mono b.1, Str.bytes_mono b.2]
    · exact D.mono ρ _ b

variable [DecidableEq X] {D : Sem X} {S : St (KN ⊕ X)}

theorem Inv.state (h : Inv D.sponge τ S) {n : KN} (b : n.below τ.length = true) :
    ∃ ρ, Inv D.sponge (τ ++ ρ) (S.state n).2 ∧ Mt (τ ++ ρ) (S.state n).1 (stateBytes (n.val τ)) :=
  have ok : Entry.Ok D.sponge τ (stateBytes (n.val τ)) ⟨.ext (.inl n), none⟩ := ⟨b, rfl, nofun⟩
  let ⟨ρ, a, b, c⟩ := h.internAfter ok fun _ e => e
  ⟨ρ, a, c ▸ Mt.seg b (c ▸ length_stateBytes _)⟩

/-- The string is an atom, and the atom is the state. -/
def Whole (τ : List Bytes) (s : Str) (x : State) : Prop := ∃ k, s = atom k 200 ∧ k < τ.length ∧ τ.getD k [] = stateBytes x

omit [Perm] [DecidableEq X] in
theorem Whole.mt {s x} (h : Whole τ s x) : Mt τ s (stateBytes x) := by
  obtain ⟨k, rfl, l, e⟩ := h; exact e ▸ Mt.seg l (by rw [e]; simp)

theorem Inv.whole (h : Inv D.sponge τ S) {n : KN} (b : n.below τ.length = true) :
    ∃ ρ, Inv D.sponge (τ ++ ρ) (S.state n).2 ∧ Whole (τ ++ ρ) (S.state n).1 (n.val τ) :=
  have ok : Entry.Ok D.sponge τ (stateBytes (n.val τ)) ⟨.ext (.inl n), none⟩ := ⟨b, rfl, nofun⟩
  let ⟨ρ, a, l, e⟩ := h.internAfter ok fun _ e => e; ⟨ρ, a, _, rfl, l, e⟩

omit [Perm] in
theorem bytes_nothing : nothing.bytes τ = List.replicate 200 0 := by
  rw [nothing, ← (Mt.const 0 200).eq rfl]; decide +kernel

omit [Perm] in
theorem lanes_zero : lanes (List.replicate 200 0) = List.replicate 25 0 := by decide +kernel

omit [Perm] in
theorem xor_zero {a : State} (h : a.length = 25) : List.zipWith (· ^^^ ·) a (List.replicate 25 0) = a :=
  List.ext_getElem (by simp [h]) fun i _ _ => by rw [List.getElem_zipWith, List.getElem_replicate]; simp
omit [Perm] in
theorem zero_xor {a : State} (h : a.length = 25) : List.zipWith (· ^^^ ·) (List.replicate 25 0) a = a :=
  List.ext_getElem (by simp [h]) fun i _ _ => by rw [List.getElem_zipWith, List.getElem_replicate]; simp

theorem perm_nothing (a : Str) : (KN.perm a nothing).val τ = permute (lanes (a.bytes τ)) := by
  rw [KN.val, bytes_nothing, absorbBlock, lanes_zero, xor_zero (length_lanes _)]

omit [DecidableEq X] in
theorem Inv.squeezeOn (h : Inv D.sponge τ S) {a : Str} (b : a.below τ.length = true) :
    (squeezeOn S a).below τ.length = true ∧ (squeezeOn S a).val τ = permute (lanes (a.bytes τ)) := by
  have plain : (KN.perm a nothing).below τ.length = true ∧ _ := ⟨by simp [KN.below, b, nothing, Str.below], perm_nothing (τ := τ) a⟩
  unfold Top.squeezeOn
  split
  · split
    · rename_i k _ k' n e
      obtain ⟨l, bl, s⟩ := h.ext e
      have s : τ.getD k [] = stateBytes _ := s
      rw [← (Mt.seg l (by rw [s]; simp)).eq rfl, s, lanes_stateBytes (KN.length _)]
      exact ⟨bl, by simp only [KN.val, Num.val, Nat.add_right_comm n.c 1, Nat.repeat]⟩
    · rename_i k _ _ _ e
      obtain ⟨l, _, s⟩ := h.ext e
      have s : τ.getD k [] = stateBytes _ := s
      rw [← (Mt.seg l (by rw [s]; simp)).eq rfl]
      exact ⟨by simpa [KN.below, Num.below] using l, rfl⟩
    · exact plain
  · exact plain

omit [Perm] in
theorem lanes_pad (b : Bytes) (k : Nat) : lanes (b ++ List.replicate k 0) = lanes b := by
  have zero : ∀ k, little (List.replicate k 0) = 0 := fun k => by induction k <;> simp_all [little, List.replicate_succ]
  have key : ∀ (n : Nat) (b : Bytes) k, little ((b ++ List.replicate k 0).take n) = little (b.take n) := by
    intro n b k
    induction b generalizing n with
    | nil => rw [List.nil_append, List.take_replicate, zero, List.take_nil]; rfl
    | cons x r ih => cases n <;> simp_all [little]
  refine List.map_congr_left fun i _ => ?_
  rw [List.drop_append, List.drop_replicate, key]

theorem Inv.absorb' (h : Inv D.sponge τ S) {a b : Str} {x : State} {y : Bytes} (hx : x.length = 25) (ha : Mt τ a (stateBytes x)) (hb : Mt τ b y) :
    ∃ ρ, Inv D.sponge (τ ++ ρ) (S.absorb a b).2 ∧ Mt (τ ++ ρ) (S.absorb a b).1 (stateBytes (absorbBlock x y)) ∧
      (a.solid = true → (b ++ [Piece.const 0 (200 - b.len)]).norm.solid = true → Whole (τ ++ ρ) (S.absorb a b).1 (absorbBlock x y)) := by
  have z : Mt τ [.const 0 (200 - b.len)] (List.replicate (200 - b.len) 0) := by
    simpa [List.map_const'] using Mt.const (τ := τ) 0 (200 - b.len)
  have hb' := (hb.append z).norm
  unfold St.absorb
  generalize (b ++ [Piece.const 0 (200 - b.len)]).norm = c at *
  dsimp only
  split
  · rename_i s
    simp only [Bool.and_eq_true] at s
    have ea : lanes (a.bytes τ) = x := by rw [← ha.eq s.1, lanes_stateBytes hx]
    have ec : lanes (c.bytes τ) = lanes y := by rw [← hb'.eq s.2, lanes_pad]
    suffices k : ∀ n : KN, n.below τ.length = true ∧ n.val τ = absorbBlock x y → ∃ ρ, Inv D.sponge (τ ++ ρ) (S.state n).2 ∧
        Whole (τ ++ ρ) (S.state n).1 (absorbBlock x y) by
      refine (k _ ?_).imp fun ρ h => ⟨h.1, h.2.mt, fun _ _ => h.2⟩
      split
      · subst c
        rw [absorbBlock, ← ec, bytes_nothing, lanes_zero, xor_zero hx, ← ea]; exact h.squeezeOn ha.below
      · split
        · subst a
          rw [perm_nothing, absorbBlock, ← ea, bytes_nothing, lanes_zero, zero_xor (length_lanes _), ec]
          exact ⟨by simp [KN.below, hb'.below, nothing, Str.below], rfl⟩
        · exact ⟨by simp [KN.below, ha.below, hb'.below], by rw [KN.val, ea, absorbBlock, ec]; rfl⟩
    exact fun n k => k.2 ▸ h.whole k.1
  · exact ⟨[], by simpa using h, Mt.junk (length_stateBytes _), fun p q => by simp_all⟩

theorem Inv.absorb (h : Inv D.sponge τ S) {a b : Str} {x : State} {y : Bytes} (hx : x.length = 25) (ha : Mt τ a (stateBytes x)) (hb : Mt τ b y) :
    ∃ ρ, Inv D.sponge (τ ++ ρ) (S.absorb a b).2 ∧ Mt (τ ++ ρ) (S.absorb a b).1 (stateBytes (absorbBlock x y)) :=
  (h.absorb' hx ha hb).imp fun _ k => ⟨k.1, k.2.1⟩

theorem Inv.chain : ∀ {l : List Str} {y : List Bytes} {S : St (KN ⊕ X)} {τ a x}, Inv D.sponge τ S → x.length = 25 → Mt τ a (stateBytes x) →
    Mts τ l y → ∃ ρ, Inv D.sponge (τ ++ ρ) (S.chain a l).2 ∧
      ∀ b ≤ y.length, Mt (τ ++ ρ) ((a :: (S.chain a l).1).getD b []) (stateBytes ((y.take b).foldl absorbBlock x))
  | [], [], _, _, _, _, h, _, ha, _ => ⟨[], by simpa [St.chain] using h, fun b hb => by
      obtain rfl : b = 0 := by simpa using hb
      simpa using ha⟩
  | b :: r, y :: t, S, τ, a, x, h, hx, ha, m => by
    obtain ⟨ρ, h1, m1⟩ := h.absorb hx ha m.1
    obtain ⟨ρ', h2, m2⟩ := h1.chain (length_permute _) m1 (m.2.mono ρ)
    rw [List.append_assoc] at h2 m2
    refine ⟨_, h2, fun j hj => ?_⟩
    cases j with
    | zero => exact ha.mono _
    | succ j => exact m2 j (by simpa using hj)

/-! ## Words -/

def Ws (τ : List Bytes) (x : Trie Str) (w : List W) : Prop := ∀ j, Mt τ (wordAt x j) (b8 (w.getD j 0))

omit [Perm] in
theorem Mt.zero8 : Mt τ [.const 0 8] (b8 0) := Mt.const 0 8

omit [Perm] in
theorem chop_ok : ∀ (n : Nat) {l : Str} {b : Bytes}, Mt τ l b → ∀ j, j < n → Mt τ ((chop n l).getD j []) ((b.drop (8 * j)).take 8)
  | n + 1, _, _, m, 0, _ => (m.take 8).norm
  | n + 1, _, b, m, j + 1, h => by
    have := chop_ok n (m.drop 8) j (by omega)
    rwa [List.drop_drop, show 8 + 8 * j = 8 * (j + 1) by omega] at this

omit [Perm] in
theorem length_chop : ∀ (n : Nat) (l : Str), (chop n l).length = n
  | 0, _ => rfl
  | n + 1, _ => by simp [chop, length_chop n]

omit [Perm] in
theorem Ws.of {l : Str} {b : Bytes} (m : Mt τ l b) : Ws τ (Trie.ofList (chop (l.len / 8) l)) (toWords b) := fun j => by
  have len := m.length
  by_cases c : j < l.len / 8
  · have := chop_ok _ m j c
    have e : b8 ((toWords b).getD j 0) = (b.drop (8 * j)).take 8 := by
      have l8 : ((b.drop (8 * j)).take 8).length = 8 := by simp; omega
      refine eq_of_little (by simp [l8]) ?_
      have := Math.Dsa.little_lt ((b.drop (8 * j)).take 8)
      rw [l8] at this
      simp [little_b8, toWords, len, c, Nat.mod_eq_of_lt this]
    rw [e, wordAt, Trie.get_ofList]
    rw [List.getD_eq_getElem?_getD] at this
    rwa [List.getElem?_eq_getElem (by simpa [length_chop])] at this ⊢
  · rw [wordAt, Trie.get_ofList, List.getElem?_eq_none (by simp [length_chop]; omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp [toWords]; omega)]
    exact Mt.zero8

omit [Perm] in
theorem parts_ok : ∀ {a l i}, parts a = some l → Args τ a i → Mt τ l i.flatten
  | [], _, [], e, _ => by cases e; exact .nil
  | .part _ :: _, _, _ :: _, e, k => by
    obtain ⟨t, e0, rfl⟩ := Option.map_eq_some_iff.1 e
    exact Mt.append k.1 (parts_ok e0 k.2)

omit [Perm] in
theorem Mts.flatten : ∀ {l b}, Mts τ l b → Mt τ l.flatten b.flatten
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => h.1.append h.2.flatten

omit [Perm] in
theorem Mts.map {α : Type} {f : α → Str} {g : α → Bytes} : ∀ {l : List α}, (∀ a ∈ l, Mt τ (f a) (g a)) → Mts τ (l.map f) (l.map g)
  | [], _ => trivial
  | a :: _, h => ⟨h a (by simp), map fun x hx => h x (by simp [hx])⟩

omit [Perm] in
theorem Mts.append : ∀ {l b l' b'}, Mts τ l b → Mts τ l' b' → Mts τ (l ++ l') (b ++ b')
  | [], [], _, _, _, k => k
  | _ :: _, _ :: _, _, _, h, k => ⟨h.1, h.2.append k⟩

omit [Perm] in
theorem Mts.flatMap {α : Type} {f : α → List Str} {g : α → List Bytes} :
    ∀ {l : List α}, (∀ a ∈ l, Mts τ (f a) (g a)) → Mts τ (l.flatMap f) (l.flatMap g)
  | [], _ => trivial
  | a :: _, h => (h a (by simp)).append (flatMap fun x hx => h x (by simp [hx]))

omit [Perm] in
theorem Mts.take : ∀ {l b} (n), Mts τ l b → Mts τ (l.take n) (b.take n)
  | [], [], _, _ => by simp [Mts]
  | _ :: _, _ :: _, 0, _ => trivial
  | _ :: _, _ :: _, n + 1, h => ⟨h.1, h.2.take n⟩
omit [Perm] in
theorem Mts.drop : ∀ {l b} (n), Mts τ l b → Mts τ (l.drop n) (b.drop n)
  | [], [], _, _ => by simp [Mts]
  | _ :: _, _ :: _, 0, h => h
  | _ :: _, _ :: _, n + 1, h => h.2.drop n
omit [Perm] in
theorem Mts.length : ∀ {l b}, Mts τ l b → l.length = b.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) h.2.length

omit [Perm] in
theorem bytesOf_words (y : List W) {k : Nat} (h : k ≤ y.length) : bytesOf y (8 * k) = ((y.map b8).take k).flatten := by
  have l8 : ∀ x ∈ (y.map b8).take k, x.length = 8 := fun x hx => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hx); simp
  refine List.ext_getElem (by rw [length_flatten8 l8]; simp; omega) fun i h1 h2 => ?_
  have hi : i < 8 * k := by simpa using h1
  have := congrArg (·[i % 8]?) (part_flatten8 l8 (i / 8))
  simp only [List.getElem?_take, Nat.mod_lt i (by decide : 0 < 8), ite_true, List.getElem?_drop, Nat.div_add_mod, List.getElem?_eq_getElem h2,
    List.getD_eq_getElem?_getD, show i / 8 < k by omega, List.getElem?_map, List.getElem?_eq_getElem (show i / 8 < y.length by omega),
    Option.map_some, Option.getD_some, b8, word, List.getElem?_range (Nat.mod_lt i (by decide : 0 < 8)), Option.some.injEq] at this
  rw [this]; simp [bytesOf, Isa.Core.byteOf, show i / 8 < y.length by omega]

omit [Perm] in
theorem cutS_ok : ∀ {l ys out} {y : List W}, cutS l ys = some out → Mts τ ys (y.map b8) → Mts τ out (cut l y)
  | [], _, _, _, e, _ => by cases e; trivial
  | n :: r, ys, _, y, e, m => by
    simp only [cutS, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e
    obtain ⟨c, t, e0, rfl⟩ := e
    have len : ys.length = y.length := by simpa using m.length
    obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k := ⟨n / 8, by omega⟩
    rw [Nat.mul_div_cancel_left _ (by decide)] at *
    rw [cut, show (8 * k + 7) / 8 = k by omega, bytesOf_words y (by omega)]
    exact ⟨(m.take k).flatten.norm, cutS_ok e0 (List.map_drop ▸ m.drop k)⟩

omit [Perm] in
theorem Mt.lane {s : Str} {a : State} (m : Mt τ s (stateBytes a)) (h : a.length = 25) (i : Nat) : Mt τ (lane s i) (b8 (a.getD i 0)) := by
  unfold Top.lane
  cases c : Nat.blt i 25
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [h, ← Nat.not_lt, ← Nat.blt_eq] using c)]; exact Mt.zero8
  · have := m.part (8 * i) 8
    rw [stateBytes_eq, part_flatten8 (by simp)] at this
    simpa [show i < 25 by simpa using c] using this

theorem length_after (q : Pool) (r count x j) : ∀ b, (q.after r count x j b).length = 25
  | 0 => by simp [Pool.after, Pool.state]
  | _ + 1 => length_permute _

def blockBytes (q : Pool) (r count : Nat) (w : List W) (j : Nat) : List Bytes :=
  (List.range count).map fun b => if j < 2 then ((List.range r).map fun i => b8 (w.getD (q.size + r * (count * j + b) + i) 0)).flatten else []

theorem after_eq (q : Pool) (r count w j) : ∀ b ≤ count,
    ((blockBytes q r count w j).take b).foldl absorbBlock (q.state w j) = q.after r count w j b
  | 0, _ => rfl
  | b + 1, h => by
    rw [List.take_add_one, List.foldl_append, after_eq q r count w j b (by omega), Pool.after]
    have a := length_after q r count w j b
    generalize q.after r count w j b = s at *
    simp only [blockBytes, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.toList_some, List.foldl_cons, List.foldl_nil,
      absorbBlock]
    congr 1
    refine List.ext_getElem (by simp [a, length_lanes, xorIn]) fun i h1 h2 => ?_
    have i25 : i < 25 := by simpa [xorIn] using h2
    have := lanes_words (fun i => w.getD (q.size + r * (count * j + b) + i) 0) (r := r) 0
    simp only [Nat.mul_zero, List.replicate_zero, List.append_nil] at this
    by_cases j2 : j < 2
    · simp only [j2, ite_true, this]
      by_cases c : i < r <;> simp [xorIn, section_, a, i25, c]
    · simp [j2, xorIn, a, i25, lanes, little]

theorem Inv.slots {q : Pool} {r count x w} : ∀ {js : List Nat} {S : St (KN ⊕ X)} {τ}, Inv D.sponge τ S → Ws τ x w →
    ∃ ρ, Inv D.sponge (τ ++ ρ) (St.slots q r count x js S).2 ∧ ∀ t j, js[t]? = some j → ∀ b ≤ count,
      Mt (τ ++ ρ) (stateAt (St.slots q r count x js S).1 t b) (stateBytes (q.after r count w j b))
  | [], _, _, h, _ => ⟨[], by simpa [St.slots] using h, nofun⟩
  | j :: t, S, τ, h, k => by
    have a : Mt τ (glue ((List.range 25).map fun i => wordAt x (q.place i j))) (stateBytes (q.state w j)) :=
      stateBytes_eq _ ▸ (Mts.map fun i hi => by simpa [Pool.state, List.mem_range.1 hi] using k (q.place i j)).flatten.norm
    obtain ⟨ρ, h1, m1⟩ := h.chain (l := blocksOf q r count x j) (y := blockBytes q r count w j) (by simp [Pool.state]) a
      (Mts.map fun b _ => by
        split
        · exact (Mts.map fun i _ => k _).flatten.norm
        · exact .nil)
    obtain ⟨ρ', h2, m2⟩ := h1.slots (q := q) (r := r) (count := count) (js := t) fun j => (k j).mono ρ
    refine ⟨ρ ++ ρ', List.append_assoc .. ▸ h2, fun u j' e b hb => List.append_assoc .. ▸ ?_⟩
    cases u with
    | zero => cases e; exact after_eq q r count w j b hb ▸ (m1 b (by simpa [blockBytes])).mono ρ'
    | succ u => exact m2 u j' e b hb

omit [Perm] in
theorem find_lt {q : Pool} {n p j i} (e : q.find n p = some (j, i)) : j < n := by
  have := List.mem_of_find?_eq_some e
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at this
  obtain ⟨_, h, _, _, rfl, _⟩ := this; exact h

theorem finalWords_ok {q : Pool} {r n count x w l} (k : Ws τ x w)
    (m : ∀ j < n, ∀ b ≤ count, Mt τ (stateAt l j b) (stateBytes (q.after r count w j b))) (places : List Nat) :
    Mts τ (finalWords q n count x l places) ((q.final r n count w places).map b8) := by
  rw [Pool.final, List.map_map]
  refine Mts.map fun p _ => ?_
  simp only [Function.comp]
  rcases e : q.find n p with _ | ⟨j, i⟩
  · exact k p
  · exact (m _ (find_lt e) _ (Nat.le_refl _)).lane (length_after ..) _

omit [Perm] in
theorem all_ok {α : Type} {f : α → Option Str} {g : α → Bytes} :
    ∀ {l : List α} {y}, all f l = some y → (∀ a ∈ l, ∀ s, f a = some s → Mt τ s (g a)) → Mts τ y (l.map g)
  | [], _, e, _ => by cases e; trivial
  | a :: _, _, e, h => by
    obtain ⟨s, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨t, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨h a (by simp) s e1, all_ok e2 fun x hx => h x (by simp [hx])⟩

omit [Perm] in
theorem Mt.const8 {c : Nat} {w : W} (m : Mt τ [.const c 8] (b8 w)) : w.toNat = c % 2 ^ 64 := by
  rw [← little_b8, m.eq rfl]; exact nat_const c 8

omit [Perm] in
theorem seededWord_ok {w a rate x v i j s} (k : Ws τ x v) (e : seededWord w a rate x i j = some s) :
    Mt τ s (b8 (seeded w a rate v i j)) := by
  have m : Mt τ (if i < a then wordAt x (25 * w + 1 + i) else if i = a then wordAt x (25 * w + 1 + a + j) else [.const 0 8])
      (b8 (if i < a then v.getD (25 * w + 1 + i) 0 else if i = a then v.getD (25 * w + 1 + a + j) 0 else 0)) := by
    split
    · exact k _
    · split
      · exact k _
      · exact Mt.zero8
  unfold seededWord at e
  unfold seeded
  generalize (if i < a then wordAt x _ else _) = u at *
  generalize (if i < a then v.getD _ 0 else _) = y at *
  dsimp only at e
  split at e
  · split at e <;> cases e
    rw [ite_eq_left ‹_›, b8, BitVec.toNat_xor, m.const8]; exact Mt.const _ 8
  · cases e; rw [ite_eq_right ‹_›]; simpa using m

theorem runRule_ok {q n lost count step x w S' outs} (e : runRule q n lost count step x S = some (S', outs)) (h : Inv D.sponge τ S) (k : Ws τ x w) :
    ∃ ρ, Inv D.sponge (τ ++ ρ) S' ∧ Mts (τ ++ ρ) outs (cut (runSig q 0 n lost count step).outSizes (runResult q n lost count step w)) := by
  simp only [runRule, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨c, y, e0, rfl, rfl⟩ := e
  obtain ⟨ρ, h1, m⟩ := h.slots (q := q) (r := 17) (count := count) (js := List.range n) k
  have m := fun j hj => m j j (List.getElem?_range hj)
  refine ⟨ρ, h1, cutS_ok e0 ?_⟩
  rw [runResult, List.map_append, List.map_flatMap]
  refine (finalWords_ok (fun j => (k j).mono ρ) m _).append (Mts.flatMap fun j hj => ?_)
  rw [List.map_map]
  exact Mts.map fun w _ => (m j (List.mem_range.1 hj) _ (by omega)).lane (length_after ..) _

theorem wordRule_pre {s c x y i} (e : wordRule c x S = some y) (k : Ws τ x (toWords i.flatten)) : (c.meaning s).pre i := by
  cases c
  case skip q n flags skipped count step =>
    simp only [wordRule, Option.ite_none_right_eq_some, List.all_eq_true, zerosAt, List.mem_range, beq_iff_eq] at e
    intro j hj t ht
    have := k (q.size + 17 * count * j + t)
    rw [e.1 j hj t ht] at this
    exact BitVec.eq_of_toNat_eq this.const8
  all_goals trivial

theorem wordRule_ok {s c x S' outs i} (e : wordRule c x S = some (S', outs)) (h : Inv D.sponge τ S) (k : Ws τ x (toWords i.flatten)) :
    ∀ o, (c.meaning s).post i o → ∃ ρ, Inv D.sponge (τ ++ ρ) S' ∧ Mts (τ ++ ρ) outs o := by
  unfold wordRule at e
  split at e
  · rintro _ ⟨_, rfl, rfl⟩
    exact runRule_ok e h k
  · rintro _ ⟨_, rfl, rfl⟩
    exact runRule_ok (Option.ite_none_right_eq_some.1 e).2 h k
  · rename_i q n lost count
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨y, e0, rfl, rfl⟩ := e
    obtain ⟨ρ, h1, m⟩ := h.slots (q := q) (r := 17) (count := count) (js := List.range n) k
    have m := fun j hj => m j j (List.getElem?_range hj)
    rintro _ ⟨_, rfl, rfl⟩
    refine ⟨ρ, h1, cutS_ok e0 ?_⟩
    rw [chainResult, List.map_append, List.map_flatMap]
    refine (finalWords_ok (fun j => (k j).mono ρ) m _).append (Mts.flatMap fun j hj => ?_)
    rw [List.map_map]
    exact Mts.map fun w _ => (m j (List.mem_range.1 hj) _ (Nat.le_refl _)).lane (length_after ..) _
  · rename_i a64 r count
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨y, e0, rfl, rfl⟩ := e
    obtain ⟨ρ, h1, m⟩ := h.slots (q := lone a64) (r := r) (count := count) (js := List.range 1) k
    rintro _ ⟨_, rfl, rfl⟩
    exact ⟨ρ, h1, cutS_ok e0 (finalWords_ok (fun j => (k j).mono ρ) (fun j hj => m j j (List.getElem?_range hj)) _)⟩
  · rename_i w a
    split at e
    · rename_i v em
      simp only [Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨rate, er, c, y, e1, z, e0, rfl, rfl⟩ := e
      have k0 : Mt τ [.const v 8] _ := em ▸ k (25 * w)
      rintro _ ⟨y, hy, rfl⟩
      obtain rfl := hy rate (List.mem_of_find?_eq_some er) _ c
        (BitVec.eq_of_toNat_eq (k0.const8.trans (Eq.symm (by simpa using List.find?_some er))))
      refine ⟨[], by simpa using h, ?_⟩
      rw [List.append_nil]
      refine cutS_ok e0 ?_
      rw [seedResult, List.map_map]
      refine all_ok e1 fun p _ s e => ?_
      simp only [Function.comp]
      split at e
      · rw [ite_eq_left ‹_›]; exact seededWord_ok k e
      · cases e; rw [ite_eq_right ‹_›]; exact k p
    · cases e
  · cases e

/-- Soundness of a rule for calls. -/
def Sound {N : Type} (D : Sem N) (rule : List Arg → St N → Option (St N × List Str)) (μ : Meaning) : Prop :=
  ∀ {a S S' outs τ i}, rule a S = some (S', outs) → Inv D τ S → Args τ a i → μ.pre i ∧
    ∀ o, μ.post i o → o.map (·.length) = μ.sig.outSizes → ∃ ρ, Inv D (τ ++ ρ) S' ∧ Mts (τ ++ ρ) outs o

theorem commonRule_ok (s : Nat) (c : Common) : Sound D.sponge (commonRule c) (c.meaning s) := by
  intro a S S' outs τ i e h k
  unfold commonRule at e
  split at e
  · cases e
    rename_i n
    refine ⟨trivial, ?_⟩
    rintro _ rfl _
    exact ⟨[], by simpa using h, Mt.norm (by simpa [List.map_const'] using Mt.const (τ := τ) 0 n), trivial⟩
  · cases e
    refine ⟨trivial, fun o _ len => ?_⟩
    obtain rfl : o = [] := by
      simp only [Common.meaning, PQ.spoil] at len
      split at len <;> simpa [Sig.outSizes, Param.scratch, Param.input] using len
    exact ⟨[], by simpa using h, trivial⟩
  · rename_i n a b
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨c, rfl, rfl⟩ := e
    match i, k with
    | [x, y], k =>
      refine ⟨trivial, fun o ho len => ?_⟩
      obtain ⟨v, rfl, l8⟩ : ∃ v, o = [v] ∧ v.length = 8 := by simpa [Common.meaning, PQ.memcmp, Sig.outSizes, Param.input] using len
      have ma : Mt τ a x := k.1
      have mb : Mt τ b y := k.2.1
      refine ⟨[v], h.push ⟨rfl, trivial, fun z hz => ?_⟩, h.n ▸ Mt.new l8, trivial⟩
      cases hz
      exact ⟨l8, by simp [Cond.under, ma.below, mb.below], by rw [Cond.Holds, ← ma.eq c.1, ← mb.eq c.2]; exact ho, nofun⟩
  · obtain ⟨l, e1, e⟩ := Option.bind_eq_some_iff.1 e
    exact ⟨wordRule_pre e (Ws.of (parts_ok e1 k)), fun o ho _ => wordRule_ok (s := s) e h (Ws.of (parts_ok e1 k)) o ho⟩

omit [Perm] in
theorem stateBytes_lanes {b : Bytes} (h : b.length = 200) : stateBytes (lanes b) = b := by
  have : ∀ (n : Nat) (b : Bytes), b.length = 8 * n → ((List.range n).map fun i => (b.drop (8 * i)).take 8).flatten = b := by
    intro n b h
    have := Math.Dsa.flatMap_part 8 n b
    rwa [List.take_of_length_le (by omega)] at this
  rw [stateBytes_eq, ← this 25 b h]
  refine congrArg _ (List.map_congr_left fun i hi => ?_)
  have i25 := List.mem_range.1 hi
  have l8 : ((b.drop (8 * i)).take 8).length = 8 := by simp; omega
  refine eq_of_little (by simp [l8]) ?_
  have lt := Math.Dsa.little_lt ((b.drop (8 * i)).take 8)
  rw [l8] at lt
  rw [this 25 b h]
  simp [little_b8, lanes, i25, Nat.mod_eq_of_lt lt]

theorem Inv.ride (h : Inv D.sponge τ S) {r r' s b x y} (hs : Mt τ s x) (hb : Mt τ b y) (z : r ≠ 0 → y = []) :
    ∃ ρ, Inv D.sponge (τ ++ ρ) (S.ride r r' s b).2 ∧
      Mt (τ ++ ρ) (S.ride r r' s b).1 (stateBytes (rounds r r' (List.zipWith (· ^^^ ·) (lanes x) (lanes y)))) := by
  have junk : ∀ a, ∃ ρ, Inv D.sponge (τ ++ ρ) S ∧ Mt (τ ++ ρ) [.junk 200] (stateBytes a) :=
    fun a => ⟨[], by simpa using h, Mt.junk (length_stateBytes _)⟩
  have go : ∀ {a b : Str}, a.below τ.length = true → b.below τ.length = true → a.solid = true → b.solid = true → a.len = 200 →
      ∃ ρ, Inv D.sponge (τ ++ ρ) (if r' = 24 then S.absorb a b else S.state (.part a b r')).2 ∧
        Mt (τ ++ ρ) (if r' = 24 then S.absorb a b else S.state (.part a b r')).1 (stateBytes ((KN.part a b r').val τ)) := by
    intro a b ba bb sa sb l
    split
    · subst r'
      rw [KN.val, rounds_all, ← absorbBlock]
      exact h.absorb (length_lanes _) (by rw [stateBytes_lanes (by simp [l])]; exact Mt.of ba sa) (Mt.of bb sb)
    · exact h.state (by simp [KN.below, ba, bb])
  unfold St.ride
  dsimp only
  split
  · subst r
    split
    · rename_i c
      simp only [Bool.and_eq_true, Nat.beq_eq] at c
      rw [hs.eq c.1.1, hb.eq c.1.2]; exact go hs.below hb.below c.1.1 c.1.2 c.2
    · exact junk _
  · split
    · split
      · split
        · rename_i k _ a b t e c
          obtain ⟨rfl, le, _, sa, sb, la⟩ := c
          obtain ⟨l, bl, s⟩ := h.ext e
          have s : τ.getD k [] = stateBytes _ := s
          have bl : (a.below τ.length && b.below τ.length) = true := bl
          simp only [Bool.and_eq_true] at bl
          rw [hs.eq rfl, ← (Mt.seg l (by rw [s]; simp)).eq rfl, s, lanes_stateBytes (KN.length _), z ‹_›,
            show lanes [] = List.replicate 25 0 by decide, xor_zero (KN.length _), KN.val, rounds_join (by simp [length_lanes]) le]
          exact go bl.1 bl.2 sa sb la
        · exact junk _
      · exact junk _
    · exact junk _

omit [Perm] [DecidableEq X] in
theorem Args.split : ∀ {a i} (n), Args τ a i → Args τ (a.take n) (i.take n) ∧ Args τ (a.drop n) (i.drop n)
  | [], [], _, _ => by simp [Args]
  | _ :: _, _ :: _, 0, h => ⟨trivial, h⟩
  | _ :: _, _ :: _, n + 1, h => ⟨⟨h.1, (h.2.split n).1⟩, (h.2.split n).2⟩

theorem ridingRule_ok {rule μ} (ok : Sound D.sponge rule μ) (st : μ.sig.status = false) (r r') :
    Sound D.sponge (ridingRule rule μ.sig.inSizes.length r r') (Meaning.riding μ r r') := by
  intro a S S' outs τ i e h k
  obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨k1, k2⟩ := k.split μ.sig.inSizes.length
  obtain ⟨p, q⟩ := ok e1 h k1
  refine ⟨p, fun o ho len => ?_⟩
  have sz : (Meaning.riding μ r r').sig.outSizes = μ.sig.outSizes ++ [200] := by
    simp only [Meaning.riding, Sig.outSizes, st, List.flatMap_append]; split <;> simp [Param.input]
  obtain ⟨ρ, h1, m⟩ := q _ ho.1 (by rw [List.map_take, len, sz]; simp)
  have o2 := ho.2
  rw [← List.take_append_drop μ.sig.outSizes.length o, o2]
  have g : ∀ j, i.getD (μ.sig.inSizes.length + j) [] = (i.drop μ.sig.inSizes.length).getD j [] := fun j => by simp
  rw [g 1, ← Nat.add_zero μ.sig.inSizes.length, g 0]
  simp only [Nat.add_zero]
  generalize i.drop _ = t at *
  generalize a.drop _ = u at *
  split at e
  · match t, k2 with
    | [s, b], k2 =>
      split at e <;> cases e
      obtain ⟨ρ', h2, m2⟩ := h1.ride (r := r) (r' := r') (Mt.mono k2.1 ρ) (Mt.mono k2.2.1 ρ) fun c => absurd ‹_› c
      exact ⟨ρ ++ ρ', List.append_assoc .. ▸ h2, List.append_assoc .. ▸ (m.mono ρ').append ⟨by simpa [*] using m2, trivial⟩⟩
  · match t, k2 with
    | [s], k2 =>
      split at e <;> cases e
      obtain ⟨ρ', h2, m2⟩ := h1.ride (r := r) (r' := r') (Mt.mono k2.1 ρ) .nil fun _ => rfl
      exact ⟨ρ ++ ρ', List.append_assoc .. ▸ h2, List.append_assoc .. ▸ (m.mono ρ').append ⟨by simpa [*] using m2, trivial⟩⟩
  · cases e

end PQ.Top
