import Nunatak.Engine.Statement.Layout
import Nunatak.Engine.Witness.Delivers
/-! # The layout of a body is a code

The proofs of the claims of `Statement.Layout`. Each field's parser reads back what its encoder writes (`Reads`), and takes no
other bytes for it (`Exact`). The next body of an honest signer has its halves on their sides' coordinates and its level
within its count (`Fits`), so it is read back whole. -/
noncomputable section
namespace Nunatak.Engine.Wire.Layout
open Function Common Nunatak.Protocol Nunatak.Engine.Delivery
open Nunatak.Adder (Bit)

/-! ## Bits -/
theorem bits_byte : ∀ y : Fin 256,
    Fin.ofNat 256 (∑ u : Fin 8, (((y.val / 2 ^ u.val : ℕ) : ZMod 2)).val * 2 ^ u.val) = y := by decide +kernel
theorem byte_bits (f : Fin 8 → ZMod 2) (t : Fin 8) :
    (((Fin.ofNat 256 (∑ u : Fin 8, (f u).val * 2 ^ u.val)).val / 2 ^ t.val : ℕ) : ZMod 2) = f t := by
  have key : ∀ a b c d e g h i : ZMod 2, ∀ t : Fin 8, (((Fin.ofNat 256 (∑ u : Fin 8, (![a, b, c, d, e, g, h, i] u).val *
      2 ^ u.val)).val / 2 ^ t.val : ℕ) : ZMod 2) = ![a, b, c, d, e, g, h, i] t := by decide +kernel
  have e : f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := by funext u; fin_cases u <;> rfl
  rw [e]; exact key _ _ _ _ _ _ _ _ t
open Classical
@[simp] theorem length_pack (n : ℕ) (x : ℕ → Bit) : (pack n x).length = n := by simp [pack]
theorem bitAt_pack {n i : ℕ} (x : ℕ → Bit) (h : i < 8 * n) : bitAt (pack n x) i = x i := by
  have hj : i / 8 < n := by omega
  have := byte_bits (fun t => x (8 * (i / 8) + t.val)) ⟨i % 8, Nat.mod_lt _ (by norm_num)⟩
  rw [show 8 * (i / 8) + i % 8 = i from Nat.div_add_mod i 8] at this
  rw [bitAt, List.getD_eq_getElem _ _ (by simpa using hj)]
  simpa only [pack, List.getElem_ofFn] using this
theorem pack_bitAt {n : ℕ} {x : Bytes} (h : x.length = n) {f : ℕ → Bit} (e : ∀ i < 8 * n, f i = bitAt x i) : pack n f = x := by
  refine List.ext_getElem (by simp [h]) fun j h1 h2 => ?_
  simp only [pack, List.getElem_ofFn]
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun t _ => ?_)) (bits_byte x[j])
  have := t.2
  rw [e _ (by omega), bitAt, show (8 * j + t.val) / 8 = j by omega, show (8 * j + t.val) % 8 = t.val by omega,
    List.getD_eq_getElem _ _ h2]

/-! ## Parsers -/
section Parsers
variable {α β : Type}
theorem run_bind (p : Parser α) (f : α → Parser β) (x : Bytes) : (p >>= f) x = (p x).bind fun r => f r.1 r.2 := by
  show (p x).bind _ = _
  cases p x <;> rfl
theorem run_map (p : Parser α) (f : α → β) (x : Bytes) : (f <$> p) x = (p x).map fun r => (f r.1, r.2) := by
  show (p x).bind _ = _
  cases p x <;> rfl
theorem run_pure (a : α) (x : Bytes) : (pure a : Parser α) x = some (a, x) := rfl
/-- The parser reads `a` from the bytes `y`, whatever follows. -/
def Reads (get : Parser α) (y : Bytes) (a : α) : Prop := ∀ r, get (y ++ r) = some (a, r)
/-- The parser reads each value from the bytes that `put` writes for it, and from no others. -/
def Exact (get : Parser α) (put : α → Bytes) : Prop := ∀ x a r, get x = some (a, r) → x = put a ++ r
theorem Reads.bind {p : Parser α} {f : α → Parser β} {y y' a b} (h : Reads p y a) (h' : Reads (f a) y' b) :
    Reads (p >>= f) (y ++ y') b := fun r => by rw [run_bind, List.append_assoc, h]; exact h' r
theorem Reads.last {p : Parser α} {f : α → β} {y a} (h : Reads p y a) : Reads (p >>= fun a => pure (f a)) y (f a) :=
  fun r => by rw [run_bind, h]; rfl
theorem Reads.map {p : Parser α} {f : α → β} {y a b} (h : Reads p y a) (e : f a = b) : Reads (f <$> p) y b :=
  fun r => by rw [run_map, h, ← e]; rfl
theorem reads_next {n : ℕ} {y : Bytes} (h : y.length = n) : Reads (next n) y y := fun r => by
  simp [next, ← h]
theorem bind_some {p : Parser α} {f : α → Parser β} {x b r} (h : (p >>= f) x = some (b, r)) :
    ∃ a y, p x = some (a, y) ∧ f a y = some (b, r) := by
  rw [run_bind] at h
  obtain ⟨⟨a, y⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨a, y, h1, h2⟩
theorem map_some {p : Parser α} {f : α → β} {x b r} (h : (f <$> p) x = some (b, r)) : ∃ a, p x = some (a, r) ∧ f a = b := by
  rw [run_map] at h
  obtain ⟨⟨a, y⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  exact ⟨a, h1, rfl⟩
theorem next_some {n : ℕ} {x y r : Bytes} (h : next n x = some (y, r)) : y.length = n ∧ x = y ++ r := by
  unfold next at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨by simpa, (List.take_append_drop _ _).symm⟩
  · cases h

theorem reads_flag {get : Parser α} {put : α → Bytes} {o : Option α} (h : ∀ a ∈ o, Reads get (put a) a) :
    Reads (getFlag get) (putFlag put o) o := by
  cases o with
  | none => exact fun r => ((reads_next (y := [0]) rfl).bind (y' := []) (fun _ => by rw [if_pos rfl]; rfl)) r
  | some a =>
    exact (reads_next (y := [1]) rfl).bind (y' := put a) (by
      rw [if_neg (by decide), if_pos rfl]; exact (h a rfl).map rfl)
theorem Exact.flag {get : Parser α} {put : α → Bytes} (h : Exact get put) : Exact (getFlag get) (putFlag put) := by
  intro x o r e
  obtain ⟨f, y, e1, e2⟩ := bind_some e
  obtain ⟨-, rfl⟩ := next_some e1
  split_ifs at e2 with h0 h1
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2); rw [h0]; rfl
  · obtain ⟨a, e3, rfl⟩ := map_some e2
    rw [h1, h _ _ _ e3]; rfl
  · cases e2
/-- Each value of the list meets `ok` at its number, counted from `o`. -/
def Each (ok : ℕ → α → Prop) : ℕ → List α → Prop
  | _, [] => True
  | o, a :: as => ok o a ∧ Each ok (o + 1) as
theorem reads_all {get : ℕ → Parser α} {put : ℕ → α → Bytes} {ok : ℕ → α → Prop} (h : ∀ o a, ok o a → Reads (get o) (put o a) a) :
    ∀ {o as}, Each ok o as → Reads (getAll get o as.length) (putAll put o as) as
  | _, [], _ => fun _ => rfl
  | o, a :: _, e => (h o a e.1).bind (reads_all h e.2).last
theorem exact_all {get : ℕ → Parser α} {put : ℕ → α → Bytes} (h : ∀ o, Exact (get o) (put o)) :
    ∀ {n o x as r}, getAll get o n x = some (as, r) → as.length = n ∧ x = putAll put o as ++ r
  | 0, _, _, _, _, e => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact ⟨rfl, rfl⟩
  | n + 1, o, _, _, _, e => by
    obtain ⟨a, y, e1, e2⟩ := bind_some e
    obtain ⟨as, y', e3, e4⟩ := bind_some e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e4)
    obtain ⟨l, rfl⟩ := exact_all h e3
    exact ⟨congrArg (· + 1) l, by rw [h o _ _ _ e1, putAll, List.append_assoc]⟩
theorem length_putAll {put : ℕ → α → Bytes} {n : ℕ} (h : ∀ o a, (put o a).length = n) :
    ∀ o as, (putAll put o as).length = as.length * n
  | _, [] => by simp [putAll]
  | o, a :: as => by rw [putAll, List.length_append, h, length_putAll h, List.length_cons]; ring
end Parsers

@[simp] theorem length_putBits (n : ℕ) (x : Fin (8 * n) → Bit) : (putBits n x).length = n := length_pack ..
theorem reads_bits (n : ℕ) (x : Fin (8 * n) → Bit) : Reads (getBits n) (putBits n x) x :=
  (reads_next (length_putBits n x)).map (funext fun i => by rw [putBits, bitAt_pack _ i.2, dif_pos i.2])
theorem exact_bits (n : ℕ) : Exact (getBits n) (putBits n) := by
  intro x a r e
  obtain ⟨y, e1, rfl⟩ := map_some e
  obtain ⟨l, rfl⟩ := next_some e1
  rw [putBits, pack_bitAt l fun i hi => dif_pos hi]
theorem putBits_injective (n : ℕ) : Injective (putBits n) := fun x y e => by
  have := reads_bits n x []
  rw [e, reads_bits n y []] at this
  exact (Prod.mk.inj (Option.some.inj this)).1.symm

/-! ## Halves -/
theorem plane_bits (p : Plan) (s : Side) : 8 * planeBytes p s = p.items s * s.coords := by
  cases s <;> simp only [planeBytes, Side.coords] <;> omega
/-- The half belongs to an opening that exists, and is zero off the coordinates of its side. -/
def HalfOk (p : Plan) (o : ℕ) (h : Opening .commit) : Prop := o < nonceOpenings p + 15 ∧
  ∀ k c, ¬ (k.val < p.items (sideOf p o) ∧ c.val < (sideOf p o).coords) → h k c = 0
theorem coords_pos (s : Side) : 0 < s.coords := by cases s <;> decide
theorem reads_half (p : Plan) (o : ℕ) (h : Opening .commit) (ok : HalfOk p o h) : Reads (getHalf p o) (putHalf p o h) h := by
  unfold getHalf putHalf
  rw [if_pos ok.1]
  refine (reads_next (length_pack ..)).map (funext fun k => funext fun c => ?_)
  split
  · next e =>
    have pos := coords_pos (sideOf p o)
    rw [bitAt_pack _ (by rw [plane_bits]; nlinarith [e.1, e.2])]
    congr 1
    · exact Fin.ext (by
        simp only [split, toCap]
        rw [add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt e.2, zero_add, Nat.mod_eq_of_lt k.2])
    · exact Fin.ext (by simp only [split, wide]; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt e.2])
  · next e => exact (ok.2 k c e).symm
theorem items_le {p : Plan} (ok : p.Ok) (s : Side) : p.items s ≤ 64 := by
  cases s
  exacts [ok.1, ok.2.2.1]
theorem exact_half {p : Plan} (ok : p.Ok) (o : ℕ) : Exact (getHalf p o) (putHalf p o) := by
  intro x h r e
  unfold getHalf at e
  split at e
  swap
  · cases e
  obtain ⟨y, e1, rfl⟩ := map_some e
  obtain ⟨l, rfl⟩ := next_some e1
  rw [putHalf, pack_bitAt l fun i hi => ?_]
  rw [plane_bits] at hi
  have pos := coords_pos (sideOf p o)
  have lt : i / (sideOf p o).coords < p.items (sideOf p o) := (Nat.div_lt_iff_lt_mul pos).2 hi
  have := items_le ok (sideOf p o)
  have e₁ : ((split (sideOf p o) i).1).val = i / (sideOf p o).coords := Nat.mod_eq_of_lt (show _ < 64 by omega)
  have e₂ : (wide (sideOf p o) (split (sideOf p o) i).2).val = i % (sideOf p o).coords := rfl
  rw [e₁, e₂, if_pos ⟨lt, Nat.mod_lt _ pos⟩, Nat.div_add_mod']
theorem length_half (p : Plan) (o : ℕ) (h : Opening .commit) : (putHalf p o h).length = planeBytes p (sideOf p o) := by
  rw [putHalf, length_pack]
/-- The bytes of the halves of the openings from `o` on, under the largest plan. -/
def rest (p : Plan) (o : ℕ) : ℕ :=
  if o < nonceOpenings p then 10240 * (nonceOpenings p - o) + 12288 * 15 else 12288 * (nonceOpenings p + 15 - o)
theorem halves_le {p : Plan} (ok : p.Ok) : ∀ {o hs}, Each (HalfOk p) o hs → (putAll (putHalf p) o hs).length ≤ rest p o
  | _, [], _ => Nat.zero_le _
  | o, h :: hs, e => by
    have ih := halves_le ok e.2
    have := e.1.1; have := ok.1; have := ok.2.2.1
    rw [putAll, List.length_append, length_half]
    unfold rest at ih ⊢
    unfold sideOf
    split_ifs at ih ⊢ <;> simp only [planeBytes, Plan.items, Side.coords, cap] at * <;> omega
theorem length_shape (p : Plan) : ∀ o (hs : List (Opening .commit)),
    (putAll (putHalf p) o hs).length = (putAll (putHalf p) o (hs.map fun _ => 0)).length
  | _, [] => rfl
  | o, h :: hs => by simp only [List.map_cons, putAll, List.length_append, length_half, length_shape p (o + 1) hs]

/-! ## Elements and levels -/
variable {F : Field₂} (co : F.E ≃ B32)
@[simp] theorem length_putElt (x : F.E) : (putElt co x).length = 32 := length_putBits ..
theorem reads_elt (x : F.E) : Reads (getElt co) (putElt co x) x := (reads_bits 32 _).map (co.symm_apply_apply x)
theorem exact_elt : Exact (getElt co) (putElt co) := by
  intro x a r e
  obtain ⟨y, e1, rfl⟩ := map_some e
  rw [putElt, co.apply_symm_apply, exact_bits 32 _ _ _ e1]
theorem widths_le {ns B : ℕ} (pos : 1 ≤ B) (h : ns ≤ B ^ 4) :
    Check.width ns 1 ≤ B ∧ Check.width ns 2 ≤ B ∧ Check.width ns 3 ≤ B ∧ Check.width ns 4 ≤ B := by
  have b1 : Check.before ns 1 ≤ B ^ 4 := max_le h (Nat.one_le_pow _ _ pos)
  have s1 : 1 ≤ Check.width ns 1 ∧ Check.before ns 1 ≤ Check.width ns 1 ^ 4 := Check.least_spec 3 _
  have w1 : Check.width ns 1 ≤ B := Facts.least_le_of 3 _ B pos b1
  have b2 : Check.before ns 2 ≤ B ^ 3 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Check.before_succ _ _ (by norm_num)]
    exact (Facts.ceil_div_le _ _ _ s1.1 (by rw [← pow_succ']; exact s1.2)).trans (Nat.pow_le_pow_left w1 3)
  have s2 : 1 ≤ Check.width ns 2 ∧ Check.before ns 2 ≤ Check.width ns 2 ^ 3 := Check.least_spec 2 _
  have w2 : Check.width ns 2 ≤ B := Facts.least_le_of 2 _ B pos b2
  have b3 : Check.before ns 3 ≤ B ^ 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Check.before_succ _ _ (by norm_num)]
    exact (Facts.ceil_div_le _ _ _ s2.1 (by rw [← pow_succ']; exact s2.2)).trans (Nat.pow_le_pow_left w2 2)
  have s3 : 1 ≤ Check.width ns 3 ∧ Check.before ns 3 ≤ Check.width ns 3 ^ 2 := Check.least_spec 1 _
  have w3 : Check.width ns 3 ≤ B := Facts.least_le_of 1 _ B pos b3
  have b4 : Check.before ns 4 ≤ B ^ 1 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Check.before_succ _ _ (by norm_num)]
    exact (Facts.ceil_div_le _ _ _ s3.1 (by rw [← pow_succ']; exact s3.2)).trans (Nat.pow_le_pow_left w3 1)
  exact ⟨w1, w2, w3, Facts.least_le_of 0 _ B pos b4⟩
theorem levelCount_le {p : Plan} (ok : p.Ok) {l : ℕ} (hl : l < 5) : levelCount p l ≤ 52 := by
  have := ok.1; have := ok.2.2.1
  obtain ⟨w1, w2, w3, w4⟩ := widths_le (ns := 3200 * p.fresh + 3744 * p.attempts.length) (B := 26) (by norm_num)
    (by simp only [cap] at *; omega)
  unfold levelCount
  interval_cases l <;> simp only [Check.count] <;> norm_num <;> omega
theorem length_level (p : Plan) (l : ℕ) (v : LevelVals F) : (putLevel co p l v).length = levelCount p l * 32 := by
  rw [putLevel, length_putAll fun _ => length_putElt co, List.length_map, List.length_range]
/-- The level is one of the five, and is zero after its count. -/
def LevelOk (p : Plan) (l : ℕ) (v : LevelVals F) : Prop := l < 5 ∧ ∀ t : Fin 128, levelCount p l ≤ t.val → v t = 0
theorem each_true {α : Type} : ∀ o (as : List α), Each (fun _ _ => True) o as
  | _, [] => trivial
  | o, _ :: as => ⟨trivial, each_true (o + 1) as⟩
theorem reads_level (p : Plan) (l : ℕ) (v : LevelVals F) (ok : LevelOk p l v) : Reads (getLevel co p l) (putLevel co p l v) v := by
  have := reads_all (get := fun _ => getElt co) (fun _ a _ => reads_elt co a)
    (each_true 0 ((List.range (levelCount p l)).map (Check.Field.vals F v)))
  rw [List.length_map, List.length_range] at this
  unfold getLevel
  rw [if_pos ok.1]
  refine this.map (funext fun t => ?_)
  by_cases h : t.val < levelCount p l
  · rw [Ex.getD_map_range _ h, Check.Field.vals, dif_pos t.2]
  · rw [List.getD_eq_default _ _ (by simpa using h), ok.2 t (by omega)]
theorem exact_level {p : Plan} (ok : p.Ok) (l : ℕ) : Exact (getLevel co p l) (putLevel co p l) := by
  intro x v r e
  unfold getLevel at e
  split at e
  swap
  · cases e
  next hl =>
  obtain ⟨xs, e1, rfl⟩ := map_some e
  obtain ⟨len, rfl⟩ := exact_all (fun _ => exact_elt co) e1
  have := levelCount_le ok hl
  rw [putLevel]
  congr 2
  refine List.ext_getElem (by simp [len]) fun t h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, Check.Field.vals, dif_pos (by omega), List.getD_eq_getElem _ _ h1]

/-! ## Bodies -/
/-- The halves and the level of the body fit its place. -/
def Fits (p : Plan) (a : Place) (b : Body F) : Prop := Each (HalfOk p) a.1 b.halves ∧ ∀ v ∈ b.level, LevelOk p a.2 v
theorem each_length {p : Plan} : ∀ {o hs}, Each (HalfOk p) o hs → hs.length ≤ nonceOpenings p + 15 - o
  | _, [], _ => Nat.zero_le _
  | _, _ :: _, e => by have := each_length e.2; have := e.1.1; rw [List.length_cons]; omega
theorem openings_le (p : Plan) : nonceOpenings p ≤ 16 := by unfold nonceOpenings; split <;> omega
theorem dec_enc {p : Plan} (i : Signer) {a : Place} {b : Body F} (h : Fits p a b) : dec co p i a (enc co p i a b) = some b := by
  have short : (Fin.ofNat 256 b.halves.length).val = b.halves.length := by
    have := each_length h.1; have := openings_le p
    exact Nat.mod_eq_of_lt (by omega)
  have r : Reads (getBody co p a) (enc co p i a b) b :=
    (reads_flag fun x _ => (reads_elt co x.1).bind ((reads_elt co x.2.1).bind (reads_elt co x.2.2).last)).bind
      ((reads_next (y := [Fin.ofNat 256 b.halves.length]) rfl).bind (Reads.bind (a := b.halves)
        (by rw [List.headD_cons, short]; exact reads_all (reads_half p) h.1)
        ((reads_flag fun x _ => (reads_elt co x.1).bind (reads_elt co x.2).last).bind
          ((reads_flag fun v hv => reads_level co p a.2 v (h.2 v hv)).bind (reads_flag fun x _ => reads_bits 32 x).last))))
  have := r []
  rw [List.append_nil] at this
  rw [dec, this]; rfl
theorem canonical : Canonical := by
  intro F co p i a x b ok e
  obtain ⟨⟨b', r⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e2
  split at e2
  swap
  · cases e2
  subst r
  obtain rfl := Option.some.inj e2
  have three : Exact (do let x ← getElt co; let u ← getElt co; let g ← getElt co; pure (x, u, g))
      fun x => putElt co x.1 ++ (putElt co x.2.1 ++ putElt co x.2.2) := fun y _ _ e => by
    obtain ⟨_, _, f1, e⟩ := bind_some e
    obtain ⟨_, _, f2, e⟩ := bind_some e
    obtain ⟨_, _, f3, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rw [exact_elt co _ _ _ f1, exact_elt co _ _ _ f2, exact_elt co _ _ _ f3]; simp
  have two : Exact (do let x ← getElt co; let t ← getElt co; pure (x, t)) fun x => putElt co x.1 ++ putElt co x.2 :=
    fun y _ _ e => by
      obtain ⟨_, _, f1, e⟩ := bind_some e
      obtain ⟨_, _, f2, e⟩ := bind_some e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      rw [exact_elt co _ _ _ f1, exact_elt co _ _ _ f2]; simp
  obtain ⟨_, _, f1, e1⟩ := bind_some e1
  obtain ⟨n, _, f2, e1⟩ := bind_some e1
  obtain ⟨hs, _, f3, e1⟩ := bind_some e1
  obtain ⟨_, _, f4, e1⟩ := bind_some e1
  obtain ⟨_, _, f5, e1⟩ := bind_some e1
  obtain ⟨_, _, f6, e1⟩ := bind_some e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
  obtain ⟨l2, rfl⟩ := next_some f2
  obtain ⟨n, rfl⟩ := List.length_eq_one_iff.1 l2
  obtain ⟨l3, rfl⟩ := exact_all (exact_half ok) f3
  rw [three.flag _ _ _ f1, two.flag _ _ _ f4, (exact_level co ok a.2).flag _ _ _ f5, (exact_bits 32).flag _ _ _ f6, enc, l3]
  simp
theorem length_flag {α : Type} {put : α → Bytes} {n : ℕ} (h : ∀ a, (put a).length = n) (o : Option α) :
    (putFlag put o).length = 1 + if o.isSome then n else 0 := by cases o <;> simp [putFlag, h, add_comm]
theorem length_enc (p : Plan) (i : Signer) (a : Place) (b : Body F) : (enc co p i a b).length =
    5 + (if b.first.isSome then 96 else 0) + (putAll (putHalf p) a.1 b.halves).length + (if b.coin.isSome then 64 else 0) +
      (if b.level.isSome then levelCount p a.2 * 32 else 0) + if b.fin.isSome then 32 else 0 := by
  simp only [enc, List.length_append, List.length_cons]
  rw [length_flag (n := 96) (by simp), length_flag (n := 64) (by simp), length_flag (length_level co p a.2),
    length_flag (length_putBits 32)]
  omega

theorem filter_range (a b : ℕ) : ∀ n, ∃ d, ((List.range n).filter fun o => a ≤ o ∧ o ≤ b) = List.range' a d ∧
    d = min n (b + 1) - a
  | 0 => ⟨0, rfl, by omega⟩
  | n + 1 => by
    obtain ⟨d, e, hd⟩ := filter_range a b n
    rw [List.range_succ, List.filter_append, e]
    by_cases h : a ≤ n ∧ n ≤ b
    · exact ⟨d + 1, by rw [List.range'_concat, List.filter_cons_of_pos (by simpa using h)]; congr 2; omega, by omega⟩
    · exact ⟨d, by rw [List.filter_cons_of_neg (by simpa using h)]; simp, by omega⟩
theorem each_fold {α : Type} {ok : ℕ → α → Prop} {f : List α → ℕ → α} {a : ℕ} :
    ∀ d, (∀ acc o, o < a + d → ok o (f acc o)) → let l := (List.range' a d).foldl (fun acc o => acc ++ [f acc o]) []
      l.length = d ∧ ∀ r, Each ok (a + d) r → Each ok a (l ++ r)
  | 0, _ => ⟨rfl, fun _ h => h⟩
  | d + 1, h => by
    obtain ⟨l, e⟩ := each_fold (a := a) d fun acc o ho => h acc o (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, one_mul]
    exact ⟨by simp [l], fun r hr => by rw [List.append_assoc]; exact e _ ⟨h _ _ (by omega), hr⟩⟩
variable {M : EtaMac}
theorem half_ok (I : Inputs F M) (P : Part F M) (st : RunState F M) {o : ℕ} (h : o < I.total) :
    HalfOk I.rq.plan o (I.myHalf P st o) := by
  refine ⟨h, fun k c e => ?_⟩
  have := c.2
  unfold sideOf at e
  unfold Inputs.myHalf
  change ¬ (k.val < I.rq.plan.items (if o < I.nonceOpenings then _ else _) ∧
    c.val < Side.coords (if o < I.nonceOpenings then _ else _)) at e
  split_ifs at e ⊢ <;> first | rfl | (exfalso; omega)
/-- The halves of a signer's next body: they fit their places, and there is one for each opening that is due. -/
theorem newHalves_fit (I : Inputs F M) (P : Part F M) (st : RunState F M) :
    Each (HalfOk I.rq.plan) (placeAfter st.mine).1 (newHalves I P st) ∧ (newHalves I P st).length =
      min I.total ((Inputs.halvesOf st false).length + 1) - (Inputs.halvesOf st true).length := by
  obtain ⟨d, e, hd⟩ := filter_range (Inputs.halvesOf st true).length (Inputs.halvesOf st false).length I.total
  by_cases h : d = 0
  · rw [newHalves, opens, e, ← hd, h]; exact ⟨trivial, rfl⟩
  obtain ⟨l, k⟩ := each_fold (ok := HalfOk I.rq.plan) (f := fun acc x => I.myHalf P (withHalves st acc) x)
    (a := (Inputs.halvesOf st true).length) d fun acc o ho => half_ok I P _ (by omega)
  rw [newHalves, opens, e, ← hd]
  have := k [] trivial
  rw [List.append_nil] at this
  exact ⟨this, l⟩
theorem leaves_if {Q α : Type} {R : Q → Type} {P : α → Prop} {c : Prop} [Decidable c] {p q : Prog Q R α} (hp : Leaves P p)
    (hq : Leaves P q) : Leaves P (if c then p else q) := by split <;> assumption
theorem next_fits (I : Inputs F M) (P : Part F M) (st : RunState F M) :
    Leaves (Fits I.rq.plan (placeAfter st.mine)) (I.nextBody P st) := by
  have lv (st' : RunState F M) (h : Inputs.levelsOut st < 5) : Leaves (LevelOk I.rq.plan (Inputs.levelsOut st))
      (I.myLevel P st' ⟨Inputs.levelsOut st % 5, Nat.mod_lt _ (by norm_num)⟩) := by
    refine leaves_any _ fun w => ⟨h, fun t ht => Facts.restrict.2.2.2.2.2.2.2.2.1 F _ _ _ _ _ _ _ _ _ _ t ?_⟩
    rw [show (I.firstTables P st').1 = _ from Facts.lanes.1 I.rq _ _ (Facts.sizes.1 (I.loc P st') I.me 0 0 0).2.2.1,
      Facts.laneShape_sum, Facts.signerShape_sums.1, Facts.signerShape_sums.2]
    refine le_of_eq_of_le (congrArg₂ Check.count (by ring) (Nat.mod_eq_of_lt h)) ht
  unfold Inputs.nextBody
  refine leaves_any _ fun gs => leaves_any _ fun first => leaves_bind.2 (leaves_mono
    (P := fun l => ∀ v ∈ l, LevelOk I.rq.plan (Inputs.levelsOut st) v) ?_ fun level hl => ?_)
  · split
    · next h => exact leaves_map.2 (leaves_mono (lv _ h.1) fun v hv _ e => Option.some.inj e ▸ hv)
    · exact fun _ e => nomatch e
  · exact leaves_if (leaves_any _ fun _ => ⟨(newHalves_fit I P st).1, hl⟩) ⟨(newHalves_fit I P st).1, hl⟩

/-- The layout as a code. -/
def code (M : EtaMac) : Code F M padBytes where
  enc := enc co
  dec := dec co
  dig := putBits 64
  dig_injective := putBits_injective 64
  dig_length := length_putBits 64
  dec_nil _ _ _ := rfl
  sends I P st ok := leaves_mono (next_fits I P st) fun b h => by
    refine ⟨dec_enc co _ h, by simp only [length_enc, Body.shape, Option.isSome_map, ← length_shape], ?_⟩
    have h1 := halves_le ok h.1
    have h2 : (if b.level.isSome then levelCount I.rq.plan (placeAfter st.mine).2 * 32 else 0) ≤ 52 * 32 := by
      split
      · next e =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 e
        exact Nat.mul_le_mul_right _ (levelCount_le ok (h.2 v hv).1)
      · omega
    have h3 := openings_le I.rq.plan
    rw [length_enc, show padBytes = 350053 from rfl]
    unfold rest at h1
    split_ifs at h1 h2 ⊢ <;> omega
theorem meets : Meets := ⟨rfl, fun _ M co => ⟨code co M, rfl, rfl, rfl⟩⟩

theorem leaves_ev {Q α : Type} {R : Q → Type} (o : (x : Q) → R x) {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) :
    P (ev o p) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact ih _ (h _)
  | ask x k ih => exact ih _ (h _)
theorem rest_step {p : Plan} (h1 : p.fresh = 64) (h2 : p.attempts.length = 64) :
    ∀ o < 31, planeBytes p (sideOf p o) + rest p (o + 1) = rest p o := by
  have n : nonceOpenings p = 16 := by simp [nonceOpenings, h1]
  have a : planeBytes p .nonce = 10240 := by rw [planeBytes, Plan.items, h1]; rfl
  have b : planeBytes p .commit = 12288 := by rw [planeBytes, Plan.items, h2]; rfl
  simp only [rest, sideOf, n, apply_ite (planeBytes p), a, b]
  decide +kernel
theorem halves_full {p : Plan} (h1 : p.fresh = 64) (h2 : p.attempts.length = 64) :
    ∀ o (hs : List (Opening .commit)), o + hs.length = 31 → (putAll (putHalf p) o hs).length = rest p o
  | o, [], e => by obtain rfl : o = 31 := e; simp [putAll, rest, nonceOpenings, h1]
  | o, h :: hs, e => by
    rw [List.length_cons] at e
    rw [putAll, List.length_append, length_half, halves_full h1 h2 (o + 1) hs (by omega),
      rest_step h1 h2 o (by omega)]
theorem needs : Needs := by
  intro F M co L C e
  have o : (y : Call F M) → Call.Reply F M y := fun y => (ν F M y).support_nonempty.choose
  obtain ⟨I, hI⟩ : ∃ I : Inputs F M, I.rq.plan = ⟨Equiv.refl _, 64, [], List.range 64⟩ :=
    ⟨⟨Classical.arbitrary _, ⟨_, 0, 0⟩, 0, 0, Classical.arbitrary _, Classical.arbitrary _, 0⟩, rfl⟩
  obtain ⟨st, h1, h2⟩ : ∃ st : RunState F M, st.mine = [] ∧ (Inputs.halvesOf st false).length = 31 :=
    ⟨⟨none, [], [⟨none, List.replicate 31 0, none, none, none⟩], false⟩, rfl, by simp [Inputs.halvesOf]⟩
  have h := (leaves_ev o (C.sends I (.inl 0) st (hI ▸ largest_ok _))).2.2
  have n : nonceOpenings I.rq.plan = 16 := by simp [nonceOpenings, hI]
  have l : (newHalves I (.inl 0) st).length = 31 := by
    rw [(newHalves_fit I _ st).2, h2, show I.total = nonceOpenings I.rq.plan + 15 from rfl, n]; simp [Inputs.halvesOf, h1]
  rw [ev_nextBody, e, length_enc, show (Delivery.next o I (.inl 0) st).halves = newHalves I (.inl 0) st from rfl,
    if_pos (show (Delivery.next o I (.inl 0) st).first.isSome by simp [Delivery.next, plain, h1]), h1,
    halves_full (by rw [hI]) (by simp [hI]) _ _ (by rw [l]; rfl), show (placeAfter (F := F) []).1 = 0 from rfl, rest, n,
    if_pos (by omega)] at h
  omega

/-! ## What the parser takes -/
section Taken
variable {α β : Type}
/-- A parser that reads a value from the head of some bytes reads the same value whatever is appended. -/
def Ext (get : Parser α) : Prop := ∀ x a r y, get x = some (a, r) → get (x ++ y) = some (a, r ++ y)
theorem ext_pure (a : α) : Ext (pure a : Parser α) := fun x b r y e => by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); rfl
theorem ext_fail : Ext (failure : Parser α) := fun x b r y e => by cases e
theorem ext_next (n : ℕ) : Ext (next n) := fun x a r y e => by
  obtain ⟨l, rfl⟩ := next_some e
  rw [List.append_assoc]; exact reads_next l _
theorem ext_bind {p : Parser α} {f : α → Parser β} (hp : Ext p) (hf : ∀ a, Ext (f a)) : Ext (p >>= f) := fun x b r y e => by
  obtain ⟨a, z, e1, e2⟩ := bind_some e
  rw [run_bind, hp _ _ _ y e1]; exact hf a _ _ _ y e2
theorem ext_map {p : Parser α} (f : α → β) (hp : Ext p) : Ext (f <$> p) := fun x b r y e => by
  obtain ⟨a, e1, rfl⟩ := map_some e
  rw [run_map, hp _ _ _ y e1]; rfl
theorem ext_ite {c : Prop} [Decidable c] {p q : Parser α} (hp : Ext p) (hq : Ext q) : Ext (if c then p else q) := by
  split <;> assumption
theorem ext_flag {get : Parser α} (h : Ext get) : Ext (getFlag get) :=
  ext_bind (ext_next 1) fun _ => ext_ite (ext_pure _) (ext_ite (ext_map _ h) ext_fail)
theorem ext_all {get : ℕ → Parser α} (h : ∀ o, Ext (get o)) : ∀ n o, Ext (getAll get o n)
  | 0, _ => ext_pure _
  | n + 1, o => ext_bind (h o) fun _ => ext_bind (ext_all h n (o + 1)) fun _ => ext_pure _
theorem ext_bits (n : ℕ) : Ext (getBits n) := ext_map _ (ext_next n)
theorem ext_elt : Ext (getElt co) := ext_map _ (ext_bits 32)
theorem ext_half (p : Plan) (o : ℕ) : Ext (getHalf p o) := ext_ite (ext_map _ (ext_next _)) ext_fail
theorem ext_level (p : Plan) (l : ℕ) : Ext (getLevel co p l) :=
  ext_ite (ext_map _ (ext_all (fun _ => ext_elt co) _ _)) ext_fail
theorem ext_body (p : Plan) (a : Place) : Ext (getBody co p a) :=
  ext_bind (ext_flag (ext_bind (ext_elt co) fun _ => ext_bind (ext_elt co) fun _ => ext_bind (ext_elt co) fun _ => ext_pure _))
    fun _ => ext_bind (ext_next 1) fun _ => ext_bind (ext_all (ext_half p) _ _) fun _ =>
    ext_bind (ext_flag (ext_bind (ext_elt co) fun _ => ext_bind (ext_elt co) fun _ => ext_pure _)) fun _ =>
    ext_bind (ext_flag (ext_level co p _)) fun _ => ext_bind (ext_flag (ext_bits 32)) fun _ => ext_pure _
end Taken
variable {co} in
theorem dec_some {p i a x} {b : Body F} (h : dec co p i a x = some b) : getBody co p a x = some (b, []) := by
  obtain ⟨⟨c, r⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at e2
  split at e2
  · next hr => subst hr; obtain rfl := Option.some.inj e2; exact e1
  · cases e2
theorem prefixFree : PrefixFree := by
  intro F co p i a x x' y y' b b' h h' e
  have h1 := ext_body co p a _ _ _ y (dec_some h)
  rw [e, ext_body co p a _ _ _ y' (dec_some h')] at h1
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Option.some.inj h1)
  exact ⟨e₁.symm, e₂.symm⟩
theorem all_fit {p : Plan} : ∀ {n o x hs r}, getAll (getHalf p) o n x = some (hs, r) → Each (HalfOk p) o hs
  | 0, _, _, _, _, e => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); trivial
  | n + 1, o, _, _, _, e => by
    obtain ⟨a, y, e1, e2⟩ := bind_some e
    obtain ⟨as, y', e3, e4⟩ := bind_some e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e4)
    refine ⟨?_, all_fit e3⟩
    unfold getHalf at e1
    split at e1
    · next ho =>
      obtain ⟨z, -, rfl⟩ := map_some e1
      exact ⟨ho, fun k c hk => if_neg hk⟩
    · cases e1
variable {co} in
/-- A body that the parser gives fits its place. -/
theorem fits_of_dec {p i a x} {b : Body F} (h : dec co p i a x = some b) : Fits p a b := by
  obtain ⟨_, _, -, e⟩ := bind_some (dec_some h)
  obtain ⟨_, _, -, e⟩ := bind_some e
  obtain ⟨hs, _, f3, e⟩ := bind_some e
  obtain ⟨_, _, -, e⟩ := bind_some e
  obtain ⟨lv, _, f5, e⟩ := bind_some e
  obtain ⟨_, _, -, e⟩ := bind_some e
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
  refine ⟨all_fit f3, ?_⟩
  rintro v rfl
  obtain ⟨f, y, -, g⟩ := bind_some f5
  split_ifs at g
  · cases g
  · obtain ⟨w, g', e⟩ := map_some g
    obtain rfl := Option.some.inj e
    clear g
    unfold getLevel at g'
    split at g'
    · next hl =>
      obtain ⟨xs, g, rfl⟩ := map_some g'
      exact ⟨hl, fun t ht => List.getD_eq_default _ _ ((exact_all (fun _ => exact_elt co) g).1 ▸ ht)⟩
    · cases g'
  · cases g
theorem takenFits : TakenFits := by
  intro F co p i a x b ok h
  have fit := fits_of_dec h
  have h1 := halves_le ok fit.1
  have lv (e : b.level.isSome) : a.2 < 5 := let ⟨v, hv⟩ := Option.isSome_iff_exists.1 e; (fit.2 v hv).1
  have h2 : (if b.level.isSome then levelCount p a.2 * 32 else 0) ≤ 52 * 32 := by
    split
    · next e => exact Nat.mul_le_mul_right _ (levelCount_le ok (lv e))
    · omega
  have h3 := openings_le p
  refine ⟨?_, fun e => ?_, lv⟩
  · rw [← canonical F co p i a x b ok h, length_enc, show padBytes = 350053 from rfl]
    unfold rest at h1
    split_ifs at h1 h2 ⊢ <;> omega
  · have := each_length fit.1
    have := List.length_pos_iff.2 e
    omega

/-! ## What a signer's end reads -/
/-- The bytes of bodies that two signers send in turn, after the bodies `u` of the one whose turn it is and `v` of the other. -/
def turns (p : Plan) : List (Body F) → List (Body F) → List (Body F) → Bytes
  | _, _, [] => []
  | u, v, b :: l => enc co p 0 (placeAfter u) b ++ turns p v (u ++ [b]) l
/-- Each of these bodies, sent in turn, fits its place. -/
def InTurn (p : Plan) : List (Body F) → List (Body F) → List (Body F) → Prop
  | _, _, [] => True
  | u, v, b :: l => Fits p (placeAfter u) b ∧ InTurn p v (u ++ [b]) l
/-- Each of these bodies of one signer fits its place after the bodies `u`. -/
def InOrder (p : Plan) : List (Body F) → List (Body F) → Prop
  | _, [] => True
  | u, b :: l => Fits p (placeAfter u) b ∧ InOrder p (u ++ [b]) l
theorem turns_inj {p : Plan} : ∀ {l l' u v : List (Body F)}, InTurn p u v l → InTurn p u v l' →
    turns co p u v l = turns co p u v l' → l = l'
  | [], [], _, _, _, _, _ => rfl
  | [], b :: _, _, _, _, _, e => by
    have := congrArg List.length e
    simp only [turns, List.length_nil, List.length_append, length_enc] at this
    omega
  | b :: _, [], _, _, _, _, e => by
    have := congrArg List.length e
    simp only [turns, List.length_nil, List.length_append, length_enc] at this
    omega
  | b :: l, b' :: l', u, v, h, h', e => by
    obtain ⟨rfl, e⟩ := prefixFree F co p 0 _ _ _ _ _ b b' (dec_enc co 0 h.1) (dec_enc co 0 h'.1) e
    rw [turns_inj h.2 h'.2 e]
theorem inOrder_of {p : Plan} : ∀ {l u : List (Body F)}, (∀ j (h : j < l.length), Fits p (placeAfter (u ++ l.take j)) l[j]) →
    InOrder p u l
  | [], _, _ => trivial
  | b :: l, u, h => ⟨by have := h 0 (by simp); rwa [List.take_zero, List.append_nil] at this,
    inOrder_of fun j hj => by rw [List.append_assoc]; exact h (j + 1) (by simpa using hj)⟩
theorem weave_turns {p : Plan} : ∀ {as bs u v : List (Body F)}, bs.length ≤ as.length → as.length ≤ bs.length + 1 →
    (weave (as.mapIdx fun j b => enc co p 0 (placeAfter (u ++ as.take j)) b)
      (bs.mapIdx fun j b => enc co p 0 (placeAfter (v ++ bs.take j)) b)).flatten = turns co p u v (interleave as bs) ∧
    (InOrder p u as → InOrder p v bs → InTurn p u v (interleave as bs))
  | [], [], _, _, _, _ => ⟨rfl, fun _ _ => trivial⟩
  | [], _ :: _, _, _, h, _ => nomatch h
  | [a], [], u, v, _, _ => ⟨by simp [weave, interleave, turns], fun h _ => ⟨h.1, trivial⟩⟩
  | _ :: _ :: _, [], _, _, _, h => by simp at h
  | a :: as, b :: bs, u, v, h, h' => by
    obtain ⟨e, k⟩ := weave_turns (p := p) (as := as) (bs := bs) (u := u ++ [a]) (v := v ++ [b]) (by simpa using h) (by simpa using h')
    refine ⟨?_, fun x y => ⟨x.1, y.1, k x.2 y.2⟩⟩
    simp only [List.mapIdx_cons, weave, interleave, turns, List.flatten_cons, List.take_zero, List.append_nil, List.take_succ_cons, ← e,
      List.append_assoc, List.singleton_append]
theorem turns_last {p : Plan} (b : Body F) : ∀ {as bs u v : List (Body F)}, bs.length ≤ as.length → as.length ≤ bs.length + 1 →
    let w := if as.length = bs.length then u ++ as else v ++ bs
    turns co p u v (interleave as bs ++ [b]) = turns co p u v (interleave as bs) ++ enc co p 0 (placeAfter w) b ∧
    (InTurn p u v (interleave as bs) → Fits p (placeAfter w) b → InTurn p u v (interleave as bs ++ [b]))
  | [], [], _, _, _, _ => ⟨by simp [interleave, turns], fun _ h => ⟨by simpa using h, trivial⟩⟩
  | [], _ :: _, _, _, h, _ => nomatch h
  | [a], [], u, v, _, _ => ⟨by simp [interleave, turns], fun h h' => ⟨h.1, by simpa using h', trivial⟩⟩
  | _ :: _ :: _, [], _, _, _, h => by simp at h
  | a :: as, c :: bs, u, v, h, h' => by
    obtain ⟨e, k⟩ := turns_last (p := p) b (as := as) (bs := bs) (u := u ++ [a]) (v := v ++ [c]) (by simpa using h) (by simpa using h')
    simp only [List.length_cons, Nat.add_right_cancel_iff, List.append_assoc, List.singleton_append] at e k ⊢
    exact ⟨by simp only [interleave, List.cons_append, turns, e, List.append_assoc], fun x y => ⟨x.1, x.2.1, k x.2.2 y⟩⟩
theorem flatMap_inj {α : Type} {f : α → Bytes} {n : ℕ} (len : ∀ a, (f a).length = n) (inj : Injective f) :
    ∀ {l l' : List α} {r r' : Bytes}, l.length = l'.length → l.flatMap f ++ r = l'.flatMap f ++ r' → l = l' ∧ r = r'
  | [], [], _, _, _, e => ⟨rfl, e⟩
  | a :: l, a' :: l', _, _, h, e => by
    simp only [List.flatMap_cons, List.append_assoc] at e
    obtain ⟨e₁, e₂⟩ := List.append_inj e ((len a).trans (len a').symm)
    obtain ⟨rfl, rfl⟩ := flatMap_inj len inj (Nat.succ.inj h) e₂
    exact ⟨by rw [inj e₁], rfl⟩
variable {co} in
/-- The bytes that an end reads are those of its values in turn, with the last flag set. -/
theorem end_turns {L : ℕ} {C : Code F M L} {I : Inputs F M} (gs) {st : RunState F M} {b : Body F} (hC : Is co C)
    (h : Ending co I st b) : ∃ l x, endValues I gs st b = .fin I.me (List.ofFn gs, l) ∧ InTurn I.rq.plan [] [] l ∧
      turns co I.rq.plan [] [] l = x ++ [0] ∧ endBytes C I gs st b = (List.ofFn gs).flatMap (putBits 64) ++ x ++ [1] := by
  obtain ⟨fin, len, mine, theirs⟩ := h
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 fin
  have order {i l} (h : Taken co I.rq.plan i l) : InOrder I.rq.plan [] l :=
    inOrder_of fun j hj => let ⟨_, e⟩ := h j hj; fits_of_dec e
  have mine' : InOrder I.rq.plan [] st.mine := inOrder_of fun j hj => by
    obtain ⟨_, e⟩ := mine j (by simp; omega)
    rw [List.take_append_of_le_length hj.le, List.getElem_append_left hj] at e
    exact fits_of_dec e
  have last : Fits I.rq.plan (placeAfter st.mine) { b with fin := none } := by
    obtain ⟨_, e⟩ := mine st.mine.length (by simp)
    rw [List.take_left', List.getElem_concat_length rfl] at e
    exacts [fits_of_dec (b := b) e, rfl]
  obtain ⟨y, e₀, e₁⟩ : ∃ y, enc co I.rq.plan 0 (placeAfter st.mine) { b with fin := none } = y ++ [0] ∧
      enc co I.rq.plan I.me (placeAfter st.mine) b = y ++ [1] ++ putBits 32 t :=
    ⟨_, by simp only [enc, putFlag, ← List.append_assoc, ← List.cons_append]; rfl,
      by simp only [enc, ht, putFlag, List.append_assoc, List.cons_append, List.nil_append]⟩
  have e₂ : endBytes C I gs st b = C.transcript ⟨I.sid, I.me, I.rq.plan, gs, st.mine, st.theirs, true⟩ ++ (y ++ [1]) := by
    rw [endBytes, hC.1, e₁, List.length_append, length_putBits, Nat.add_sub_cancel, List.take_left]
  simp only [Code.transcript, Code.bodies, hC.1, hC.2.2] at e₂
  rcases signer_cases I.me with e | e <;> rw [e] at len
  · replace len : st.theirs.length = st.mine.length := len
    obtain ⟨w, k⟩ := weave_turns co (p := I.rq.plan) (as := st.mine) (bs := st.theirs) (u := []) (v := []) len.le (by omega)
    obtain ⟨w', k'⟩ := turns_last co (p := I.rq.plan) { b with fin := none } (as := st.mine) (bs := st.theirs) (u := []) (v := [])
      len.le (by omega)
    rw [if_pos len.symm] at w' k'
    refine ⟨_, turns co I.rq.plan [] [] (interleave st.mine st.theirs) ++ y, by rw [endValues, Inputs.transcript, if_pos e],
      k' (k mine' (order theirs)) last, by rw [w', List.append_assoc]; exact congrArg _ e₀, ?_⟩
    rw [e₂, if_pos e, ← w]
    simp only [List.append_assoc]; rfl
  · replace len : st.theirs.length = st.mine.length + 1 := len
    obtain ⟨w, k⟩ := weave_turns co (p := I.rq.plan) (as := st.theirs) (bs := st.mine) (u := []) (v := []) (by omega) len.le
    obtain ⟨w', k'⟩ := turns_last co (p := I.rq.plan) { b with fin := none } (as := st.theirs) (bs := st.mine) (u := []) (v := [])
      (by omega) len.le
    rw [if_neg (by omega)] at w' k'
    have ne : I.me ≠ 0 := e ▸ one_ne_zero
    refine ⟨_, turns co I.rq.plan [] [] (interleave st.theirs st.mine) ++ y, by rw [endValues, Inputs.transcript, if_neg ne],
      k' (k (order theirs) mine') last, by rw [w', List.append_assoc]; exact congrArg _ e₀, ?_⟩
    rw [e₂, if_neg ne, ← w]
    simp only [List.append_assoc]; rfl
theorem endReads : EndReads := by
  intro F M L co C I gs gs' st st' b b' hC h h'
  obtain ⟨l, x, e₁, t, e₂, e₃⟩ := end_turns gs hC h
  obtain ⟨l', x', e₁', t', e₂', e₃'⟩ := end_turns gs' hC h'
  rw [e₁, e₁', e₃, e₃', List.append_left_inj]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨q, rfl⟩ := flatMap_inj (length_putBits 64) (putBits_injective 64) (by simp) e
    rw [q, turns_inj co t t' (e₂.trans e₂'.symm)]
  · obtain ⟨q, rfl⟩ := Prod.mk.inj (MacIn.fin.inj e).2
    rw [q, List.append_cancel_right (e₂.symm.trans e₂')]
theorem via_fixed {Q α : Type} {R : Q → Type} (o : (x : Q) → R x) {p : Prog Q R α} (h : NoDraw p) :
    (p.via fun y => pure (o y) : Prog Empty (fun _ => Unit) α) = pure (ev o p) := by
  induction p with
  | ret a => rfl
  | draw l k _ => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem taken_of {p : Plan} (i : Signer) {l : List (Body F)} (h : ∀ j (hj : j < l.length), Fits p (placeAfter (l.take j)) l[j]) :
    Taken co p i l := fun j hj => ⟨_, dec_enc co i (h j hj)⟩
theorem endsMeet : EndsMeet := by
  intro F M co I P o turns next
  have e (st) : next st = pure (ev o (I.digests P), Delivery.next o I P st) := (via_fixed o (by
    exact noDraw_bind (noDraw_digests I P) fun _ => noDraw_bind (noDraw_nextBody I P st) fun _ => trivial)).trans
      (by simp only [ev_bind, ev_pure, ev_nextBody])
  refine ⟨fun st ⟨h₁, h₂, h₃⟩ => e st ▸ fun t ht => ⟨⟨Option.isSome_of_mem ht, h₁, fun j hj => ?_, h₃⟩, ?_⟩, ?_⟩
  · rcases (show j < st.mine.length ∨ j = st.mine.length by simp at hj; omega) with q | rfl
    · simp only [List.take_append_of_le_length q.le, List.getElem_append_left q]
      exact h₂ j q
    · simp only [List.take_left', List.getElem_concat_length]
      exact ⟨_, dec_enc co _ (ev_nextBody o I P st ▸ leaves_ev o (next_fits I P st))⟩
  · replace ht : (if SendsEnd st then some _ else none) = some t := ht
    split at ht
    exacts [(Option.some.inj ht).symm, nomatch ht]
  let v : Body F := ⟨none, [], none, some 0, none⟩
  have five (i) (l : List (Body F)) (hl : ∀ b ∈ l, b = ⟨none, [], none, none, none⟩) : Taken co I.rq.plan i ([v, v, v, v, v] ++ l) :=
    taken_of co i fun j hj => by
      rcases j with _ | _ | _ | _ | _ | j
      iterate 5 exact ⟨trivial, fun _ q => Option.some.inj q ▸ ⟨by simp [placeAfter, v], fun _ _ => rfl⟩⟩
      rw [hl _ (show ([v, v, v, v, v] ++ l)[j + 5] ∈ l from List.getElem_mem (l := l) (n := j) (by simpa using hj))]
      exact ⟨trivial, fun _ q => nomatch q⟩
  refine ⟨⟨none, [v, v, v, v, v] ++ [], [v, v, v, v, v] ++ List.replicate I.me.val ⟨none, [], none, none, none⟩, false⟩,
    ⟨by simp; omega, five _ _ (by simp), five _ _ fun _ => List.eq_of_mem_replicate⟩, ?_⟩
  rw [e]
  show (if SendsEnd _ then some _ else none : Option B32).isSome
  rw [if_pos (by simp [SendsEnd, SendsLevel, Inputs.levelsIn, Inputs.levelsOut, v])]
  rfl
theorem atDesign : AtDesign := ⟨field_exists, fun F h => ⟨Fintype.equivOfCardEq (by
  rw [h, Fintype.card_fun, ZMod.card, Fintype.card_fin])⟩⟩
end Nunatak.Engine.Wire.Layout
