/-! Byte codecs that carry their proofs: a format built from these parts round-trips and has one encoding. -/
namespace LedgerRules
abbrev Bytes := List UInt8
structure Codec (α : Type) where
  enc : α → Bytes
  dec : Bytes → Option (α × Bytes)
  ok : α → Prop
  rt : ∀ a r, ok a → dec (enc a ++ r) = some (a, r)
  can : ∀ s a r, dec s = some (a, r) → ok a ∧ s = enc a ++ r
namespace Codec
variable {α β : Type}
def parse (c : Codec α) (s : Bytes) : Option α := match c.dec s with | some (a, []) => some a | _ => none
theorem parse_enc (c : Codec α) {a} (h : c.ok a) : c.parse (c.enc a) = some a := by
  have := c.rt a [] h; simp only [List.append_nil] at this; simp [parse, this]
/-- canonical bytes -/
theorem enc_parse (c : Codec α) {s a} (h : c.parse s = some a) : c.ok a ∧ c.enc a = s := by
  unfold parse at h; split at h
  · next e => cases h; have := c.can _ _ _ e; exact ⟨this.1, by simpa using this.2.symm⟩
  · cases h
theorem parse_inj (c : Codec α) {s t a} (h : c.parse s = some a) (g : c.parse t = some a) : s = t :=
  (c.enc_parse h).2.symm.trans (c.enc_parse g).2
/-- injective and prefix-free -/
theorem enc_inj (c : Codec α) {a b r s} (ha : c.ok a) (hb : c.ok b) (h : c.enc a ++ r = c.enc b ++ s) : a = b ∧ r = s := by
  have := (c.rt a r ha).symm.trans (h ▸ c.rt b s hb); simpa using this

def byte : Codec UInt8 where
  enc a := [a]
  dec | [] => none | a :: r => some (a, r)
  ok _ := True
  rt _ _ _ := rfl
  can s a r h := by cases s <;> simp_all
/-- a first part, then a part whose format depends on it -/
def dep (c : Codec α) (f : α → Codec β) : Codec (α × β) where
  enc p := c.enc p.1 ++ (f p.1).enc p.2
  dec s := (c.dec s).bind fun x => ((f x.1).dec x.2).map fun y => ((x.1, y.1), y.2)
  ok p := c.ok p.1 ∧ (f p.1).ok p.2
  rt p r h := by simp [List.append_assoc, c.rt _ _ h.1, (f p.1).rt _ _ h.2]
  can s p r h := by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    have a := c.can _ _ _ hx; have b := (f x.1).can _ _ _ hy
    exact ⟨⟨a.1, b.1⟩, by rw [a.2, List.append_assoc, ← b.2]⟩
def prod (c : Codec α) (d : Codec β) : Codec (α × β) := dep c fun _ => d
def map (c : Codec α) (f : α → β) (g : β → α) (h : ∀ a, c.ok a → g (f a) = a) : Codec β where
  enc b := c.enc (g b)
  dec s := (c.dec s).map fun x => (f x.1, x.2)
  ok b := c.ok (g b) ∧ f (g b) = b
  rt b r k := by simp [c.rt _ _ k.1, k.2]
  can s b r k := by
    obtain ⟨x, hx, k⟩ := Option.map_eq_some_iff.1 k
    cases k
    have a := c.can _ _ _ hx
    simp [h _ a.1, a.1, ← a.2]
def guard (c : Codec α) (p : α → Bool) : Codec α where
  enc := c.enc
  dec s := (c.dec s).filter fun x => p x.1
  ok a := c.ok a ∧ p a = true
  rt a r k := by simp [c.rt _ _ k.1, k.2, Option.filter]
  can s a r k := by
    have k := Option.filter_eq_some_iff.1 k
    have := c.can _ _ _ k.1; exact ⟨⟨this.1, k.2⟩, this.2⟩
def decN (c : Codec α) : Nat → List α → Bytes → Option (List α × Bytes)
  | 0, acc, s => some (acc.reverse, s)
  | n+1, acc, s => match c.dec s with | none => none | some x => decN c n (x.1 :: acc) x.2
theorem decN_rt (c : Codec α) (l acc r) (h : ∀ a ∈ l, c.ok a) :
    c.decN l.length acc (l.flatMap c.enc ++ r) = some (acc.reverse ++ l, r) := by
  induction l generalizing acc with
  | nil => simp [decN]
  | cons a t ih =>
    simp only [List.length_cons, decN, List.flatMap_cons, List.append_assoc, c.rt _ _ (h a (.head _))]
    rw [ih _ fun b m => h b (.tail _ m)]; simp
theorem decN_can (c : Codec α) (n acc s l r) (h : c.decN n acc s = some (l, r)) :
    ∃ t, l = acc.reverse ++ t ∧ t.length = n ∧ (∀ a ∈ t, c.ok a) ∧ s = t.flatMap c.enc ++ r := by
  induction n generalizing acc s with
  | zero => cases h; exact ⟨[], by simp⟩
  | succ n ih =>
    unfold decN at h; split at h
    · cases h
    · next x e =>
      obtain ⟨t, a, b, k, d⟩ := ih _ _ h
      have := c.can _ _ _ e
      exact ⟨x.1 :: t, by simpa using a, by simp [b], by simpa [this.1] using k, by simp [this.2, ← d]⟩
/-- exactly n items -/
def rep (n : Nat) (c : Codec α) : Codec (List α) where
  enc l := l.flatMap c.enc
  dec s := c.decN n [] s
  ok l := l.length = n ∧ ∀ a ∈ l, c.ok a
  rt l r k := by rw [← k.1, c.decN_rt _ _ _ k.2]; rfl
  can s l r k := by
    obtain ⟨t, a, b, k, d⟩ := c.decN_can _ _ _ _ _ k
    cases (show l = t from a); exact ⟨⟨b, k⟩, d⟩
def toLE : Nat → Nat → Bytes | 0, _ => [] | k+1, n => .ofNat (n % 256) :: toLE k (n / 256)
def ofLE (s : Bytes) : Nat := s.foldr (fun a n => a.toNat + 256 * n) 0
theorem toLE_ofLE (s : Bytes) : toLE s.length (ofLE s) = s := by
  induction s with
  | nil => rfl
  | cons a r ih =>
    have := a.toNat_lt
    have e : ofLE (a :: r) = a.toNat + 256 * ofLE r := rfl
    simp only [List.length_cons, toLE, e]
    rw [show (a.toNat + 256 * ofLE r) % 256 = a.toNat by omega, show (a.toNat + 256 * ofLE r) / 256 = ofLE r by omega, ih]; simp
theorem length_toLE (k n) : (toLE k n).length = k := by induction k generalizing n <;> simp [toLE, *]
theorem ofLE_toLE (k n) (h : n < 256 ^ k) : ofLE (toLE k n) = n := by
  induction k generalizing n with
  | zero => simp [toLE, ofLE]; omega
  | succ k ih =>
    have e : ofLE (toLE (k+1) n) = (UInt8.ofNat (n % 256)).toNat + 256 * ofLE (toLE k (n / 256)) := rfl
    rw [e, ih _ (by omega)]; simp; omega
theorem ofLE_lt (s : Bytes) : ofLE s < 256 ^ s.length := by
  induction s with
  | nil => simp [ofLE]
  | cons a r ih =>
    have := a.toNat_lt
    have e : ofLE (a :: r) = a.toNat + 256 * ofLE r := rfl
    simp only [List.length_cons, e]; omega
/-- little-endian, k bytes -/
def le (k : Nat) : Codec Nat := (rep k byte).map ofLE (toLE k) fun s h => by rw [← h.1, toLE_ofLE]
theorem le_ok {k n} : (le k).ok n ↔ n < 256 ^ k :=
  ⟨fun h => by have := ofLE_lt (toLE k n); rwa [h.2, length_toLE] at this,
   fun h => ⟨⟨length_toLE k n, fun _ _ => trivial⟩, ofLE_toLE k n h⟩⟩
def u64 : Codec UInt64 := (le 8).map UInt64.ofNat UInt64.toNat fun n h => by
  have := le_ok.1 h; simp; omega
theorem u64_ok (x) : u64.ok x := ⟨le_ok.2 (by have := x.toNat_lt; omega), by simp⟩
/-- a count of k bytes, then the items -/
def list (k : Nat) (c : Codec α) : Codec (List α) :=
  ((le k).dep fun n => rep n c).map (·.2) (fun l => (l.length, l)) fun p h => by rw [h.2.1]
theorem list_ok {k} {c : Codec α} {l} : (list k c).ok l ↔ l.length < 256 ^ k ∧ ∀ a ∈ l, c.ok a :=
  ⟨fun h => ⟨le_ok.1 h.1.1, h.1.2.2⟩, fun h => ⟨⟨le_ok.2 h.1, rfl, h.2⟩, rfl⟩⟩
def bool : Codec Bool := (byte.guard (· < 2)).map (· == 1) (fun b => if b then 1 else 0) fun a h => by
  have h : a < 2 := by simpa using h.2
  have : a.toNat = 0 ∨ a.toNat = 1 := by have := UInt8.lt_iff_toNat_lt.1 h; simp at this; omega
  rcases this with e | e
  · have : a = 0 := UInt8.toNat_inj.1 e; subst this; rfl
  · have : a = 1 := UInt8.toNat_inj.1 e; subst this; rfl
theorem bool_ok (b) : bool.ok b := by cases b <;> exact ⟨⟨trivial, rfl⟩, rfl⟩
/-- sizes -/
theorem size_rep {n} {c : Codec α} {l m} (h : (rep n c).ok l) (e : ∀ a, c.ok a → (c.enc a).length = m) :
    ((rep n c).enc l).length = n * m := by
  obtain ⟨rfl, h⟩ := h
  show (l.flatMap c.enc).length = _
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.flatMap_cons, List.length_append, e a (h a (.head _)), ih fun b m => h b (.tail _ m),
                     List.length_cons, Nat.add_mul]; omega
theorem size_le (k n) : ((le k).enc n).length = k := by
  have := size_rep (n := k) (c := byte) (l := toLE k n) (m := 1) ⟨length_toLE k n, fun _ _ => trivial⟩ fun _ _ => rfl
  exact this.trans (Nat.mul_one k)
end Codec
end LedgerRules
