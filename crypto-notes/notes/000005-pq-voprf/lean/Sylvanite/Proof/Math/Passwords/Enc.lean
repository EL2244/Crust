import Sylvanite.Spec.Lemmas.Math.Passwords.Enc
import Sylvanite.Proof.Math.Passwords.ToolsBytes
import Sylvanite.Proof.Math.Hash
/-! The encodings of the password layer are injective and parse back. -/
namespace Sylvanite.Pw
open Final

/-! ### Lengths and frames -/

@[simp] theorem length_le64 (n : ℕ) : (le64 n).length = 8 := by simp [le64, Fips202.bytesOfLane]
@[simp] theorem length_put32 (f : Bytes) : (put32 f).length = 4 + f.length := by simp [put32]
@[simp] theorem length_str (s : String) : (str s).length = s.toList.length := by simp [str]

theorem le64_inj {n m : ℕ} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) (h : le64 n = le64 m) : n = m := by
  have := congrArg BitVec.toNat (Hash.bytesOfLane_injective h)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at this

theorem ones_inj {n m : ℕ} {a b : Bytes} (h : List.replicate n 1 ++ 0 :: a = List.replicate m 1 ++ 0 :: b) :
    n = m ∧ a = b := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m => simpa using ih (by simpa [List.replicate_succ] using h)

/-- The length encoding is prefix-free. -/
theorem len64_inj {n m : ℕ} {a b : Bytes} (h : len64 n ++ a = len64 m ++ b) : n = m ∧ a = b := by
  unfold len64 at h
  split_ifs at h with hn hm hm <;> (try simp only [List.append_assoc] at h) <;>
    obtain ⟨e, r⟩ := List.append_inj h ((length_le64 _).trans (length_le64 _).symm)
  · exact ⟨le64_inj (by omega) (by omega) e, r⟩
  · have := le64_inj (by omega) (by omega) e; omega
  · have := le64_inj (by omega) (by omega) e; omega
  · exact ones_inj r

theorem len64_ne_nil (n : ℕ) : len64 n ≠ [] := by
  intro h; have := congrArg List.length h; unfold len64 at this; split_ifs at this <;> simp at this

theorem fields_inj {l l' : List Bytes}
    (h : (l.flatMap fun f => len64 f.length ++ f) = l'.flatMap fun f => len64 f.length ++ f) : l = l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all [len64_ne_nil]
  | cons f l ih =>
    cases l' with
    | nil => simp [len64_ne_nil] at h
    | cons f' l' =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨e, h⟩ := len64_inj h
      obtain ⟨e', h'⟩ := List.append_inj h e
      rw [ih h', e']

theorem frame_inj {l l' : String} {f f' : List Bytes} (h : frame l f = frame l' f') : str l = str l' ∧ f = f' :=
  List.cons.inj (fields_inj h)

@[simp] theorem frame_same {l : String} {f f' : List Bytes} : frame l f = frame l f' ↔ f = f' :=
  ⟨fun h => (frame_inj h).2, fun h => h ▸ rfl⟩

/-- For two literals, the hypothesis is `by decide`. -/
theorem frame_ne {l l' : String} (h : str l ≠ str l') (f f' : List Bytes) : frame l f ≠ frame l' f' :=
  fun e => h (frame_inj e).1

example : str "rw" ≠ str "salt" := by decide
example : str "envelope pad" ≠ str "envelope tag" := by decide

/-! ### Numbers and fields -/

@[simp] theorem ofBe_byte (b : Byte) : ofBe [b] = b.toNat := by simp [ofBe]
theorem ofBe_be32 {n : ℕ} (h : n < 2 ^ 32) : ofBe (be32 n) = n := by simp [ofBe, be32]; omega
theorem be32_inj {n m : ℕ} (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) (h : be32 n = be32 m) : n = m := by
  rw [← ofBe_be32 hn, h, ofBe_be32 hm]
theorem ofBe_lt (b : Bytes) : ofBe b < 256 ^ b.length := by
  induction b using List.reverseRecOn with
  | nil => simp [ofBe]
  | append_singleton b x ih =>
    have := x.isLt
    simp only [ofBe, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton,
      pow_succ] at ih ⊢
    omega
theorem be32_ofBe {b : Bytes} (h : b.length = 4) : be32 (ofBe b) = b := by
  match b, h with
  | [w, x, y, z], _ =>
    have := w.isLt; have := x.isLt; have := y.isLt; have := z.isLt
    simp only [be32, ofBe, List.foldl, List.map, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp <;> omega

theorem put8_eq_ok {f b : Bytes} : put8 f = .ok b ↔ f.length < 256 ∧ b = BitVec.ofNat 8 f.length :: f := by
  unfold put8; split_ifs with h
  · simp [h, pure, Except.pure, eq_comm]
  · simp [h, throw, throwThe, MonadExceptOf.throw]

theorem put8_inj {f f' b b' r r' : Bytes} (h : put8 f = .ok b) (h' : put8 f' = .ok b') (e : b ++ r = b' ++ r') :
    f = f' ∧ r = r' := by
  obtain ⟨h, rfl⟩ := put8_eq_ok.1 h
  obtain ⟨h', rfl⟩ := put8_eq_ok.1 h'
  obtain ⟨e, e'⟩ := List.cons.inj e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  exact List.append_inj e' (by omega)

theorem tag_eq_ok {role : String} {a b t : Bytes} : tag role a b = .ok t ↔
    ∃ x y z, put8 (str role) = .ok x ∧ put8 a = .ok y ∧ put8 b = .ok z ∧ t = x ++ y ++ z := by
  unfold tag
  cases put8 (str role) <;> cases put8 a <;> cases put8 b <;> simp [bind, Except.bind, pure, Except.pure, eq_comm]

theorem tag_inj {r r' : String} {a b a' b' t : Bytes} (h : tag r a b = .ok t) (h' : tag r' a' b' = .ok t) :
    str r = str r' ∧ a = a' ∧ b = b' := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := tag_eq_ok.1 h
  obtain ⟨x', y', z', hx', hy', hz', e⟩ := tag_eq_ok.1 h'
  simp only [List.append_assoc] at e
  obtain ⟨e1, e⟩ := put8_inj hx hx' e
  obtain ⟨e2, e⟩ := put8_inj hy hy' e
  exact ⟨e1, e2, (put8_inj hz hz' (r := []) (r' := []) (by simpa using e)).1⟩

theorem tag_length {r : String} {a b t : Bytes} (h : tag r a b = .ok t) :
    t.length = 3 + (str r).length + a.length + b.length ∧ a.length < 256 ∧ b.length < 256 := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := tag_eq_ok.1 h
  obtain ⟨-, rfl⟩ := put8_eq_ok.1 hx
  obtain ⟨ha, rfl⟩ := put8_eq_ok.1 hy
  obtain ⟨hb, rfl⟩ := put8_eq_ok.1 hz
  exact ⟨by simp; omega, ha, hb⟩

theorem Stretch.ok_lt {c : Stretch} (h : c.ok) : c.kib < 2 ^ 32 ∧ c.passes < 2 ^ 32 ∧ c.lanes < 2 ^ 32 := by
  simp only [Stretch.ok, decide_eq_true_eq] at h
  have : c.passes ≤ c.kib * c.passes := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem Stretch.bytes_inj {c c' : Stretch} (h : c.ok) (h' : c'.ok) (e : c.bytes = c'.bytes) : c = c' := by
  obtain ⟨a, b, d⟩ := ok_lt h
  obtain ⟨a', b', d'⟩ := ok_lt h'
  obtain ⟨e, e3⟩ := List.append_inj' e rfl
  obtain ⟨e1, e2⟩ := List.append_inj' e rfl
  cases c; cases c'
  simp only [Stretch.mk.injEq]
  exact ⟨be32_inj a a' e1, be32_inj b b' e2, be32_inj d d' e3⟩

/-! ### Parsers -/
section
variable {α β : Type}

theorem Parser.bind_eq_ok {p : Parser α} {f : α → Parser β} {b o} :
    (p >>= f) b = .ok o ↔ ∃ a r, p b = .ok (a, r) ∧ f a r = .ok o := by
  change (p b >>= fun x => f x.1 x.2) = _ ↔ _
  cases p b with
  | error e => simp [bind, Except.bind]
  | ok x => simp [bind, Except.bind, Prod.ext_iff]
theorem Parser.bind_of_ok {p : Parser α} {f : α → Parser β} {b a r} (h : p b = .ok (a, r)) :
    (p >>= f) b = f a r := by
  change (p b >>= fun x => f x.1 x.2) = _
  rw [h]; rfl
theorem Parser.map_eq_ok {p : Parser α} {f : α → β} {b y r} :
    (f <$> p) b = .ok (y, r) ↔ ∃ a, p b = .ok (a, r) ∧ f a = y := by
  rw [map_eq_pure_bind, Parser.bind_eq_ok]
  constructor
  · rintro ⟨a, r', h, e⟩; cases e; exact ⟨a, h, rfl⟩
  · rintro ⟨a, h, rfl⟩; exact ⟨a, r, h, rfl⟩
theorem Parser.all_eq_ok {p : Parser α} {b a} : p.all b = .ok a ↔ p b = .ok (a, []) := by
  unfold Parser.all
  cases p b with
  | error e => simp [bind, Except.bind]
  | ok x =>
    obtain ⟨x, r⟩ := x
    by_cases h : r = [] <;> simp [bind, Except.bind, h, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem take_eq_ok {n b a r} : take n b = .ok (a, r) ↔ a.length = n ∧ b = a ++ r := by
  unfold take; split_ifs with h
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    exact ⟨by rintro ⟨rfl, rfl⟩; simp [h], by rintro ⟨rfl, rfl⟩; simp⟩
  · simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq, false_iff]
    rintro ⟨rfl, rfl⟩; simp at h
theorem take_append {n} {a : Bytes} (h : a.length = n) (r) : take n (a ++ r) = .ok (a, r) := take_eq_ok.2 ⟨h, rfl⟩
theorem num_eq_ok {n b k r} : num n b = .ok (k, r) ↔ ∃ a, a.length = n ∧ b = a ++ r ∧ ofBe a = k := by
  simp only [num, Parser.map_eq_ok, take_eq_ok, and_assoc]
theorem num_be32 {n} (h : n < 2 ^ 32) (r) : num 4 (be32 n ++ r) = .ok (n, r) :=
  num_eq_ok.2 ⟨_, rfl, rfl, ofBe_be32 h⟩
theorem num_byte (x : Byte) (r) : num 1 (x :: r) = .ok (x.toNat, r) := num_eq_ok.2 ⟨[x], rfl, rfl, by simp⟩

theorem field8_eq_ok {b a r} : field8 b = .ok (a, r) ↔ ∃ x, put8 a = .ok x ∧ b = x ++ r := by
  simp only [field8, Parser.bind_eq_ok, num_eq_ok, take_eq_ok, put8_eq_ok]
  constructor
  · rintro ⟨_, _, ⟨x, hx, rfl, rfl⟩, e, rfl⟩
    match x, hx with
    | [x], _ =>
      have := x.isLt
      rw [ofBe_byte] at e
      exact ⟨_, ⟨by omega, rfl⟩, by simp [e]⟩
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨[_], rfl, rfl, rfl⟩, by simp; omega, rfl⟩
theorem field32_eq_ok {b a r} : field32 b = .ok (a, r) ↔ a.length < 2 ^ 32 ∧ b = put32 a ++ r := by
  simp only [field32, Parser.bind_eq_ok, num_eq_ok, take_eq_ok]
  constructor
  · rintro ⟨_, _, ⟨x, hx, rfl, rfl⟩, e, rfl⟩
    have := ofBe_lt x
    rw [hx] at this
    exact ⟨by omega, by rw [put32, e, be32_ofBe hx, List.append_assoc]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, _, ⟨be32 _, rfl, List.append_assoc .., rfl⟩, (ofBe_be32 h).symm, rfl⟩

theorem Stretch.read_eq_ok {b c r} : Stretch.read b = .ok (c, r) ↔ c.ok ∧ b = c.bytes ++ r := by
  constructor
  · simp only [Stretch.read, Parser.bind_eq_ok, num_eq_ok]
    rintro ⟨_, _, ⟨x, hx, rfl, rfl⟩, _, _, ⟨y, hy, rfl, rfl⟩, _, _, ⟨z, hz, rfl, rfl⟩, h⟩
    split_ifs at h with ho
    · cases h; exact ⟨ho, by simp [Stretch.bytes, be32_ofBe, hx, hy, hz]⟩
    · cases h
  · rintro ⟨h, rfl⟩
    obtain ⟨a, b, d⟩ := Stretch.ok_lt h
    simp only [Stretch.read, Stretch.bytes, List.append_assoc]
    rw [Parser.bind_of_ok (num_be32 a _), Parser.bind_of_ok (num_be32 b _), Parser.bind_of_ok (num_be32 d _)]
    simp [h]

theorem put32_ne_nil (f : Bytes) : put32 f ≠ [] := by simp [put32, be32]

/-- One request, which ends the string, or two. -/
theorem requests_eq_ok {b l r} : requests b = .ok (l, r) ↔ (∀ q ∈ l, q.length < 2 ^ 32) ∧
    b = (l.map put32).flatten ++ r ∧ (l.length = 1 ∧ r = [] ∨ l.length = 2) := by
  simp only [requests, Parser.bind_eq_ok, field32_eq_ok, Parser.get_apply, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, r, ⟨h, rfl⟩, _, _, ⟨rfl, rfl⟩, e⟩
    split_ifs at e with hr
    · cases e; simpa [hr] using h
    · obtain ⟨a', r', e', e⟩ := Parser.bind_eq_ok.1 e
      cases e
      obtain ⟨h', rfl⟩ := field32_eq_ok.1 e'
      simpa using And.intro h h'
  · rintro ⟨h, rfl, ⟨hl, rfl⟩ | hl⟩
    · match l, hl with
      | [a], _ => exact ⟨a, [], ⟨h a (by simp), by simp⟩, _, _, ⟨rfl, rfl⟩, by simp⟩
    · match l, hl with
      | [a, a'], _ =>
        refine ⟨a, put32 a' ++ r, ⟨h a (by simp), by simp⟩, _, _, ⟨rfl, rfl⟩, ?_⟩
        rw [if_neg (by simp [put32_ne_nil]), Parser.bind_of_ok (field32_eq_ok.2 ⟨h a' (by simp), rfl⟩)]
        rfl
end

/-! ### Xor -/

theorem xor_comm' (a b : Bytes) : xor a b = xor b a := List.zipWith_comm_of_comm fun x y => BitVec.xor_comm x y
/-- A pad at least as long as the data cancels. -/
theorem xor_cancel {a p : Bytes} (h : a.length ≤ p.length) : xor (xor a p) p = a := by
  rw [xor_comm' _ p, xor_comm' a, xor_xor h]
end Sylvanite.Pw
