import Cost.Proof.List
/-! # Strings of bytes as numbers

A string is one number, so length, take, drop and append cost steps in proportion to its bits, with no loop. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val
open Data (code)
variable {α : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b d k m m' m'' n : ℕ}

theorem ev_num (n d : ℕ) (h : n.size + 1 ≤ d := by decide) : Ev E v n (sized d) (.num n) d := ⟨_, _, rfl, ⟨rfl, h⟩, h⟩
/-! ## Shifts -/
section
variable {x y : ℕ}
theorem Ev.bits (h : Ev E v x (sized a) c m) : Ev E v x.size (sized (wd a)) (ap .bits c (.num 0)) (m + 1 + 1 + a + 1) :=
  h.nat .bits (y := 0) (b := 1) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ fun p _ =>
    ⟨rfl, wd_eq a ▸ Nat.lt_succ_of_le (Nat.size_le_size p.le), by simp [Op.run, Val.nat]; omega⟩
theorem Ev.low (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x % 2 ^ y) (sized a) (ap .low c c') (m + m' + 1 + (a + b) + 1) := h.nat .low h' fun p p' =>
  ⟨rfl, (Nat.size_le_size (Nat.mod_le ..)).trans_lt p, by simp [Op.run, Val.nat]; omega⟩
theorem Ev.shr (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (x / 2 ^ y) (sized a) (ap .shr c c') (m + m' + 1 + (a + b) + 1) := h.nat .shr h' fun p p' =>
  ⟨rfl, (Nat.size_le_size (Nat.div_le_self ..)).trans_lt p, by simp [Op.run, Val.nat]; omega⟩
theorem Ev.shl (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') (hy : y ≤ d) :
    Ev E v (x * 2 ^ y) (sized (a + d)) (ap .shl c c') (m + m' + 1 + (a + b + d) + 1) := h.nat .shl h' fun p p' =>
  ⟨rfl, (show (x * 2 ^ y).size < a - 1 + y + 1 from size_lt.2 (by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (lt_pow p) (by positivity))).trans_le (by omega),
    by simp [Op.run, Val.nat]; omega⟩
instance [h : Ev E v (x - (x - y)) (sized a) c m] : Ev E v (min x y) (sized a) c m :=
  h.as fun _ u => (show x - (x - y) = min x y by omega) ▸ u
end

instance [NeZero n] [h : Ev E v (lit (k % n)) (sized b) c m] : Ev E v (no_index (OfNat.ofNat k : Fin n)) (sized b) c m := h.fin rfl
instance [NeZero n] [h : Ev E v (k % lit n) (sized b) c m] : Ev E v (Fin.ofNat n k) (sized b) c m := h.fin rfl

/-! ## Strings -/
def body (y : Bytes) : ℕ := Nat.ofDigits 256 (y.map Fin.val)
def pack (y : Bytes) : ℕ := Nat.ofDigits 256 (y.map Fin.val ++ [1])
theorem pow8 (n : ℕ) : 256 ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num
theorem pack_eq (y : Bytes) : pack y = body y + 2 ^ (8 * y.length) := by simp [pack, body, Nat.ofDigits_append, pow8]
theorem body_lt (y : Bytes) : body y < 2 ^ (8 * y.length) := by
  simpa [body, pow8] using Nat.ofDigits_lt_base_pow_length (b := 256) (l := y.map Fin.val) (by norm_num) (by simp)
theorem size_pack (y : Bytes) : (pack y).size = 8 * y.length + 1 := by
  have := body_lt y
  refine le_antisymm (Nat.size_le.2 ?_) (Nat.lt_size.2 ?_) <;> rw [pack_eq]
  · rw [pow_succ]; omega
  · omega
theorem pack_append (x y : Bytes) : pack (x ++ y) = body x + pack y * 2 ^ (8 * x.length) := by
  simp [pack, body, Nat.ofDigits_append, pow8]; ring
theorem pack_mod (x y : Bytes) : pack (x ++ y) % 2 ^ (8 * x.length) = body x := by
  rw [pack_append, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (body_lt x)]
theorem pack_div (x y : Bytes) : pack (x ++ y) / 2 ^ (8 * x.length) = pack y := by
  rw [pack_append, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (body_lt x), zero_add]
theorem sized_pack {y : Bytes} : sized a y w ↔ w = num (pack y) ∧ 8 * y.length + 2 ≤ a :=
  sized_num (x := pack y) |>.trans (by rw [size_pack])
instance : Inj Bytes := ⟨fun x y h => by
  have e : pack x = pack y := Val.num.inj h
  have l : x.length = y.length := by have := size_pack x; rw [e, size_pack] at this; omega
  have := Nat.ofDigits_inj_of_len_eq (b := 256) (L1 := x.map Fin.val) (L2 := y.map Fin.val) (by norm_num) (by simp [l])
    (by simp) (by simp) (by have := pack_eq x; rw [e, pack_eq, l] at this; exact (Nat.add_right_cancel this).symm)
  exact List.map_injective_iff.2 Fin.val_injective this⟩
variable {x y : Bytes}
theorem Ev.pack (h : Ev E v y (sized a) c m) : Ev E v (pack y) (sized a) c m := h.as fun _ => id
/-- The number of bits in the string's bytes. -/
abbrev span (c : Code) : Code := ap .sub (ap .bits c (.num 0)) (.num 1)
theorem Ev.span (h : Ev E v y (sized a) c m) : Ev E v (8 * y.length) (sized (wd a)) (span c) (m + a + wd a + 9) := by
  have h1 := h.pack.bits
  have h2 := ev_num (E := E) (v := v) 1 2
  have h3 := (inferInstance : Ev E v ((Cost.pack y).size - 1) _ _ _)
  exact (h3.as fun _ u => by simpa [size_pack] using u).le (by omega)
instance [h : Ev E v y (sized a) c m] : Ev E v y.length (sized (wd a)) (ap .shr (span c) (.num 3)) (m + a + 2 * wd a + 17) :=
  ((h.span.shr (ev_num 3 3)).as fun _ u => by simpa using u).le (by omega)
instance : Ev E v ([] : Bytes) (sized 2) (.num 1) 2 := ⟨_, _, rfl, sized_pack.2 ⟨rfl, le_rfl⟩, by decide⟩
instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] : Ev E v (x ++ y) (sized (a + b))
    (.comp (ap .add (ap .low .fst (span .fst)) (ap .shl .snd (span .fst))) (.pair c c'))
    (m + m' + 1 + (6 * a + 2 * b + 4 * wd a + 28) + 1) :=
  (h.two h').comp fun _ ⟨u, u', e, p, p'⟩ => by
    subst e; change sized a x u at p; change sized b y u' at p'
    have X : Ev E (pair u u') x (sized a) .fst 1 := ⟨_, _, rfl, p, le_rfl⟩
    have Y : Ev E (pair u u') y (sized b) .snd 1 := ⟨_, _, rfl, p', le_rfl⟩
    have l := (sized_pack.1 p).2; have l' := (sized_pack.1 p').2
    have h1 := X.pack.low X.span; have h2 := Y.pack.shl (d := a) X.span (by omega)
    have h3 := (inferInstance : Ev E (pair u u') (pack x % 2 ^ (8 * x.length) + pack y * 2 ^ (8 * x.length)) _ _ _)
    refine (h3.as fun _ t => ?_).le (by omega)
    refine sized_pack.2 ⟨?_, by simp; omega⟩
    rw [t.1, pack_append, ← pack_mod x [], List.append_nil]; rfl
instance {z : Fin 256} [h : Ev E v y (sized a) c m] [h' : Ev E v z (sized b) c' m'] : Ev E v (z :: y) (sized (a + 8))
    (ap .add c' (ap .shl c (.num 8))) (m' + (m + 5 + 1 + (a + 5 + 8) + 1) + 1 + (b + (a + 8)) + 1) := by
  have h1 := h.pack.shl (ev_num 8 5) le_rfl
  obtain ⟨_, _, -, p, -⟩ := h.out; have l := (sized_pack.1 p).2
  refine (inferInstance : Ev E v (z.val + pack y * 2 ^ 8) _ _ _).as fun _ t => sized_pack.2 ⟨?_, by simp; omega⟩
  rw [t.1]; exact congrArg num (by simp [pack, Nat.ofDigits_cons]; ring)
/-- The bits of the first k bytes, or of all bytes if there are fewer. -/
abbrev cutAt : Code := ap .sub (span .fst) (ap .sub (span .fst) (ap .shl .snd (.num 3)))
theorem cutAt_ev {u u' : Val} (p : sized a y u) (p' : sized b k u') :
    Ev E (pair u u') (8 * (y.take k).length) (sized (wd a)) cutAt (2 * a + 5 * wd a + 2 * b + 40) := by
  have Y : Ev E (pair u u') y (sized a) .fst 1 := ⟨_, _, rfl, p, le_rfl⟩
  have K : Ev E (pair u u') k (sized b) .snd 1 := ⟨_, _, rfl, p', le_rfl⟩
  have h1 := Y.span
  have h2 := K.shl (ev_num 3 3) le_rfl
  have h3 := (inferInstance : Ev E (pair u u') (8 * y.length - (8 * y.length - k * 2 ^ 3)) _ _ _)
  refine (h3.as fun _ t => ?_).le (by omega)
  rwa [show 8 * (y.take k).length = 8 * y.length - (8 * y.length - k * 2 ^ 3) by simp; omega]
instance [h : Ev E v y (sized a) c m] [h' : Ev E v k (sized b) c' m'] : Ev E v (y.drop k) (sized a)
    (.comp (ap .shr .fst cutAt) (.pair c c')) (m + m' + 1 + (3 * a + 6 * wd a + 2 * b + 43) + 1) :=
  (h.two h').comp fun _ ⟨u, u', e, p, p'⟩ => by
    subst e; change sized a y u at p; change sized b k u' at p'
    have Y : Ev E (pair u u') y (sized a) .fst 1 := ⟨_, _, rfl, p, le_rfl⟩
    have l := (sized_pack.1 p).2
    refine ((Y.pack.shr (cutAt_ev p p')).as fun _ t => sized_pack.2 ⟨?_, by simp; omega⟩).le (by omega)
    rw [t.1, ← pack_div (y.take k) (y.drop k), List.take_append_drop]; rfl
instance [h : Ev E v y (sized a) c m] [h' : Ev E v k (sized b) c' m'] : Ev E v (y.take k) (sized a)
    (.comp (ap .add (ap .low .fst cutAt) (ap .shl (.num 1) cutAt)) (.pair c c'))
    (m + m' + 1 + (8 * a + 12 * wd a + 4 * b + 95) + 1) :=
  (h.two h').comp fun _ ⟨u, u', e, p, p'⟩ => by
    subst e; change sized a y u at p; change sized b k u' at p'
    have Y : Ev E (pair u u') y (sized a) .fst 1 := ⟨_, _, rfl, p, le_rfl⟩
    have l := (sized_pack.1 p).2
    have h1 := Y.pack.low (cutAt_ev p p')
    have h2 := (ev_num 1 2).shl (d := a) (cutAt_ev (E := E) p p') (by simp; omega)
    have h3 := (inferInstance : Ev E (pair u u') (pack y % 2 ^ (8 * (y.take k).length) + 1 * 2 ^ (8 * (y.take k).length)) _ _ _)
    refine (h3.as fun _ t => sized_pack.2 ⟨?_, by simp; omega⟩).le (by omega)
    rw [t.1, pack_eq (y.take k), ← pack_mod (y.take k) (y.drop k), List.take_append_drop, one_mul]; rfl

end Cost
