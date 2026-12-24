import Cost.Proof.Bytes
/-! # Single bytes, and functions from Fin n to bytes

Such a function has the code of the string of its values, so reading one value is a shift. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val
open Data (code)
variable {E : Library} {v w : Val} {c c' c'' : Code} {a b d k m m' m'' n : ℕ} {x y : Bytes}

theorem body_cons (z : Fin 256) (y : Bytes) : body (z :: y) = z.val + 256 * body y := by simp [body, Nat.ofDigits_cons]
theorem body_getD : ∀ (y : Bytes) (i : ℕ), body y / 2 ^ (8 * i) % 2 ^ 8 = (y.getD i 0).val
  | [], i => by simp [body]
  | z :: y, 0 => by simp [body_cons]
  | z :: y, i + 1 => by
    have := z.isLt
    rw [List.getD_cons_succ, ← body_getD y i, body_cons, show 8 * (i + 1) = 8 + 8 * i by ring, pow_add, ← Nat.div_div_eq_div_mul]
    congr 2; omega
theorem pack_low (y : Bytes) : pack y % 2 ^ (8 * y.length) = body y := by simpa using pack_mod y []
/-- The bytes of a string as one number. -/
theorem Ev.body (h : Ev E v y (sized a) c m) :
    Ev E v (body y) (sized a) (.comp (ap .low .id (Cost.span .id)) c) (m + (2 * a + 2 * wd a + 13) + 1) :=
  h.comp fun u p => by
    have Y : Ev E u y (sized a) .id 1 := ⟨_, _, rfl, p, le_rfl⟩
    exact ((Y.pack.low Y.span).as fun _ t => pack_low y ▸ t).le (by omega)
/-- Byte k of the number that c gives. -/
abbrev byteOf (c c' : Code) : Code := ap .low (ap .shr c (ap .shl c' (.num 3))) (.num 8)
theorem Ev.byte {x : ℕ} (h : Ev E v x (sized a) c m) (h' : Ev E v k (sized b) c' m') :
    Ev E v (x / 2 ^ (8 * k) % 2 ^ 8) (sized (wd 256)) (byteOf c c') (m + m' + 2 * a + 2 * b + 28) :=
  (((h.shr (h'.shl (ev_num 3 3) le_rfl)).low (ev_num 8 5)).as fun _ t => by
    rw [show 8 * k = k * 2 ^ 3 by ring]
    exact sized_num.2 ⟨t.1, wd_eq 256 ▸ Nat.succ_le_succ (Nat.size_le_size (Nat.mod_lt _ (by norm_num)).le)⟩).le (by omega)
instance [h : Ev E v y (sized a) c m] [h' : Ev E v k (sized b) c' m'] : Ev E v (y.getD k 0) (sized (wd 256))
    (byteOf (.comp (ap .low .id (span .id)) c) c') (m + (2 * a + 2 * wd a + 13) + 1 + m' + 2 * a + 2 * b + 28) :=
  (h.body.byte h').fin (body_getD y k).symm
instance (priority := 900) {z : Fin 256} [h : Ev E v (if k < y.length then y.getD k 0 else z) (sized b) c m] :
    Ev E v (y.getD k z) (sized b) c m := h.as fun _ t => by
  have : (if k < y.length then y.getD k 0 else z) = y.getD k z := by
    split_ifs with e
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 e)]
  exact this ▸ t
instance [Fixed k] [Fixed n] : Fixed (k / n) := ⟨⟩
instance [Fixed k] [Fixed n] : Fixed (k - n) := ⟨⟩
/-- The first k bytes, for a fixed k, have a bound of their own. -/
instance [Fixed k] [h : Ev E v y (sized a) c m] : Ev E v (y.take k) (sized (8 * k + 2))
    (.comp (ap .add (ap .low .fst cutAt) (ap .shl (.num 1) cutAt)) (.pair c (.num k)))
    (m + wd k + 1 + (8 * a + 12 * wd a + 4 * wd k + 95) + 1) :=
  (inferInstance : Ev E v (y.take (lit k)) _ _ _).as fun _ t => sized_pack.2 ⟨t.1, by
    have := List.length_take_le k y; change 8 * (y.take k).length + 2 ≤ _; omega⟩
/-- A string that the code holds as a constant. -/
def word (y : Bytes) : Code := .num (pack y)
instance : Sized (word y) (8 * y.length + 2) := ⟨by simp [word, Code.size, size_pack]⟩
theorem ev_word (y : Bytes) (h : y.length ≤ k) : Ev E v y (sized (8 * k + 2)) (word y) (8 * k + 2) :=
  ⟨_, _, rfl, sized_pack.2 ⟨rfl, by omega⟩, by rw [size_pack]; omega⟩
instance [Fixed k] : Ev E v (List.replicate k 0 : Bytes) (sized (8 * k + 2)) (word (List.replicate k 0)) (8 * k + 2) :=
  ev_word (List.replicate k 0) List.length_replicate.le
theorem pack_zeros (k : ℕ) : pack (List.replicate k 0) = 1 * 2 ^ (k * 2 ^ 3) := by
  rw [pack_eq, show body (List.replicate k 0) = 0 by simp [body]]
  simp [mul_comm]
instance (priority := 900) [h : Ev E v k (upto n) c m] : Ev E v (List.replicate k 0 : Bytes) (sized (8 * n + 2))
    (ap .shl (.num 1) (ap .shl c (.num 3))) (m + 2 * wd n + 8 * n + 21) := by
  obtain ⟨_, _, -, ⟨-, l⟩, -⟩ := h.out
  have K : Ev E v k (sized (wd n)) c m := h.as fun _ t => sized_num.2 ⟨t.1, wd_eq n ▸ Nat.succ_le_succ (Nat.size_le_size l)⟩
  exact (((ev_num 1 2).shl (d := 8 * n) (K.shl (ev_num 3 3) le_rfl) (by omega)).as fun _ t =>
    sized_pack.2 ⟨by rw [t.1, pack_zeros]; rfl, by simp; omega⟩).le (by omega)

/-! ## Functions from Fin n to bytes -/
instance {i : Fin k} {e : k ≤ n} [h : Ev E v i (sized b) c m] : Ev E v (i.castLE e) (sized b) c m := h.as fun _ => id
variable {f : Fin n → Fin 256}
instance : Small (Fin n → Fin 256) (8 * n + 2) := ⟨fun f => (sized_pack (y := List.ofFn f) (a := 8 * n + 2)).2 ⟨rfl, by simp⟩ |>.2⟩
instance : Inj (Fin n → Fin 256) := ⟨fun _ _ h => List.ofFn_injective (Inj.out (α := Bytes) h)⟩
instance [h : Ev E v f (sized a) c m] : Ev E v (List.ofFn f) (sized a) c m := h.as fun _ => id
/-- A function whose values a string lists. -/
theorem Ev.ofList (h : Ev E v y (sized a) c m) (e : List.ofFn f = y) : Ev E v f (sized (8 * n + 2)) c m :=
  h.as fun _ t => ⟨by rw [t.1, ← e]; rfl, by rw [t.1, ← e]; exact Small.out f⟩
theorem pack_byte {k : ℕ} (e : k < y.length) : pack y / 2 ^ (8 * k) % 2 ^ 8 = (y.getD k 0).val := by
  rw [← body_getD, pack_eq, show 8 * y.length = 8 * k + (8 + 8 * (y.length - k - 1)) by omega, pow_add,
    Nat.add_mul_div_left _ _ (by positivity), pow_add, Nat.add_mul_mod_self_left]
instance (priority := 410) {i : Fin n} [Source v f] [h : Ev E v f (sized a) c m] [h' : Ev E v i (sized b) c' m'] :
    Ev E v (f i) (sized (wd 256)) (byteOf c c') (m + m' + 2 * a + 2 * b + 28) :=
  (Ev.byte (x := pack (List.ofFn f)) (k := i.val) (h.as fun _ => id) (h'.as fun _ => id)).fin (by
    rw [pack_byte (by simp)]; simp [List.getD_eq_getElem?_getD])
/-- The string is written from its last byte down. -/
instance (priority := 310) evBytes [Fixed n] [h : ∀ i : Held (sized (wd n) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (fun i => asIs (f i)) (sized (8 * n + 2)) (upTo n (.num 1) (ap .add (.comp c (.pair (.comp .fst .fst)
      (ap .sub (.num (n - 1)) (.comp .snd .fst)))) (ap .shl .snd (.num 8))))
      (n * (m + b + 3 * n.size + 16 * n + 50 + 2 * n.size + 17) + 2 + n.size + 10) :=
  Ev.upTo (x := ([] : Bytes)) (fun i s => s = num (pack ((List.ofFn f).drop (n - i)))) inferInstance
    (fun _ u => by rw [u.1, List.drop_eq_nil_of_le (by simp)]; rfl) (fun i e s u => by
      have e' : n - 1 - i < n := by omega
      have s1 := Nat.size_le_size e.le; have s2 := Nat.size_le_size (Nat.sub_le n 1)
      have I : Ev E (pair (pair v (num i)) s) () (fun _ t => t = pair v (num (n - 1 - i))) (.pair (.comp .fst .fst)
          (ap .sub (.num (n - 1)) (.comp .snd .fst))) (3 * n.size + 11) := ⟨_, 3 + ((n - 1).size + 1 + 3 + 1 +
        ((n - 1).size + i.size + 1) + 1) + 1, rfl, rfl, by omega⟩
      have F := I.comp (e' := (f ⟨_, e'⟩).val) (r' := sized b) (c' := c) (m' := m) fun _ t =>
        t ▸ (h ⟨⟨_, e'⟩, num (n - 1 - i), rfl, Small.out (α := Fin n) ⟨_, e'⟩⟩).as fun _ => id
      have S : Ev E (pair (pair v (num i)) s) (pack ((List.ofFn f).drop (n - i))) (sized (8 * n + 2)) .snd 1 :=
        ⟨_, _, rfl, sized_pack.2 ⟨u, by simp⟩, le_rfl⟩
      have S' := S.shl (ev_num 8 5) le_rfl
      have G := (inferInstance : Ev E (pair (pair v (num i)) s) ((f ⟨_, e'⟩).val + pack ((List.ofFn f).drop (n - i)) * 2 ^ 8) _ _ _)
      refine (G.as fun _ t => ?_).le (by omega)
      rw [t.1, show n - (i + 1) = n - 1 - i by omega, List.drop_eq_getElem_cons (i := n - 1 - i) (by simpa using e'), List.getElem_ofFn,
        show n - 1 - i + 1 = n - i by omega]
      exact congrArg num (by simp [pack, Nat.ofDigits_cons]; ring))
    fun _ u => by rw [Nat.sub_self, List.drop_zero] at u; exact ⟨u, u ▸ Small.out f⟩
instance [Fixed n] : Ev E v (0 : Fin n → Fin 256) (sized (8 * n + 2)) (word (List.replicate n 0)) (8 * n + 2) :=
  (ev_word (k := n) _ (by simp)).ofList (by simp [List.ofFn_const, Pi.zero_def])
end Cost
