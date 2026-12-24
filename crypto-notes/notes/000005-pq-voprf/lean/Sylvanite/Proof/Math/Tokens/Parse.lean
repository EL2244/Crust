import Sylvanite.Spec.Math.Tokens.Parse
import Sylvanite.Spec.Tokens.Record
/-! Parsers as functions, and what it means that a parser reads exactly an encoding. -/
namespace Sylvanite.Tok

/-- `p` accepts exactly the strings that start with the encoding of a well-formed value. -/
def Reads {α} (p : Parser α) (WF : α → Prop) (enc : α → Bytes) : Prop :=
  ∀ b v r, p b = some (v, r) ↔ WF v ∧ b = enc v ++ r

theorem Reads.enc {α} {p : Parser α} {WF enc} (h : Reads p WF enc) {v} (hv : WF v) (r) :
    p (enc v ++ r) = some (v, r) := (h ..).2 ⟨hv, rfl⟩

/-- No encoding is a proper prefix of another. -/
theorem Reads.inj {α} {p : Parser α} {WF enc} (h : Reads p WF enc) {v v' r r'} (hv : WF v) (hv' : WF v')
    (e : enc v ++ r = enc v' ++ r') : v = v' ∧ r = r' := by
  have := h.enc hv r
  rw [e, h.enc hv'] at this
  simpa [eq_comm] using this

theorem Reads.whole {α} {p : Parser α} {WF enc} (h : Reads p WF enc) (b v) :
    whole p b = some v ↔ WF v ∧ b = enc v := by
  simp only [Tok.whole, Option.bind_eq_some_iff, Prod.exists, h _ _ _]
  constructor
  · rintro ⟨a, r, ⟨h1, h2⟩, h3⟩
    split_ifs at h3 with c
    cases h3; subst c; exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨v, [], ⟨h1, by simpa using h2⟩, by simp⟩

theorem beVal_snoc (l : Bytes) (c : Byte) : beVal (l ++ [c]) = beVal l * 256 + c.toNat := by simp [beVal]
@[simp] theorem length_be (n x : ℕ) : (be n x).length = n := by simp [be]
theorem be_cons (n x : ℕ) : be (n + 1) x = BitVec.ofNat 8 (x / 256 ^ n) :: be n x := by
  simp [be, List.range_succ]

theorem be_snoc (n x : ℕ) : be (n + 1) x = be n (x / 256) ++ [BitVec.ofNat 8 x] := by
  induction n with
  | zero => simp [be_cons]
  | succ n ih => rw [be_cons, ih, be_cons n, Nat.div_div_eq_div_mul, pow_succ']; rfl

theorem beVal_lt (l : Bytes) : beVal l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l c ih =>
    have := c.isLt
    rw [beVal_snoc, List.length_append, List.length_singleton, pow_succ]; omega

theorem be_beVal (l : Bytes) : be l.length (beVal l) = l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l c ih =>
    have := c.isLt
    rw [beVal_snoc, List.length_append, List.length_singleton, be_snoc,
      show (beVal l * 256 + c.toNat) / 256 = beVal l by omega, ih]
    congr 2
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega

theorem beVal_be (n x : ℕ) (h : x < 256 ^ n) : beVal (be n x) = x := by
  induction n generalizing x with
  | zero => simp at h; simp [h]
  | succ n ih =>
    rw [be_snoc, beVal_snoc, ih _ (by rw [pow_succ] at h; omega), BitVec.toNat_ofNat]; omega

theorem be_one (c : Byte) : be 1 c.toNat = [c] := by simp [be]

theorem reads_getN (n : ℕ) : Reads (getN n) (·.length = n) id := by
  intro b v r
  simp only [getN, id]
  constructor
  · intro h; split_ifs at h with c
    cases h; exact ⟨by simp [c], by simp⟩
  · rintro ⟨rfl, rfl⟩; simp

theorem reads_getBe (n : ℕ) : Reads (getBe n) (· < 256 ^ n) (be n) := by
  intro b v r
  simp only [getBe, Option.map_eq_some_iff, Prod.exists, reads_getN n _ _ _, id, Prod.mk.injEq]
  constructor
  · rintro ⟨a, r, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨beVal_lt a, by rw [be_beVal]⟩
  · rintro ⟨h, rfl⟩; exact ⟨be n v, r, ⟨by simp, rfl⟩, beVal_be n v h, rfl⟩

/-- `vec16` is `vecN` with a length of two bytes. -/

theorem vec16_eq (b : Bytes) : vec16 b = vecN 2 b := rfl
@[simp] theorem length_vecN (n b) : (vecN n b).length = n + b.length := by simp [vecN]
@[simp] theorem length_vec16 (b) : (vec16 b).length = 2 + b.length := by simp [vec16]

theorem reads_getVec (n : ℕ) : Reads (getVec n) (·.length < 256 ^ n) (vecN n) := by
  intro b v r
  simp only [getVec, Option.bind_eq_some_iff, Prod.exists, reads_getBe n _ _ _, reads_getN _ _ _ _, id, vecN]
  constructor
  · rintro ⟨a, r, ⟨h, rfl⟩, rfl, rfl⟩; exact ⟨h, by simp⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, v ++ r, ⟨h, by simp⟩, rfl, rfl⟩

theorem varForm_iff (n base least : ℕ) (b v r) : varForm n base least b = some (v, r) ↔
    least ≤ v.length ∧ base + v.length < 256 ^ n ∧ b = be n (base + v.length) ++ v ++ r := by
  simp only [varForm, Option.bind_eq_some_iff, Prod.exists, reads_getBe n _ _ _]
  constructor
  · rintro ⟨x, r', ⟨h, rfl⟩, h2⟩
    split_ifs at h2 with c
    obtain ⟨h3, rfl⟩ := (reads_getN _ _ _ _).1 h2
    obtain rfl : x = base + v.length := by omega
    exact ⟨by omega, h, by simp⟩
  · rintro ⟨h1, h2, rfl⟩
    refine ⟨_, v ++ r, ⟨h2, by simp⟩, ?_⟩
    rw [if_neg (by omega)]
    exact (reads_getN _ _ _ _).2 ⟨by simp, rfl⟩

theorem head_be {n x : ℕ} {c : Byte} {t r : Bytes} (h : x < 256 ^ (n + 1)) (e : c :: t = be (n + 1) x ++ r) :
    c.toNat = x / 256 ^ n := by
  rw [be_cons] at e
  obtain ⟨rfl, -⟩ := List.cons.inj e
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [pow_succ] at h))

theorem reads_getVar : Reads getVar (·.length < 2 ^ 62) vecVar := by
  intro b v r
  constructor
  · intro h
    rcases b with _ | ⟨c, t⟩
    · cases h
    simp only [getVar] at h
    split_ifs at h with c1 c2 c3 <;> obtain ⟨h1, h2, e⟩ := (varForm_iff ..).1 h <;>
      have := head_be h2 (e.trans (List.append_assoc ..)) <;> rw [e] <;> simp only [vecVar, varint] <;>
      norm_num at * <;> refine ⟨by omega, ?_⟩
    · omega
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rintro ⟨h, e⟩
    have key : ∀ n x, x < 256 ^ (n + 1) → b = be (n + 1) x ++ v ++ r →
        ∃ c t, b = c :: t ∧ c.toNat = x / 256 ^ n := fun n x hx e => by
      rcases b with _ | ⟨c, t⟩
      · simp [be_cons] at e
      · exact ⟨c, t, rfl, head_be hx (e.trans (List.append_assoc ..))⟩
    simp only [vecVar, varint] at e h
    split_ifs at e with c1 c2 c3 <;> obtain ⟨c, t, rfl, hc⟩ := key _ _ (by omega) e <;> simp only [getVar]
    · rw [if_pos (by omega)]; exact (varForm_iff ..).2 ⟨by omega, by omega, by simpa using e⟩
    · rw [if_neg (by omega), if_pos (by omega)]; exact (varForm_iff ..).2 ⟨by omega, by omega, e⟩
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact (varForm_iff ..).2 ⟨by omega, by omega, e⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact (varForm_iff ..).2 ⟨by omega, by omega, e⟩

theorem length_vecVar_le (b : Bytes) : (vecVar b).length ≤ 8 + b.length := by
  simp only [vecVar, varint]; split_ifs <;> simp

theorem Reads.row {α} {p : Parser α} {WF enc} (h : Reads p WF enc) (n : ℕ) :
    Reads (getRow p n) (fun l => l.length = n ∧ ∀ x ∈ l, WF x) (·.flatMap enc) := by
  induction n with
  | zero =>
    intro b v r
    simp only [getRow, Option.some.injEq, Prod.mk.injEq, List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨⟨rfl, -⟩, rfl⟩; simp
  | succ n ih =>
    intro b v r
    simp only [getRow, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, h _ _ _, ih _ _ _,
      Prod.mk.injEq]
    constructor
    · rintro ⟨x, _, ⟨hx, rfl⟩, l, _, ⟨⟨rfl, hl⟩, rfl⟩, rfl, rfl⟩
      exact ⟨⟨rfl, by simpa using ⟨hx, hl⟩⟩, by simp⟩
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      rcases v with _ | ⟨x, l⟩
      · cases h1
      exact ⟨x, _, ⟨h2 x (by simp), by rw [List.flatMap_cons, List.append_assoc]⟩, l, r,
        ⟨⟨by simpa using h1, fun y hy => h2 y (by simp [hy])⟩, rfl⟩, rfl, rfl⟩

theorem getRow_snoc {α} (p : Parser α) (n : ℕ) (b : Bytes) : getRow p (n + 1) b =
    (getRow p n b).bind fun y => (p y.2).map fun x => (y.1 ++ [x.1], x.2) := by
  induction n generalizing b with
  | zero => simp only [getRow]; cases h : p b <;> simp [h]
  | succ n ih =>
    show ((p b).bind fun x => (getRow p (n + 1) x.2).map _) = ((p b).bind _).bind _
    simp only [ih]
    cases p b with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      cases getRow p n x.2 with
      | none => rfl
      | some y => simp only [Option.bind_some, Option.map_some]; cases p y.2 <;> rfl

theorem getRow_none {α} (p : Parser α) {n m : ℕ} {b : Bytes} (h : getRow p n b = none) (hm : n ≤ m) :
    getRow p m b = none := by
  induction hm with
  | refl => exact h
  | step _ ih => rw [getRow_snoc, ih]; rfl

theorem Reads.list {α} {p : Parser α} {WF enc} (h : Reads p WF enc) {limit : ℕ} (hl : limit < 2 ^ 16) :
    Reads (getList limit p) (fun l => l.length ≤ limit ∧ ∀ x ∈ l, WF x) (encList enc) := by
  intro b v r
  simp only [getList, getCount, Option.bind_eq_some_iff, Prod.exists, reads_getBe 2 _ _ _, h.row _ _ _ _, encList]
  constructor
  · rintro ⟨n, t, ⟨n', t', ⟨h1, rfl⟩, h2⟩, ⟨rfl, h3⟩, rfl⟩
    split_ifs at h2 with c
    cases h2; exact ⟨⟨c, h3⟩, by simp⟩
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    exact ⟨_, _, ⟨v.length, _, ⟨by omega, List.append_assoc ..⟩, if_pos h1⟩, ⟨rfl, h2⟩, rfl⟩

theorem length_flatMap_le {α} (enc : α → Bytes) (l : List α) (k : ℕ) (h : ∀ x ∈ l, (enc x).length ≤ k) :
    (l.flatMap enc).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    rw [List.flatMap_cons, List.length_append, List.length_cons, add_mul]; omega

theorem length_encList_le {α} (enc : α → Bytes) (l : List α) (n k : ℕ) (hn : l.length ≤ n)
    (h : ∀ x ∈ l, (enc x).length ≤ k) : (encList enc l).length ≤ 2 + n * k := by
  have := length_flatMap_le enc l k h
  have := Nat.mul_le_mul_right k hn
  rw [encList, List.length_append, length_be]; omega

end Sylvanite.Tok
