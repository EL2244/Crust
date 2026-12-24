import Refine.Nunatak.Proof.Signer.Mid
import Refine.Nunatak.Proof.Dealer.Bits
/-! # The readers of bytes, part by part -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange.Form
open Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
open _root_.Nunatak.Adder (Bit bit)
variable {α β : Type} {y rest : Bytes}

theorem bind_ok {r : Reader α} {f : α → Reader β} {b} :
    (r >>= f) y = .ok (b, rest) ↔ ∃ a m, r y = .ok (a, m) ∧ f a m = .ok (b, rest) := by
  show (r y >>= fun p => f p.1 p.2) = _ ↔ _
  cases r y with
  | error e => exact ⟨fun h => (by cases h), fun ⟨_, _, h, _⟩ => by cases h⟩
  | ok p => exact ⟨fun h => ⟨p.1, p.2, rfl, h⟩, fun ⟨a, m, e, h⟩ => (by cases e; exact h)⟩
theorem pure_ok {a b : α} : (pure a : Reader α) y = .ok (b, rest) ↔ a = b ∧ y = rest := by
  show Except.ok (a, y) = _ ↔ _
  simp
theorem map_ok {r : Reader α} {f : α → β} {b} : (f <$> r) y = .ok (b, rest) ↔ ∃ a, r y = .ok (a, rest) ∧ f a = b := by
  rw [← bind_pure_comp, bind_ok]
  simp only [pure_ok]
  exact ⟨fun ⟨a, m, e, h, g⟩ => ⟨a, g ▸ e, h⟩, fun ⟨a, e, h⟩ => ⟨a, rest, e, h, rfl⟩⟩
theorem throw_ok {e : Abort} {b : α} : (throw e : Reader α) y = .ok (b, rest) ↔ False :=
  ⟨fun h => (by cases h), False.elim⟩
theorem get_ok {z : Bytes} : (get : Reader Bytes) y = .ok (z, rest) ↔ y = z ∧ y = rest := pure_ok
theorem refuse_ok {c : Prop} {e u} : refuse c e y = .ok (u, rest) ↔ ¬ c ∧ y = rest := by
  unfold refuse
  split <;> simp [throw_ok, pure_ok, *]
theorem cut_ok {n : ℕ} {z : Bytes} : cut n y = .ok (z, rest) ↔ z.length = n ∧ y = z ++ rest := by
  unfold cut
  split
  · refine ⟨fun h => (by cases h), fun ⟨a, b⟩ => ?_⟩
    subst b; simp at *; omega
  · refine ⟨fun h => ?_, fun ⟨a, b⟩ => by subst a b; simp⟩
    cases h; exact ⟨by simp; omega, (List.take_append_drop _ _).symm⟩
theorem flagged_ok {b : Bool} : flagged y = .ok (b, rest) ↔ y = flag b ++ rest := by
  unfold flagged
  rw [bind_ok]
  constructor
  · rintro ⟨a, m, e, h⟩
    obtain ⟨-, rfl⟩ := cut_ok.1 e
    split_ifs at h with h₀ h₁
    · obtain ⟨rfl, rfl⟩ := pure_ok.1 h; rw [h₀]; rfl
    · obtain ⟨rfl, rfl⟩ := pure_ok.1 h; rw [h₁]; rfl
    · cases h
  · rintro rfl
    exact ⟨flag b, rest, cut_ok.2 ⟨rfl, rfl⟩, by cases b <;> rfl⟩
theorem optional_ok {r : Reader α} {o} : optional r y = .ok (o, rest) ↔
    ∃ m, y = flag o.isSome ++ m ∧ o.elim (m = rest) fun a => r m = .ok (a, rest) := by
  unfold optional
  simp only [bind_ok, flagged_ok]
  constructor
  · rintro ⟨b, m, rfl, h⟩
    cases b
    · obtain ⟨rfl, rfl⟩ := pure_ok.1 h; exact ⟨m, rfl, rfl⟩
    · obtain ⟨a, e, rfl⟩ := map_ok.1 h; exact ⟨m, rfl, e⟩
  · rintro ⟨m, rfl, h⟩
    cases o with
    | none => exact ⟨false, m, rfl, pure_ok.2 ⟨rfl, h⟩⟩
    | some a => exact ⟨true, m, rfl, map_ok.2 ⟨a, h, rfl⟩⟩
/-- A part after its flag, for a reader that reads the bytes e a of each value a that meets N. -/
theorem optional_iff {r : Reader α} {e : α → Bytes} {N : α → Prop} (h : ∀ y a rest, r y = .ok (a, rest) ↔ N a ∧ y = e a ++ rest)
    {o} : optional r y = .ok (o, rest) ↔ (∀ a ∈ o, N a) ∧ y = flag o.isSome ++ (o.elim [] e ++ rest) := by
  rw [optional_ok]
  cases o with
  | none => simp
  | some a => simp [h, and_comm]
theorem mapM_ok {f : ℕ → Reader α} {e : ℕ → α → Bytes} {N : ℕ → α → Prop}
    (h : ∀ i y a rest, f i y = .ok (a, rest) ↔ N i a ∧ y = e i a ++ rest) {n : ℕ} {l : List α} :
    (List.range n).mapM f y = .ok (l, rest) ↔
      l.length = n ∧ (∀ i, ∀ a ∈ l[i]?, N i a) ∧ y = (l.zipIdx.flatMap fun a => e a.2 a.1) ++ rest := by
  induction n generalizing l rest with
  | zero =>
    rw [List.range_zero, List.mapM_nil, pure_ok]
    exact ⟨fun ⟨a, b⟩ => (by subst a b; simp), fun ⟨a, _, b⟩ => by obtain rfl := List.length_eq_zero_iff.1 a; simpa using b⟩
  | succ n ih =>
    simp only [List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil, bind_ok, pure_ok, ih, h]
    constructor
    · rintro ⟨l₁, m, ⟨a₁, a₂, rfl⟩, l₂, m', ⟨a, m₁, ⟨b₁, rfl⟩, l₃, m₂, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
      refine ⟨by simp [a₁], fun i z hz => ?_, by simp [List.zipIdx_append, a₁]⟩
      by_cases c : i < l₁.length
      · exact a₂ i z (by rwa [Option.mem_def, List.getElem?_append_left c] at hz)
      · have := (List.getElem?_eq_some_iff.1 hz).1
        obtain rfl : i = l₁.length := by simp at this; omega
        obtain rfl : a = z := by simpa using hz
        exact a₁ ▸ b₁
    · rintro ⟨a₁, a₂, rfl⟩
      obtain ⟨l₁, a, rfl⟩ : ∃ l₁ a, l = l₁ ++ [a] := by
        rcases List.eq_nil_or_concat' l with rfl | x
        · cases a₁
        · exact x
      obtain rfl : l₁.length = n := by simpa using a₁
      refine ⟨l₁, e l₁.length a ++ rest, ⟨rfl, fun i z hz => a₂ i z ?_, by simp [List.zipIdx_append]⟩, [a], rest,
        ⟨a, rest, ⟨a₂ _ a (by simp), rfl⟩, [], rest, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
      rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hz).1]; exact hz
/-- A reader of n bytes through a map that has an inverse on the values that meet N. -/
theorem cut_iff {n : ℕ} {d : Bytes → α} {e : α → Bytes} {N : α → Prop} (len : ∀ a, (e a).length = n)
    (de : ∀ a, N a → d (e a) = a) (ed : ∀ z, z.length = n → N (d z) ∧ e (d z) = z) (y a rest) :
    (d <$> cut n) y = .ok (a, rest) ↔ N a ∧ y = e a ++ rest := by
  simp only [map_ok, cut_ok]
  exact ⟨fun ⟨z, ⟨l, w⟩, v⟩ => (by subst v; rw [(ed z l).2]; exact ⟨(ed z l).1, w⟩), fun ⟨u, w⟩ => ⟨e a, ⟨len a, w⟩, de a u⟩⟩

/-! ## Numbers, words and chunks -/

theorem le_number (z : Bytes) : le z.length (number z) = z := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number z) / 256 = number z by omega, ih]
    congr 1; exact Fin.ext (by simp)
theorem le_number' {z : Bytes} {n : ℕ} (h : z.length = n) : le n (number z) = z := h ▸ le_number z
theorem sum_low (N n : ℕ) : ∑ b ∈ Finset.range n, N / 2 ^ b % 2 * 2 ^ b = N % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, mul_comm]
theorem chunks (z : Bytes) (m n : ℕ) : (List.range n).flatMap (fun w => (z.drop (m * w)).take m) = z.take (m * n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.take_add]
theorem chunks_length {f : ℕ → Bytes} {m : ℕ} (h : ∀ w, (f w).length = m) (n : ℕ) : ((List.range n).flatMap f).length = m * n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ, List.flatMap_append, List.length_append, ih, Nat.mul_succ]; simp [h]
theorem chunk_at {f : ℕ → Bytes} {m : ℕ} (h : ∀ w, (f w).length = m) {n w : ℕ} (l : w < n) :
    (((List.range n).flatMap f).drop (m * w)).take m = f w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
  rw [Nat.add_assoc, List.range_add, List.flatMap_append, List.drop_left' (chunks_length h w), List.range_succ_eq_map]
  simp [List.take_left' (h w)]
theorem chunks_congr {f : ℕ → Bytes} {z : Bytes} {m n : ℕ} (l : z.length = m * n)
    (h : ∀ w < n, f w = (z.drop (m * w)).take m) : (List.range n).flatMap f = z := by
  rw [List.flatMap_congr fun w hw => h w (List.mem_range.1 hw), chunks, ← l, List.take_length]
theorem chunk_length {z : Bytes} {m n w : ℕ} (l : z.length = m * n) (h : w < n) : ((z.drop (m * w)).take m).length = m := by
  have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
  simp only [List.length_take, List.length_drop, l, Nat.mul_succ] at *; omega

/-! ## Elements, halves, levels and ends -/

theorem fieldBytes_length (e : GF) : (fieldBytes e).length = 32 := le_length _ _
theorem fieldBytes_chunk {z : Bytes} {a : ℕ} (h : ((z.drop a).take 32).length = 32) :
    fieldBytes (fieldAt z a) = (z.drop a).take 32 := by
  have := number_lt ((z.drop a).take 32)
  rw [fieldBytes, fieldAt, gfCode_gfOf (by rw [h] at this; exact this.trans_eq (by norm_num))]
  exact le_number' h
theorem fieldAt_chunk {z : Bytes} {a : ℕ} {e : GF} (h : (z.drop a).take 32 = fieldBytes e) : fieldAt z a = e := by
  rw [fieldAt, h, fieldBytes, number_le, Nat.mod_eq_of_lt ((gfCode_lt e).trans_eq (by norm_num)), gfOf_gfCode]
theorem element_ok (y : Bytes) (e : GF) (rest : Bytes) : element y = .ok (e, rest) ↔ y = fieldBytes e ++ rest :=
  (cut_iff (N := fun _ => True) fieldBytes_length (fun a _ => fieldAt_chunk (by simp [List.take_of_length_le, fieldBytes_length]))
    (fun z l => ⟨trivial, (fieldBytes_chunk (by simp [l])).trans (by simp [List.take_of_length_le, l])⟩) y e rest).trans (by simp)
theorem b32At_eq (z : Bytes) : b32At z = toB32 z := by
  funext i; simp only [b32At, toB32, bitsFrom, bitIn, bit, Nat.mul_zero, Nat.zero_add]; exact ZMod.natCast_mod _ 2
theorem end_ok (y : Bytes) (t : B32) (rest : Bytes) : (b32At <$> cut 32) y = .ok (t, rest) ↔ True ∧ y = b32Bytes t ++ rest :=
  cut_iff (N := fun _ => True) b32Bytes_length (fun a _ => (b32At_eq _).trans (toB32_b32Bytes a))
    (fun z l => ⟨trivial, by rw [b32At_eq, b32Bytes_toB32 l]⟩) y t rest
/-- The bytes of the first count values of a level. -/
def levelEnc (count : ℕ) (v : LevelVals gfField) : Bytes :=
  (List.range count).flatMap fun i => gfEnc (Check.Field.vals gfField v i)
theorem levelEnc_length (c v) : (levelEnc c v).length = 32 * c := chunks_length (fun _ => fieldBytes_length _) c
theorem level_ok {c : ℕ} (hc : c ≤ 128) (y v rest) : (levelAt c <$> cut (32 * c)) y = .ok (v, rest) ↔
    (∀ i : Fin 128, c ≤ i.val → v i = 0) ∧ y = levelEnc c v ++ rest := by
  refine cut_iff (N := fun v => ∀ i : Fin 128, c ≤ i.val → v i = 0) (levelEnc_length c) (fun v h => funext fun i => ?_)
    (fun z l => ⟨fun i h => if_neg (Nat.not_lt.2 h), chunks_congr l fun w hw => ?_⟩) y v rest
  · by_cases l : i.val < c
    · exact (if_pos l).trans (fieldAt_chunk ((chunk_at (fun _ => fieldBytes_length _) l).trans
        (congrArg gfEnc (dif_pos i.isLt))))
    · exact (if_neg l).trans (h i (Nat.not_lt.1 l)).symm
  · rw [← fieldBytes_chunk (chunk_length l hw)]
    exact congrArg gfEnc ((dif_pos (hw.trans_le hc)).trans (if_pos hw))
/-- A half that is zero outside the items and coordinates of its side. -/
def NormalHalf (p : Plan) (o : ℕ) (h : Opening .commit) : Prop :=
  ∀ k c, ¬ (k.val < p.items (sideAt p o) ∧ c.val < (sideAt p o).coords) → h k c = 0
theorem halfBytes_length (p o h) : (halfBytes p o h).length = 8 * halfWords p o := chunks_length (fun _ => le_length _ _) _
theorem side_words (s : Side) : s.coords = 64 * itemWords s ∧ 0 < itemWords s ∧ itemWords s ≤ 24 := by
  cases s <;> simp [itemWords, Side.coords]
theorem bit_of_testBit {N j : ℕ} {a : ZMod 2} (h : N.testBit j = decide (a.val = 1)) : ((N / 2 ^ j : ℕ) : ZMod 2) = a := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at h
  have := ZMod.val_lt a
  rw [← ZMod.natCast_mod, show N / 2 ^ j % 2 = a.val by omega, ZMod.natCast_zmod_val]
theorem half_ok {p : Plan} (f : p.fresh ≤ cap) (t : p.attempts.length ≤ cap) (o y h rest) :
    (halfFrom p o <$> cut (8 * halfWords p o)) y = .ok (h, rest) ↔ NormalHalf p o h ∧ y = halfBytes p o h ++ rest := by
  obtain ⟨e, pos, le24⟩ := side_words (sideAt p o)
  have items : p.items (sideAt p o) ≤ 64 := by cases sideAt p o <;> assumption
  refine cut_iff (halfBytes_length p o) (fun h n => funext fun k => funext fun c => ?_)
    (fun z l => ⟨fun k c n => if_neg n, chunks_congr l fun w hw => ?_⟩) y h rest
  · simp only [halfFrom, halfOf]
    split
    · rename_i u
      have c₁ : c.val / 64 < itemWords (sideAt p o) := by omega
      have w : k.val * itemWords (sideAt p o) + c.val / 64 < halfWords p o :=
        lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt u.1))
      obtain ⟨s₁, s₂⟩ := sum_bits (fun b => (h (toCap ((k.val * itemWords (sideAt p o) + c.val / 64) / itemWords (sideAt p o)))
        ⟨(64 * ((k.val * itemWords (sideAt p o) + c.val / 64) % itemWords (sideAt p o)) + b) % 1536,
          Nat.mod_lt _ (by norm_num)⟩).val) (fun _ => ZMod.val_lt _) 64
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range w, Option.map_some, Option.getD_some, halfBytes,
        chunk_at (fun _ => le_length _ _) w, number_le, wordOf, Nat.mod_eq_of_lt (s₁.trans_eq (by norm_num)), bit,
        bit_of_testBit (s₂ _ (Nat.mod_lt _ (by norm_num)))]
      have d₁ : (k.val * itemWords (sideAt p o) + c.val / 64) / itemWords (sideAt p o) = k.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt c₁, Nat.zero_add]
      have d₂ : (k.val * itemWords (sideAt p o) + c.val / 64) % itemWords (sideAt p o) = c.val / 64 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c₁]
      congr 1
      · exact Fin.ext (by rw [d₁]; exact Nat.mod_eq_of_lt k.isLt)
      · exact Fin.ext (by simp only [d₂, Nat.div_add_mod]; exact Nat.mod_eq_of_lt c.isLt)
    · rename_i u; exact (n k c u).symm
  · have q₁ : w / itemWords (sideAt p o) < p.items (sideAt p o) := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hw)
    have q₂ := Nat.mod_lt w pos
    have n := number_lt ((z.drop (8 * w)).take 8)
    rw [chunk_length l hw] at n
    have : wordOf p o (halfFrom p o z) w = number ((z.drop (8 * w)).take 8) := by
      rw [← Nat.mod_eq_of_lt (n.trans_eq (by norm_num : 256 ^ 8 = 2 ^ 64)), ← sum_low]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb := Finset.mem_range.1 hb
      have a₁ : w / itemWords (sideAt p o) % cap = w / itemWords (sideAt p o) := Nat.mod_eq_of_lt (by unfold cap; omega)
      have a₂ : (64 * (w % itemWords (sideAt p o)) + b) % 1536 = 64 * (w % itemWords (sideAt p o)) + b := Nat.mod_eq_of_lt (by omega)
      have a₃ : (64 * (w % itemWords (sideAt p o)) + b) / 64 = w % itemWords (sideAt p o) := by omega
      have a₄ : (64 * (w % itemWords (sideAt p o)) + b) % 64 = b := by omega
      simp only [halfFrom, halfOf, toCap, a₁, a₂, a₃, a₄, Nat.div_add_mod']
      rw [if_pos ⟨q₁, by omega⟩, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw, Option.map_some,
        Option.getD_some, bit, ZMod.val_natCast]
    rw [this]
    exact le_number' (chunk_length l hw)

end Refine.Nunatak.Engine.Exchange.Form
