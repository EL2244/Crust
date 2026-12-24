import Rime.Counted.Proof.Bytes.Write
open Cost Rime.Encoding
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted.Long
open Classical Cost.Val Rime.Counted.Strings
open Rime
open Common (Bytes)
open Cost.Data (code)
variable {α β : Type} {E : Library} {v : Val} {c c' g : Code} {k m m' n s w : ℕ}

theorem rounds_code [Data α] : ∀ l : List α, (code l).rounds = l.length
  | [] => rfl | _ :: l => congrArg (· + 1) (rounds_code l)
theorem ev_exact [Data α] {y : α} (h : Ev E v y exact c m) : ∃ j ≤ m, run E c v = pure (code y, j) :=
  let ⟨_, j, a, b, d⟩ := h.out; ⟨j, d, b ▸ a⟩
theorem again_stop {u : Val} {i : ℕ} (h : run E g v = pure (pair (num 0) u, i)) : again (run E g) (n + 1) v = pure (u, i + (n + 1).size) := by
  rw [again, h]; show (if num 0 = num 0 then (pure (u, 0) : _root_.Cost.Run _) else _).bind _ = _
  rw [if_pos rfl]; rfl
theorem again_go {u t : Val} {i j : ℕ} (h : run E g v = pure (pair (num 1) u, i)) (h' : again (run E g) n u = pure (t, j)) :
    again (run E g) (n + 1) v = pure (t, i + j + (n + 1).size) := by
  rw [again, h]; show (if num 1 = num 0 then _ else again _ n u).bind _ = _
  rw [if_neg (by simp), h']; rfl
theorem run_after {u t : Val} {i j : ℕ} (h : run E c v = pure (u, i)) (h' : run E c' u = pure (t, j)) :
    run E (.comp c' c) v = pure (t, i + j + 1) := by rw [run, h]; show (run E c' u).bind _ = _; rw [h']; rfl
theorem run_two {u t : Val} {i j : ℕ} (h : run E c v = pure (u, i)) (h' : run E c' v = pure (t, j)) :
    run E (.pair c c') v = pure (pair u t, i + j + 1) := by rw [run, h]; show (run E c' v).bind _ = _; rw [h']; rfl

abbrev pushBody (g : Code) : Code := .pair (.num 1) (.pair (.comp .snd .fst) (.pair (.comp g (.comp .fst .fst)) .snd))
abbrev pushCode (g c c' : Code) : Code := .comp .snd (.comp (.loop (pushBody g)) (.comp (.pair .fst .id) (.pair c c')))
theorem again_push [Data α] [Data β] {f : α → β} (H : ∀ a, Ev E (code a) (f a) exact g n) : ∀ (l : List α) (o : List β), l.length.size ≤ s →
    ∃ j ≤ l.length * (n + s + 13) + 1, again (run E (pushBody g)) l.length (pair (code l) (code o)) =
      pure (pair (num 0) (code ((l.map f).reverse ++ o)), j)
  | [], _, _ => ⟨1, by simp, rfl⟩
  | a :: l, o, h => by
    obtain ⟨i, hi, e⟩ := ev_exact (H a)
    obtain ⟨j, hj, e'⟩ := again_push H l (f a :: o) ((Nat.size_le_size (Nat.le_succ _)).trans h)
    rw [List.map_cons, List.reverse_cons, List.append_assoc]
    refine ⟨_, ?_, again_go (run_two rfl (run_two rfl (run_two (run_after rfl e) rfl))) e'⟩
    simp only [List.length_cons, Nat.succ_mul, Nat.size_one] at *; omega
theorem push_ev [Data α] [Data β] {f : α → β} {l : List α} {o : List β} (H : ∀ a, Ev E (code a) (f a) exact g n) (h : Ev E v l exact c m)
    (h' : Ev E v o exact c' m') (hs : l.length.size ≤ s) :
    Ev E v ((l.map f).reverse ++ o) exact (pushCode g c c') (m + m' + l.length * (n + s + 13) + 9) := by
  obtain ⟨i, hi, e⟩ := ev_exact h; obtain ⟨i', hi', e'⟩ := ev_exact h'
  obtain ⟨j, hj, e₁⟩ := again_push H l o hs
  rw [← rounds_code] at e₁
  exact ⟨_, _, run_after (run_after (run_after (run_two e e') rfl) e₁) rfl, rfl, by omega⟩
theorem turn_ev [Data α] {l : List α} (h : Ev E v l exact c m) (hs : l.length.size ≤ s) :
    Ev E v l.reverse exact (pushCode .id c (.num 0)) (m + l.length * (s + 14) + 10) :=
  ((push_ev (f := id) (o := []) (n := 1) (m' := 1) (fun _ => ev_id rfl) h ⟨_, _, rfl, rfl, le_rfl⟩ hs).as fun _ u => by simpa using u).le
    (by rw [show 1 + s + 13 = s + 14 by omega]; omega)

def twos (w : ℕ) : List ℕ → List ℕ | a :: b :: l => (a + b * 2 ^ w) :: twos w l | l => l
theorem twos_spec (w : ℕ) : ∀ l : List ℕ, (∀ a ∈ l, a < 2 ^ w) → (twos w l).length = (l.length + 1) / 2 ∧ (∀ a ∈ twos w l, a < 2 ^ (2 * w)) ∧
    Nat.ofDigits (2 ^ (2 * w)) (twos w l) = Nat.ofDigits (2 ^ w) l
  | [], _ => ⟨rfl, nofun, rfl⟩
  | [a], h => ⟨by simp [twos], fun b hb => (h b hb).trans_le (Nat.pow_le_pow_right two_pos (by omega)), by simp [twos]⟩
  | a :: b :: l, h => by
    obtain ⟨p, q, r⟩ := twos_spec w l fun y hy => h y (by simp [hy])
    have ha := h a (by simp); have hb := h b (by simp)
    have lt : b * 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by rw [two_mul, pow_add, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
    refine ⟨by simp only [twos, List.length_cons, p]; omega, List.forall_mem_cons.2 ⟨by omega, q⟩, ?_⟩
    simp only [twos, Nat.ofDigits_cons, r]; ring
abbrev left : Code := .comp .fst .snd
abbrev twosBody : Code := .ite (.comp .snd left) (.pair (.num 1) (.pair .fst (.pair (.comp .snd (.comp .snd left))
    (.pair (ap .add (.comp .fst left) (ap .shl (.comp .fst (.comp .snd left)) .fst)) (.comp .snd .snd)))))
  (.pair (.num 0) (.ite left (.pair (.comp .fst left) (.comp .snd .snd)) (.comp .snd .snd)))
theorem again_twos : ∀ (l o : List ℕ) (n : ℕ), (∀ a ∈ l, a < 2 ^ w) → l.length / 2 < n → n.size ≤ s →
    ∃ j ≤ l.length / 2 * (5 * w + w.size + s + 46) + s + 21, again (run E twosBody) n (pair (num w) (pair (code l) (code o))) =
      pure (code ((twos w l).reverse ++ o), j)
  | [], o, n + 1, _, _, hs => by
    refine ⟨_, ?_, again_stop (run_else rfl (run_two rfl (run_else rfl rfl)))⟩; simp only [Nat.size_zero]; omega
  | [a], o, n + 1, _, _, hs => by
    refine ⟨_, ?_, again_stop (run_else rfl (run_two rfl (run_then (x := code [a]) rfl nofun rfl)))⟩; simp only [Nat.size_zero]; omega
  | a :: b :: l, o, n + 1, h, hn, hs => by
    have e : (a :: b :: l).length / 2 = l.length / 2 + 1 := by simp only [List.length_cons]; omega
    obtain ⟨j, hj, e'⟩ := again_twos l ((a + b * 2 ^ w) :: o) n (fun y hy => h y (by simp [hy])) (by omega)
      ((Nat.size_le_size (Nat.le_succ _)).trans hs)
    have s₁ := Nat.size_le.2 (h a (by simp)); have hb := h b (by simp); have s₂ := Nat.size_le.2 hb
    have s₃ : (b * 2 ^ w).size ≤ 2 * w := Nat.size_le.2 (by rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_pos_right hb (by positivity))
    rw [twos, List.reverse_cons, List.append_assoc]
    refine ⟨_, ?_, again_go (run_then (x := code (b :: l)) rfl nofun rfl) e'⟩
    rw [e, Nat.succ_mul]; simp only [Val.fst, Val.snd, Val.nat, code, List.foldr, Nat.size_one]; omega
abbrev roundBody : Code := .ite (.comp .snd .snd) (.pair (.num 1) (.pair (ap .add .fst .fst)
  (pushCode .id (.comp (.loop twosBody) (.pair .snd (.pair .fst (.pair .snd (.num 0))))) (.num 0)))) (.pair (.num 0) .id)
theorem round_run {l : List ℕ} (e : l.length = k + 2) (h : ∀ a ∈ l, a < 2 ^ w) (hl : k + 2 ≤ 2 ^ 248) (hw : w < 2 ^ 257) :
    ∃ i ≤ 5 * ((k + 2) / 2 * w) + 552 * ((k + 2) / 2) + 263 * ((k + 3) / 2) + 818,
      run E roundBody (pair (num w) (code l)) = pure (pair (num 1) (pair (num (2 * w)) (code (twos w l))), i) := by
  have s₁ : l.length.size ≤ 249 := Nat.size_le.2 (by omega)
  have s₂ := Nat.size_le.2 hw
  have p := (twos_spec w l h).1
  obtain ⟨j, hj, e₁⟩ := again_twos (E := E) l [] l.length h (by omega) s₁
  rw [← rounds_code, List.append_nil] at e₁
  have A : Ev E (pair (num w) (code l)) (twos w l).reverse exact (.comp (.loop twosBody) (.pair .snd (.pair .fst (.pair .snd (.num 0))))) (7 + j + 1) :=
    ⟨_, _, run_after rfl e₁, rfl, le_rfl⟩
  obtain ⟨i, hi, e₂⟩ := ev_exact (turn_ev (s := 249) A (Nat.size_le.2 (by rw [List.length_reverse]; omega)))
  rw [List.reverse_reverse] at e₂
  rw [two_mul w]
  refine ⟨_, ?_, run_then (x := (code l).snd) rfl ?_ (run_two rfl (run_two rfl e₂))⟩
  · have := Nat.mul_le_mul_left (l.length / 2) (show 5 * w + w.size + 249 + 46 ≤ 5 * w + 552 by omega)
    rw [List.length_reverse, p] at hi
    rw [e] at hi hj this
    have : (k + 2) / 2 * (5 * w + 552) = 5 * ((k + 2) / 2 * w) + 552 * ((k + 2) / 2) := by ring
    simp only [Val.fst, Val.snd, Val.nat, Nat.size_one]; omega
  · match l, e with | _ :: _ :: _, _ => nofun
theorem again_rounds : ∀ (J n w k : ℕ) (l : List ℕ), J ≤ n → n ≤ 248 → l.length = k + 1 → k + 1 ≤ 2 ^ J → (∀ a ∈ l, a < 2 ^ w) → k * w < 2 ^ 257 →
    ∃ j u, again (run E roundBody) n (pair (num w) (code l)) = pure (pair u (code [Nat.ofDigits (2 ^ w) l]), j) ∧
      2 * j + (if k = 0 then 0 else 5 * w) ≤ 5 * (J * (k * w)) + 10 * (k * w) + 3808 * k + 30
  | J, n, w, 0, [a], _, hn, _, _, _, _ => by
    rw [Nat.ofDigits_singleton]
    cases n with
    | zero => exact ⟨1, _, rfl, by simp⟩
    | succ n =>
      have : (n + 1).size ≤ 8 := Nat.size_le.2 (by omega)
      exact ⟨_, _, again_stop (run_else rfl rfl), by simp only [if_true, Nat.size_zero]; omega⟩
  | 0, _, _, k + 1, _, _, _, _, h, _, _ => by omega
  | J + 1, n + 1, w, k + 1, l, hJ, hn, e, hk, h, hw => by
    have w₁ : w ≤ (k + 1) * w := Nat.le_mul_of_pos_left _ (by omega)
    have top : 2 ^ (J + 1) ≤ 2 ^ 248 := Nat.pow_le_pow_right two_pos (by omega)
    obtain ⟨i, hi, e₁⟩ := round_run (E := E) e h (by omega) (by omega)
    obtain ⟨p, q, r⟩ := twos_spec w l h
    have t₁ : (k + 1) / 2 * (2 * w) ≤ (k + 1) * w := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have t₂ : 2 * ((k + 2) / 2 * w) ≤ (k + 1) * w + w := by rw [← mul_assoc, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have t₃ := Nat.mul_le_mul_left J t₁
    obtain ⟨j, u, e₂, hj⟩ := again_rounds J n (2 * w) ((k + 1) / 2) (twos w l) (by omega) (by omega) (by omega) (by omega) q (by omega)
    have : (n + 1).size ≤ 8 := Nat.size_le.2 (by omega)
    refine ⟨_, u, r ▸ again_go e₁ e₂, ?_⟩
    rw [if_neg (by omega), Nat.succ_mul J]
    split_ifs at hj with z
    · obtain rfl : k = 0 := by omega
      simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.reduceDiv] at *; omega
    · have : (k + 3) / 2 ≤ (k + 2) / 2 + 1 ∧ 1 ≤ (k + 2) / 2 ∧ (k + 1) / 2 + (k + 2) / 2 = k + 1 := by omega
      omega

def joinLong : Code := .comp (.comp .fst .snd) (.comp (.loop roundBody) (.pair (.num 248) (.pair (.num 512)
  (pushCode (ap .low .id (.num 512)) (pushCode .id .id (.num 0)) (.pair (.num 1) (.num 0))))))
instance : _root_.Cost.Sized joinLong 230 := ⟨by decide⟩
theorem join_log {J : ℕ} (l : List Dig) (hJ : J ≤ 248) (h : l.length + 1 ≤ 2 ^ J) :
    Ev E (code l) (digs l) exact joinLong ((1280 * J + 5527) * l.length + 70) := by
  have top : 2 ^ J ≤ 2 ^ 248 := Nat.pow_le_pow_right two_pos hJ
  have s₁ : l.length.size ≤ 249 := Nat.size_le.2 (by omega)
  have cut (d : Dig) : Ev E (code d) (body d.bytes) exact (ap .low .id (.num 512)) 538 := by
    have := pack_mod d.bytes []
    rw [List.append_nil, bytes_length] at this
    refine ⟨_, _, rfl, congrArg num this, ?_⟩
    change 1 + (Nat.size 512 + 1) + 1 + ((pack d.bytes).size + Nat.size 512 + 1) + 1 ≤ _
    rw [size_pack, bytes_length]; decide
  have A := push_ev (o := [1]) (c' := .pair (.num 1) (.num 0)) (m' := 4) (s := 249) cut (turn_ev (E := E) (ev_id rfl) s₁) ⟨_, _, rfl, rfl, by decide⟩ (by rwa [List.length_reverse])
  rw [List.map_reverse, List.reverse_reverse, List.length_reverse] at A
  obtain ⟨i, hi, e₁⟩ := ev_exact A
  obtain ⟨j, u, e₂, hj⟩ := again_rounds (E := E) J 248 512 l.length ((l.map fun d => body d.bytes) ++ [1]) hJ le_rfl (by simp) h (by
    simp only [List.mem_append, List.mem_map, List.mem_singleton]
    rintro _ (⟨d, -, rfl⟩ | rfl)
    · simpa [bytes_length] using body_lt d.bytes
    · norm_num) (by omega)
  refine ⟨_, _, run_after (run_after (run_two rfl (run_two rfl e₁)) e₂) rfl, congrArg num ?_, ?_⟩
  · rw [Nat.ofDigits_append, ← body_rows (m := 64) bytes_length, List.length_map, Nat.ofDigits_singleton, ← pow_mul]
    change _ = pack _
    rw [pack_eq, digs, Encoding.flat_len _ 64 bytes_length, mul_one, ← mul_assoc]; rfl
  · have : J * (l.length * 512) = 512 * (J * l.length) := by ring
    have : (1280 * J + 5527) * l.length = 1280 * (J * l.length) + 5527 * l.length := by ring
    simp +ground only; omega
theorem digs_size : ∀ l : List Dig, (code l).size = 515 * l.length + 1
  | [] => rfl
  | d :: l => by have := digs_size l; have := Witness.b_size d; change (code d).size + (code l).size + 1 = _; simp only [List.length_cons]; omega
theorem join_long (l : List Dig) (h : (code l).size < 2 ^ 257) : Ev E (code l) (digs l) exact joinLong (322967 * l.length + 70) :=
  join_log (J := 248) l le_rfl (by rw [digs_size] at h; omega)
end Rime.Counted.Long
