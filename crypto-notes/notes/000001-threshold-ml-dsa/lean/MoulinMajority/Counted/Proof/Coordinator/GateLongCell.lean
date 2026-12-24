import MoulinMajority.Counted.Proof.Programs.ByteRep
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Shared.Games Shared.GamesMoulin Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {E : Library} {v : Val} {c c' : Code} {a b m m' n N w x j : ℕ}

def cellOf (x w j : ℕ) : ℕ := x / 2 ^ (w * j) % 2 ^ w
theorem cellOf_lt : cellOf x w j < 2 ^ w := Nat.mod_lt _ (by positivity)
theorem cellOf_sized : sized (w + 1) (cellOf x w j) (num (cellOf x w j)) := ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 cellOf_lt)⟩
theorem cellOf_even : cellOf x w (2 * j) = cellOf x (2 * w) j % 2 ^ w := by
  unfold cellOf
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), show w * (2 * j) = 2 * w * j by ring]
theorem cellOf_odd : cellOf x w (2 * j + 1) = cellOf x (2 * w) j / 2 ^ w := by
  unfold cellOf
  rw [show 2 ^ (2 * w) = 2 ^ w * 2 ^ w by ring, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add,
    show w * (2 * j + 1) = 2 * w * j + w by ring]
theorem cellOf_double : cellOf x (2 * w) j = cellOf x w (2 * j) + cellOf x w (2 * j + 1) * 2 ^ w := by
  rw [cellOf_even, cellOf_odd, mul_comm _ (2 ^ w), Nat.mod_add_div]
theorem cellOf_far (h : x < 2 ^ (w * n)) (e : n ≤ j) : cellOf x w j = 0 := by
  rw [cellOf, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ e))), Nat.zero_mod]
abbrev fillCode (c' c : Code) : Code := upToBy c' (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst)))
theorem evFill {f : ℕ → ℕ} (hn : Ev E v n (upto N) c' m') (h : ∀ j < n, Ev E (pair v (num j)) (f j) (sized (b + 1)) c m)
    (z : ∀ j, n ≤ j → f j = 0) : Ev E v f (table (sized (b + 1))) (fillCode c' c) (N * (m + 4 * N.size + 30) + m' + 10) :=
  (Ev.upToBy (x := ()) (r := fun _ s => s = num 0) (m := m + 2 * N.size + 11)
    (fun i s => ∀ j, if j < i then sized (b + 1) (f j) (s.get (num j).path) else s.get (num j).path = num 0) hn
    ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e j => by rw [e, if_neg (Nat.not_lt_zero _), get_zero]) (fun i e s u => by
      obtain ⟨w, j, h1, h2, h3⟩ := (h i e).out
      have := Nat.size_le_size (e.le.trans hn.most)
      refine ⟨s.put (num i).path w, 1 + (3 + (1 + j + 1) + 1) + 1 + 2 * (i.size + 1) + 1, ?_, fun y => ?_, by omega⟩
      · simp only [run]; show ((((run E c (pair v (num i))).bind _).bind _).bind _).bind _ = _
        rw [h1]; rfl
      · rw [get_put]; have := u y
        by_cases g : y = i
        · subst g; simpa using h2
        · have g' : y < i + 1 ↔ y < i := by omega
          simpa [g, g'] using this)
    fun s u j => by
      have := u j
      split_ifs at this with g
      · exact this
      · rw [z j (by omega)]; exact ⟨this, (show s.get (num j).path = _ from this) ▸ Nat.le_add_left 1 b⟩).le (by
    have := Nat.mul_le_mul_left N (show m + 2 * N.size + 11 + 2 * N.size + 17 ≤ m + 4 * N.size + 30 by omega)
    simp only [Nat.size_zero]; omega)
theorem evGet {f : ℕ → ℕ} (h : Ev E v f (table (sized a)) c m) (h' : Ev E v j (sized b) c' m') :
    Ev E v (f j) (sized a) (ap .get c c') (m + m' + 1 + 2 * b + 1) := have : Source v f := ⟨⟩; inferInstance
theorem num_sized (h : x < 2 ^ 300) : sized 301 x (num x) := ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 h)⟩
theorem fill_le (hn : n < 2 ^ 300) (h : m ≤ 4 * w + 2800) : n * (m + 4 * n.size + 30) + 3 + 10 ≤ 4 * (n * w) + 2 ^ 12 * n + 16 := by
  have := Nat.size_le.2 hn
  have := Nat.mul_le_mul_left n (show m + 4 * n.size + 30 ≤ 4 * w + 2 ^ 12 by omega)
  rw [Nat.mul_add n (4 * w), Nat.mul_left_comm, mul_comm n (2 ^ 12)] at this; omega
theorem halve_made : Made 100 fun g => ∀ E x w n t, w < 2 ^ 300 → n < 2 ^ 300 → x < 2 ^ (w * n) →
    table (sized (2 * w + 1)) (cellOf x (2 * w)) t →
    Ev E (pair t (pair (num w) (num n))) (cellOf x w) (table (sized (w + 1))) g (4 * (n * w) + 2 ^ 12 * n + 16) := by
  apply Exists.intro; refine ⟨fun E x w n t hw hn hx ht => ?_, ?_⟩
  · apply Ev.le (hm := fill_le hn le_rfl)
    apply evFill (m' := 3) (c' := .comp .snd .snd) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ (z := fun j => cellOf_far hx)
    intro j e
    have T : Ev E (pair (pair t (pair (num w) (num n))) (num j)) _ _ (.comp .fst .fst) 3 := ⟨_, _, rfl, ht, le_rfl⟩
    have W : Ev E (pair (pair t (pair (num w) (num n))) (num j)) _ _ (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, num_sized hw, le_rfl⟩
    have J : Ev E (pair (pair t (pair (num w) (num n))) (num j)) _ _ .snd 1 := ev_snd (num_sized (e.trans hn))
    have A := evGet T (J.shr (ev_num 1 2))
    refine ((J.low (ev_num 1 2)).branch (p := j % 2 = 1) (fun _ u => by rw [u.1]; simp [code])
      (fun p => (A.shr W).as fun _ u => ?_) fun p => (A.low W).as fun _ u => ?_).le (by omega)
    · rw [u.1, ← cellOf_odd, show 2 * (j / 2 ^ 1) + 1 = j by omega]; exact cellOf_sized
    · rw [u.1, ← cellOf_even, show 2 * (j / 2 ^ 1) = j by omega]; exact cellOf_sized
  · exact Sized.out.trans (by decide +kernel)
theorem double_made : Made 100 fun g => ∀ E x w n t, w < 2 ^ 300 → n < 2 ^ 299 → x < 2 ^ (2 * w * n) →
    table (sized (w + 1)) (cellOf x w) t →
    Ev E (pair t (pair (num w) (num n))) (cellOf x (2 * w)) (table (sized (2 * w + 1))) g (4 * (n * (2 * w)) + 2 ^ 13 * n + 16) := by
  apply Exists.intro; refine ⟨fun E x w n t hw hn hx ht => ?_, ?_⟩
  · apply Ev.le (hm := (fill_le (n := n) (w := 2 * w + 1024) (by omega) le_rfl).trans (by rw [Nat.mul_add n]; omega))
    apply evFill (m' := 3) (c' := .comp .snd .snd) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ (z := fun j => cellOf_far hx)
    intro j e
    have T : Ev E (pair (pair t (pair (num w) (num n))) (num j)) _ _ (.comp .fst .fst) 3 := ⟨_, _, rfl, ht, le_rfl⟩
    have W : Ev E (pair (pair t (pair (num w) (num n))) (num j)) _ _ (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, num_sized hw, le_rfl⟩
    have J : Ev E (pair (pair t (pair (num w) (num n))) (num j)) _ _ .snd 1 := ev_snd (num_sized (x := j) (by omega))
    have D := J.shl (ev_num 1 2) le_rfl
    have O := ev_num (E := E) (v := pair (pair t (pair (num w) (num n))) (num j)) 1 2
    have A := evGet T D
    have B := (evGet T (inferInstance : Ev E _ (j * 2 ^ 1 + 1) _ _ _)).shl W le_rfl
    refine ((inferInstance : Ev E _ (cellOf x w (j * 2 ^ 1) + cellOf x w (j * 2 ^ 1 + 1) * 2 ^ w) _ _ _).as fun _ u => ?_).le (by omega)
    rw [u.1, show j * 2 ^ 1 = 2 * j by omega, ← cellOf_double]; exact cellOf_sized
  · exact Sized.out.trans (by decide +kernel)
theorem wide_lt {W L i : ℕ} (hW : W ≤ 536) (hL : L ≤ 258) (e : i ≤ L) : W * 2 ^ i < 2 ^ 299 :=
  (Nat.mul_le_mul hW (Nat.pow_le_pow_right two_pos (e.trans hL))).trans_lt (by norm_num)
theorem rounds_le {L P m' : ℕ} (hL : L ≤ 258) (h : m ≤ P + 2 ^ 12) (h' : m' ≤ 1000) :
    L * (m + 2 * L.size + 17) + m' + 3 + 9 ≤ 258 * P + 2 ^ 21 := by
  have := Nat.size_le.2 (show L < 2 ^ 9 by omega)
  have := Nat.mul_le_mul hL (show m + 2 * L.size + 17 ≤ P + (2 ^ 12 + 35) by omega)
  omega
theorem split_made : Made 200 fun g => ∀ E x W L, W ≤ 536 → L ≤ 258 → x < 2 ^ (W * 2 ^ L) →
    Ev E (pair (num x) (pair (num W) (num L))) (cellOf x W) (table (sized (W + 1))) g (258 * (6240 * 2 ^ L) + 2 ^ 21) := by
  apply Exists.intro; refine ⟨fun E x W L hW hL hx => ?_, ?_⟩
  · apply Ev.le (hm := rounds_le (m' := 8) hL le_rfl (by omega))
    apply Ev.upToBy (N := L) (c'' := .comp .snd .snd) (m'' := 3) (x := ()) (r := fun _ s => s = (num 0).put (num 0).path (num x))
      (c' := ap .put (.num 0) (.pair (.num 0) .fst))
      (fun i s => table (sized (W * 2 ^ (L - i) + 1)) (cellOf x (W * 2 ^ (L - i))) s) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
      ⟨_, _, rfl, rfl, le_rfl⟩ (stop := fun s u => by simpa using u)
    · intro s e j
      have : s.get (code j).path = num (cellOf x (W * 2 ^ (L - 0)) j) := by
        rw [e]; change Val.get _ (num j).path = _; rw [get_put, get_zero]; split_ifs with g
        · rw [Val.num.inj g, cellOf, Nat.mul_zero, pow_zero, Nat.div_one, Nat.sub_zero, Nat.mod_eq_of_lt hx]
        · rw [cellOf_far (n := 1) (by simpa using hx) (by by_contra q; exact g (congrArg num (by omega)))]
      rw [this]; exact cellOf_sized
    · intro i e s u
      have I : Ev E (pair (pair (pair (num x) (pair (num W) (num L))) (num i)) s) i (sized 10) (.comp .snd .fst) 3 :=
        ⟨_, _, rfl, (⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩ : sized 10 i (num i)), le_rfl⟩
      have L' : Ev E (pair (pair (pair (num x) (pair (num W) (num L))) (num i)) s) L (sized 10) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 :=
        ⟨_, _, rfl, (⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩ : sized 10 L (num L)), le_rfl⟩
      have W' : Ev E (pair (pair (pair (num x) (pair (num W) (num L))) (num i)) s) W (sized 12) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 :=
        ⟨_, _, rfl, (⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩ : sized 12 W (num W)), le_rfl⟩
      have O := ev_num (E := E) (v := pair (pair (pair (num x) (pair (num W) (num L))) (num i)) s) 1 2
      have A := W'.shl (d := 258) (inferInstance : Ev E _ (L - (i + 1)) _ _ _) (by omega)
      have B := O.shl (d := 258) (inferInstance : Ev E _ (i + 1) _ _ _) (by omega)
      have e1 : W * 2 ^ (L - i) = 2 * (W * 2 ^ (L - (i + 1))) := by rw [show L - i = L - (i + 1) + 1 by omega]; ring
      have e2 : 1 * 2 ^ (i + 1) * (W * 2 ^ (L - (i + 1))) = W * 2 ^ L := by
        rw [show 2 ^ L = 2 ^ (i + 1) * 2 ^ (L - (i + 1)) by rw [← pow_add]; congr 1; omega]; ring
      have e3 := Nat.pow_le_pow_right two_pos (show i + 1 ≤ L from e)
      have e4 := Nat.mul_le_mul_right (2 ^ L) hW
      have e5 := wide_lt hW hL (Nat.sub_le L (i + 1)); have e6 := wide_lt (W := 1) (by norm_num) hL (show i + 1 ≤ L from e)
      refine (((ev_snd (r := fun _ t => t = s) (x := ()) rfl).two (A.two B)).comp (c' := halve_made.code)
        (m' := 4 * (W * 2 ^ L) + 2 ^ 12 * (1 * 2 ^ (i + 1)) + 16) fun _ ⟨_, _, q, q1, _, _, q', q2, q3⟩ => ?_).le (by omega)
      subst q q1 q'; rw [q2.1, q3.1, ← e2]
      exact (halve_made.spec E x (W * 2 ^ (L - (i + 1))) (1 * 2 ^ (i + 1)) _ (by omega) (by omega) (by rw [mul_comm, e2]; exact hx) (e1 ▸ u)).as fun _ => id
  · exact Sized.out.trans (by decide +kernel)
theorem glue_made : Made 200 fun g => ∀ E x W L t, W ≤ 536 → L ≤ 258 → x < 2 ^ (W * 2 ^ L) → table (sized (W + 1)) (cellOf x W) t →
    Ev E (pair t (pair (num W) (num L))) x (sized (W * 2 ^ L + 1)) g (258 * (10336 * 2 ^ L) + 2 ^ 21 + 6) := by
  apply Exists.intro; refine ⟨fun E x W L t hW hL hx ht => ?_, ?_⟩
  · apply Ev.as (e := cellOf x (W * 2 ^ L) 0) (hr := fun _ u => by
      rwa [cellOf, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx] at u)
    apply Ev.le (m := 258 * (10336 * 2 ^ L) + 2 ^ 21 + 1 + 1 + 2 * 1 + 1) (hm := by omega)
    apply evGet (h' := ev_num 0 1)
    apply Ev.le (hm := rounds_le (m' := 1) hL le_rfl (by omega))
    apply Ev.upToBy (N := L) (c'' := .comp .snd .snd) (m'' := 3) (x := ()) (r := fun _ s => s = t) (c' := .fst)
      (fun i s => table (sized (W * 2 ^ i + 1)) (cellOf x (W * 2 ^ i)) s) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
      ⟨_, _, rfl, rfl, le_rfl⟩ (fun s e => by simpa [e] using ht) (stop := fun s u => u)
    · intro i e s u
      have I : Ev E (pair (pair (pair t (pair (num W) (num L))) (num i)) s) i (sized 10) (.comp .snd .fst) 3 :=
        ⟨_, _, rfl, (⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩ : sized 10 i (num i)), le_rfl⟩
      have L' : Ev E (pair (pair (pair t (pair (num W) (num L))) (num i)) s) L (sized 10) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 :=
        ⟨_, _, rfl, (⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩ : sized 10 L (num L)), le_rfl⟩
      have W' : Ev E (pair (pair (pair t (pair (num W) (num L))) (num i)) s) W (sized 12) (.comp .fst (.comp .snd (.comp .fst .fst))) 7 :=
        ⟨_, _, rfl, (⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩ : sized 12 W (num W)), le_rfl⟩
      have O := ev_num (E := E) (v := pair (pair (pair t (pair (num W) (num L))) (num i)) s) 1 2
      have A := W'.shl (d := 258) I (by omega)
      have B := O.shl (d := 258) (inferInstance : Ev E _ (L - (i + 1)) _ _ _) (by omega)
      have e1 : W * 2 ^ (i + 1) = 2 * (W * 2 ^ i) := by ring
      have e2 : 1 * 2 ^ (L - (i + 1)) * (2 * (W * 2 ^ i)) = W * 2 ^ L := by
        rw [show 2 ^ L = 2 ^ (i + 1) * 2 ^ (L - (i + 1)) by rw [← pow_add]; congr 1; omega]; ring
      have e3 := Nat.pow_le_pow_right two_pos (Nat.sub_le L (i + 1))
      have e4 := Nat.mul_le_mul_right (2 ^ L) hW
      have e5 := wide_lt hW hL e.le; have e6 := wide_lt (W := 1) (by norm_num) hL (Nat.sub_le L (i + 1))
      refine (((ev_snd (r := fun _ t => t = s) (x := ()) rfl).two (A.two B)).comp (c' := double_made.code)
        (m' := 4 * (W * 2 ^ L) + 2 ^ 13 * (1 * 2 ^ (L - (i + 1))) + 16) fun _ ⟨_, _, q, q1, _, _, q', q2, q3⟩ => ?_).le (by omega)
      subst q q1 q'; rw [q2.1, q3.1, ← e2]
      exact (double_made.spec E x _ _ _ (by omega) e6 (by rw [mul_comm, e2]; exact hx) u).as fun _ g => e1 ▸ g
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Gate
