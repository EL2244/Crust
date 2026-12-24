import MoulinMajority.Counted.Proof.Programs.BackStream
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Forgery.Route
open Classical Shared.Games Shared.GamesMoulin Cost.Val MoulinMajority.Counted.Programs.Back
open Cost.Data (code)
variable {E : Library} {v t : Val} {c c' : Code} {a b h j m m' n x y L : ℕ}

def slice (x h j : ℕ) : ℕ := x / 2 ^ (j * h) % 2 ^ h
theorem size_slice (x h j : ℕ) : (slice x h j).size ≤ h := Nat.size_le.2 (Nat.mod_lt _ (by positivity))
theorem slice_zero (e : x.size ≤ h) : slice x h 0 = x := by
  rw [slice, zero_mul, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (Nat.size_le.1 e)]
theorem slice_join (x h j : ℕ) : slice x h (j * 2 ^ 1) + slice x h (j * 2 ^ 1 + 1) * 2 ^ h = slice x (2 * h) j := by
  rw [slice, slice, slice, two_mul h, pow_add, Nat.mod_mul, add_mul, one_mul, pow_add, ← Nat.div_div_eq_div_mul,
    show j * 2 ^ 1 * h = j * (h + h) by ring, mul_comm (2 ^ h)]
theorem slice_half (x h j : ℕ) : slice x (2 * h) (j / 2 ^ 1) / 2 ^ (j % 2 ^ 1 * h) % 2 ^ h = slice x h j := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have e : j / 2 ^ 1 * (2 * h) + j % 2 ^ 1 * h = j * h := by
    conv_rhs => rw [← Nat.div_add_mod' j (2 ^ 1)]
    ring
  have : j % 2 ^ 1 * h ≤ 1 * h := Nat.mul_le_mul_right _ (by omega)
  simp only [slice, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases l : i < h
  · rw [show i + j % 2 ^ 1 * h + j / 2 ^ 1 * (2 * h) = i + j * h by omega, decide_eq_true (show i + j % 2 ^ 1 * h < 2 * h by omega), Bool.true_and]
  · simp [l]
def slices (x h n : ℕ) (t : Val) : Prop := ∀ j < n, t.get (num j).path = num (slice x h j)
def blocks (x b n : ℕ) (t : Val) : Prop := ∀ j < n, t.get (num j).path = num (slice x b j + 1 * 2 ^ b)
abbrev is (t : Val) : _root_.Cost.Rep Unit := fun _ w => w = t
theorem ev_cell (hT : Ev E v () (is t) c m) (hJ : Ev E v j (sized 32) c' m') (e : t.get (num j).path = num y) (hy : y.size < a) :
    Ev E v y (sized a) (ap .get c c') (m + m' + 1 + 64 + 1) := hT.op .get hJ fun u u' p p' => by
  obtain ⟨rfl, q⟩ := sized_num.1 p'
  exact ⟨sized_num.2 ⟨p ▸ e, hy⟩, Nat.mul_le_mul_left 2 p'.2⟩

abbrev pass (c : Code) : Code := overCode (.comp .fst .fst) (.num 0) c
abbrev cT : Code := .comp .snd .fst
abbrev cH : Code := .comp .snd (.comp .fst .fst)
theorem pass_ev {P : ℕ → ℕ} (hn : n.size ≤ 29) (hh : h.size ≤ 29) (step : ∀ j < n, ∀ w, Ev E w () (is t) cT 3 → Ev E w j (sized 30) .snd 1 →
      Ev E w h (sized 30) cH 5 → Ev E w (P j) (sized b) c m) :
    Ev E (pair (pair (num n) (num h)) t) () (fun _ s => s.size ≤ 1 + n * (b + 4 * wd n) ∧ ∀ j < n, s.get (num j).path = num (P j)) (pass c)
      (n * (m + 144) + 13) := by
  refine (Ev.over (P := fun j u => u = num (P j)) (B := n) (N := n) (K := n) (a := 1) (m := m) (m'' := 3) (m' := 1) ⟨_, 3, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
    ⟨_, 1, rfl, ⟨le_rfl, fun j e e' => by omega⟩, le_rfl⟩ fun j e => ?_).le ?_
  · have := Nat.size_le_size e.le
    exact (step j e _ ⟨_, 3, rfl, rfl, le_rfl⟩ ⟨_, 1, rfl, sized_num.2 ⟨rfl, by omega⟩, le_rfl⟩
      ⟨_, 5, rfl, sized_num.2 ⟨rfl, by omega⟩, le_rfl⟩).as fun _ => id
  · have := Nat.mul_le_mul_left n (show m + 4 * n.size + 28 ≤ m + 144 by omega); omega
abbrev halveCode : Code := pass (ap .low (ap .shr (ap .get cT (ap .shr .snd (.num 1))) (ap .mul (ap .low .snd (.num 1)) cH)) cH)
theorem halve_ev (hn : n.size ≤ 29) (hh : h.size ≤ 29) (e : n = 2 * a) (ht : slices x (2 * h) a t) :
    Ev E (pair (pair (num n) (num h)) t) () (fun _ => slices x h n) halveCode (n * (4 * h + 440) + 13) := by
  refine (pass_ev (P := slice x h) (b := 2 * h + 1) (m := 4 * h + 296) hn hh fun j l w T J H => ?_).as fun _ p => p.2
  have A := ev_cell (a := 2 * h + 1) T ((J.shr (ev_num 1 2)).as fun _ p => And.intro p.1 (p.2.trans (by decide))) (ht _ (by omega))
    (Nat.lt_succ_of_le (size_slice ..))
  have B := (J.low (ev_num 1 2)).tight (b := 2) (Nat.succ_le_succ (Nat.size_le.2 (Nat.mod_lt _ (by decide))))
  have C := (inferInstance : Ev E w (j % 2 ^ 1 * h) _ _ _)
  exact (((A.shr C).low H).as fun _ p => slice_half x h j ▸ p).le (by omega)
abbrev twice : Code := ap .shl .snd (.num 1)
abbrev mergeCode : Code := pass (ap .add (ap .get cT twice) (ap .shl (ap .get cT (ap .add twice (.num 1))) cH))
theorem merge_ev (hn : n.size ≤ 29) (hh : h.size ≤ 29) (e : a = 2 * n) (ht : slices x h a t) :
    Ev E (pair (pair (num n) (num h)) t) () (fun _ => slices x (2 * h) n) mergeCode (n * (5 * h + 440) + 13) := by
  refine (pass_ev (P := slice x (2 * h)) (b := 2 * h + 2) (m := 5 * h + 296) hn hh fun j l w T J H => ?_).as fun _ p => p.2
  have D := J.shl (ev_num 1 2) le_rfl
  have A := ev_cell (a := h + 1) T (D.as fun _ p => And.intro p.1 (p.2.trans (by decide))) (ht _ (by omega))
    (Nat.lt_succ_of_le (size_slice ..))
  have B := (ev_cell (a := h + 1) T (inferInstance : Ev E w (j * 2 ^ 1 + 1) _ (ap .add twice (.num 1)) _) (ht _ (by omega))
    (Nat.lt_succ_of_le (size_slice ..))).shl H le_rfl
  have C := (inferInstance : Ev E w (slice x h (j * 2 ^ 1) + slice x h (j * 2 ^ 1 + 1) * 2 ^ h) _ _ _)
  exact (C.as fun _ p => And.intro (slice_join x h j ▸ p.1) (p.2.trans (by omega))).le (by omega)
abbrev capCode : Code := pass (ap .add (ap .get cT .snd) (ap .shl (.num 1) cH))
theorem cap_ev (hn : n.size ≤ 29) (hh : h.size ≤ 29) (ht : slices x h n t) :
    Ev E (pair (pair (num n) (num h)) t) () (fun _ s => s.size ≤ 1 + n * (h + 3 + 4 * wd n) ∧ blocks x h n s) capCode (n * (3 * h + 280) + 13) := by
  refine pass_ev (P := fun j => slice x h j + 1 * 2 ^ h) (m := 3 * h + 136) hn hh fun j l w T J H => ?_
  have A := ev_cell (a := h + 1) T (J.as fun _ p => And.intro p.1 (p.2.trans (by decide))) (ht _ l) (Nat.lt_succ_of_le (size_slice ..))
  have B := (ev_num (E := E) (v := w) 1 2).shl H le_rfl
  have C := (inferInstance : Ev E w (slice x h j + 1 * 2 ^ h) _ _ _)
  exact (C.as fun _ p => And.intro p.1 (p.2.trans (by omega))).le (by omega)
abbrev bareCode : Code := pass (ap .low (ap .get cT .snd) cH)
theorem bare_ev (hn : n.size ≤ 29) (hh : h.size ≤ 29) (ht : blocks x h n t) :
    Ev E (pair (pair (num n) (num h)) t) () (fun _ => slices x h n) bareCode (n * (h + 280) + 13) := by
  refine (pass_ev (P := slice x h) (b := h + 2) (m := h + 136) hn hh fun j l w T J H => ?_).as fun _ p => p.2
  have s := Nat.size_le.1 (size_slice x h j)
  have A := ev_cell (a := h + 2) T (J.as fun _ p => And.intro p.1 (p.2.trans (by decide))) (ht _ l) (size_lt.2 (by rw [pow_succ]; omega))
  exact ((A.low H).as fun _ p => by rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s] at p).le (by omega)

theorem feed {α : Type} {e : α} {r : _root_.Cost.Rep α} {T : _root_.Cost.Rep Unit} {c'' d : Code} {m'' k : ℕ} (hn : Ev E v n (sized a) c m)
    (hh : Ev E v h (sized b) c' m') (hT : Ev E v () T c'' m'') (H : ∀ t, T () t → Ev E (pair (pair (num n) (num h)) t) e r d k) :
    Ev E v e r (.comp d (.pair (.pair c c') c'')) (m + m' + 1 + m'' + 1 + k + 1) :=
  ((hn.two hh).two hT).comp fun _ ⟨_, t, e, ⟨_, _, e', p, p'⟩, q⟩ => by rw [e, e', p.1, p'.1]; exact H t q
theorem level_facts {i : ℕ} (hb : 0 < b) (hW : b * 2 ^ L < 2 ^ 29) (hi : i ≤ L) :
    i ≤ 28 ∧ i.size ≤ 5 ∧ 2 ^ i ≤ 2 ^ L ∧ (2 ^ i).size ≤ 29 ∧ (b * 2 ^ i).size ≤ 29 := by
  have p := Nat.pow_le_pow_right two_pos hi
  have q := Nat.mul_le_mul_left b p
  have r := Nat.le_mul_of_pos_left (2 ^ i) hb
  have l : i < 29 := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by omega)
  exact ⟨by omega, Nat.size_le.2 (by omega), p, Nat.size_le.2 (by omega), Nat.size_le.2 (by omega)⟩
abbrev rest (L : ℕ) : Code := ap .sub (.num (L - 1)) cT
theorem rest_ev {i : ℕ} {s : Val} (hL : L.size ≤ 5) (hi : i.size ≤ 5) : Ev E (pair (pair v (num i)) s) (L - (i + 1)) (sized 6) (rest L) 23 := by
  have A := ev_num (E := E) (v := pair (pair v (num i)) s) (L - 1) 6 (by have := Nat.size_le_size (Nat.sub_le L 1); omega)
  have B : Ev E (pair (pair v (num i)) s) i (sized 6) cT 3 := ⟨_, 3, rfl, sized_num.2 ⟨rfl, by omega⟩, le_rfl⟩
  exact (inferInstance : Ev E _ (L - 1 - i) _ _ _).as fun _ p => by rwa [Nat.sub_sub, add_comm] at p
abbrev spreadCode (L b : ℕ) : Code := .comp capCode (.pair (.pair (.num (2 ^ L)) (.num b))
  (upTo L (ap .put (.num 0) (.pair (.num 0) (ap .low .id (.num (b * 2 ^ L)))))
    (.comp halveCode (.pair (.pair (ap .shl (.num 2) cT) (ap .shl (.num b) (rest L))) .snd))))
theorem spread_ev (hb : 0 < b) (hW : b * 2 ^ L < 2 ^ 29) (hx : x.size < a) :
    Ev E (num x) () (fun _ s => s.size ≤ 1 + 2 ^ L * (b + 3 + 4 * wd (2 ^ L)) ∧ blocks x b (2 ^ L) s) (spreadCode L b)
      (L * (4 * (b * 2 ^ L) + 440 * 2 ^ L + 230) + 2 ^ L * (3 * b + 280) + a + 200) := by
  obtain ⟨l, l', -, n, w⟩ := level_facts hb hW le_rfl
  obtain ⟨-, -, -, -, b'⟩ := level_facts hb hW (Nat.zero_le _)
  rw [pow_zero, mul_one] at b'
  have X : Ev E (num x) x (sized a) .id 1 := ⟨_, 1, rfl, sized_num.2 ⟨rfl, hx⟩, le_rfl⟩
  have S : Ev E (num x) () (fun _ => slices x (b * 2 ^ (L - 0)) (2 ^ 0)) _ _ :=
    (ev_num 0 1).op (k := 2) .put ((ev_num 0 1).two (X.low (ev_num (b * 2 ^ L) 30 (by omega)))) fun _ _ p ⟨_, _, e, q, q'⟩ => by
      rw [e, q.1, q'.1]
      refine ⟨fun j hj => ?_, le_rfl⟩
      obtain rfl : j = 0 := by omega
      exact (get_put_self ..).trans (by rw [slice, zero_mul, pow_zero, Nat.div_one]; rfl)
  have U := Ev.upTo (n := L) (e := ()) (r' := fun _ => slices x b (2 ^ L)) (m := 4 * (b * 2 ^ L) + 440 * 2 ^ L + 200)
    (c := .comp halveCode (.pair (.pair (ap .shl (.num 2) cT) (ap .shl (.num b) (rest L))) .snd))
    (fun i => slices x (b * 2 ^ (L - i)) (2 ^ i)) S (fun _ => id) (fun i e s p => by
      obtain ⟨j, j', -, -, -⟩ := level_facts hb hW e.le
      obtain ⟨-, -, k, k', -⟩ := level_facts hb hW (show i + 1 ≤ L from e)
      obtain ⟨-, -, -, -, u⟩ := level_facts hb hW (Nat.sub_le L (i + 1))
      have I : Ev E (pair (pair (num x) (num i)) s) i (sized 6) cT 3 := ⟨_, 3, rfl, sized_num.2 ⟨rfl, by omega⟩, le_rfl⟩
      have e₁ : 2 * 2 ^ i = 2 ^ (i + 1) := by ring
      have e₂ : 2 * (b * 2 ^ (L - (i + 1))) = b * 2 ^ (L - i) := by rw [show L - i = L - (i + 1) + 1 by omega]; ring
      have e₃ : 2 ^ (i + 1) * (4 * (b * 2 ^ (L - (i + 1))) + 440) = 4 * (b * 2 ^ L) + 440 * 2 ^ (i + 1) := by
        rw [show 2 ^ L = 2 ^ (i + 1) * 2 ^ (L - (i + 1)) by rw [← pow_add]; congr 1; omega]; ring
      refine (feed (e₁ ▸ (ev_num 2 3).shl (d := 28) I j) ((ev_num b 30 (by omega)).shl (d := 28) (rest_ev l' j') (by omega))
        (ev_snd (r := is s) (x := ()) rfl) fun t q => halve_ev k' u e₁.symm (by rw [e₂, q]; exact p)).le (by omega))
    fun s p => by rwa [Nat.sub_self, pow_zero, mul_one] at p
  refine (feed (ev_num _ 30 (by omega)) (ev_num b 30 (by omega)) U fun t q => cap_ev n b' q).le ?_
  have := Nat.mul_le_mul_left L (show 4 * (b * 2 ^ L) + 440 * 2 ^ L + 200 + 2 * L.size + 17 ≤ 4 * (b * 2 ^ L) + 440 * 2 ^ L + 230 by omega)
  omega
abbrev packCode (L b : ℕ) : Code := ap .get (upTo L (.comp bareCode (.pair (.pair (.num (2 ^ L)) (.num b)) .id))
  (.comp mergeCode (.pair (.pair (ap .shl (.num 1) (rest L)) (ap .shl (.num b) cT)) .snd))) (.num 0)
theorem pack_ev (hb : 0 < b) (hW : b * 2 ^ L < 2 ^ 29) (hx : x.size ≤ b * 2 ^ L) (ht : blocks x b (2 ^ L) t) :
    Ev E t x (sized (b * 2 ^ L + 1)) (packCode L b) (L * (3 * (b * 2 ^ L) + 440 * 2 ^ L + 230) + 2 ^ L * (b + 280) + 200) := by
  obtain ⟨l, l', -, n, w⟩ := level_facts hb hW le_rfl
  obtain ⟨-, -, -, -, b'⟩ := level_facts hb hW (Nat.zero_le _)
  rw [pow_zero, mul_one] at b'
  have S := feed (E := E) (v := t) (T := is t) (ev_num _ 30 (by omega)) (ev_num b 30 (by omega)) (c'' := .id) ⟨_, 1, rfl, rfl, le_rfl⟩
    fun t q => bare_ev n b' (q ▸ ht)
  have U := Ev.upTo (n := L) (e := ()) (r' := fun _ => slices x (b * 2 ^ L) 1) (m := 3 * (b * 2 ^ L) + 440 * 2 ^ L + 200)
    (c := .comp mergeCode (.pair (.pair (ap .shl (.num 1) (rest L)) (ap .shl (.num b) cT)) .snd))
    (fun i => slices x (b * 2 ^ i) (2 ^ (L - i))) S (fun _ p => by rwa [pow_zero, mul_one]) (fun i e s p => by
      obtain ⟨j, j', -, -, u⟩ := level_facts hb hW e.le
      obtain ⟨-, -, k, k', -⟩ := level_facts hb hW (Nat.sub_le L (i + 1))
      have I : Ev E (pair (pair t (num i)) s) i (sized 6) cT 3 := ⟨_, 3, rfl, sized_num.2 ⟨rfl, by omega⟩, le_rfl⟩
      have e₁ : 2 ^ (L - i) = 2 * 2 ^ (L - (i + 1)) := by rw [show L - i = L - (i + 1) + 1 by omega]; ring
      have e₂ : 2 * (b * 2 ^ i) = b * 2 ^ (i + 1) := by ring
      have e₃ : 2 * (2 ^ (L - (i + 1)) * (5 * (b * 2 ^ i) + 440)) = 5 * (b * 2 ^ L) + 880 * 2 ^ (L - (i + 1)) := by
        rw [show 2 ^ L = 2 ^ (i + 1) * 2 ^ (L - (i + 1)) by rw [← pow_add]; congr 1; omega]; ring
      refine (feed (one_mul (2 ^ (L - (i + 1))) ▸ (ev_num 1 2).shl (d := 28) (rest_ev l' j') (by omega)) ((ev_num b 30 (by omega)).shl (d := 28) I j)
        (ev_snd (r := is s) (x := ()) rfl) fun t q => e₂ ▸ merge_ev k' u e₁ (q ▸ p)).le (by omega))
    fun s p => by rwa [Nat.sub_self, pow_zero] at p
  refine (U.op (k := 2) .get (ev_num 0 1) fun s _ p q => ⟨sized_num.2 ⟨?_, by omega⟩, by rw [q.1]; rfl⟩).le ?_
  · rw [q.1]; exact (p 0 one_pos).trans (by rw [slice_zero hx])
  · have := Nat.mul_le_mul_left L (show 3 * (b * 2 ^ L) + 440 * 2 ^ L + 200 + 2 * L.size + 17 ≤ 3 * (b * 2 ^ L) + 440 * 2 ^ L + 230 by omega)
    omega
end MoulinMajority.Counted.Forgery.Route
