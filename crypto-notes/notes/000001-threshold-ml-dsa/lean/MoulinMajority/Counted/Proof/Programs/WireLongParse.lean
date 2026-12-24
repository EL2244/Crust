import MoulinMajority.Counted.Proof.Programs.WireLongCut
open Common Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option exponentiation.threshold 2100
namespace MoulinMajority.Counted.Programs.Wire
open Classical Shared.Games Shared.GamesMoulin MoulinMajority Cost.Val
open Cost.Data (code)
variable {E : Library} {v w : Val} {a b k m m' n : ℕ}

def highFirst (y : Bytes) : ℕ → ℕ | 0 => 0 | i + 1 => (y.getD i 0).val + highFirst y i * 256
theorem highFirst_lt (y : Bytes) : ∀ i, highFirst y i < 256 ^ i
  | 0 => Nat.one_pos | i + 1 => by have := highFirst_lt y i; have := (y.getD i 0).isLt; rw [highFirst, pow_succ]; omega
theorem highFirst_eq (y : Bytes) : ∀ i ≤ y.length, highFirst y i = integer (y.take i).reverse
  | 0, _ => rfl
  | i + 1, h => by
    rw [highFirst, highFirst_eq y i (by omega), List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
    rw [Option.toList_some, List.reverse_append, mul_comm]; rfl
def lenAt (d : Bytes) : ℕ := highFirst ((d.drop 1).take 33) (min (d.getD 0 0).val 33) / 8
def after (d : Bytes) : Bytes := d.drop ((d.getD 0 0).val + 1)
def cutOne (s : Bytes × List Bytes) : Bytes × List Bytes :=
  if s.1 = [] then s else ((after s.1).drop (lenAt s.1), (after s.1).take (lenAt s.1) :: s.2)
def parse (d : Bytes) : List Bytes := (cutOne^[8] (d, [])).2.reverse
theorem cutOne_encode (p : Bytes) (l o : List Bytes) (h : p.length < 2 ^ 257) : cutOne (encode (p :: l), o) = (encode l, p :: o) := by
  have n33 : Byte.lenBytes p.length ≤ 33 := by
    unfold Byte.lenBytes
    rcases Nat.eq_zero_or_pos p.length with e | e
    · simp [e]
    · have : (8 * p.length).log2 < 260 := (Nat.log2_lt (by omega)).2 (by omega)
      omega
  have lt := Byte.lt_lenBytes p.length
  rw [cutOne, if_neg (Byte.encode_ne_nil p l), Byte.encode_cons]
  generalize Byte.lenBytes p.length = n at n33 lt
  have hn : (Fin.ofNat 256 n).val = n := Nat.mod_eq_of_lt (by omega)
  have len : (le n (8 * p.length)).reverse.length = n := by rw [List.length_reverse, Byte.le_length]
  have A : after ((Fin.ofNat 256 n :: (le n (8 * p.length)).reverse ++ p) ++ encode l) = p ++ encode l := by
    simp only [after, List.cons_append, List.getD_cons_zero, hn, List.drop_succ_cons, List.append_assoc]
    exact List.drop_left' len
  have B : lenAt ((Fin.ofNat 256 n :: (le n (8 * p.length)).reverse ++ p) ++ encode l) = p.length := by
    simp only [lenAt, List.cons_append, List.getD_cons_zero, hn, List.drop_succ_cons, List.drop_zero, List.append_assoc, min_eq_left n33]
    rw [highFirst_eq _ _ (by simp only [List.length_take, List.length_append, len]; omega), List.take_take, min_eq_left n33,
      List.take_left' len, List.reverse_reverse, Byte.integer_le, Nat.mod_eq_of_lt lt]
    omega
  simp only [A, B, List.drop_left, List.take_left]
theorem cut_encode : ∀ (k : ℕ) (l o : List Bytes), l.length ≤ k → (encode l).length < 2 ^ 257 → cutOne^[k] (encode l, o) = ([], l.reverse ++ o)
  | 0, l, o, h, _ => by obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h); rfl
  | k + 1, [], o, _, h => cut_encode k [] o (Nat.zero_le _) h
  | k + 1, p :: l, o, h, h' => by
    rw [Function.iterate_succ_apply, cutOne_encode p l o ((Byte.length_lt_of_mem List.mem_cons_self).trans_lt h'),
      cut_encode k l _ (by simpa using h) (by rw [Byte.encode_cons, List.length_append] at h'; omega)]
    simp
theorem cut_small (d : Bytes) : ∀ i, (cutOne^[i] (d, [])).2.length ≤ i ∧
    (cutOne^[i] (d, [])).1.length + (cutOne^[i] (d, [])).2.flatten.length ≤ d.length
  | 0 => by simp
  | i + 1 => by
    have := cut_small d i; rw [Function.iterate_succ_apply']
    generalize cutOne^[i] (d, []) = s at this
    unfold cutOne; split_ifs
    · omega
    · simp only [after, List.length_cons, List.length_drop, List.flatten_cons, List.length_append, List.length_take]; omega
theorem parse_small (d : Bytes) : (parse d).length ≤ 8 ∧ (parse d).flatten.length ≤ d.length := by
  have := cut_small d 8
  refine ⟨by simpa [parse] using this.1, ?_⟩
  rw [parse, List.length_flatten, List.map_reverse, List.sum_reverse, ← List.length_flatten]; omega
theorem few_eq (d : Bytes) (h : d.length < 2 ^ 257) :
    ((decodeParts d).filter fun l => l.length ≤ 8) = if encode (parse d) = d then some (parse d) else none := by
  split_ifs with e
  · have := Byte.decode_encode (parse d) (by rw [e]; exact h.trans (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [e] at this; simp [this, (parse_small d).1]
  · rcases f : decodeParts d with _ | l
    · rfl
    · obtain rfl := Byte.decode_sound d l f
      refine Option.filter_eq_none_iff.2 fun _ q g => e ?_
      cases q; rw [parse, cut_encode 8 l [] (by simpa using g) h]; simp
theorem encode_more : ∀ l : List Bytes, l.flatten.length + l.length ≤ (encode l).length
  | [] => le_rfl
  | p :: l => by have := encode_more l; rw [Byte.encode_cons]; simp at *; omega
theorem high_made : Made 200 fun g => ∀ E (y : Bytes) (n : ℕ) u w, sized 266 y u → upto 33 n w →
    Ev E (pair u w) (highFirst y n) (sized 266) g (2 ^ 18) := by
  apply Exists.intro; refine ⟨fun E y n u w h h' => ?_, ?_⟩
  · have : Has _ y u := ⟨h⟩
    apply Ev.le
    · apply ev_loop (f := highFirst y) (sized 266) (ev_snd h') (ev_num 0 266); intro i e s p
      have : Has _ (highFirst y i.a) s := ⟨p⟩
      refine (Ev.wantCode (e := (y.getD i.a 0).val + highFirst y i.a * 256)).as fun _ g => ⟨g.1, g.1 ▸ Nat.succ_le_succ (Nat.size_le.2 ?_)⟩
      have := h'.2
      exact (highFirst_lt y (i.a + 1)).trans_le ((Nat.pow_le_pow_right (by decide) (show i.a + 1 ≤ 33 by omega)).trans (by decide))
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem cutOne_made : Made 1000 fun g => ∀ E a (s : Bytes × List Bytes) w, a < 2 ^ 257 → _root_.Cost.both (sized a) (many (sized a) 8) s w →
    Ev E w (cutOne s) (_root_.Cost.both (sized a) (many (sized a) 9)) g (64 * a + 2 ^ 19) := by
  apply Exists.intro; refine ⟨fun E a s w ha h => ?_, ?_⟩
  · have : Has _ s w := ⟨h⟩
    have N : Ev E w (min (s.1.getD 0 0).val 33) (upto 33) _ _ := (Ev.wantCode (e := min (s.1.getD 0 0).val 33)).upto (min_le_right ..)
    have Y : Ev E w ((s.1.drop 1).take 33) (sized 266) _ _ := Ev.want
    have H := ((Y.two N).comp fun _ ⟨u, t, e, g, g'⟩ => e ▸ high_made.spec E _ _ u t g g').shr (ev_num 3 3)
    have A : Ev E w (after s.1) (sized a) _ _ := Ev.want (e := s.1.drop ((s.1.getD 0 0).val + 1))
    have B : Ev E w (s, after s.1, lenAt s.1) (_root_.Cost.both (_root_.Cost.both (sized a) (many (sized a) 8)) (_root_.Cost.both (sized a) (sized 266))) _ _ :=
      ((ev_id h).two (A.two H)).as fun _ ⟨_, _, e, g, _, _, e', g', g''⟩ => e ▸ e' ▸ ⟨g, g', g''⟩
    apply Ev.le
    · apply B.once (f := fun z => if z.1.1 = [] then z.1 else (z.2.1.drop z.2.2, z.2.1.take z.2.2 :: z.1.2)); intro z
      apply Ev.branch (p := z.a.1.1 = []) Ev.wantCode (fun _ => test_zero)
      · intro e; rw [if_pos e]; exact (inferInstance : Ev E z.w z.a.1 (_root_.Cost.both (sized a) (many (sized a) 8)) _ _).as fun _ g => ⟨g.1, g.2.le (g.2.1.trans (by decide))⟩
      · intro e; rw [if_neg e]; exact (inferInstance : Ev E z.w (z.a.2.1.drop z.a.2.2, z.a.2.1.take z.a.2.2 :: z.a.1.2) (_root_.Cost.both (sized a) (many (sized _) 9)) _ _).as
          fun _ g => ⟨g.1, many_mono (fun _ _ => sized_le (by simp)) g.2 g.2.1⟩
    · have := wd_small ha; simp only [show wd 256 = 10 by rw [wd_eq]; decide, show wd 33 = 7 by rw [wd_eq]; decide]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem decode_few : Made (2 ^ 12) fun g => ∀ E a (d : Bytes) w, a < 2 ^ 257 → sized a d w →
    Ev E w ((decodeParts d).filter fun l => l.length ≤ 8) (maybe (strings a 8)) g (2 ^ 13 * a + 2 ^ 24) := by
  apply Exists.intro; refine ⟨fun E a d w ha h => ?_, ?_⟩
  · have hd := (sized_pack.1 h).2
    have S := parse_small d; have C := code_bits (parse d)
    have A := ev_loop (E := E) (v := w) (f := fun i => cutOne^[i] (d, [])) (n := 8) (N := 8) (_root_.Cost.both (sized a) (many (sized a) 8))
      ((ev_num 8 5).upto le_rfl) (((ev_id h).two (evNil (r := sized a) (k := 8))).as fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨g, g'⟩) fun i e s p =>
        ((ev_snd p).comp fun t g => cutOne_made.spec E a _ t ha g).as fun _ g => by
          have := (cut_small d (i.a + 1)).1
          rw [Function.iterate_succ_apply'] at this ⊢; exact ⟨g.1, g.2.le (by omega)⟩
    have P : Ev E w (parse d) (strings (a + 24) 8) _ _ := (inferInstance : Ev E w (cutOne^[8] (d, [])).2.reverse (many (sized a) 8) _ _).as
      fun _ g => ⟨⟨(code_of_many g).1, (code_of_many g).1 ▸ (by change (code (parse d)).size ≤ _; omega)⟩, S.1⟩
    rw [few_eq d (by omega)]
    apply Ev.le
    · apply P.keep; intro t g
      have T := (ev_snd (E := E) (v := w) g).comp fun t g => encode_made.spec E _ 8 _ _ t g (encode_bits' g.1)
      have : Has _ d w := ⟨h⟩
      apply Ev.branch (p := encode (parse d) = d) Ev.wantCode (fun _ => test_zero)
      · intro e; have := encode_more (parse d); rw [e] at this
        rw [if_pos e]; exact evSome ⟨⟨g.1.1, g.1.1 ▸ (by omega)⟩, g.2⟩
      · intro e; rw [if_neg e]; exact evNone
    · simp only [show Nat.size 8 = 4 by decide]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Wire
