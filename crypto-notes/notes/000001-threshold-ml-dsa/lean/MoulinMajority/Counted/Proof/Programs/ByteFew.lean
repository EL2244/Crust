import MoulinMajority.Counted.Proof.Programs.ByteStub
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Byte
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {E : Library} {v w : Val} {c c' : Code} {a b k m m' n B D W : ℕ}
open MoulinMajority.Byte (lenBytes le_length)

def spanned : Cost.Rep Bytes := fun y w => w = pair (num (Cost.pack y)) (num (8 * y.length))
theorem pack_join (x y : Bytes) : Cost.pack (x ++ y) = Cost.pack x + (Cost.pack y - 1) * 2 ^ (8 * x.length) := by
  have : 1 ≤ Cost.pack y := by rw [pack_eq]; exact Nat.one_le_two_pow.trans (Nat.le_add_left ..)
  obtain ⟨z, e⟩ := Nat.exists_eq_add_of_le this
  rw [Cost.pack_append, pack_eq x, e, Nat.add_sub_cancel_left]; ring
theorem num_wd (h : n ≤ D) : sized (wd D) n (num n) := upto_sized ⟨rfl, h⟩
theorem join_made : Made 40 fun g => ∀ E D (x y : Bytes) u w, spanned x u → spanned y w → 8 * (x ++ y).length ≤ D →
    Ev E (pair u w) (x ++ y) spanned g (3 * (8 * (x ++ y).length) + 3 * wd D + 60) := by
  apply Exists.intro; refine ⟨fun E D x y u w h h' l => ?_, ?_⟩
  · subst h h'; rw [List.length_append] at l
    have X : Ev E (pair (pair (num (Cost.pack x)) (num (8 * x.length))) (pair (num (Cost.pack y)) (num (8 * y.length)))) (Cost.pack x)
      (sized (8 * x.length + 2)) (.comp .fst .fst) 3 := ⟨_, _, rfl, sized_pack.2 ⟨rfl, le_rfl⟩, le_rfl⟩
    have Y : Ev E (pair (pair (num (Cost.pack x)) (num (8 * x.length))) (pair (num (Cost.pack y)) (num (8 * y.length)))) (Cost.pack y)
      (sized (8 * y.length + 2)) (.comp .fst .snd) 3 := ⟨_, _, rfl, sized_pack.2 ⟨rfl, le_rfl⟩, le_rfl⟩
    have A : Ev E (pair (pair (num (Cost.pack x)) (num (8 * x.length))) (pair (num (Cost.pack y)) (num (8 * y.length)))) (8 * x.length)
      (sized (wd D)) (.comp .snd .fst) 3 := ⟨_, _, rfl, num_wd (by omega), le_rfl⟩
    have B : Ev E (pair (pair (num (Cost.pack x)) (num (8 * x.length))) (pair (num (Cost.pack y)) (num (8 * y.length)))) (8 * y.length)
      (sized (wd D)) (.comp .snd .snd) 3 := ⟨_, _, rfl, num_wd (by omega), le_rfl⟩
    have O := ev_num (E := E) (v := pair (pair (num (Cost.pack x)) (num (8 * x.length))) (pair (num (Cost.pack y)) (num (8 * y.length)))) 1 2
    generalize pair (pair (num (Cost.pack x)) (num (8 * x.length))) (pair (num (Cost.pack y)) (num (8 * y.length))) = v at *
    have S := (inferInstance : Ev E v (Cost.pack y - 1) (sized _) _ _).shl A le_rfl
    have T := (inferInstance : Ev E v (Cost.pack x + (Cost.pack y - 1) * 2 ^ (8 * x.length)) (sized _) _ _)
    have U := (inferInstance : Ev E v (8 * x.length + 8 * y.length) (sized _) _ _)
    refine ((T.two U).as ?_).le (by rw [List.length_append]; omega)
    rintro _ ⟨_, _, rfl, ⟨rfl, -⟩, rfl, -⟩
    rw [spanned, pack_join, List.length_append, Nat.mul_add]; rfl
  · exact Sized.out.trans (by decide +kernel)
def heading (L : ℕ) : Bytes := Fin.ofNat 256 (hi L.log2 3 + 1) :: (le (hi L.log2 3 + 1) L).reverse
theorem heading_made : Made 200 fun g => ∀ E W (L : ℕ) u, sized W L u → Ev E u (heading L) (sized (W + 18)) g (W * W + 46 * W + 700) := by
  apply Exists.intro; refine ⟨fun E W L u h => ?_, ?_⟩
  · have : Has (sized W) L u := ⟨h⟩
    have l : hi L.log2 3 + 1 ≤ W / 8 + 1 := by
      have := (sized_num.1 h).2; rw [log2_eq, hi]; omega
    have N : Ev E u (hi L.log2 3 + 1) (sized _) _ _ := inferInstance
    have U : Up E u (hi L.log2 3 + 1) (W / 8 + 1) _ _ := ⟨N.upto l⟩
    have h2 := wd_le (W / 8 + 1); have h3 := wd_le W
    have h5 : (W / 8 + 1) * (2 * W + 16 * (W / 8 + 1) + 5 * wd (W / 8 + 1) + 120) ≤ W * W + 24 * W + 150 := by
      have : 8 * (W / 8 + 1) ≤ W + 8 := by omega
      generalize wd (W / 8 + 1) = x at *; generalize W / 8 + 1 = y at *; nlinarith
    refine Ev.mono (r := sized _) (by unfold heading; infer_instance) (fun _ => sized_le (by omega)) ?_
    simp only [wds]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem framed_eq (p : Bytes) : encode [p] = heading (8 * p.length) ++ p := by simp [encode_form, heading, hi]
theorem piece_ev : Made 300 fun g => ∀ E D (p : Bytes), 8 * p.length + 2 ≤ D →
    Ev E (code p) (encode [p]) spanned g (3 * (8 * p.length) + (wd D * wd D + 62 * wd D + 1300)) := by
  apply Exists.intro; refine ⟨fun E D p l => ?_, ?_⟩
  · have P : sized (8 * p.length + 2) p (code p) := sized_pack.2 ⟨rfl, le_rfl⟩
    have e : wd (8 * p.length + 2) ≤ wd D := by rw [wd_eq, wd_eq]; exact Nat.succ_le_succ (Nat.size_le_size l)
    have := wd_le (wd D + 18)
    apply Ev.le
    · apply ((ev_id (E := E) P).span.as (r' := sized (wd D)) fun _ => sized_le e).keep; intro u hu
      apply ((ev_snd (v := code p) hu).comp (heading_made.spec E _ _)).keep; intro t ht
      have H : Ev E (pair (pair (code p) u) t) (heading (8 * p.length)) (sized (wd D + 18)) .snd 1 := ev_snd ht
      have Y : Ev E (pair (pair (code p) u) t) (Cost.pack p) (sized (8 * p.length + 2)) (.comp .fst .fst) 3 := ⟨_, _, rfl, P, le_rfl⟩
      have L : Ev E (pair (pair (code p) u) t) (8 * p.length) (sized (wd D)) (.comp .snd .fst) 3 := ⟨_, _, rfl, hu, le_rfl⟩
      have S := H.span; have A := H.body
      have B := Y.shl (d := wd D + 18) S (by have := (sized_pack.1 ht).2; omega)
      have T := (inferInstance : Ev E (pair (pair (code p) u) t) (Cost.body (heading (8 * p.length)) +
        Cost.pack p * 2 ^ (8 * (heading (8 * p.length)).length)) (sized _) _ _)
      have U := (inferInstance : Ev E (pair (pair (code p) u) t) (8 * (heading (8 * p.length)).length + 8 * p.length) (sized _) _ _)
      refine (T.two U).as ?_
      rintro _ ⟨_, _, rfl, ⟨rfl, -⟩, rfl, -⟩
      rw [spanned, framed_eq, Cost.pack_append, List.length_append, Nat.mul_add]; rfl
    · omega
  · exact Sized.out.trans (by decide +kernel)
def dropCode : ℕ → Code | 0 => .id | n + 1 => .comp (dropCode n) .snd
theorem run_drop : ∀ n (l : List Bytes), run E (dropCode n) (code l) = pure (code (l.drop n), 2 * n + 1)
  | 0, _ => rfl
  | n + 1, l => by
    have e : (code l).snd = code l.tail := by cases l <;> rfl
    rw [dropCode, run, run, e]
    show (run E (dropCode n) (code l.tail)).bind _ = _
    rw [run_drop n, List.drop_tail]; exact congrArg Prog.ret (Prod.ext rfl (by simp only; omega))
theorem size_drop : ∀ n, (dropCode n).size = 2 * n + 1 | 0 => rfl | n + 1 => by rw [dropCode, Code.size, size_drop n]; rfl
def treeCode : ℕ → Code
  | 0 => .comp (.ite .id piece_ev.code (.pair (.num 1) (.num 0))) .fst
  | d + 1 => .comp join_made.code (.pair (treeCode d) (.comp (treeCode d) (dropCode (2 ^ d))))
theorem size_tree : ∀ d, (treeCode d).size + 50 ≤ 2 ^ d * (360 + d)
  | 0 => by have := Sized.out (c := piece_ev.code); simp only [treeCode, Code.size, Nat.size_one, Nat.size_zero]; omega
  | d + 1 => by
    have := Sized.out (c := join_made.code); have := size_tree d
    simp only [treeCode, Code.size, size_drop, pow_succ] at *; nlinarith
theorem encode_append (l l' : List Bytes) : encode (l ++ l') = encode l ++ encode l' := by simp [encode_form]
theorem tree_ev : ∀ d (l : List Bytes), 8 * (encode (l.take (2 ^ d))).length + 2 ≤ D → ∃ j,
    Ev E (code l) (encode (l.take (2 ^ d))) spanned (treeCode d) j ∧ j + (3 * wd D + 70) ≤
      (3 * d + 3) * (8 * (encode (l.take (2 ^ d))).length) + 2 ^ d * (wd D * wd D + 66 * wd D + 1400 + d)
  | 0, [], _ => ⟨_, Ev.comp (e := ()) (r := fun _ u => u = num 0) (m := 1) (m' := 6) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => e ▸
      ⟨pair (num 1) (num 0), _, run_else rfl rfl, rfl, by decide⟩, by omega⟩
  | 0, p :: l, h => by
    rw [show (p :: l).take (2 ^ 0) = [p] from rfl] at h ⊢
    have e : p.length ≤ (encode [p]).length := by rw [framed_eq, List.length_append]; omega
    obtain ⟨x, j, h1, h2, h3⟩ := (piece_ev.spec E D p (by omega)).out
    have P : Ev E (code p) (encode [p]) spanned (.ite .id piece_ev.code (.pair (.num 1) (.num 0))) (1 + j + 1) :=
      ⟨_, _, run_then rfl (fun z => by have := size_pack p; rw [show Cost.pack p = 0 from Val.num.inj z] at this; simp at this) h1, h2, le_rfl⟩
    refine ⟨_, Ev.comp (e := ()) (r := fun _ u => u = code p) (m := 1) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => e ▸ P, ?_⟩
    omega
  | d + 1, l, h => by
    have e : l.take (2 ^ (d + 1)) = l.take (2 ^ d) ++ (l.drop (2 ^ d)).take (2 ^ d) := by rw [pow_succ, mul_two, List.take_add]
    rw [e, encode_append] at h ⊢
    have h0 := h; rw [List.length_append] at h0
    obtain ⟨i, A, hi⟩ := tree_ev d l (by omega)
    obtain ⟨j, B, hj⟩ := tree_ev d (l.drop (2 ^ d)) (by omega)
    have B' : Ev E (code l) _ spanned (.comp (treeCode d) (dropCode (2 ^ d))) (2 * 2 ^ d + 1 + j + 1) :=
      Ev.comp (e := ()) (r := fun _ u => u = code (l.drop (2 ^ d))) ⟨_, _, run_drop .., rfl, le_rfl⟩ fun _ e => e ▸ B
    refine ⟨_, (A.two B').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ join_made.spec E D _ _ u w g g' (Nat.le_of_add_right_le h), ?_⟩
    rw [List.length_append]
    generalize (encode (l.take (2 ^ d))).length = x at *; generalize (encode ((l.drop (2 ^ d)).take (2 ^ d))).length = y at *
    generalize wd D * wd D + 66 * wd D + 1400 = K at *
    rw [pow_succ]; nlinarith
end MoulinMajority.Counted.Programs.Byte
namespace MoulinMajority.Counted.Programs
open Classical Shared.Games Shared.GamesMoulin MoulinMajority Cost.Val MoulinMajority.Counted.Programs.Byte Byte MoulinMajority.Byte
open Cost.Data (code)
theorem encodeFew_made (d : ℕ) : Made (2 ^ d * (360 + d)) fun g => ∀ E D (l : List Bytes) w, w = code l → l.length ≤ 2 ^ d →
    8 * (encode l).length + 2 ≤ D → Ev E w (encode l) (sized D) g ((3 * d + 3) * D + 2 ^ d * (2 * (wd D * wd D) + 2 ^ 12 + d)) := by
  refine ⟨.comp .fst (treeCode d), fun E D l w e h hD => ?_, by have := size_tree d; simp only [Code.size]; omega⟩
  subst e
  obtain ⟨j, A, hj⟩ := tree_ev (E := E) (D := D) d l (by rwa [List.take_of_length_le h])
  rw [List.take_of_length_le h] at A hj
  refine (A.comp (m' := 1) fun _ g => ⟨_, _, rfl, g ▸ sized_pack.2 ⟨rfl, hD⟩, le_rfl⟩).le ?_
  have h1 := Nat.mul_le_mul_left (3 * d + 3) (show 8 * (encode l).length ≤ D by omega)
  have h2 := Nat.mul_le_mul_left (2 ^ d) (show wd D * wd D + 66 * wd D + 1400 + d ≤ 2 * (wd D * wd D) + 2 ^ 12 + d by
    nlinarith [sq_nonneg ((wd D : ℤ) - 33)])
  omega
def depth (k : ℕ) : ℕ := (k - 1).size
theorem le_depth (k : ℕ) : k ≤ 2 ^ depth k := by have := Nat.lt_size_self (k - 1); unfold depth; omega
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' B D : ℕ} {l : List Bytes}
theorem Ev.encodeFew (d : ℕ) (h : Ev E v l (strings B k) c m) (e : k ≤ 2 ^ d) (hD : B + k * (wd B + 16) + 1 ≤ D) :
    Ev E v (encode l) (sized D) (.comp (encodeFew_made d).code c) (m + ((3 * d + 3) * D + 2 ^ d * (2 * (wd D * wd D) + 2 ^ 12 + d)) + 1) :=
  h.comp fun w g => (encodeFew_made d).spec E D l w g.1.1 (g.2.trans e) ((encode_bits g).trans hD)
theorem Ev.encodeEight (h : Ev E v l (strings B 8) c m) (e : B < 2 ^ 299) :
    Ev E v (encode l) (sized (B + 2 ^ 12)) (.comp (encodeFew_made 3).code c) (m + 12 * B + 2 ^ 21) := by
  have s {n : ℕ} (g : n < 2 ^ 300) : wd n ≤ 301 := by rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 g)
  have h1 := s (n := B) (by omega); have h2 := s (n := B + 2 ^ 12) (by omega)
  have := Nat.mul_le_mul h2 h2
  exact (Ev.encodeFew 3 h le_rfl (by omega)).le (by omega)
theorem encode_cons_eq (z : Bytes) (l : List Bytes) : encode (z :: l) = encode [z] ++ encode l := encode_append [z] l
theorem Ev.encodeCons {z : Bytes} (h : Ev E v (encode [z]) (sized a) c m) (h' : Ev E v (encode l) (sized b) c' m') :
    Ev E v (encode (z :: l)) (sized (a + b)) (.comp (ap .add (ap .low .fst (Cost.span .fst)) (ap .shl .snd (Cost.span .fst))) (.pair c c'))
      (m + m' + 1 + (6 * a + 2 * b + 4 * wd a + 28) + 1) := by rw [encode_cons_eq]; infer_instance
instance (priority := 1100) [h : Ev E v l (strings B k) c m] [Le k 16] : Ev E v (encode l) (sized (B + k * (wd B + 16) + 1))
    (.comp (encodeFew_made (depth k)).code c) (m + ((3 * depth k + 3) * (B + k * (wd B + 16) + 1) + 2 ^ depth k *
      (2 * (wd (B + k * (wd B + 16) + 1) * wd (B + k * (wd B + 16) + 1)) + 2 ^ 12 + depth k)) + 1) := Ev.encodeFew _ h (le_depth k) le_rfl
end MoulinMajority.Counted.Programs
