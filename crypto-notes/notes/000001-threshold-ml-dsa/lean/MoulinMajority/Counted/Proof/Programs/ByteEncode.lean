import MoulinMajority.Counted.Proof.Programs.ByteAudit
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Byte
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' d : Code} {a b j k m m' n s x y B D N W : ℕ}
open MoulinMajority.Byte (lenBytes encode_cons le_length)

theorem loop_le (h : a ≤ b) (h' : x + y + 9 ≤ k) : N * a + x + y + 9 ≤ N * b + k := by
  have := Nat.mul_le_mul_left N h; omega
theorem rev_made : Made 85 fun g => ∀ E N a (z : Held (_root_.Cost.both (upto N) (sized a))),
    Ev E z.w (le z.a.1 z.a.2).reverse (sized (8 * N + 2)) g (N * (2 * a + 16 * N + 5 * wd N + 120) + 20) := by
  apply Exists.intro; refine ⟨fun E N a z => ?_, ?_⟩
  · have S : ∀ (i : Held (upto N)) (y : Held (sized (8 * N + 2) : _root_.Cost.Rep Bytes)), Ev E (pair (pair z.w i.w) y.w)
        (Fin.ofNat 256 (z.a.2 / 256 ^ i.a) :: y.a) (sized _) _ _ := fun i y =>
      have : Ev E (pair (pair z.w i.w) y.w) (Fin.ofNat 256 (z.a.2 / 256 ^ i.a)) (sized _) _ _ :=
        (inferInstance : Ev E _ (lo (hi z.a.2 (up i.a 3)) 8) _ _ _).fin (by simp [lo, hi, up, pow8, mul_comm])
      inferInstance
    have L := ev_loop (f := fun i => (le i z.a.2).reverse) (sized (8 * N + 2)) (⟨_, _, rfl, z.ok.1, le_rfl⟩ : Ev E z.w z.a.1 (upto N) .fst 1)
      (c' := .num 1) (m' := 2) ⟨_, _, rfl, sized_pack.2 ⟨rfl, by simp [le_length]⟩, by decide⟩ fun i l u p =>
        (S i ⟨_, u, p⟩).as fun _ q => sized_pack.2 ⟨q.1.trans (by simp [le, List.range_succ]; rfl), by
          have := z.ok.1.2; simp [le_length]; omega⟩
    refine L.le (loop_le (x := 2) (y := 1) ?_ (by omega))
    simp only [wds, wd_eq N]; omega
  · exact Sized.out.trans (by decide +kernel)
instance [h : Up E v n N c m] [h' : Ev E v x (sized a) c' m'] : Ev E v (le n x).reverse (sized (8 * N + 2))
    (.comp rev_made.code (.pair c c')) (m + m' + 1 + (N * (2 * a + 16 * N + 5 * wd N + 120) + 20) + 1) :=
  call2 (f := fun n x => (le n x).reverse) (rev_made.spec E N a) h.ev h'
theorem wd_sq (B : ℕ) : wd B * wd B ≤ 8 * B + 4 := by
  have key : ∀ s, (s + 1) * (s + 1) ≤ 2 ^ (s + 2) := fun s => by
    induction s with
    | zero => decide
    | succ s ih => have := Nat.lt_two_pow_self (n := s); simp only [pow_succ] at *; nlinarith
  rcases Nat.eq_zero_or_pos B with rfl | h
  · decide +kernel
  · have h1 := Nat.lt_size.1 (show B.size - 1 < B.size by have := Nat.size_pos.2 h; omega)
    have h2 := key B.size
    rw [show B.size + 2 = B.size - 1 + 3 by have := Nat.size_pos.2 h; omega, pow_add] at h2
    rw [wd_eq]; omega
theorem lenBytes_le {L : ℕ} (h : 8 * L ≤ B) : lenBytes L ≤ wd B / 8 + 1 := by
  have := Nat.size_le_size h; rw [lenBytes, log2_eq, wd_eq]; omega
def framed (p : Bytes) : Bytes := Fin.ofNat 256 (lenBytes p.length) :: (le (lenBytes p.length) (8 * p.length)).reverse ++ p
theorem framed_made : Made 280 fun g => ∀ E B (p : Bytes) u, sized B p u → Ev E u (framed p) (sized (2 * B + 60)) g (40 * B + 2000) := by
  apply Exists.intro; refine ⟨fun E B p u h => ?_, ?_⟩
  · have : Has (sized B) p u := ⟨h⟩
    have l := lenBytes_le (L := p.length) (B := B) (by have := (sized_pack.1 h).2; omega)
    have A := (ev_id (E := E) h).span
    have N : Ev E u (lenBytes p.length) (sized _) _ _ := (inferInstance : Ev E u (hi (8 * p.length).log2 3 + 1) _ _ _)
    have U : Up E u (lenBytes p.length) (wd B / 8 + 1) _ _ := ⟨N.upto l⟩
    have h1 := wd_sq B; have h2 := wd_le (wd B / 8 + 1); have h3 := wd_le (wd B); have h4 : 64 * wd B ≤ wd B * wd B + 1024 := by nlinarith [sq_nonneg ((wd B : ℤ) - 32)]
    have h5 : (wd B / 8 + 1) * (2 * wd B + 16 * (wd B / 8 + 1) + 5 * wd (wd B / 8 + 1) + 120) ≤ 8 * B + 600 := by
      have : 8 * (wd B / 8 + 1) ≤ wd B + 8 := by omega
      generalize wd (wd B / 8 + 1) = x at *; generalize wd B / 8 + 1 = y at *; nlinarith
    have h6 := wd_le (8 * (wd B / 8 + 1) + 2 + 8)
    refine Ev.mono (r := sized _) (by unfold framed; infer_instance) (fun _ => sized_le (by omega)) ?_
    simp only [wds]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem encode_made : Made 400 fun g => ∀ E B k D (l : List Bytes) w, strings B k l w → 8 * (encode l).length + 2 ≤ D →
    Ev E w (encode l) (sized D) g (k * (16 * D + 128 * B + 2 ^ 12) + 32) := by
  apply Exists.intro; refine ⟨fun E B k D l w h hD => ?_, ?_⟩
  · have p := strings_many h
    have := (many_of_code l (h.1.1 ▸ h.1.2)).1.1; have := wd_le l.length
    rewrite [encode_form] at hD ⊢
    refine (Ev.flatMap (ev_id (p.le le_rfl)) (fun z _ => (ev_snd z.ok).comp fun u q => framed_made.spec E B _ u q) hD).le ?_
    have := Nat.mul_le_mul h.2 (show 1 + (40 * B + 2000) + 1 + 10 * D + 2 * (2 * B + 60) + l.length.size + 66 ≤ 16 * D + 128 * B + 2 ^ 12 by
      rw [wd_eq] at this; omega)
    omega
  · exact Sized.out.trans (by decide +kernel)
theorem size_cons (p : Bytes) (l : List Bytes) : (code (p :: l)).size = 8 * p.length + 3 + (code l).size := by
  change (_root_.Cost.pack p).size + 1 + (code l).size + 1 = _; rw [size_pack]; omega
theorem encode_bits {l : List Bytes} {w : Val} (h : strings B k l w) : 8 * (encode l).length + 2 ≤ B + k * (wd B + 16) + 1 := by
  have key : ∀ l : List Bytes, (code l).size ≤ B → 8 * (encode l).length + 1 ≤ (code l).size + l.length * (wd B + 16) := fun l => by
    induction l with
    | nil => exact fun _ => by simp [encode_form, code, Val.size]
    | cons p l ih =>
      intro e; rw [size_cons] at e ⊢
      have := ih (by omega); have := lenBytes_le (L := p.length) (B := B) (by omega)
      simp only [encode_cons, List.length_append, List.length_cons, List.length_reverse, le_length, Nat.succ_mul]; omega
  have e : (code l).size ≤ B := h.1.1 ▸ h.1.2
  have := key l e; have := Nat.mul_le_mul_right (wd B + 16) h.2; omega
theorem encode_bits' {l : List Bytes} {w : Val} (h : sized B l w) : 8 * (encode l).length + 2 ≤ 6 * B := by
  have key : ∀ l : List Bytes, 8 * (encode l).length + 2 ≤ 6 * (code l).size := fun l => by
    induction l with
    | nil => decide
    | cons p l ih =>
      have : (8 * p.length).size ≤ 8 * p.length := Nat.size_le.2 Nat.lt_two_pow_self
      simp only [size_cons, encode_cons, List.length_append, List.length_cons, List.length_reverse, le_length, lenBytes, log2_eq]; omega
  have e : (code l).size ≤ B := h.1 ▸ h.2
  have := key l; omega
theorem counted_val (y : Bytes) : counted (y.map (·.val)) = le 1 y.length ++ y := by
  rw [counted, List.length_map]; congr 1
  induction y with
  | nil => rfl
  | cons z y ih => rw [List.map_cons, List.flatMap_cons, ih]; simp [le]

def useTag : Use → ℕ | .point _ => 0 | .deal _ => 1 | .opening _ => 2 | .rounding => 3 | .online => 4
def useArg : Use → ℕ | .point b | .deal b => b.toNat | .opening n => n | _ => 0
theorem use_code (u : Use) : (code u).fst.nat + (code u).nat = useTag u ∧ (code u).fst.nat < 2 ^ 3 ∧ (code u).nat < 2 ^ 3 ∧
    (code u).snd = num (useArg u) ∧ useArg u < 2 ^ 5 := by
  rcases u with b | b | n | _ | _ <;> refine ⟨rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl, ?_⟩
  exacts [by cases b <;> decide, by cases b <;> decide, n.isLt, by decide, by decide]
theorem input_eq (x : StreamId) : x.input = if useTag x.1 ≤ 1 then some (if useTag x.1 = 0 then "point" else "deal",
      [le 2 x.2.2.1, le 2 x.2.2.2, text (if useArg x.1 = 1 then "kept" else "plain"), le 8 (modulus x.2.1)])
    else if useTag x.1 = 2 ∧ x.2.1 = false ∨ useTag x.1 = 3 then
      some (if useTag x.1 = 2 then "show pad" else if x.2.1 = true then "field pad" else "round pad",
        [le 2 x.2.2.1, le 2 x.2.2.2, le 2 (useArg x.1)]) else none := by
  obtain ⟨u, h, i, j⟩ := x
  rcases u with b | b | n | _ | _ <;> cases h <;> (try cases b) <;> rfl
theorem input_made : Made 2000 fun g => ∀ E (x : StreamId) w, w = code x →
    Ev E w x.input (maybe (_root_.Cost.both named (many (sized 98) 4))) g (2 ^ 13) := by
  apply Exists.intro; refine ⟨fun E x w h => ?_, ?_⟩
  · subst h
    obtain ⟨h1, h2, h3, h4, h5⟩ := use_code x.1
    have h2 := Nat.size_le.2 h2; have h3 := Nat.size_le.2 h3
    have A : Ev E (code x) (useTag x.1) (sized 5) (.comp (ap .add .fst .id) .fst) 20 :=
      ⟨num ((code x.1).fst.nat + (code x.1).nat), 1 + (3 + ((code x.1).fst.nat.size + (code x.1).nat.size + 1) + 1) + 1, rfl,
        sized_num.2 ⟨by rw [h1], size_lt.2 (by cases x.1 <;> simp [useTag])⟩, by omega⟩
    have B : Ev E (code x) (useArg x.1) (sized 6) (.comp .snd .fst) 3 := ⟨(code x.1).snd, _, rfl, sized_num.2 ⟨h4, size_lt.2 h5⟩, le_rfl⟩
    have C : Ev E (code x) x.2.1 (sized 2) (.comp .fst .snd) 3 := ⟨_, _, rfl, ⟨rfl, Small.out x.2.1⟩, le_rfl⟩
    have I : Ev E (code x) x.2.2.1.val (sized 17) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, ⟨rfl, size_lt.2 x.2.2.1.isLt⟩, le_rfl⟩
    have J : Ev E (code x) x.2.2.2.val (sized 17) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, ⟨rfl, size_lt.2 x.2.2.2.isLt⟩, le_rfl⟩
    rw [input_eq]
    exact (Ev.into' inferInstance).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Byte
