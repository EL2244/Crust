import Cost.Proof.FastApp
import Rime.Counted.Proof.Samplers.Vec
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 20000
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q scale modq image)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ} {ρ : Row}

theorem high_made' : Made 300 fun c => ∀ E (x : Vec 6 Fq), Ev E (code x) (cellOf x) highs c 330000 :=
  ⟨_, fun E x => (Ev.fit (Ev.each (f := fun y : Fq => (Fin.ofNat 1024 ((y.val + y.val / 2 ^ 10) / 2 ^ 13))) (r := sized 24) (s := exact) 1536 le_rfl
    (fun i => ⟨rfl, fq_size _⟩) fun z => (inferInstance : Ev E z.w ((z.a.val + z.a.val / 2 ^ 10) / 2 ^ 13) (sized _) _ _).as fun _ p => p.1.trans
      (congrArg num (Nat.mod_eq_of_lt (by have := ZMod.val_lt z.a; unfold q at this; omega)).symm)) (Tight.out _)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem wrap_le (h : ρ ∈ Rime.rows) : 2 ^ 10 ≤ 2 ^ bits 1 ∧ 2 ^ bits 1 ≤ 2 ^ 13 :=
  have := row_facts ρ h; ⟨Nat.pow_le_pow_right two_pos (by omega), Nat.pow_le_pow_right two_pos (by omega)⟩
theorem code_wrap (h : ρ ∈ Rime.rows) (x : High) : code (x.wrap : Wrap 1) = code x := by
  rw [code_listed, code_listed]; congr 2; funext i
  exact congrArg num (ZMod.val_natCast_of_lt (by have := (x i).2; have := wrap_le h; omega))
theorem size_wrap (h : ρ ∈ Rime.rows) (x : Wrap 1) : (code x).size ≤ 23041 := size_list fun i => mod_size (wrap_le h).2 (x i)
theorem size_wraps (h : ρ ∈ Rime.rows) (x : Masked.Wraps ρ) : (code x).size ≤ 5622249 :=
  (size_list fun i => size_wrap h (x i)).trans (by have := (row_facts ρ h).2.2.2.1; omega)
theorem dec_lt {y t : ℕ} (l : y < 2 ^ 10) (h : t ≤ 5) :
    (2 * y + t) * 2 ^ 12 - (2 * y + t) * 2 ^ 2 + (2 * y + t) / 2 ^ 11 < 2 * q := by
  unfold q; omega
theorem dec_val {y t : ℕ} : (((2 * y + t) * q / 2 ^ 11 : ℕ) : Fq).val =
    ((2 * y + t) * 2 ^ 12 - (2 * y + t) * 2 ^ 2 + (2 * y + t) / 2 ^ 11) % q := by
  rw [ZMod.val_natCast]; congr 1; unfold q; omega
theorem decOne_made (t : ℕ) : Made 200 fun c => t ≤ 5 → ∀ E (y : ℕ) w, sized 14 y w → y < 2 ^ 10 →
    Ev E w (((2 * y + t) * q / 2 ^ 11 : ℕ) : Fq) exact c 440 :=
  ⟨_, fun h E y w p l => by
    have : Has _ y w := ⟨p⟩
    have h₀ : Ev E w t (sized 4) _ _ := (ev_cst (b := 3) (N := 5) h (by decide)).as fun _ p => sized_le (by decide +kernel) (upto_sized p)
    have h₁ : Ev E w (2 * y + t) (sized 13) _ _ := (Ev.plus (Ev.plus (ev_id p) (ev_id p)) h₀).as fun _ g =>
      ⟨by rw [g.1, two_mul], by rw [g.1]; exact size_lt.2 (by omega)⟩
    exact (h₁.comp fun u g => ev_red q_le (Ev.plus (Ev.minus ((ev_id g).shl (ev_num 12 5) le_rfl) ((ev_id g).shl (ev_num 2 3) le_rfl))
      (have : Has _ (2 * y + t) u := ⟨g⟩; (inferInstance : Ev E u ((2 * y + t) / 2 ^ 11) (sized _) _ _))) (dec_lt l h) dec_val).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem dec_made (ρ : Row) : Made 400 fun c => ρ ∈ Rime.rows → ∀ E (x : Wrap 1), Ev E (code x) (openSum ρ.t x) six c 810000 :=
  ⟨_, fun h E x => (Ev.fit (Ev.each (f := fun y : ZMod (2 ^ bits 1) => (((2 * y.val + ρ.t) * q / 2 ^ 11 : ℕ) : Fq)) (r := sized 14)
    1536 le_rfl (fun i => ⟨rfl, mod_size (wrap_le h).2 _⟩) fun z => (decOne_made ρ.t).spec (by have := row_facts ρ h; omega) E z.a.val z.w z.ok (ZMod.val_lt z.a))
    (vec_size (openSum ρ.t x))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem addWrap_made (ρ : Row) : Made 400 fun c => ρ ∈ Rime.rows → ∀ E (x y : Wrap 1),
    Ev E (code (x, y)) (x + y) wrapped c 506000 :=
  ⟨_, fun h E x y => Ev.fit (ev_addMods ((wrap_le h).2.trans (by decide)) le_rfl x y) (size_wrap h _), Sized.out.trans (by decide +kernel)⟩
theorem subWrap_made (ρ : Row) : Made 400 fun c => ρ ∈ Rime.rows → ∀ E (x y : Wrap 1),
    Ev E (code (x, y)) (x - y) wrapped c 629000 :=
  ⟨_, fun h E x y => Ev.fit (ev_subMods ((wrap_le h).2.trans (by decide)) le_rfl x y) (size_wrap h _), Sized.out.trans (by decide +kernel)⟩
theorem addWraps_made (ρ : Row) : Made 800 fun c => ρ ∈ Rime.rows → ∀ E (x y : Masked.Wraps ρ),
    Ev E (code (x, y)) (x + y) wraps c 123900000 :=
  ⟨_, fun h E x y => (Ev.fit (Ev.places (r := exact) (r' := exact) (f := (· + ·)) 244 (row_facts ρ h).2.2.2.1 (fun _ => rfl) (fun _ => rfl) fun z =>
    Ev.onTwo (ev_fst z.ok.1) (ev_snd' z.ok.2) ((addWrap_made ρ).spec h E z.a.1 z.a.2)) (size_wraps h (x + y))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem subWraps_made (ρ : Row) : Made 800 fun c => ρ ∈ Rime.rows → ∀ E (x y : Masked.Wraps ρ),
    Ev E (code (x, y)) (x - y) wraps c 153900000 :=
  ⟨_, fun h E x y => (Ev.fit (Ev.places (r := exact) (r' := exact) (f := (· - ·)) 244 (row_facts ρ h).2.2.2.1 (fun _ => rfl) (fun _ => rfl) fun z =>
    Ev.onTwo (ev_fst z.ok.1) (ev_snd' z.ok.2) ((subWrap_made ρ).spec h E z.a.1 z.a.2)) (size_wraps h (x - y))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem zeroWraps_made (ρ : Row) : Made 300 fun c => ρ ∈ Rime.rows → ∀ E v, Ev E v (0 : Masked.Wraps ρ) wraps c 170000 := by
  by_cases h : ρ ∈ Rime.rows
  · have k := (row_facts ρ h).2.2.2.1
    have s : ρ.K.size ≤ 8 := Nat.size_le.2 (by omega); have := Nat.size_le_size (Nat.sub_le ρ.K 1)
    apply Exists.intro
    refine ⟨fun _ E v => (Ev.fit (((zeros_made (6 * 256) (num 0)).spec (ZMod (2 ^ bits 1)) E v 0 (congrArg num ZMod.val_zero)).comp fun w p =>
      evDown (f := fun _ : Fin ρ.K => (0 : Wrap 1)) fun i => ev_fst p) (size_wraps h 0)).le ?_, Sized.out.trans ?_⟩
    · have := Nat.mul_le_mul k (show 1 + 5 * ρ.K.size + 34 ≤ 75 by omega); simp only [Val.size, sz, Nat.reduceMul]; omega
    · simp only [wd_eq, Val.size, sz, Nat.reduceMul]; omega
  · exact ⟨.id, fun g => absurd g h, by decide⟩
theorem xor_bits : ∀ (k a b : ℕ), a < 2 ^ k → b < 2 ^ k → ∑ t : Fin k, (a / 2 ^ t.val + b / 2 ^ t.val) % 2 ^ 1 * 2 ^ (1 * t.val) = a ^^^ b
  | 0, a, b, h, h' => by simp at h h'; simp [h, h']
  | k + 1, a, b, h, h' => by
    have := xor_bits k (a / 2) (b / 2) (by omega) (by omega)
    rw [Fin.sum_univ_succ, ← Nat.div_add_mod (a ^^^ b) 2, Nat.xor_div_two, Nat.xor_mod_two_eq, ← this, mul_sum, add_comm]
    congr 1
    · exact sum_congr rfl fun t _ => by simp only [Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ', one_mul]; ring
    · simp
theorem xor_made (k : ℕ) : Made (2 * wd k + 100) fun c => ∀ E (z : _root_.Cost.Held (both (sized (k + 1) : _root_.Cost.Rep ℕ) (sized (k + 1) : _root_.Cost.Rep ℕ))),
    Ev E z.w (z.a.1 ^^^ z.a.2) exact c (k * (9 * k + 9 * wd k + 75) + wd k + 12) :=
  ⟨_, fun E z => by
    have : Fixed k := ⟨⟩
    have h := (inferInstance : Ev E z.w (stack 1 fun t : Fin k => (z.a.1 / 2 ^ t.val + z.a.2 / 2 ^ t.val) % 2 ^ 1) (sized _) _ _)
    rw [stack, xor_bits k _ _ (size_lt.1 (sized_num.1 z.ok.1).2) (size_lt.1 (sized_num.1 z.ok.2).2)] at h
    refine (h.as fun _ p => p.1).le ?_
    clear h
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left k
      (show _ ≤ 9 * k + 9 * wd k + 75 by simp only [wd_eq, sz]; omega)) _) _) _).trans (by simp only [wd_eq]; omega),
    Sized.out.trans (by simp only [wd_eq, sz]; omega)⟩
theorem code_of (x : Vec 6 Fq) : code (Wide.of x) = code x := by
  rw [code_listed, code_listed]; congr 2; funext i
  exact congrArg num (Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le q_le))
theorem wideXor_made : Made 600 fun c => ∀ E (x y : Wide), Ev E (code (x, y)) (x.xor y) wides c 12200000 :=
  ⟨_, fun E x y => (Ev.fit (Ev.places (r := sized 24) (r' := sized 24) (s := exact)
    (f := fun a b : Fin (2 ^ 23) => (⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.2 b.2⟩ : Fin (2 ^ 23))) 1536 le_rfl
    (fun _ => ⟨rfl, Tight.out _⟩) (fun _ => ⟨rfl, Tight.out _⟩) fun z => ((xor_made 23).spec E ⟨(z.a.1.val, z.a.2.val), z.w, z.ok⟩).as fun _ => id)
    (Tight.out (x.xor y))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem wideRead_made : Made 300 fun c => ∀ E (x : Wide), Ev E (code x) x.read (maybe six) c 200000 :=
  ⟨_, fun E x => by
    have : Ev E (code x) (List.ofFn x) (many (sized 24) 1536) .id 1 := ev_id (cells le_rfl fun _ => ⟨rfl, Tight.out _⟩)
    have h := (inferInstance : Ev E (code x) (∀ y ∈ List.ofFn x, y.val < lit q) _ _ _).test (p' := ∀ i, (x i).val < q)
      List.forall_mem_ofFn_iff
    refine (h.branch (fun _ => test_zero) (c' := .pair (.num 1) .id) (m' := 4) (c'' := .num 0) (m'' := 1) (fun p => ⟨_, _, rfl, ?_, by decide⟩) fun p => ?_).le (by decide +kernel)
    · rw [Wide.read, if_pos p]; refine holds_some (?_ : sized _ _ _)
      have e : code x = code (fun i => (((x i).val : ℕ) : Fq)) := by
        rw [code_listed, code_listed]; congr 2; funext i; exact congrArg num (ZMod.val_natCast_of_lt (p i)).symm
      exact ⟨e, e ▸ vec_size _⟩
    · rw [Wide.read, if_neg p]; exact evNone, Sized.out.trans (by decide +kernel)⟩

theorem slim_scaled {e : Pair} (h : Slim b e) : Slim (b + 2) (scaled e) :=
  ⟨(h.mono (Nat.le_add_right b 2)).1, fun i => by have := h.2 i; simp only [scaled, abs_mul, pow_add]; norm_num; omega⟩
theorem scaled_made : Made 600 fun c => ∀ E (e : Pair) w, pairs 9 e w → Ev E w (scaled e) (pairs 11) c 360000 :=
  ⟨_, fun E e w p => by
    have h := Ev.on (E := E) (v := w) (x := e.2) (r := exact) (ev_snd' (by rw [p.1]; rfl)) (Ev.each (f := fun y : ℤ => 4 * y) (r := sized 13)
      1536 le_rfl (fun i => ⟨rfl, size_abs (p.2.2 i)⟩) fun z => (inferInstance : Ev E z.w (4 * z.a) (sized _) _ _))
    exact ((Ev.codes (ev_fst (x := e.1) (r := exact) (by rw [p.1]; rfl)) h).as fun _ g => ⟨g, slim_scaled p.2⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem zero_made : Made 300 fun c => ∀ E v, Ev E v (0 : Pair) (pairs 0) c 265000 :=
  ⟨_, fun E v => ((Ev.codes ((zeros_made (5 * 256) (code (0 : ℤ))).spec ℤ E v 0 rfl) ((zeros_made (6 * 256) (code (0 : ℤ))).spec ℤ E v 0 rfl)).as
    fun _ g => ⟨g, by simp [Slim]⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem slim_add {x y : Pair} (h : Slim b x) (h' : Slim b y) : Slim (b + 1) (x + y) :=
  ⟨fun i => (abs_add_le _ _).trans_lt (by have := h.1 i; have := h'.1 i; rw [pow_succ]; omega),
    fun i => (abs_add_le _ _).trans_lt (by have := h.2 i; have := h'.2 i; rw [pow_succ]; omega)⟩
theorem Ev.pairwise {f : ℤ → ℤ → ℤ} {x y : Pair} {u s} (p : pairs a x u) (p' : pairs b y w) [_root_.Cost.Sub s exact]
    (g : ∀ z : _root_.Cost.Held (both (sized (a + 4)) (sized (b + 4))), Ev E z.w (f z.a.1 z.a.2) s d j) :
    Ev E (pair u w) ((fun i => f (x.1 i) (y.1 i), fun i => f (x.2 i) (y.2 i)) : Pair) exact
      (.pair (.comp (zipCode .fst .snd (.comp d .snd)) (.pair (.comp .fst .fst) (.comp .fst .snd)))
        (.comp (zipCode .fst .snd (.comp d .snd)) (.pair (.comp .snd .fst) (.comp .snd .snd)))) (2816 * (j + 109) + 95) :=
  (Ev.codes (Ev.on (x := (x.1, y.1)) (r := exact) ⟨_, 7, rfl, by rw [p.1, p'.1]; rfl, le_rfl⟩
      (Ev.places 1280 le_rfl (fun i => ⟨rfl, size_abs (p.2.1 i)⟩) (fun i => ⟨rfl, size_abs (p'.2.1 i)⟩) g))
    (Ev.on (x := (x.2, y.2)) (r := exact) ⟨_, 7, rfl, by rw [p.1, p'.1]; rfl, le_rfl⟩
      (Ev.places 1536 le_rfl (fun i => ⟨rfl, size_abs (p.2.2 i)⟩) (fun i => ⟨rfl, size_abs (p'.2.2 i)⟩) g))).le (by simp only [sz]; omega)
theorem addPair_made : Made 800 fun c => ∀ b E (x y : Pair) u w, pairs b x u → pairs b y w →
    Ev E (pair u w) (x + y) (pairs (b + 1)) c (940000 + 67584 * b) :=
  ⟨_, fun b E x y u w p p' => ((Ev.pairwise (f := (· + ·)) p p' fun z => (inferInstance : Ev E z.w (z.a.1 + z.a.2) (sized _) _ _)).as
    fun _ g => ⟨g, slim_add p.2 p'.2⟩).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem image_made' : Made 6000 fun c => ∀ E (A : Mat) (e : Pair) u w, mat A u → pairs 40 e w →
    Ev E (pair u w) (Common.image A e) six c 312000000 :=
  ⟨_, fun E A e u w p p' => by
    have : Has _ A u := ⟨p⟩
    have h := Ev.once (E := E) (v := pair u w) (x := (A, e)) (r := both mat (pairOf 44)) (f := fun z => z.1.app (modq z.2.1) + modq z.2.2) (r' := six)
      (((ev_fst p).two ((ev_snd p').comp (loadPair_made.spec 40 E e))).as fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨g, g'⟩) fun z =>
        Ev.onTwo (Ev.out' (inferInstance : Ev E z.w (z.a.1.app (modq z.a.2.1)) (vec 6) _ _) fun _ => fq_size _)
          ((inferInstance : Ev E z.w z.a.2.2 (table (sized 44)) _ _).comp ((modq_made 6).spec le_rfl 44 E _)) ((addVec_made 6).spec le_rfl E _ _)
    exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Rime.Counted
