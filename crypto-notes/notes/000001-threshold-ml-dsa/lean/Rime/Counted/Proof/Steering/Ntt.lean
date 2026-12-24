import Rime.Counted.Proof.Steering.Choose
import Rime.Counted.Proof.Steering.NttEq
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace Rime.Counted.Steering.In
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig scale modq high sampleInBall w1Encode modpm ringMul)
open Common.Negacyclic (divNat_pair modNat_pair pair_div_mod)
open Cost.Data (code)
open scoped Rime.Counted.Steering.In.Quick
variable {α β : Type} {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N : ℕ}
open Rime.Wide (Poly brv zeta ntt intt)

def trim (x : ℕ) : ℕ := if lit q ≤ x then x - lit q else x
theorem trim_made : Made 62 fun c => ∀ E x w, sized 25 x w → Ev E w (trim x) (sized 25) c 156 :=
  ⟨_, fun E x w p => have : Has _ x w := ⟨p⟩; Ev.le (by unfold trim; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem Ev.trimmed {x : ℕ} {y : Fq} (h : Ev E v x (sized a) c m) (l : x < 2 * q) (e : y.val = x % q) :
    Ev E v y (sized 24) (.comp trim_made.code c) (m + 156 + 1) :=
  ((h.tight (b := 25) (Nat.succ_le_succ (Nat.size_le.2 (l.trans (by norm_num [q]))))).comp fun w p =>
    (trim_made.spec E x w p).zmod (e.trans (by unfold trim lit; simp only [q] at *; split <;> omega))).tight (fq_sized y).2
namespace Quick
scoped instance (priority := 1100) {x y : Fq} [h : Ev E v (x.val + y.val) (sized a) c m] :
    Ev E v (x + y) (sized 24) (.comp trim_made.code c) (m + 156 + 1) :=
  Ev.trimmed h (by have := ZMod.val_lt x; have := ZMod.val_lt y; omega) (ZMod.val_add x y)
scoped instance (priority := 1100) {x y : Fq} [h : Ev E v (x.val + (lit q - y.val)) (sized a) c m] :
    Ev E v (x - y) (sized 24) (.comp trim_made.code c) (m + 156 + 1) :=
  Ev.trimmed h (by have := ZMod.val_lt x; have := ZMod.val_lt y; simp only [lit]; omega) (by
    have := ZMod.val_lt y
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val']; simp only [lit, q] at *; omega)
end Quick

abbrev twoPuts (c : Code) : Code := .comp (ap .put (ap .put .fst (.comp .fst .snd)) (.comp .snd .snd)) (.pair .snd (.comp c .fst))
theorem Ev.byTwos {f : Fin 256 → β} {r : _root_.Cost.Rep β} (i j : Fin 128 → Fin 256) (all : ∀ x, ∃ k, x = i k ∨ x = j k)
    (h : ∀ k : _root_.Cost.Held (sized 8 : _root_.Cost.Rep (Fin 128)), Ev E (pair v k.w) ((i k.a, f (i k.a)), j k.a, f (j k.a))
      (fun z w => ∃ a b, w = pair (pair (code z.1.1) a) (pair (code z.2.1) b) ∧ r z.1.2 a ∧ r z.2.2 b) c m) :
    Ev E v f (table r) (upTo 128 (.num 0) (twoPuts c)) (128 * (m + 85) + 19) := by
  refine (Ev.upTo (x := ()) (r := fun _ s => s = num 0) (m := m + 52) (m' := 1)
    (fun n s => ∀ k : Fin 128, k.val < n → r (f (i k)) (s.get (code (i k)).path) ∧ r (f (j k)) (s.get (code (j k)).path))
    ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ _ _ e => absurd e (Nat.not_lt_zero _)) (fun n e s u => ?_)
    fun s u x => by obtain ⟨k, rfl | rfl⟩ := all x; exacts [(u k k.isLt).1, (u k k.isLt).2]).le (by norm_num [size_log])
  have h1 := ((evVal (E := E) (v := pair (pair v (num n)) s) (c := .snd) (n := 1) rfl).two
    (h ⟨⟨n, e⟩, num n, rfl, Nat.succ_le_succ (Nat.size_le.2 e)⟩).inRound).comp
    (c' := ap .put (ap .put .fst (.comp .fst .snd)) (.comp .snd .snd)) (m' := 47) (e' := ()) (r' := fun _ t => ∀ x,
      (r (f x) (s.get (code x).path) ∨ x = i ⟨n, e⟩ ∨ x = j ⟨n, e⟩) → r (f x) (t.get (code x).path)) fun _ ⟨_, _, e₁, e₂, a, b, e₃, g, g'⟩ => by
    subst e₁ e₃; rw [show _ = _ from e₂]
    have s1 : (i ⟨n, e⟩).val.size ≤ 8 := Nat.size_le.2 (Fin.isLt _)
    have s2 : (j ⟨n, e⟩).val.size ≤ 8 := Nat.size_le.2 (Fin.isLt _)
    refine ⟨(s.put (code (i ⟨n, e⟩)).path a).put (code (j ⟨n, e⟩)).path b,
      1 + 3 + 1 + 2 * ((i ⟨n, e⟩).val.size + 1) + 1 + 3 + 1 + 2 * ((j ⟨n, e⟩).val.size + 1) + 1, rfl, fun x hx => ?_, by omega⟩
    rw [get_put, get_put]; split_ifs with e1 e2
    · rw [Inj.out e1]; exact g'
    · rw [Inj.out e2]; exact g
    · rcases hx with hx | rfl | rfl; exacts [hx, absurd rfl e2, absurd rfl e1]
  refine (h1.le (by omega)).as fun t g k hk => ?_
  by_cases l : k.val < n
  · exact ⟨g _ (.inl (u k l).1), g _ (.inl (u k l).2)⟩
  · obtain rfl : k = ⟨n, e⟩ := Fin.ext (by simp only; omega)
    exact ⟨g _ (.inr (.inl rfl)), g _ (.inr (.inr rfl))⟩
def loOf (s k : ℕ) : ℕ := k + k / 2 ^ s * 2 ^ s
theorem flies : ∀ s < 8, (∀ k < 128, let l := loOf s k % 2 ^ 8 % 256; let h := (l + 2 ^ s) % 2 ^ 8 % 256
    lower s l = l ∧ lower s h = l ∧ l % 2 ^ (s + 1) < 2 ^ s ∧ ¬ h % 2 ^ (s + 1) < 2 ^ s ∧ rootAt s l = 128 / 2 ^ s + k / 2 ^ s ∧
    rootAt s h = 128 / 2 ^ s + k / 2 ^ s) ∧ ∀ i < 256, let k := i / 2 ^ (s + 1) * 2 ^ s + i % 2 ^ s
      k < 128 ∧ (i = loOf s k % 2 ^ 8 % 256 ∨ i = (loOf s k % 2 ^ 8 % 256 + 2 ^ s) % 2 ^ 8 % 256) := by decide +kernel
abbrev residues : _root_.Cost.Rep _root_.Rime.Wide.Poly := table (sized 24)
abbrev round' : _root_.Cost.Rep (_root_.Rime.Wide.Poly × _root_.Rime.Wide.Poly × ℕ × ℕ × ℕ) := both residues (both residues (both (upto 7) (both (upto 128) (upto 128))))
instance [h : Ev E v (Fin.ofNat 256 (k % 2 ^ 8)) (sized a) c m] : Ev E v (place k) (sized a) c m := h
def flyOf (z : _root_.Rime.Wide.Poly × _root_.Rime.Wide.Poly × ℕ × ℕ × ℕ) (k : ℕ) (l : Fin 256) (h : Fin 256) := ((l, h), z.2.1 l, z.2.1 h, z.1 (place (z.2.2.2.2 + k / 2 ^ z.2.2.1)))
abbrev fly : _root_.Cost.Rep ((Fin 256 × Fin 256) × Fq × Fq × Fq) := both (both (sized 9) (sized 9)) (both (sized 24) (both (sized 24) (sized 24)))
theorem fly_made : Made 177 fun c => ∀ E (z : _root_.Cost.Held round') (k : _root_.Cost.Held (sized 8 : _root_.Cost.Rep (Fin 128))), Ev E (pair z.w k.w)
    (flyOf z.a k.a (place (loOf z.a.2.2.1 k.a)) (place ((place (loOf z.a.2.2.1 k.a)).val + z.a.2.2.2.1))) fly c 371 :=
  ⟨_, fun E z k => by
    have s := (inferInstance : WantCode E (pair z.w k.w) z.a.2.2.1 _ _ _).out
    have g := (inferInstance : Ev E (pair z.w k.w) (k.a.val / 2 ^ z.a.2.2.1) (sized _) _ _).shl s z.ok.2.2.1.2
    have l := (inferInstance : Ev E (pair z.w k.w) (place (k.a.val + k.a.val / 2 ^ z.a.2.2.1 * 2 ^ z.a.2.2.1)) (sized 9) _ _)
    have h := l.beside (f := fun l => flyOf z.a k.a l (place (l.val + z.a.2.2.2.1))) (r' := fly) fun l =>
      Ev.beside (s := place (l.a.val + z.a.2.2.2.1)) (r := sized 9) (f := flyOf z.a k.a l.a) inferInstance
        fun _ => by unfold flyOf; infer_instance
    exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem mod_thrice (x : ℕ) : x % 2 ^ 8 % 256 % 2 ^ 8 = x % 2 ^ 8 := by omega
def written : _root_.Cost.Rep ((Fin 256 × Fq) × Fin 256 × Fq) := fun z w =>
  ∃ a b, w = pair (pair (code z.1.1) a) (pair (code z.2.1) b) ∧ sized 24 z.1.2 a ∧ sized 24 z.2.2 b
theorem Ev.writes {z : (Fin 256 × Fq) × Fin 256 × Fq} (h : Ev E v z (sized a) c m) : Ev E v z written c m :=
  h.as fun _ g => ⟨_, _, g.1, fq_sized _, fq_sized _⟩
theorem fwdFly_made : Made 240 fun c => ∀ E (y : _root_.Cost.Held fly), Ev E y.w ((y.a.1.1, y.a.2.1 + y.a.2.2.2 * y.a.2.2.1), y.a.1.2,
    y.a.2.1 - y.a.2.2.2 * y.a.2.2.1) written c 2294 :=
  ⟨_, fun E y => (Ev.beside (s := y.a.2.2.2 * y.a.2.2.1) (r := sized _) (f := fun t => ((y.a.1.1, y.a.2.1 + t), y.a.1.2, y.a.2.1 - t))
    inferInstance fun _ => Ev.writes Ev.wantCode).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem bwdFly_made : Made 235 fun c => ∀ E (y : _root_.Cost.Held fly), Ev E y.w ((y.a.1.1, y.a.2.1 + y.a.2.2.1), y.a.1.2,
    (y.a.2.1 - y.a.2.2.1) * y.a.2.2.2) written c 2288 :=
  ⟨_, fun E y => (Ev.writes Ev.wantCode).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem fwd_made : Made 475 fun c => ∀ E (z : _root_.Cost.Held round'), z.a.2.2.2.1 = 2 ^ z.a.2.2.1 → z.a.2.2.2.2 = 128 / 2 ^ z.a.2.2.1 →
    Ev E z.w (fwd z.a.1 z.a.2.1 z.a.2.2.1) residues c 352147 :=
  ⟨_, fun E z e e' => by
    have F := flies _ (Nat.lt_succ_of_le z.ok.2.2.1.2)
    refine (Ev.byTwos (fun k => place (loOf z.a.2.2.1 k)) (fun k => place ((place (loOf z.a.2.2.1 k)).val + z.a.2.2.2.1))
      (fun x => ⟨⟨_, (F.2 x x.isLt).1⟩, (F.2 x x.isLt).2.imp Fin.ext fun g => Fin.ext (by rw [e]; exact g)⟩) fun k =>
      ((fly_made.spec E z k).comp fun w p => (fwdFly_made.spec E ⟨_, w, p⟩).as fun _ ⟨a, b, g, g₁, g₂⟩ => ⟨a, b, g, ?_, ?_⟩)).le (by decide +kernel)
    all_goals
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := F.1 k.a k.a.isLt
      simp only [flyOf, fwd, e, e', place, Fin.val_ofNat, p1, p2, p3, p4, p5, p6, if_true, if_false, mod_thrice] at g₁ g₂ ⊢
    exacts [g₁, g₂], Sized.out.trans (by decide +kernel)⟩
theorem bwd_made : Made 470 fun c => ∀ E (z : _root_.Cost.Held round'), z.a.2.2.2.1 = 2 ^ z.a.2.2.1 → z.a.2.2.2.2 = 128 / 2 ^ z.a.2.2.1 →
    Ev E z.w (bwd z.a.1 z.a.2.1 z.a.2.2.1) residues c 351379 :=
  ⟨_, fun E z e e' => by
    have F := flies _ (Nat.lt_succ_of_le z.ok.2.2.1.2)
    refine (Ev.byTwos (fun k => place (loOf z.a.2.2.1 k)) (fun k => place ((place (loOf z.a.2.2.1 k)).val + z.a.2.2.2.1))
      (fun x => ⟨⟨_, (F.2 x x.isLt).1⟩, (F.2 x x.isLt).2.imp Fin.ext fun g => Fin.ext (by rw [e]; exact g)⟩) fun k =>
      ((fly_made.spec E z k).comp fun w p => (bwdFly_made.spec E ⟨_, w, p⟩).as fun _ ⟨a, b, g, g₁, g₂⟩ => ⟨a, b, g, ?_, ?_⟩)).le (by decide +kernel)
    all_goals
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := F.1 k.a k.a.isLt
      simp only [flyOf, bwd, e, e', place, Fin.val_ofNat, p1, p2, p3, p4, p5, p6, if_true, if_false, mod_thrice] at g₁ g₂ ⊢
    exacts [g₁, g₂], Sized.out.trans (by decide +kernel)⟩

theorem forth_made : Made 580 fun c => ∀ E (z : _root_.Cost.Held (both residues residues)), Ev E z.w (forth z.a.1 z.a.2 8) residues c 2818200 :=
  ⟨_, fun E z => (Ev.upTo (n := 8) (fun i s => residues (forth z.a.1 z.a.2 i) s) (Ev.right (ev_id z.ok)) (fun _ => id) (fun i hi s p => by
    have : Has (upto 7) i (num i) := ⟨⟨rfl, by omega⟩⟩
    generalize e : forth z.a.1 z.a.2 i = X at p
    have : Has _ X s := ⟨p⟩
    have h := (inferInstance : Want E (pair (pair z.w (num i)) s) (z.a.1, X, 7 - i) (both residues (both residues (upto 7))) _ _).out.once
      (f := fun y => (y.1, y.2.1, y.2.2, 2 ^ y.2.2, 128 / 2 ^ y.2.2)) (r' := round') fun y => bothOf inferInstance (bothOf inferInstance
        (bothOf Ev.want (bothOf (Ev.upto Ev.wantCode (Nat.pow_le_pow_right two_pos y.ok.2.2.2)) (Ev.upto Ev.wantCode (Nat.div_le_self ..)))))
    exact (h.comp (e' := fwd z.a.1 X (7 - i)) fun w u => fwd_made.spec E ⟨_, w, u⟩ rfl rfl).as fun _ u => by rw [forth, e]; exact u)
    fun _ => id).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem back_made : Made 565 fun c => ∀ E (z : _root_.Cost.Held (both residues residues)), Ev E z.w (back z.a.1 z.a.2 8) residues c 2812000 :=
  ⟨_, fun E z => (Ev.upTo (n := 8) (fun i s => residues (back z.a.1 z.a.2 i) s) (Ev.right (ev_id z.ok)) (fun _ => id) (fun i hi s p => by
    have : Has (upto 7) i (num i) := ⟨⟨rfl, by omega⟩⟩
    generalize e : back z.a.1 z.a.2 i = X at p
    have : Has _ X s := ⟨p⟩
    have h := (inferInstance : Want E (pair (pair z.w (num i)) s) (z.a.1, X, i) (both residues (both residues (upto 7))) _ _).out.once
      (f := fun y => (y.1, y.2.1, y.2.2, 2 ^ y.2.2, 128 / 2 ^ y.2.2)) (r' := round') fun y => bothOf inferInstance (bothOf inferInstance
        (bothOf Ev.want (bothOf (Ev.upto Ev.wantCode (Nat.pow_le_pow_right two_pos y.ok.2.2.2)) (Ev.upto Ev.wantCode (Nat.div_le_self ..)))))
    exact (h.comp (e' := bwd z.a.1 X (i)) fun w u => bwd_made.spec E ⟨_, w, u⟩ rfl rfl).as fun _ u => by rw [back, e]; exact u)
    fun _ => id).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem constant_made (Z : _root_.Rime.Wide.Poly) : Made 6500 fun c => ∀ E v, Ev E v Z residues c 26200 := by
  have s : (code Z).size ≤ 6401 := Small.out Z |>.trans (by decide +kernel)
  exact ⟨_, fun E v => (Ev.onCode ((inferInstance : Ev E v (lit Z) _ _ _).as fun _ g => g.1)
    ((loadVec_made 256).spec Fq _ E Z fun _ => fq_sized _)).le (by norm_num [wd_eq, size_log]; omega),
    Sized.out.trans (by norm_num [wd_eq, size_log]; omega)⟩
theorem scaled_made : Made 110 fun c => ∀ E (z : _root_.Cost.Held residues), Ev E z.w (fun k => z.a k * 8347681) residues c 478800 :=
  ⟨_, fun E z => (Ev.tabulate fun _ => Ev.tight inferInstance (fq_sized _).2).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Steering.In
