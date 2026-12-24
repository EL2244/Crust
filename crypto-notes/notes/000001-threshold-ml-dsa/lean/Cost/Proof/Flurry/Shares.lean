import Cost.Proof.Flurry.Plan
import Cost.Proof.Range.Through
import Cost.Proof.StepPick
/-! # Flurry on the machine: Lagrange weights, padded points and the choice by the row -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (rd up_of nums nums_zero ev_load ev_store up_num ev_get loadNums storeNums ev_code)
open Cost.Nilas.Core (ev_ite ev_in ev_eq)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_ff ev_sf)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v : Val} {c c' c'' : Code} {m m' m'' n : ℕ}

/-! ## Weights -/
/-- The inverses of the differences of two numbers up to 128. -/
def invs (k : Fin 257) : Fq := ((k.val : Fq) - 128)⁻¹
theorem invs_made : Made 6600 fun c => ∀ E v, Ev E v invs (nums 257) c 30000 := by
  have s : (code invs).size ≤ 6430 := (Small.out invs).trans (by decide +kernel)
  have : Sized (quote (code invs)) 6430 := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun E v => (ev_code (⟨_, _, run_quote E v (code invs), rfl, s⟩ : Ev E v invs asCode _ 6430)
    ((loadNums 257 257 le_rfl (by decide)).spec E invs)).le (n := 30000) (by norm_num), Sized.out.trans (by decide +kernel)⟩
/-- The factor `(x - b)/(p - b)`. -/
def fac (p x b : ℕ) : Fq := ((x : Fq) - b) * ((p : Fq) - b)⁻¹
/-- On (the inverses, p, x, b). -/
theorem fac_made : Made 150 fun c => ∀ E u (p x b : ℕ), nums 257 invs u → p ≤ 128 → x ≤ 128 → b ≤ 128 →
    Ev E (pair u (pair (num p) (pair (num x) (num b)))) (fac p x b) (sized (wd q)) c 3000 := by
  apply Exists.intro
  refine ⟨fun E u p x b h hp hx hb => ?_, ?_⟩
  · let v := pair u (pair (num p) (pair (num x) (num b)))
    have s {y : ℕ} (e : y ≤ 128) : sized 9 y (num y) := ⟨rfl, Nilas.size_nat (k := 8) (by omega)⟩
    have P : Ev E v p (sized 9) _ _ := rd (.comp .fst .snd) 3 (s hp)
    have X : Ev E v x (sized 9) _ _ := rd (.comp .fst (.comp .snd .snd)) 5 (s hx)
    have B : Ev E v b (sized 9) _ _ := rd (.comp .snd (.comp .snd .snd)) 5 (s hb)
    have k₁ : Ev E v 128 (sized 9) _ _ := ev_num 128 9
    have k₂ : Ev E v q (sized 24) _ _ := ev_num q 24 (by decide +kernel)
    have a : Ev E v (p + 128 - b) (sized _) _ _ := inferInstance
    have i := ev_at (rd (E := E) (v := v) .fst 1 h) (x := (⟨p + 128 - b, by omega⟩ : Fin 257)) (a.as fun _ z => z)
    have d : Ev E v ((x + q - b : ℕ) : Fq) (sized _) _ _ := inferInstance
    have e : fac p x b = ((x + q - b : ℕ) : Fq) * invs ⟨p + 128 - b, by omega⟩ := by
      have : b ≤ x + q := hb.trans (by unfold q; omega)
      simp only [fac, invs, Nat.cast_sub this, Nat.cast_sub (show b ≤ p + 128 by omega), Nat.cast_add, ZMod.natCast_self]; ring_nf
    rw [e]
    exact ((ev_both d i).once (f := fun y : Fq × Fq => y.1 * y.2) fun _ => inferInstance).mono (fun _ p => ⟨p.1, p.1 ▸ Small.out (α := Fq) _⟩) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_fac {p x b j j' j'' m₀ : ℕ} {c₀ : Code} (u : Ev E v invs (nums 257) c₀ m₀) (h : Ev E v p (sized j) c m) (h' : Ev E v x (sized j') c' m') (h'' : Ev E v b (sized j'') c'' m'')
    (hp : p ≤ 128) (hx : x ≤ 128) (hb : b ≤ 128) : Ev E v (fac p x b) (sized (wd q)) (.comp fac_made.code (.pair c₀ (.pair c (.pair c' c'')))) (m₀ + m + m' + m'' + 3004) :=
  ((u.two (h.two (h'.two h''))).comp fun _ ⟨_, _, e₁, a₁, _, _, e₂, a₂, _, _, e₃, a₃, a₄⟩ => by
    subst e₁ e₂ e₃; rw [a₂.1, a₃.1, a₄.1]; exact fac_made.spec E _ p x b a₁ hp hx hb).le (by omega)
theorem ev_times {x y : Fq} (h : Ev E v x (sized (wd q)) c m) (h' : Ev E v y (sized (wd q)) c' m') :
    Ev E v (x * y) (sized (wd q)) (.comp (ap .mod (ap .mul (.comp .fst .id) (.comp .snd .id)) (.num q)) (.pair c c')) (m + m' + 1800) :=
  ((ev_both h h').once (f := fun y : Fq × Fq => y.1 * y.2) (m' := 1790) fun _ => Ev.le inferInstance (by decide +kernel)).mono
    (fun _ p => ⟨p.1, p.1 ▸ Small.out (α := Fq) _⟩) (by omega)
theorem wd_128 : wd 128 = 9 := by decide +kernel
theorem ev_index {N : ℕ} (hn : n ≤ 128) (j : Held (sized (wd N) : Rep (Fin n))) : Ev E (pair v j.w) j.a.val (sized 8) .snd 1 :=
  ev_snd ⟨j.ok.1, j.ok.1 ▸ Nilas.size_nat (k := 7) (by have := j.a.2; omega)⟩
theorem ev_succ {x j : ℕ} (h : Ev E v x (sized j) c m) : Ev E v (x + 1) (sized (max j 2 + 1)) (ap .add c (.num 1)) (m + j + 6) :=
  have k : Ev E v 1 (sized 2) _ _ := ev_num 1 2
  (inferInstance : Ev E v (x + 1) (sized _) _ _).le (by omega)
theorem ev_nil : Ev E v 0 (sized 1) (.num 0) 1 := ev_num 0 1
/-- The product of these factors over the parties of S, but for the party with the number p. -/
def lag (S : Finset (Fin n)) (p x : ℕ) : Fq := ∏ b : Fin n, if b ∈ S ∧ b.val + 1 ≠ p then fac p x (b.val + 1) else 1
abbrev flags (S : Finset (Fin n)) : Val → Prop := table (sized 2) (fun j => j ∈ S)
theorem size_member (hn : n ≤ 128) (i : Fin n) : (code i).size ≤ 8 := Nilas.size_nat (k := 7) (by omega)
/-- On (the inverses, the set, p, x). -/
theorem lag_made (n : ℕ) (hn : n ≤ 128) : Made 400 fun c => ∀ E u (S : Finset (Fin n)) w (p x : ℕ), nums 257 invs u → flags S w → p ≤ 128 → x ≤ 128 →
    Ev E (pair u (pair w (pair (num p) (num x)))) (lag S p x) (sized (wd q)) c (n * 5200 + 100) := by
  have := Range.sized_num hn
  have sn : n.size ≤ 8 := Nat.size_le.2 (by omega)
  apply Exists.intro
  refine ⟨fun E u S w p x h hS hp hx => ?_, ?_⟩
  · let v := pair u (pair w (pair (num p) (num x)))
    have one (z : Val) : Ev E z (1 : Fq) (sized (wd q)) (.num 1) 2 := ⟨_, _, rfl, ⟨rfl, by decide +kernel⟩, le_rfl⟩
    have a := Ev.sum (E := E) (v := v) (β := Additive Fq) (f := fun b : Fin n => Additive.ofMul (if b ∈ S ∧ b.val + 1 ≠ p then fac p x (b.val + 1) else 1))
      (fun a w => sized (wd q) a.toMul w) (r := fun a w => sized (wd q) a.toMul w) (N := n) (hn := up_num le_rfl) ⟨(one v).out⟩ (m' := 3200) (m'' := 1900)
      (fun b => by
        let z := pair v b.w
        have B : Ev E z b.a.val (sized 8) .snd 1 := ev_snd ⟨b.ok.1, b.ok.1 ▸ size_member hn b.a⟩
        have P : Ev E z p (sized 9) _ _ := rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 ⟨rfl, Nilas.size_nat (k := 8) (by omega)⟩
        have M : Ev E z (b.a ∈ S) (sized 2) _ _ := ev_at (rd (E := E) (v := z) (.comp .fst (.comp .snd .fst)) 5 hS) (x := b.a) (B.as fun _ y => y)
        have B' := ev_succ B
        have T : Ev E z (b.a ∈ S ∧ ¬ b.a.val + 1 = p) (sized 2) _ _ := have := ev_eq B' P; inferInstance
        have F := ev_fac (rd (E := E) (v := z) (.comp .fst .fst) 3 h) P (rd (r := sized 9) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 ⟨rfl, Nilas.size_nat (k := 8) (by omega)⟩)
          B' hp hx (by have := b.a.2; omega)
        exact ⟨((ev_ite T (fun _ => F) fun _ => one z).le (by decide +kernel)).out⟩)
      fun z => ⟨(((ev_id (E := E) (r := both (sized (wd q)) (sized (wd q))) (x := (z.a.1.toMul, z.a.2.toMul)) z.ok).once (f := fun y : Fq × Fq => y.1 * y.2)
        fun _ => inferInstance).mono (fun _ p => ⟨p.1, p.1 ▸ Small.out (α := Fq) _⟩) (by decide +kernel)).out⟩
    have := Nat.mul_le_mul_left n (show 1 + (1 + 3200 + 1) + 1 + 1900 + 1 + 2 * n.size + 17 ≤ 5200 by omega)
    exact (a.as (e' := lag S p x) (r' := sized (wd q)) fun _ u => by rw [toMul_sum] at u; exact u).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_lag (hn : n ≤ 128) {S : Finset (Fin n)} {p x j j' m₀ : ℕ} {c₀ : Code} (u : Ev E v invs (nums 257) c₀ m₀) (h : Ev E v S (fun S => flags S) c m)
    (h' : Ev E v p (sized j) c' m') (h'' : Ev E v x (sized j') c'' m'') (hp : p ≤ 128) (hx : x ≤ 128) :
    Ev E v (lag S p x) (sized (wd q)) (.comp (lag_made n hn).code (.pair c₀ (.pair c (.pair c' c'')))) (m₀ + m + m' + m'' + 666000) :=
  ((u.two (h.two (h'.two h''))).comp fun _ ⟨_, _, e₁, a₁, _, _, e₂, a₂, _, _, e₃, a₃, a₄⟩ => by
    subst e₁ e₂ e₃; rw [a₃.1, a₄.1]; exact (lag_made n hn).spec E _ S _ p x a₁ a₂ hp hx).le (by omega)
theorem lag_erase (S : Finset (Fin n)) (a : Fin n) (x : ℕ) : lag S (a.val + 1) x = ∏ b ∈ S.erase a, fac (a.val + 1) x (b.val + 1) := by
  rw [lag, ← Finset.prod_filter]; congr 1; ext b; simp [Fin.ext_iff, and_comm]
theorem lag_zero (S : Finset (Fin n)) (x : ℕ) : lag S 0 x = ∏ b ∈ S, fac 0 x (b.val + 1) := by
  rw [lag, ← Finset.prod_filter]; congr 1; ext b; simp
theorem weight_eq (S : Finset (Fin n)) (i : Fin n) : _root_.Flurry.weight S i = lag S (i.val + 1) 0 := by
  rw [lag_erase, _root_.Flurry.weight]
  refine prod_congr rfl fun j _ => ?_
  simp only [node, fac, Nat.cast_zero, zero_sub, div_eq_mul_inv]; rw [← neg_sub, inv_neg]; ring
theorem basis_none (S : Finset (Fin n)) (j : Fin n) : basis (insertNone S) none (node (some j)) = lag S 0 (j.val + 1) := by
  rw [lag_zero, basis, show (insertNone S).erase none = S.map Function.Embedding.some by ext (_ | a) <;> simp, prod_map]
  exact prod_congr rfl fun b _ => by simp [node, fac, div_eq_mul_inv]
theorem basis_some (S : Finset (Fin n)) (a j : Fin n) :
    basis (insertNone S) (some a) (node (some j)) = fac (a.val + 1) (j.val + 1) 0 * lag S (a.val + 1) (j.val + 1) := by
  rw [lag_erase, basis, show (insertNone S).erase (some a) = insertNone (S.erase a) by ext (_ | b) <;> simp, prod_insertNone]
  exact congrArg₂ _ (by simp [node, fac, div_eq_mul_inv]) (prod_congr rfl fun b _ => by simp [node, fac, div_eq_mul_inv])
theorem flags_code (hn : n ≤ 128) {S : Finset (Fin n)} (h : Ev E v S asCode c m) : Ev E v S (fun S => flags S) (Range.loaded n c) (m + 10000) := by
  have sn : n.size ≤ 8 := Nat.size_le.2 (by omega)
  have := Nat.mul_le_mul hn (show 4 * n.size + 41 ≤ 73 by omega)
  exact ((ev_load (f := fun i => decide (i ∈ S)) (N := n) le_rfl ⟨h.out⟩).as (e' := S) fun _ p i =>
    ⟨(p i).trans ((code_bool _).trans (by simp)), by rw [p i]; exact Small.out _⟩).le (by omega)
/-- The weight of party i in the set S, on the code of (S, i). -/
theorem weight_made (n : ℕ) (hn : n ≤ 128) : Made 7300 fun c => ∀ E (S : Finset (Fin n)) (i : Fin n),
    Ev E (code (S, i)) (_root_.Flurry.weight S i) (sized (wd q)) c 710000 := by
  have := Range.sized_num hn
  apply Exists.intro
  refine ⟨fun E S i => ?_, ?_⟩
  · rw [weight_eq]
    exact (ev_lag hn (invs_made.spec E _) (flags_code hn (rd (x := S) .fst 1 rfl)) (ev_succ (rd (r := sized 8) (x := i.val) .snd 1 ⟨rfl, size_member hn i⟩)) ev_nil
      (by have := i.2; omega) (by omega)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
/-- A fixed set of parties. -/
theorem fixedSet_made (n : ℕ) (hn : n ≤ 128) (C : Finset (Fin n)) : Made 500 fun c => ∀ E v, Ev E v C (fun S => flags S) c 10500 := by
  have := Range.sized_num hn
  have s : (code C).size ≤ 385 := (Small.out (α := Fin n → Bool) _).trans (by omega)
  have : Sized (quote (code C)) 385 := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun E v => (flags_code hn (⟨_, _, run_quote E v (code C), rfl, s⟩ : Ev E v C asCode _ 385)).le (by decide), Sized.out.trans (by decide +kernel)⟩
/-- The point of the line at party j, on the code of j. -/
theorem line_made (n : ℕ) (hn : n ≤ 128) (C : Finset (Fin n)) : Made 7700 fun c => ∀ E (j : Fin n), Ev E (code j) (line C j) (sized (wd q)) c 710000 := by
  apply Exists.intro
  refine ⟨fun E j => ?_, ?_⟩
  · rw [line, basis_none]
    exact (ev_lag hn (invs_made.spec E _) ((fixedSet_made n hn C).spec E _) ev_nil (ev_succ (rd (r := sized 8) (x := j.val) .id 1 ⟨rfl, size_member hn j⟩))
      (by omega) (by have := j.2; omega)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
/-- On (a number, a vector): the multiple. -/
theorem smul_made : Made 100 fun c => ∀ E (a : Fq) (x : Share) u w, sized (wd q) a u → vec 5 x w → Ev E (pair u w) (a • x) (vec 5) c 2500000 :=
  ⟨_, fun E a x u w p p' => (evTable (N := 5 * 256) (s := fun _ => sized (wd q)) (f := fun i => a * x i) (h := fun i =>
    ev_times (ev_ff p) (ev_at (ev_sf p') (ev_snd i.ok)))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## Padded points -/
/-- The weights of the piece and of the streams in the padded point for party j. -/
def mix (T : ℕ) (i j a : Fin n) : Fq :=
  (if a ∈ free T i then fac (a.val + 1) (j.val + 1) 0 * lag (free T i) (a.val + 1) (j.val + 1) else 0) - if a = j then 1 else 0
theorem padded_eq (T : ℕ) (i : Fin n) (s : Share) (u : Fin n → Share) : _root_.Flurry.padded T i s u =
    fun j k => lag (free T i) 0 (j.val + 1) * s k + ∑ a, mix T i j a * u a k := by
  funext j k
  simp only [_root_.Flurry.padded, dealt, sum_insertNone, basis_none, basis_some, Option.elim, mix, sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_mul,
    Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_ite_eq', mem_univ, if_true, ← sum_filter, filter_mem_eq_inter, univ_inter]
  ring
theorem free_made (n T : ℕ) (hn : n ≤ 128) (hT : T ≤ 128) : Made 150 fun c => ∀ E (i : Fin n), Ev E (code i) (free T i) (fun S => flags S) c 40000 := by
  have := Range.sized_num hn; have := Range.sized_num (show T - 1 ≤ 128 by omega)
  apply Exists.intro
  refine ⟨fun E i => ?_, ?_⟩
  · refine ⟨((evTable (N := 128) (hn := up_of hn E _) (s := fun _ => sized 2) (f := fun j : Fin n => j ∈ free T i) (m := 220) (h := fun j => by
      have a := ev_index (E := E) (v := code i) hn j
      have b : Ev E (pair (code i) j.w) i.val (sized 8) .fst 1 := rd .fst 1 ⟨rfl, size_member hn i⟩
      have d : Ev E (pair (code i) j.w) n (sized 9) _ _ := ev_num n 9 (Nilas.size_nat (k := 8) (by omega))
      have e : Ev E (pair (code i) j.w) (T - 1) (sized 9) _ _ := ev_num _ 9 (Nilas.size_nat (k := 8) (by omega))
      exact ((inferInstance : Ev E (pair (code i) j.w) ((j.a.val + n - i.val) % n < T - 1) (sized _) _ _).test (by simp [free])).le (by decide +kernel))).le
        (n := 40000) (by decide +kernel)).out⟩
  · exact Sized.out.trans (by decide +kernel)
/-- On (the inverses, the free places, j): the weights for party j. -/
theorem mix_made (n : ℕ) (hn : n ≤ 128) : Made 900 fun c => ∀ E T u w (i j : Fin n), nums 257 invs u → flags (free T i) w →
    Ev E (pair u (pair w (code j))) (mix T i j) (nums n) c 87000000 := by
  have := Range.sized_num hn
  apply Exists.intro
  refine ⟨fun E T u w i j h h' => ?_, ?_⟩
  · exact (evTable (N := 128) (hn := up_of hn E _) (s := fun _ => sized (wd q)) (f := mix T i j) (m := 674000) (h := fun a => by
      let z := pair (pair u (pair w (code j))) a.w
      have A : Ev E z a.a.val _ _ _ := ev_index hn a
      have B : Ev E z j.val (sized 8) _ _ := rd (.comp .snd (.comp .snd .fst)) 5 ⟨rfl, size_member hn j⟩
      have U := rd (E := E) (v := z) (.comp .fst .fst) 3 h
      have l₁ := a.a.2; have l₂ := j.2
      have x := ev_fac U (ev_succ A) (ev_succ B) ev_nil (by omega) (by omega) (by omega)
      have y := ev_lag hn U (rd (r := fun S => flags S) (.comp .fst (.comp .snd .fst)) 5 h') (ev_succ A) (ev_succ B) (by omega) (by omega)
      have zero : Ev E z (0 : Fq) (sized (wd q)) (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, by decide +kernel⟩, le_rfl⟩
      have one : Ev E z (1 : Fq) (sized (wd q)) (.num 1) 2 := ⟨_, _, rfl, ⟨rfl, by decide +kernel⟩, le_rfl⟩
      have p := ev_times x y
      have s₁ : Ev E z (if a.a ∈ free T i then fac (a.a.val + 1) (j.val + 1) 0 * lag (free T i) (a.a.val + 1) (j.val + 1) else 0) _ _ _ :=
        ev_ite (ev_at (rd (E := E) (v := z) (.comp .fst (.comp .snd .fst)) 5 h') (x := a.a) (ev_snd a.ok)) (fun _ => p) fun _ => zero
      have s₂ : Ev E z (if a.a = j then (1 : Fq) else 0) _ _ _ := ev_ite ((ev_eq A B).test (by simp [Fin.ext_iff])) (fun _ => one) fun _ => zero
      exact ((ev_both s₁ s₂).once (f := fun y : Fq × Fq => y.1 - y.2) fun _ => inferInstance).mono (fun _ p => ⟨p.1, p.1 ▸ Small.out (α := Fq) _⟩) (by decide +kernel))).le
        (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- On (the weight of s, the weights of u, s, u). -/
theorem blend_made (n : ℕ) (hn : n ≤ 128) : Made 300 fun c => ∀ E (a : Fq) (f : Fin n → Fq) (s : Share) (u : Fin n → Share) w₁ w₂ w₃ w₄,
    sized (wd q) a w₁ → nums n f w₂ → vec 5 s w₃ → table (vec 5) u w₄ →
    Ev E (pair (pair w₁ w₂) (pair w₃ w₄)) (fun k => a * s k + ∑ j, f j * u j k : Share) (vec 5) c 436000000 := by
  have := Range.sized_num hn
  apply Exists.intro
  refine ⟨fun E a f s u w₁ w₂ w₃ w₄ p₁ p₂ p₃ p₄ => ?_, ?_⟩
  · exact (evTable (N := 5 * 256) (s := fun _ => sized (wd q)) (f := fun k => a * s k + ∑ j, f j * u j k) (m := 340000) (h := fun k => by
      let v := pair (pair (pair w₁ w₂) (pair w₃ w₄)) k.w
      have a₁ := rd (E := E) (v := v) (.comp .fst (.comp .fst .fst)) 5 p₁
      have x₁ := ev_at (rd (E := E) (v := v) (.comp .fst (.comp .snd .fst)) 5 p₃) (ev_snd k.ok)
      have sum : Ev E v (∑ j, f j * u j k.a) (sized (wd q)) _ _ := evSum (N := 128) (hn := up_of hn E _) (h := fun j =>
        (ev_both (ev_at (rd (E := E) (v := pair v j.w) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 p₂) (ev_snd j.ok))
          (ev_at (ev_at (rd (E := E) (v := pair v j.w) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 p₄) (ev_snd j.ok)) (ev_sf k.ok))).once
          (f := fun y : Fq × Fq => y.1 * y.2) fun _ => inferInstance)
      have one := (ev_both a₁ x₁).once (f := fun y : Fq × Fq => y.1 * y.2) fun _ => inferInstance
      exact ((ev_both one sum).once (f := fun y : Fq × Fq => y.1 + y.2) fun _ => inferInstance).mono
        (fun _ p => ⟨p.1, p.1 ▸ Small.out (α := Fq) _⟩) (by decide +kernel))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- The padded points, on (the code of i, the piece, the streams). -/
theorem padded_made (n T : ℕ) (hn : n ≤ 128) (hT : T ≤ 128) : Made 9000 fun c => ∀ E (i : Fin n) (s : Share) (u : Fin n → Share) w w', vec 5 s w → table (vec 5) u w' →
    Ev E (pair (code i) (pair w w')) (_root_.Flurry.padded T i s u) (table (vec 5)) c 67100000000 := by
  have := Range.sized_num hn
  apply Exists.intro
  refine ⟨fun E i s u w w' p p' => ?_, ?_⟩
  · rw [padded_eq]
    exact (((invs_made.spec E (pair (code i) (pair w w'))).two (evAfter (c' := .fst) ((free_made n T hn hT).spec E i) rfl)).keep fun t ⟨y, y', e, h, h'⟩ => by
      subst e
      exact evTable (N := 128) (hn := up_of hn E _) (s := fun _ => vec 5) (f := fun j k => lag (free T i) 0 (j.val + 1) * s k + ∑ a, mix T i j a * u a k) (h := fun j => by
        let z := pair (pair (pair (code i) (pair w w')) (pair y y')) j.w
        have x := ev_lag hn (rd (E := E) (v := z) (.comp .fst (.comp .snd .fst)) 5 h) (rd (r := fun S => flags S) (.comp .snd (.comp .snd .fst)) 5 h') ev_nil
          (ev_succ (ev_index hn j)) (by omega) (by have := j.a.2; omega)
        have x' := evAfter (v := z) (c' := .pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .snd (.comp .snd .fst)) .snd)) (k := 13)
          ((mix_made n hn).spec E T y y' i j.a h h') (by rw [← j.ok.1]; rfl)
        exact ((x.two x').two (rd (r := fun _ t => t = pair w w') (x := ()) (.comp .snd (.comp .fst .fst)) 5 rfl)).comp fun _ ⟨_, _, e₁, ⟨_, _, e₂, a₁, a₂⟩, a₃⟩ => by
          subst e₁ e₂ a₃; exact (blend_made n hn).spec E _ _ s u _ _ _ _ a₁ a₂ p p')).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-! ## The choice by the row -/
/-- The place in the table of the row for D makers. -/
def place (D : Fin 129) : Fin 9 := ⟨min 8 (Rows.table.countP (·.most < D.val)), by omega⟩
theorem entry_place : ∀ D : Fin 129, Rows.table[(place D).val]? = some (Rows.entry D.val) := by
  have : ∀ D : Fin 129, (Rows.table[(place D).val]?.map fun e => (e.most, e.y1, e.y2, e.b, e.large, e.small, e.R)) =
      some (let e := Rows.entry D.val; (e.most, e.y1, e.y2, e.b, e.large, e.small, e.R)) := by decide +kernel
  intro D
  obtain ⟨e, h, h'⟩ := Option.map_eq_some_iff.1 (this D)
  rw [h]; cases e; generalize Rows.entry D.val = x at h'; cases x; simp_all
theorem entry_mem (D : ℕ) : Rows.entry D ∈ Rows.table := by
  unfold Rows.entry
  cases h : Rows.table.find? fun e => D ≤ e.most
  · exact List.getLast_mem (by decide)
  · exact List.mem_of_find?_eq_some h
theorem place_made : Made 900 fun c => ∀ E (D : ℕ) (h : D ≤ 128), Ev E (num D) (place ⟨D, by omega⟩) (sized 5) c 12000 := by
  have s : (code place).size ≤ 775 := by decide +kernel
  have : Sized (quote (code place)) 775 := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun E D h => ((ev_get (ev_load (N := 129) le_rfl (⟨_, _, run_quote E _ (code place), rfl, s⟩ : Ev E (num D) place asCode _ 775))
    (ev_id (r := sized 9) (x := (⟨D, by omega⟩ : Fin 129)) ⟨rfl, Nilas.size_nat (k := 8) (by omega)⟩)).as (r' := sized 5) fun _ p =>
      ⟨p, p ▸ Nilas.size_nat (k := 4) (by have := (place ⟨D, by omega⟩).2; omega)⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- On (D, v): the code of the row for D makers, on v. -/
def byRow (f : Rows.Entry → Code) : Code :=
  .comp (pick .fst (Rows.table.map fun e => .comp (f e) .snd) 0) (.pair (.comp place_made.code .fst) .snd)
theorem size_byRow {f : Rows.Entry → Code} {s : ℕ} (h : ∀ e ∈ Rows.table, (f e).size ≤ s) : (byRow f).size ≤ 9 * s + 1100 := by
  have := size_pick (tag := .fst) (a := 1) (s := s + 2) (b := 4) le_rfl (Rows.table.map fun e => .comp (f e) .snd) 0
    (fun c hc => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc; have := h e he; simp only [Code.size]; omega) (by rw [List.length_map]; decide)
  rw [show (Rows.table.map fun e => Code.comp (f e) .snd).length = 9 from rfl] at this
  have := Sized.out (c := place_made.code)
  simp only [byRow, Code.size]; omega
theorem ex_byRow {f : Rows.Entry → Code} {p : Prog Q R α} {r : Rep α} {D : ℕ} (hD : D ≤ 128) (h : Ex lib 0 J v p r (f (Rows.entry D)) n) :
    Ex lib 0 J (pair (num D) v) p r (byRow f) (n + 12300) :=
  (Ex.from (n' := n + 200) ((evAfter (c' := .fst) (place_made.spec lib D hD) rfl).two (ev_snd (r := fun _ y => y = v) (x := ()) rfl)) fun _ ⟨_, _, e, a, b⟩ => by
    rw [e, b, a.1]
    exact (Ex.pick (tag := .fst) (k := (place ⟨D, by omega⟩).val) (m := 1) rfl (by rw [List.getElem?_map, entry_place]; rfl) (h.after (k := 1) rfl)).mono (fun _ _ => id)
      (by
        have := (place ⟨D, by omega⟩).2; have s := Nat.size_le.2 (show (place ⟨D, by omega⟩).val < 2 ^ 4 by omega)
        have := Nat.mul_le_mul (show (place ⟨D, by omega⟩).val + 1 ≤ 9 by omega) (show 1 + 3 * (place ⟨D, by omega⟩).val.size + 6 ≤ 19 by omega); omega)).mono
    (fun _ _ => id) (by omega)
theorem ev_byRow {f : Rows.Entry → Code} {x : α} {r : Rep α} {D : ℕ} (hD : D ≤ 128) (h : Ev E v x r (f (Rows.entry D)) n) :
    Ev E (pair (num D) v) x r (byRow f) (n + 12300) :=
  (((evAfter (c' := .fst) (place_made.spec E D hD) rfl).two (ev_snd (r := fun _ y => y = v) (x := ()) rfl)).comp (m' := n + 200) fun _ ⟨_, _, e, a, b⟩ => by
    rw [e, b, a.1]
    exact (Ev.pick (tag := .fst) (k := (place ⟨D, by omega⟩).val) (m := 1) rfl (by rw [List.getElem?_map, entry_place]; rfl) (evAfter h (k := 1) rfl)).le (by
      have := (place ⟨D, by omega⟩).2; have s := Nat.size_le.2 (show (place ⟨D, by omega⟩).val < 2 ^ 4 by omega)
      have := Nat.mul_le_mul (show (place ⟨D, by omega⟩).val + 1 ≤ 9 by omega) (show 1 + 3 * (place ⟨D, by omega⟩).val.size + 6 ≤ 19 by omega); omega)).le (by omega)
/-- The ranges of the entries. -/
theorem entry_small : ∀ e ∈ Rows.table, 11 ≤ e.b ∧ e.b ≤ 13 ∧ |e.R| < 2 ^ 18 ∧ e.large < 2 ^ 21 ∧ e.small < 2 ^ 21 := by decide +kernel
end Cost.Flurry
