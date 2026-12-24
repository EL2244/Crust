import Rime.Counted.Proof.Library.IntBall
import Rime.Counted.Proof.Samplers.Scale
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q scale modq image)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ} {ρ : Row}
set_option maxRecDepth 20000
theorem Ev.beside' {x : α} {y : β} {r r'} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') : Ev E v (x, y) (both r r') (.pair c c') (m + m' + 1) :=
  inferInstance
theorem constant_made [Data α] (b : ℕ) (g : Fin n → α) : Made (n * (b + 1) + wd n + 60) fun c => (∀ i, (code (g i)).size ≤ b) →
    ∀ E v, Ev E v g (table (sized b)) c (n * (b + 4 * wd n + 42) + wd n + 20) := by
  by_cases h : ∀ i, (code (g i)).size ≤ b
  · have s := size_list h; have : Fixed n := ⟨⟩
    refine ⟨_, fun _ E v => (Ev.load (r := sized b) (c := quote (code g)) (m := (code g).size) ⟨_, _, run_quote E v _,
      ⟨fun i => code (g i), code_listed g, fun i => ⟨rfl, h i⟩⟩, le_rfl⟩ fun y => ev_id y.ok).le ?_, Sized.out.trans ?_⟩
    · simp only [wd_eq]; nlinarith
    · simp only [wd_eq, sz]; omega
  · exact ⟨.id, fun g => absurd g h, by simp [Code.size]⟩

def prod (x : Challenge) (N : Pair) : Pair := (scale x N.1, scale x N.2)
theorem slim_prod {x : Challenge} (h : sparse W x w) {N : Pair} (g : Slim 17 N) : Slim 26 (prod x N) := by
  have l : ((spots x).length : ℤ) ≤ 256 := by exact_mod_cast (length_spots x).trans_le ((card_filter_le ..).trans (by simp))
  simp only [prod, scale_eq h.2.1]
  exact ⟨fun i => (abs_spotSum (B := 2 ^ 17) (fun k => (g.1 _).le) _ _).trans_lt (by linarith),
    fun i => (abs_spotSum (B := 2 ^ 17) (fun k => (g.2 _).le) _ _).trans_lt (by linarith)⟩
theorem prod_made : Made 2900 fun c => ∀ W E (x : Challenge) (N : Pair) u w, sparse W x u → pairs 17 N w →
    Ev E (pair u w) (prod x N) (pairOf 30) c (6960000 + 470800 * W) :=
  ⟨_, fun W E x N u w p p' => by
    have H := (((ev_fst (E := E) (v := pair u w) (Weight.most p)).comp (spots_made.spec _ E x)).two ((ev_snd p').comp (loadPair_made.spec 17 E N))).comp
      fun s ⟨a, t, e, g, g'⟩ => ((ev_fst (v := s) (x := spots x) (r := many (upto 512) (min W 256)) (by rw [e]; exact g)).via (⟨_, 3, rfl, by rw [e]; exact g'.1, le_rfl⟩ : Ev E s N.1 (table (sized 21)) (.comp .fst .snd) 3)
        fun a b g g' => onSpots5_made.spec _ E _ _ a b (min_le_right ..) g fun i => sized_le (by decide) (g' i)).two
        ((ev_fst (v := s) (x := spots x) (r := many (upto 512) (min W 256)) (by rw [e]; exact g)).via (⟨_, 3, rfl, by rw [e]; exact g'.2, le_rfl⟩ : Ev E s N.2 (table (sized 21)) (.comp .snd .snd) 3)
        fun a b g g' => onSpots6_made.spec _ E _ _ a b (min_le_right ..) g fun i => sized_le (by decide) (g' i))
    have s := slim_prod p p'.2
    refine (H.as fun _ ⟨a, b, e, g, g'⟩ => ?_).le (by omega)
    subst e; simp only [prod, scale_eq p.2.1] at s ⊢
    exact ⟨fun i => ⟨(g i).1, (g i).1 ▸ size_abs (s.1 i)⟩, fun i => ⟨(g' i).1, (g' i).1 ▸ size_abs (s.2 i)⟩⟩, Sized.out.trans (by decide +kernel)⟩
def energyOn (P : Pair) : ℤ := (square P.1 + 2 * square P.2 : ℕ)
def crossOn (P y : Pair) : ℤ := dot y.1 P.1 + 8 * dot y.2 P.2
theorem square_cast (y : Fin n → ℤ) : (square y : ℤ) = ∑ i, y i ^ 2 := by simp [square]
theorem energy_eq (x : Challenge) (N : Pair) : energy x N = energyOn (prod x N) := by
  simp only [energy, energyOn, prod, Nat.cast_add, Nat.cast_mul, square_cast, Nat.cast_ofNat]
theorem energyOn_made : Made 400 fun c => ∀ E (P : Pair) w, pairOf 30 P w → Ev E w (energyOn P) (sized 78) c 3200000 :=
  ⟨_, fun E P w p => have : Has _ P w := ⟨p⟩
    Ev.mono (r := sized _) (by unfold energyOn; infer_instance) (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem crossOn_made : Made 900 fun c => ∀ E (P y : Pair) u w, pairOf 30 P u → pairOf 26 y w → Ev E (pair u w) (crossOn P y) (sized 80) c 7800000 :=
  ⟨_, fun E P y u w p p' => have : Has _ P u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    Ev.mono (r := sized _) (by unfold crossOn dot; infer_instance) (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem abs_dot {y z : Fin n → ℤ} (h : ∀ i, |y i| < 2 ^ a) (h' : ∀ i, |z i| < 2 ^ b) : |dot y z| ≤ n * (2 ^ a * 2 ^ b) :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => by
    rw [abs_mul]; exact mul_le_mul (h i).le (h' i).le (abs_nonneg _) (by positivity)).trans (by simp))
theorem abs_cross {P y : Pair} (h : Slim 26 P) (h' : Slim 22 y) : |crossOn P y| < 2 ^ 64 := by
  have := abs_le.1 (abs_dot h'.1 h.1); have := abs_le.1 (abs_dot h'.2 h.2)
  rw [crossOn, abs_lt]; push_cast at *; constructor <;> linarith
theorem abs_energy {P : Pair} (h : Slim 26 P) : |energyOn P| < 2 ^ 65 := by
  have := abs_le.1 (abs_dot h.1 h.1); have := abs_le.1 (abs_dot h.2 h.2)
  have : energyOn P = dot P.1 P.1 + 2 * dot P.2 P.2 := by
    simp only [energyOn, Nat.cast_add, Nat.cast_mul, square_cast, Nat.cast_ofNat, dot, sq]
  rw [this, abs_lt]; push_cast at *; constructor <;> linarith

def limits (ρ : Row) (j : Fin 64) : ℕ := ((powers ρ.Z 64 192).getD j 0).toNat
theorem limits_size : ∀ ρ ∈ Rime.rows, (∀ y ∈ powers ρ.Z 64 192, y < 2 ^ 65) ∧ ρ.lnMZ < 2 ^ 39 := by decide +kernel
theorem limit_size (h : ρ ∈ Rime.rows) (j : Fin 64) : (code (limits ρ j)).size ≤ 66 := size_lt.2 (by
  rw [limits, List.getD_eq_getElem?_getD]
  cases e : (powers ρ.Z 64 192)[j.val]? with
  | none => simp
  | some y => have := (limits_size ρ h).1 y (List.mem_of_getElem? e); simp only [Option.getD_some]; omega)
@[irreducible] def packed (y : B n) : ℕ := pack (List.ofFn y)
theorem code_packed (y : B n) : code y = num (packed y) := by unfold packed; rfl
instance evPacked {y : B n} [h : Ev E v y (sized a) c m] : Ev E v (packed y) (sized a) c m := h.as fun _ p => ⟨p.1.trans (code_packed y), p.2⟩
def acceptOn (s : ℤ) (T : Fin 64 → ℕ) (t : Fin 64 → B 8) : Prop := s ≤ 0 ∨ ∀ j : Fin 64, s.toNat.testBit j → packed (t j) % 2 ^ 64 < T j
theorem acceptOn_made : Made 400 fun c => ∀ E (z : _root_.Cost.Held (both (both (sized 90) (table (sized 66))) (table (sized 66)) : _root_.Cost.Rep ((ℤ × (Fin 64 → ℕ)) × (Fin 64 → B 8)))),
    Ev E z.w (acceptOn z.a.1.1 z.a.1.2 z.a.2) (sized 2) c 70000 :=
  ⟨_, fun E z => Ev.le (by unfold acceptOn; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem le_body : ∀ {n : ℕ} (y : B n), le y = body (List.ofFn y)
  | 0, _ => by simp [le, body]
  | n + 1, y => by
    rw [List.ofFn_succ, body_cons, ← le_body, le, le, Fin.sum_univ_succ, mul_sum]
    exact congrArg₂ _ (by simp) (sum_congr rfl fun i _ => by simp [pow_succ]; ring)
theorem le_low (y : B n) : le y = pack (List.ofFn y) % 2 ^ (8 * n) := by rw [le_body, ← pack_low, List.length_ofFn]
theorem le_packed (y : B n) : le y = packed y % 2 ^ (8 * n) := by unfold packed; exact le_low y
theorem total_made (ρ : Row) : Made 500 fun c => ρ ∈ Rime.rows → ∀ E (x y : ℤ) u w, sized 80 x u → sized 78 y w →
    Ev E (pair u w) (2 * ρ.L * x + y + ρ.lnMZ) (sized 100) c 6000 :=
  ⟨_, fun h E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have t := row_facts ρ h
    have D : Ev E (pair u w) (2 * ρ.L) (sized 5) _ _ := (ev_cst (b := 4) (N := 12) (by omega) (by decide)).as fun _ p => sized_le (by decide +kernel) (upto_sized p)
    have L : Ev E (pair u w) ρ.lnMZ (sized 40) _ _ := (ev_cst (b := 39) (N := 2 ^ 39 - 1) (by have := (limits_size ρ h).2; omega) (by decide)).as
      fun _ p => sized_le (by decide +kernel) (upto_sized p)
    have H := (inferInstance : Ev E (pair u w) (((2 * ρ.L : ℕ) : ℤ) * x + y + ρ.lnMZ) (sized _) _ _)
    push_cast at H
    exact H.mono (fun _ => sized_le (by decide)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem accept_made (ρ : Row) : Made 10000 fun c => ρ ∈ Rime.rows → ∀ W E (x : Challenge) (N y : Pair) (t : Fin 64 → B 8) u w w' w'',
    sparse W x u → pairs 17 N w → pairs 22 y w' → table (sized 66) t w'' →
    Ev E (pair (pair u w) (pair w' w'')) (accept ρ.Z ρ.L ρ.lnMZ x N y t) (sized 2) c (18350000 + 470800 * W) :=
  ⟨_, fun h W E x N y t u w w' w'' p₁ p₂ p₃ p₄ => by
    have s := slim_prod p₁ p₂.2
    have A := (prod_made.spec W E x N u w p₁ p₂).inRound (s := pair w' w'')
    have B := (⟨_, 3, rfl, p₃, le_rfl⟩ : Ev E (pair (pair u w) (pair w' w'')) y (pairs 22) (.comp .fst .snd) 3).comp (loadPair_made.spec 22 E y)
    have C := A.via B fun a b g g' => (crossOn_made.spec E _ y a b g g').via ((ev_fst g).comp (energyOn_made.spec E _)) ((total_made ρ).spec h E _ _)
    have C' := C.tight (b := 90) (size_abs (n := 86) (by
      have := abs_lt.1 (abs_cross s p₃.2); have := abs_lt.1 (abs_energy s); have := row_facts ρ h; have := (limits_size ρ h).2
      have : (ρ.L : ℤ) ≤ 6 := by omega
      rw [abs_lt]; constructor <;> nlinarith))
    have D := (Ev.beside' (Ev.beside' C' ((constant_made 66 (limits ρ)).spec (limit_size h) E _))
      (⟨_, 3, rfl, p₄, le_rfl⟩ : Ev E (pair (pair u w) (pair w' w'')) t (table (sized 66)) (.comp .snd .snd) 3)).once
      (f := fun z => acceptOn z.1.1 z.1.2 z.2) (acceptOn_made.spec E)
    refine (D.bool ?_).le (by rw [show wd 64 = 8 by decide +kernel]; omega)
    simp only [accept, acceptOn, energy_eq, le_packed, limits, Int.lt_toNat, Bool.or_eq_true, decide_eq_true_eq]; rfl,
    Sized.out.trans (by decide +kernel)⟩

theorem scale_modq (x : Challenge) (k : Fq) (y : Vec n ℤ) : scale x (k • modq y) = fun i => k * (scale x y i : ℤ) := funext fun i => by
  simp only [scale, ringMul, Pi.smul_apply, modq, smul_eq_mul, Int.cast_id]; push_cast
  rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
theorem timesMod_made (k : Fq) : Made 300 fun c => ∀ E (z : ℤ) w, sized 35 z w → Ev E w (k * z) exact c 2700 :=
  ⟨_, fun E z w p => by
    have : Has _ z w := ⟨p⟩
    have K : Ev E w k.val (sized 24) _ _ := (ev_cst (b := 23) (N := 2 ^ 23 - 1) (by have := (ZMod.val_lt k).trans_le q_le; omega)
      (by decide)).as fun _ p => sized_le (by decide +kernel) (upto_sized p)
    have A : Ev E w ((k.val * z.natAbs : ℕ) : Fq) (sized 24) _ _ :=
      ((inferInstance : Ev E w (k.val * z.natAbs % lit q) (sized _) _ _).zmod (ZMod.val_natCast ..)).tight (fq_size _)
    have e₁ (e : z < 0) : k * z = -((k.val * z.natAbs : ℕ) : Fq) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos e.le]; simp
    have e₂ (e : ¬ z < 0) : k * z = ((k.val * z.natAbs : ℕ) : Fq) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.1 e)]
    have B := (inferInstance : Ev E w (z < 0) _ _ _).branch (e := k * z) (r := exact) (fun _ => test_zero)
      (fun e => (A.comp fun u g => (negMod_made q).spec q_le E ⟨_, u, g⟩).as fun _ t => (e₁ e).symm ▸ t) fun e => A.as fun _ t => (e₂ e).symm ▸ t.1
    exact B.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem reply_made (ρ : Row) : Made 2500 fun c => ρ ∈ Rime.rows → ∀ W E (x : Challenge) (y : Vec 5 ℤ) u w, sparse W x u → table (sized 26) y w →
    Ev E (pair u w) (scale x ((ρ.L : Fq)⁻¹ • modq y)) five' c (6750000 + 214000 * W) :=
  ⟨_, fun h W E x y u w p p' => by
    rw [scale_modq]
    have H := (scale5_made.spec W E x y u w p p').comp fun t g => Ev.fit (Ev.down (f := fun i => (ρ.L : Fq)⁻¹ * (scale x y i : ℤ)) fun i =>
      have : Has _ (scale x y) t := ⟨g⟩; have : Source (pair t i.w) (scale x y) := ⟨⟩
      (inferInstance : Ev E (pair t i.w) (scale x y i.a) (sized 35) _ _).comp ((timesMod_made _).spec E _)) (vec_size _)
    exact H.le (by simp only [wd_eq, sz, Nat.reduceMul]; omega), Sized.out.trans (by decide +kernel)⟩
end Rime.Counted
