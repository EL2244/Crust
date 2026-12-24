import Faest.QProof.IcmCipher
import Faest.Proof.IdealInj
/-! Few keys agree on a window, and the game `inj*` under a fixed random oracle. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal Ideal.Inj
variable {S : Sig} {κ m d b : Nat} {α σ : Type}

abbrev Pairs := List (Block × List Block)

/-- `g_E(k, X)`. -/
abbrev gE (hb : b ≤ 4) (E : Cipher κ 128) (k : BitVec κ) (X : Block) : List Block := val (counter b hb) E k X

def Wins (hb : b ≤ 4) (L : Nat) (E : Cipher κ 128) (l : Pairs) : Prop :=
  l.length ≤ L ∧ ∃ xy ∈ l, ∃ k k', k ≠ k' ∧ gE hb E k xy.1 = xy.2 ∧ gE hb E k' xy.1 = xy.2

/-- The value of the game for a fixed oracle; `ls` reads the list from the output. -/
noncomputable def injVal (hb : b ≤ 4) (L : Nat) (H : Fn m) (B : CP (RO m) κ 128 m d α) (ls : α → Pairs) : Rat :=
  icm fun E => runC H (roH H) (ans E) (ans E) B () (qinit d) fun a _ χ => ind (Wins hb L E (ls a)) * qnorm χ

theorem count_ge {D Ω : Type} (P : Prog Sig.empty Ω) (p : D → Ω → Prop) {ρ : Rat} (h0 : 0 ≤ ρ)
    (hp : ∀ x (l : List D) (n : Rat), x ∉ l → P.expect (fun ω => ind (p x ω ∧ n ≤ lsum l fun y => ind (p y ω))) ≤
      ρ * P.expect fun ω => ind (n ≤ lsum l fun y => ind (p y ω)))
    (pts : List D) (hn : pts.Nodup) (n : Nat) :
    P.expect (fun ω => ind ((n : Rat) ≤ lsum pts fun y => ind (p y ω))) ≤ (pts.length * ρ) ^ n / fact n := by
  have z (l : List D) : P.expect (fun ω => ind (((0 : Nat) : Rat) ≤ lsum l fun y => ind (p y ω))) ≤
      (l.length * ρ) ^ 0 / fact 0 := expect_le _ fun ω => Rat.le_trans (ind_le_one _) (by simp [fact]; grind)
  induction pts generalizing n with
  | nil =>
    cases n with
    | zero => exact z _
    | succ n =>
      refine expect_le _ fun ω => ?_
      have : (0 : Rat) ≤ n := Rat.natCast_nonneg
      rw [ind_false (by simp only [lsum]; push_cast; grind)]
      simp [Rat.pow_succ, Rat.div_def]
  | cons x l ih =>
    cases n with
    | zero => exact z _
    | succ n =>
      have ⟨hx, hl⟩ := List.nodup_cons.1 hn
      have h1 := hp x l n hx
      have h2 : P.expect (fun ω => ind (((n + 1 : Nat) : Rat) ≤ lsum (x :: l) fun y => ind (p y ω))) ≤
          P.expect (fun ω => ind (((n + 1 : Nat) : Rat) ≤ lsum l fun y => ind (p y ω))) +
          P.expect (fun ω => ind (p x ω ∧ (n : Rat) ≤ lsum l fun y => ind (p y ω))) := by
        rw [← expect_add]
        refine expect_mono _ fun ω => Rat.le_trans (ind_mono ?_) (ind_or_le _ _)
        simp only [lsum]; push_cast
        by_cases h : p x ω
        · rw [ind_true h]; intro e; exact .inr ⟨h, by grind⟩
        · rw [ind_false h]; intro e; exact .inl (by grind)
      have i1 := ih hl (n + 1)
      have i2 := Rat.mul_le_mul_of_nonneg_left (ih hl n) h0
      have hy : 0 ≤ (l.length : Rat) * ρ := Rat.mul_nonneg Rat.natCast_nonneg h0
      have b := div_le_div_right' (c := fact (n + 1)) Rat.natCast_nonneg (pow_add_ge hy h0 n)
      have hf : (0 : Rat) < fact n := Rat.natCast_pos.2 (fact_pos n)
      have hn' : (0 : Rat) ≤ n := Rat.natCast_nonneg
      have e1 : ((x :: l).length : Rat) * ρ = l.length * ρ + ρ := by
        simp only [List.length_cons]; push_cast; grind
      have e2 : (fact (n + 1) : Rat) = (n + 1) * fact n := by simp only [fact]; push_cast; rfl
      have e3 : ((l.length * ρ) ^ (n + 1) + ((n : Rat) + 1) * ρ * (l.length * ρ) ^ n) / fact (n + 1) =
          (l.length * ρ) ^ (n + 1) / fact (n + 1) + ρ * ((l.length * ρ) ^ n / fact n) := by
        rw [e2]
        have : (n : Rat) + 1 ≠ 0 := by grind
        have : (fact n : Rat) ≠ 0 := by grind
        generalize (l.length * ρ : Rat) ^ (n + 1) = A
        generalize (l.length * ρ : Rat) ^ n = B
        grind
      rw [e1]; rw [e3] at b
      grind

def rho (b : Nat) : Rat := 1 / (2 ^ 128 - (b : Nat)) ^ b

theorem rho_nonneg (hb : b ≤ 4) : 0 ≤ rho b := by
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem window_le (hb : b ≤ 4) (k : BitVec κ) (X y) : icm (fun E => ind (gE hb E k X = y)) ≤ rho b := by
  have := cexp_window (κ := κ) WF.nil (k := k) ((counter b hb).nodup X) (fun _ h => nomatch h) (m := b)
    (by rw [(counter b hb).len]; show 0 + b ≤ b + 1; omega) (by omega) y
  rwa [cexp_nil, (counter b hb).len] at this

theorem gE_setKey (hb : b ≤ 4) (E E' : Cipher κ 128) (k j X) :
    gE hb (setKey E k E' k) j X = if j = k then gE hb E' k X else gE hb E j X := by
  simp only [gE, Inj.val, setKey]; split <;> rfl

theorem tail_le (hb : b ≤ 4) (X y) (n : Nat) :
    icm (fun E : Cipher κ 128 => ind ((n : Rat) ≤ lsum Enum.elems fun k => ind (gE hb E k X = y))) ≤
      (2 ^ κ * rho b) ^ n / fact n := by
  have := count_ge (idealCipher κ 128) (fun k E => gE hb E k X = y) (rho_nonneg hb) (fun x l n hx => ?_)
    Enum.elems Enum.nodup n
  · rwa [show ((Enum.elems : List (BitVec κ)).length : Rat) = 2 ^ κ by
      rw [show (Enum.elems : List (BitVec κ)).length = card (BitVec κ) from rfl]; simp] at this
  · show icm _ ≤ _ * icm _
    rw [← icm_setKey x x, icm, icm, ← expect_mul_left]
    refine expect_mono _ fun E => ?_
    have e (E' : Cipher κ 128) : lsum l (fun j => ind (gE hb (setKey E x E' x) j X = y)) =
        lsum l fun j => ind (gE hb E j X = y) :=
      lsum_congr fun j hj => by rw [gE_setKey, ite_eq_right (by rintro rfl; exact hx hj)]
    simp only [e, gE_setKey hb E _ x x, ite_true, ind_and, Rat.mul_comm _ (ind (n ≤ _))]
    rw [icm, expect_mul_left]
    exact Rat.mul_le_mul_of_nonneg_left (window_le hb x X y) (ind_nonneg _)

/-- Some value has `n` preimages. -/
def Many (hb : b ≤ 4) (n : Nat) (E : Cipher κ 128) : Prop :=
  ∃ X y, (n : Rat) ≤ lsum Enum.elems fun k => ind (gE hb E k X = y)

theorem many_le (hb : b ≤ 4) (n : Nat) (hn : 1 ≤ n) :
    icm (fun E : Cipher κ 128 => ind (Many hb n E)) ≤ 2 ^ 128 * (2 ^ 128) ^ b * ((2 ^ κ * rho b) ^ n / fact n) := by
  have h1 (E : Cipher κ 128) : ind (Many hb n E) ≤ lsum (Enum.elems : List (Block × Vector Block b)) fun z =>
      ind ((n : Rat) ≤ lsum Enum.elems fun k => ind (gE hb E k z.1 = z.2.toList)) := by
    refine Rat.le_trans (ind_mono ?_) (ind_exists_le _ _)
    rintro ⟨X, y, h⟩
    by_cases hy : y.length = b
    · exact ⟨(X, ⟨y.toArray, by simpa using hy⟩), Enum.complete _, by simpa using h⟩
    · rw [lsum_congr (g := fun _ => 0) fun k _ => ind_false fun e => hy (by
        rw [← e, gE, Inj.val, List.length_map, (counter b hb).len]; rfl), lsum_zero] at h
      have : ((1 : Nat) : Rat) ≤ n := Rat.natCast_le_natCast.2 hn
      exact absurd (Rat.le_trans this h) (by decide)
  refine Rat.le_trans (expect_mono _ h1) ?_
  rw [expect_lsum]
  refine Rat.le_trans (lsum_le_length_mul fun z _ => tail_le hb z.1 z.2.toList n) (Std.le_of_eq ?_)
  rw [show (Enum.elems : List (Block × Vector Block b)).length = card (Block × Vector Block b) from rfl,
    card_prod, card_vector, card_bitVec]
  push_cast; rfl

theorem lsum_ind_nat {D : Type} (l : List D) (p : D → Prop) : ∃ j : Nat, lsum l (fun a => ind (p a)) = j ∧ j ≤ l.length := by
  induction l with
  | nil => exact ⟨0, rfl, Nat.le_refl _⟩
  | cons a l ih =>
    obtain ⟨j, e, h⟩ := ih
    by_cases c : p a
    · exact ⟨j + 1, by simp only [lsum, e, ind_true c]; push_cast; grind, by simp; omega⟩
    · exact ⟨j, by simp only [lsum, e, ind_false c]; grind, by simp; omega⟩

theorem preimages (hb : b ≤ 4) (h2 : 2 ≤ b) (hκ : 2 * κ = 128 * b) : ∃ R : Cipher κ 128 → Rat,
    (∀ E X y, lsum Enum.elems (fun k => ind (gE hb E k X = y)) ≤ R E) ∧ icm R ≤ 2.17 := by
  refine ⟨fun E => 2 + (ind (Many hb 3 E) + (ind (Many hb 4 E) + 2 ^ κ * ind (Many hb 5 E))), fun E X y => ?_, ?_⟩
  · obtain ⟨j, e, hj⟩ := lsum_ind_nat Enum.elems fun k => gE hb E k X = y
    have t (n : Nat) (h : n ≤ j) : ind (Many hb n E) = 1 := ind_true ⟨X, y, e ▸ Rat.natCast_le_natCast.2 h⟩
    have hp : (0 : Rat) ≤ 2 ^ κ := Rat.pow_nonneg (by decide)
    have a3 := ind_nonneg (Many hb 3 E)
    have a4 := ind_nonneg (Many hb 4 E)
    have a5 := Rat.mul_nonneg hp (ind_nonneg (Many hb 5 E))
    have hk : (j : Rat) ≤ 2 ^ κ := by
      have : j ≤ 2 ^ κ := by rwa [show (Enum.elems : List (BitVec κ)).length = card (BitVec κ) from rfl, card_bitVec] at hj
      simpa using Rat.natCast_le_natCast.2 this
    dsimp only
    rw [e]
    by_cases c5 : 5 ≤ j
    · rw [t 5 c5]; grind
    · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · push_cast; grind
      · push_cast; grind
      · push_cast; grind
      · rw [t 3 (by omega)]; push_cast; grind
      · rw [t 3 (by omega), t 4 (by omega)]; push_cast; grind
  · have hp : (0 : Rat) ≤ 2 ^ κ := Rat.pow_nonneg (by decide)
    have m3 := many_le (κ := κ) hb 3 (by omega)
    have m4 := many_le (κ := κ) hb 4 (by omega)
    have m5 := Rat.mul_le_mul_of_nonneg_left (many_le (κ := κ) hb 5 (by omega)) hp
    unfold icm at *
    rw [expect_add, expect_add, expect_add, expect_mul_left, expect_const]
    have num : 2 + (2 ^ 128 * (2 ^ 128) ^ b * ((2 ^ κ * rho b) ^ 3 / fact 3) +
        (2 ^ 128 * (2 ^ 128) ^ b * ((2 ^ κ * rho b) ^ 4 / fact 4) +
         2 ^ κ * (2 ^ 128 * (2 ^ 128) ^ b * ((2 ^ κ * rho b) ^ 5 / fact 5)))) ≤ (2.17 : Rat) := by
      have : (b = 2 ∧ κ = 128) ∨ (b = 3 ∧ κ = 192) ∨ (b = 4 ∧ κ = 256) := by omega
      clear m3 m4 m5 hp
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
    have ad {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind
    exact Rat.le_trans (Rat.add_le_add_left.2 (ad m3 (ad m4 m5))) num

theorem listed_le {hb : b ≤ 4} {E : Cipher κ 128} {R : Rat}
    (hR : ∀ X y, lsum Enum.elems (fun k => ind (gE hb E k X = y)) ≤ R) (L : Nat) (l : Pairs) :
    (avg fun X : Block => avg fun k : BitVec κ => ind (l.length ≤ L ∧ (X, gE hb E k X) ∈ l)) ≤
      R * (L / (2 ^ 128 * 2 ^ κ)) := by
  have R0 : 0 ≤ R := Rat.le_trans (lsum_nonneg fun _ _ => ind_nonneg _) (hR 0 [])
  have N : (0 : Rat) < 2 ^ 128 := Rat.pow_pos (by decide)
  have Kp : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  have I : (0 : Rat) ≤ 1 / 2 ^ 128 * (R / 2 ^ κ) :=
    Rat.mul_nonneg (Rat.le_of_lt (one_div_pos N)) (by rw [Rat.div_def]; exact Rat.mul_nonneg R0 (Rat.le_of_lt (Rat.inv_pos.2 Kp)))
  have E1 : R * (L / (2 ^ 128 * 2 ^ κ)) = L * (1 / 2 ^ 128 * (R / 2 ^ κ)) := by
    generalize (2 : Rat) ^ 128 = a at *; generalize (2 : Rat) ^ κ = c at *; grind
  rw [E1]
  by_cases hl : l.length ≤ L
  · refine Rat.le_trans (avg_mono (g := fun X => lsum l fun xy => ind (X = xy.1) * (R / 2 ^ κ)) fun X => ?_) ?_
    · refine Rat.le_trans (avg_mono (g := fun k => lsum l fun xy => ind (X = xy.1) * ind (gE hb E k xy.1 = xy.2))
        fun k => ?_) ?_
      · simp only [← ind_and]
        exact Rat.le_trans (ind_mono fun h => ⟨_, h.2, rfl, rfl⟩) (ind_exists_le _ _)
      · rw [avg_lsum]
        refine lsum_mono fun xy _ => ?_
        rw [avg_mul_left]
        refine Rat.mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
        rw [avg, card_bitVec]; push_cast
        exact div_le_div_right' (Rat.le_of_lt Kp) (hR _ _)
    · rw [avg_lsum]
      simp only [avg_mul_right, avg_ind_eq, card_bitVec, lsum_const]
      push_cast
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hl) I
  · simp only [ind_false fun h : l.length ≤ L ∧ _ => hl h.1, avg_zero]
    exact Rat.mul_nonneg Rat.natCast_nonneg I

theorem runC_avg {Ω : Type} [Enum Ω] {n : Nat} {H : Fn m} {h : Handler S Sig.empty σ} {Gc Gq : Orc σ κ n}
    {μ : Prog Sig.empty Ω} (hμ : IsUnif μ) (K : Ω → α → σ → QState d → Rat) (B : CP S κ n m d α) (s ψ) :
    (avg fun ω => runC H h Gc Gq B s ψ (K ω)) = runC H h Gc Gq B s ψ fun a s χ => avg fun ω => K ω a s χ := by
  rw [← hμ, ← runC_expect]; simp only [hμ _]

/-- `eq:qinj0`. -/
theorem qinj0 (hb : b ≤ 4) (h2 : 2 ≤ b) (hκ : 2 * κ = 128 * b) (L : Nat) (H : Fn m) (h : Handler S Sig.empty σ)
    (Gc Gq : Cipher κ 128 → Orc σ κ 128) (B : CP S κ 128 m d α) (ls : α → Pairs) (s ψ) :
    icm (fun E => avg fun X : Block => avg fun k : BitVec κ => runC H h (Gc E) (Gq E) B s ψ fun a _ χ =>
      ind ((ls a).length ≤ L ∧ (X, gE hb E k X) ∈ ls a) * qnorm χ) ≤ 2.17 * L / (2 ^ 128 * 2 ^ κ) * qnorm ψ := by
  obtain ⟨R, hR, hE⟩ := preimages hb h2 hκ
  have P : (0 : Rat) < 2 ^ 128 * 2 ^ κ := Rat.mul_pos (Rat.pow_pos (by decide)) (Rat.pow_pos (by decide))
  have I : (0 : Rat) ≤ L / (2 ^ 128 * 2 ^ κ) := by
    rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.2 P))
  refine Rat.le_trans (expect_mono _ (g := fun E => L / (2 ^ 128 * 2 ^ κ) * qnorm ψ * R E) fun E => ?_) ?_
  · simp only [runC_avg (isUnif_bits _), avg_mul_right]
    have R0 : 0 ≤ R E := Rat.le_trans (lsum_nonneg fun _ _ => ind_nonneg _) (hR E 0 [])
    refine Rat.le_trans (runC_le_mul (Rat.mul_nonneg R0 I) (fun a _ χ =>
      Rat.mul_le_mul_of_nonneg_right (listed_le (hR E) L (ls a)) (qnorm_nonneg _)) B s ψ) (Std.le_of_eq ?_)
    generalize (L : Rat) / _ = u; grind
  · rw [expect_mul_left]
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hE (Rat.mul_nonneg I (qnorm_nonneg _))) (Std.le_of_eq ?_)
    simp only [Rat.div_def]; grind

theorem icm_le_of_run {n : Nat} (P : Cipher κ n → QProg (RO m) m d Bool) {a : Rat}
    (h : ∀ H, icm (fun E => (P E).run H (qinit d) b2r) ≤ a) : icm (fun E => probQROM (P E)) ≤ a := by
  obtain ⟨N, hN⟩ := expect_large (idealCipher κ n) P
  obtain ⟨L, -, hL⟩ := exists_covers N
  rw [icm, hN L hL]
  exact Es_le h

/-- A bound for every fixed oracle is a bound on the game. -/
theorem free_of_val {C : Ctx} (hb : b ≤ 4) (hm : 2 * C.P.lam = 128 * b) (B : C.QAdv C.O d (List (Block × BitVec (2 * C.P.lam))))
    {a : Rat} (h : ∀ H ls, injVal hb C.P.L H B ls ≤ a) : C.qinjFree B ≤ a := by
  refine icm_le_of_run _ fun H => Rat.le_trans (expect_mono _ fun E => ?_) (h H fun l => l.map fun xy =>
    (Ctx.ivAdd xy.1 0 0, (List.range b).map fun j => xy.2.extractLsb' (128 * j) 128))
  rw [run_bind, run_given]
  refine runC_mono (fun l _ χ => Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nonneg χ)) ..
  rw [b2r_eq]
  refine ind_mono fun e => ?_
  obtain ⟨hl, iy, h, k, k', h0, h1, h2⟩ := of_decide_eq_true e
  exact ⟨by simpa using hl, _, List.mem_map_of_mem h, k, k', h0, by rw [gE, val_of_prg E hm, h1],
    by rw [gE, val_of_prg E hm, h2]⟩

/-- The same for A3. -/
theorem a3_of_val {C : Ctx} (hb : b ≤ 4) (hm : C.P.ncom = 128 * b) (B : C.QAdv C.O d (BitVec 128 × C.Mu × List (Nat × C.Com)))
    {a : Rat} (h : ∀ H ls, injVal hb C.P.L H B ls ≤ a) : icm (fun E => (C.withE E).advQInj (B.given E)) ≤ a := by
  refine icm_le_of_run _ fun H => Rat.le_trans (expect_mono _ fun E => ?_) (h H fun r => r.2.2.map fun iy =>
    (Ctx.ivAdd (ivOf C H r.1 r.2.1) (iy.1 + C.P.L - 1) 0, (List.range b).map fun j => iy.2.extractLsb' (128 * j) 128))
  rw [run_bind, run_given]
  refine runC_mono (fun r _ χ => ?_) ..
  rw [run_ofProg]
  refine Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nonneg χ)
  show b2r _ ≤ _
  rw [b2r_eq]
  refine ind_mono fun e => ?_
  obtain ⟨hl, iy, h, -, k, k', h0, h1, h2⟩ := of_decide_eq_true e
  exact ⟨by simpa using hl, _, List.mem_map_of_mem h, k, k', h0,
    by rw [gE, val_of_prg E hm]; exact List.map_congr_left fun j _ => congrArg (BitVec.extractLsb' (128 * j) 128) h1,
    by rw [gE, val_of_prg E hm]; exact List.map_congr_left fun j _ => congrArg (BitVec.extractLsb' (128 * j) 128) h2⟩

end Faest.QI
