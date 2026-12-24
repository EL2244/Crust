import Moulin.Counted.IntTest
import Moulin.Counted.Math
import Moulin.Counted.PhiKept
import MoulinMajority.Counted.Proof.Programs.Rep
open Cost Moulin.Proof Moulin.Proof.Nonce
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Box
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}

theorem const_made [Data α] (g : Fin n → α) (b : ℕ) (h : ∀ i, (code (g i)).size ≤ b) (hn : n ≤ 16) :
    Made (16 * b + 100) fun c => ∀ E v, Ev E v g (table (sized b)) c (16 * b + 2000) := by
  have s : (code g).size ≤ n * (b + 1) + 1 := by
    have : ∀ l : List Val, (∀ x ∈ l, x.size ≤ b) → (spine l).size ≤ l.length * (b + 1) + 1 := fun l => by
      induction l with
      | nil => exact fun _ => by simp [spine, Val.size]
      | cons x l ih =>
        intro e; have := e x (by simp); have := ih fun y g => e y (by simp [g])
        change x.size + (spine l).size + 1 ≤ _; rw [List.length_cons, Nat.succ_mul]; omega
    simpa [code_listed] using this (List.ofFn fun i => code (g i)) (by simpa [List.forall_mem_ofFn_iff] using h)
  have s' := Nat.mul_le_mul_right (b + 1) hn
  have z : n.size ≤ 5 := Nat.size_le.2 (by omega)
  have : Fixed n := ⟨⟩
  refine ⟨_, fun E v => ((Ev.load (r := sized b) (c := quote (code g)) (m := (code g).size) ⟨_, _, run_quote E v _,
    ⟨fun i => code (g i), code_listed g, fun i => ⟨rfl, h i⟩⟩, le_rfl⟩ fun y => ev_id y.ok)).le ?_, Sized.out.trans ?_⟩
  · have := Nat.mul_le_mul hn (show 1 + 2 * n.size + 23 + 2 * n.size + 17 ≤ 61 by omega); rw [wd_eq]; omega
  · simp only [wd_eq, sz]; omega
theorem m_made : Made 420 fun c => ∀ E v, Ev E v M (table (sized 20)) c 2320 := const_made _ 20 (by decide +kernel) (by decide)
theorem v_made : Made 420 fun c => ∀ E v, Ev E v V (table (sized 20)) c 2320 := const_made _ 20 (by decide +kernel) (by decide)

instance : FromBits Bool 1 (· = 1) := ⟨by decide⟩
instance exBool [Flips E] {_ : Fintype Bool} {_ : Nonempty Bool} :
    _root_.Cost.Ex E δ J v (sample (unif Bool)) (sized 2) (.comp (.draw 1) (.pair (.num 0) (.num 1))) 7 :=
  (Ex.bits (N := 1) (n := 2) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩).mono (by
    rintro _ _ ⟨x, h, rfl, rfl⟩
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl <;> exact ⟨rfl, by decide⟩) le_rfl
abbrev flags {n : ℕ} : _root_.Cost.Rep (Fin n → Bool) := table (sized 2)
abbrev block : _root_.Cost.Rep Block := _root_.Cost.both flags (table (_root_.Cost.both flags flags))
theorem block_made : Made (2 ^ 10) fun c => ∀ (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) w,
    _root_.Cost.Ex E δ J w (sample (unif Block)) block c (2 ^ 28) :=
  ⟨_, fun E _ δ Q R J w => Ex.mono inferInstance (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) exBlock [Flips E] {_ : Fintype Block} {_ : Nonempty Block} :
    _root_.Cost.Ex E δ J v (sample (unif Block)) block block_made.code (2 ^ 28) := by convert block_made.spec E δ Q R J v

theorem abs_dot (w : Fin 14 → ℤ) (η) : |dot w η| ≤ ∑ k, |w k| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by cases η k <;> simp [sg])
theorem abs_tv (ω : Om) : |tv ω| ≤ 2 ^ 17 := by
  have h1 : |dot M ω.1| ≤ 56090 := (abs_dot _ _).trans (by decide)
  have h2 : |dot V ω.1| ≤ 14728 := (abs_dot _ _).trans (by decide)
  have h3 : 0 ≤ lc ω ∧ lc ω ≤ 7 :=
    ⟨sum_nonneg fun k _ => by cases ω.2 k <;> simp [bt], (sum_le_sum (g := fun _ => 1) fun k _ => by cases ω.2 k <;> simp [bt]).trans (by simp)⟩
  have := two_tv ω
  rw [abs_le] at *
  constructor <;> nlinarith
theorem size_of_abs {z : ℤ} (h : |z| < 2 ^ n) : (code z).size ≤ n + 4 := by
  have := (size_int z).2.1
  have : z.natAbs.size ≤ n := Nat.size_le.2 (by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h)
  omega
theorem dot_made : Made (2 ^ 9) fun c => ∀ E (g : Fin 14 → ℤ) (x : Fin 14 → Bool) u w, table (sized 20) g u → flags x w →
    Ev E (pair u w) (dot g x) (sized 40) c (2 ^ 14) :=
  ⟨_, fun E g x u w p p' => by
    have : Has _ g u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    exact Ev.mono (r := sized _) (by unfold dot sg; infer_instance) (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem tv_made : Made (2 ^ 12) fun c => ∀ E (x : Om) w, _root_.Cost.both flags flags x w → Ev E w (tv x) (sized 22) c (2 ^ 17) :=
  ⟨_, fun E x w p => by
    have h₁ := (m_made.spec E w).via (ev_fst' p.1) (dot_made.spec E _ x.1)
    have h₂ := (v_made.spec E w).via (ev_fst' p.1) (dot_made.spec E _ x.1)
    have h₃ : Ev E w (dot M x.1, dot V x.1, x.2) (_root_.Cost.both (sized 40) (_root_.Cost.both (sized 40) flags)) _ _ :=
      (h₁.two (h₂.two (ev_snd'' p.2))).as fun _ ⟨_, _, e, g, _, _, e', g', g''⟩ => e ▸ e' ▸ ⟨g, g', g''⟩
    have h := h₃.once (f := fun z => z.1 / 2 + z.2.1 / 2 * ∑ k, if z.2.2 k then (1 : ℤ) else 0) (r' := sized _) fun _ => inferInstance
    exact Ev.le (Ev.tight h (size_of_abs (n := 18) ((abs_tv x).trans_lt (by norm_num)))) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance evTv {x ρ} [h : Ev E v x ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both flags flags)] :
    Ev E v (tv x) (sized 22) (.comp tv_made.code c) (m + 2 ^ 17 + 1) := h.useAs' s (tv_made.spec E x)

theorem pop_and : ∀ (k x y : ℕ), pop (x &&& y) k = ∑ t : Fin k, x / 2 ^ t.val % 2 * (y / 2 ^ t.val % 2)
  | 0, _, _ => rfl
  | k + 1, x, y => by
    rw [pop, Nat.and_div_two, pop_and, Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      rw [show (x &&& y) % 2 = (x &&& y) % 2 ^ 1 from rfl, Nat.and_mod_two_pow]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;> simp [h, h']
    · exact sum_congr rfl fun t _ => by simp only [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
theorem sq43_iff (d : ℕ) : sq43 d = true ↔ ∃ k : Fin 43, k.val * k.val % 43 = d % 43 := by
  simp only [sq43, List.any_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨fun ⟨k, h, e⟩ => ⟨⟨k, h⟩, e⟩, fun ⟨k, e⟩ => ⟨k, k.isLt, e⟩⟩
def paley (r s : Fin 44) : ℤ := if r = s ∨ r.val = 0 then 1 else if s.val = 0 then -1
  else if ∃ k : Fin 43, k.val * k.val % 43 = (s.val + 43 - r.val) % 43 then 1 else -1
def walsh (r s : Fin 256) : ℤ := if (∑ t : Fin 8, r.val / 2 ^ t.val % 2 * (s.val / 2 ^ t.val % 2)) % 2 = 0 then 1 else -1
theorem hd_eq (r s : Fin 11264) : Hd r s =
    paley (.ofNat 44 (r.val / 256)) (.ofNat 44 (s.val / 256)) * walsh (.ofNat 256 r.val) (.ofNat 256 s.val) := by
  simp only [Hd, Pal, pop_and, sq43_iff, paley, walsh, Fin.ext_iff, Fin.val_ofNat,
    Nat.mod_eq_of_lt (show r.val / 256 < 44 by omega), Nat.mod_eq_of_lt (show s.val / 256 < 44 by omega)]
theorem abs_hd (r s) : |Hd r s| = 1 := by rw [hd_eq, paley, walsh]; split_ifs <;> simp
theorem signs_made : Made (2 ^ 11) fun c => ∀ E w,
    Ev E w (paley, walsh) (_root_.Cost.both (table (table (sized 5))) (table (table (sized 5)))) c (2 ^ 32) :=
  ⟨_, fun E w => Ev.le (Ev.into' (by unfold paley walsh; infer_instance)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem abs_nonce (x : Block) (g) : |x.nonce g| < 2 ^ 32 := by
  have : |∑ h, Hd g h * tv (x.2 h)| ≤ ∑ h : Fin 11264, (2 ^ 17 : ℤ) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => by rw [abs_mul, abs_hd, one_mul]; exact abs_tv _)
  have e : |sign (x.1 g)| = 1 := by cases x.1 g <;> simp [sign]
  rw [Block.nonce, abs_mul, e, one_mul]
  exact this.trans_lt (by simp)
theorem nonce_made : Made (2 ^ 14) fun c => ∀ E (x : Block) w, block x w → Ev E w x.nonce (table (sized 48)) c (2 ^ 42) := by
  apply Exists.intro
  refine ⟨fun E x w p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    have h₁ : Ev E w (x.1, fun h => tv (x.2 h)) (_root_.Cost.both flags (table (sized 22))) _ _ := inferInstance
    have h₂ : Ev E w ((x.1, fun h => tv (x.2 h)), paley, walsh) (_root_.Cost.both (_root_.Cost.both flags (table (sized 22)))
        (_root_.Cost.both (table (table (sized 5))) (table (table (sized 5))))) _ _ :=
      (h₁.two (signs_made.spec E w)).as fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨g, g'⟩
    have h := h₂.once (f := fun z (g : Fin 11264) => (if z.1.1 g then 1 else -1) * ∑ h : Fin 11264,
      z.2.1 (.ofNat 44 (g.val / 256)) (.ofNat 44 (h.val / 256)) * z.2.2 (.ofNat 256 g.val) (.ofNat 256 h.val) * z.1.2 h)
      (r' := table (sized _)) fun _ => inferInstance
    simp only [← hd_eq] at h
    exact (h.as fun u e g => ⟨(e g).1, (e g).1 ▸ (size_of_abs (abs_nonce x g)).trans (by norm_num)⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance evNonce {x : Block} {ρ} [h : Ev E v x ρ c m] [s : _root_.Cost.Sub ρ block] :
    Ev E v x.nonce (table (sized 48)) (.comp nonce_made.code c) (m + 2 ^ 42 + 1) := h.useAs' s (nonce_made.spec E x)
theorem slice_eq (x : Fin 11264 → ℤ) (i : Fin 4) : Moulin.Proof.slice x i = (fun k : Fin (5 * 256) => x (.ofNat _ (2816 * i.val + k.val)),
    fun k : Fin (6 * 256) => x (.ofNat _ (2816 * i.val + 1280 + k.val))) :=
  Prod.ext (funext fun k => congrArg x (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm))
    (funext fun k => congrArg x (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm))
theorem slice_made : Made (2 ^ 10) fun c => ∀ E (x : (Fin 11264 → ℤ) × Fin 4) w, _root_.Cost.both (table (sized 48)) (sized 4) x w →
    Ev E w (Moulin.Proof.slice x.1 x.2) (pairOf' 48) c (2 ^ 22) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.le (by rw [slice_eq]; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evSlice {x : Fin 11264 → ℤ} {i ρ} [h : Ev E v (x, i) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both (table (sized 48)) (sized 4))] :
    Ev E v (Moulin.Proof.slice x i) (pairOf' 48) (.comp slice_made.code c) (m + 2 ^ 22 + 1) := h.useAs' s (slice_made.spec E (x, i))
end MoulinMajority.Counted.Programs.Box
