import NistP.Inversion.HullSound
import NistP.Inversion.Sweep

/-!
# Soundness of the fast backward search

Controls: `tools-divstep/search_faults.py` and `search_controls.lean`.
-/
namespace NistP.Inversion
namespace Sweep

@[simp] theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

@[simp] theorem forceZ_eq {α : Type} (i : Int) (k : Int → α) : forceZ i k = k i := by cases i <;> rfl

private theorem pack_cons (a : Int) (l : List Int) : pack (a :: l) = a + 2 ^ 72 * pack l := rfl

private theorem and_eq_zero_of_split {a x : Nat} (n : Nat) (h1 : a % 2 ^ n &&& x % 2 ^ n = 0)
    (h2 : a / 2 ^ n &&& x / 2 ^ n = 0) : a &&& x = 0 := by
  have := Nat.div_add_mod (a &&& x) (2 ^ n)
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow, h1, h2] at this
  omega

private theorem ones_nonneg {α : Type} (l : List α) : 0 ≤ pack (l.map fun _ => 1) := by
  induction l with
  | nil => exact le_refl _
  | cons a l ih => rw [List.map_cons, pack_cons]; positivity

/-- Fields below `2^67` have no bit under the mask. -/
private theorem mask_and : ∀ (ds : List Int), (∀ d ∈ ds, 0 ≤ d ∧ d < 2 ^ 67) → ∀ (H X : Nat) (t : Int),
    (H : Int) = pack (ds.map fun _ => 1) * (2 ^ 72 - 2 ^ 67) → (X : Int) = pack ds + 2 ^ (72 * ds.length) * t →
    H &&& X = 0
  | [], _, H, X, _, hH, _ => by
    have : H = 0 := by simpa [pack] using hH
    simp [this]
  | d :: ds, h, H, X, t, hH, hX => by
    have hd := h d (by simp)
    have he := ones_nonneg ds
    rw [List.map_cons, pack_cons] at hH
    rw [pack_cons, List.length_cons, Nat.mul_succ, pow_add] at hX
    have ih := mask_and ds (fun u hu => h u (by simp [hu])) (H / 2 ^ 72) (X / 2 ^ 72) t
    generalize pack (ds.map fun _ => (1 : Int)) = e at *
    have hX' : (X : Int) = d + 2 ^ 72 * (pack ds + 2 ^ (72 * ds.length) * t) := by rw [hX]; ring
    generalize pack ds + 2 ^ (72 * ds.length) * t = q at *
    refine and_eq_zero_of_split 72 (and_eq_zero_of_split 67 ?_ ?_) (ih (by omega) (by omega))
    · rw [show H % 2 ^ 72 % 2 ^ 67 = 0 by omega, Nat.zero_and]
    · rw [show X % 2 ^ 72 / 2 ^ 67 = 0 by omega, Nat.and_zero]

private theorem pack_linear (l : List (Int × Int)) (m x z R : Int) :
    pack (l.map fun w => m * (w.1 * x + w.2 * z) + R) =
      m * x * pack (l.map Prod.fst) + m * z * pack (l.map Prod.snd) + R * pack (l.map fun _ => 1) := by
  induction l with
  | nil => simp [pack]
  | cons w l ih => simp only [List.map_cons, pack_cons, ih]; ring

private theorem le_spread {l : List (Int × Int)} {w : Int × Int} (h : w ∈ l) :
    w.1.natAbs + w.2.natAbs ≤ spread l := by
  induction l with
  | nil => simp at h
  | cons u l ih =>
    show _ ≤ max (spread l) (u.1.natAbs + u.2.natAbs)
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_right _ _
    · exact (ih h).trans (le_max_left _ _)

/-- A value within the bound, cut by `S` and scaled by `m`, stays below `2^66`. -/
private theorem field_lt {a b x z e₁ e₂ : Int} {ρ Z S m : Nat} (hS : 0 < S) (h₁ : 0 ≤ e₁ ∧ e₁ < S)
    (h₂ : 0 ≤ e₂ ∧ e₂ < S) (hZ : a.natAbs + b.natAbs ≤ Z)
    (h : (a * (S * x + e₁) + b * (S * z + e₂)).natAbs ≤ ρ) (hm : m * (ρ + Z * (S - 1)) ≤ 2 ^ 66 * S - 1) :
    |m * (a * x + b * z)| < 2 ^ 66 := by
  have hS' : (0 : Int) < S := by exact_mod_cast hS
  have hρ : |a * (S * x + e₁) + b * (S * z + e₂)| ≤ ρ := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  have hZ' : |a| + |b| ≤ Z := by rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact_mod_cast hZ
  have hm' : (m : Int) * (ρ + Z * (S - 1)) < 2 ^ 66 * S := by
    have : m * (ρ + Z * (S - 1)) < 2 ^ 66 * S := by omega
    have c : ((S - 1 : Nat) : Int) = S - 1 := by omega
    rw [← c]; exact_mod_cast this
  have ea : |a * e₁| ≤ |a| * (S - 1) := by
    rw [abs_mul, abs_of_nonneg h₁.1]; exact mul_le_mul_of_nonneg_left (by omega) (abs_nonneg _)
  have eb : |b * e₂| ≤ |b| * (S - 1) := by
    rw [abs_mul, abs_of_nonneg h₂.1]; exact mul_le_mul_of_nonneg_left (by omega) (abs_nonneg _)
  have e : |a * x + b * z| * S ≤ ρ + Z * (S - 1) := by
    have e1 : (a * x + b * z) * S = (a * (S * x + e₁) + b * (S * z + e₂)) - a * e₁ - b * e₂ := by ring
    have e2 := mul_le_mul_of_nonneg_right hZ' (show (0 : Int) ≤ S - 1 by omega)
    rw [← abs_of_pos hS', ← abs_mul, abs_of_pos hS', e1]
    have := abs_sub (a * (S * x + e₁) + b * (S * z + e₂) - a * e₁) (b * e₂)
    have := abs_sub (a * (S * x + e₁) + b * (S * z + e₂)) (a * e₁)
    linarith
  refine lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ hm') hS'.le
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg m), mul_assoc]
  exact mul_le_mul_of_nonneg_left e (Int.natCast_nonneg m)

/-- The test on the numerals `U V K H`. -/
def passes (U V K H s F G : Nat) : Bool :=
  Nat.beq 0 (Nat.land H (Nat.add (Nat.add K (Nat.mul U (Nat.shiftRight F s))) (Nat.mul V (Nat.shiftRight G s))))

/-- The test lets every point within the bound pass. -/
def Accepts (l : List (Int × Int)) (ρ T s U V K H : Nat) : Prop :=
  ∀ (x z : Int) (F G : Nat), (F : Int) = 2 ^ T + x → (G : Int) = 2 ^ T + z →
    (∀ w ∈ l, (w.1 * x + w.2 * z).natAbs ≤ ρ) → passes U V K H s F G = true

theorem scaled_table (l : List (Int × Int)) (z ρ : Nat) {s T : Nat} (hs : s ≤ T) :
    ∃ U V K H, Accepts l ρ T s U V K H ∧ ∀ k : Nat → Nat → Nat → Nat → Code,
      scaled (table l) z ρ s (2 ^ (T - s)) k = k U V K H := by
  obtain ⟨N, hN⟩ : ∃ N : Nat, 2 ^ (72 * l.length) = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Nat, (2 ^ 66 * 2 ^ s - 1) / (ρ + max (spread l) z * (2 ^ s - 1)) = m := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : Nat, 2 ^ (T - s) = o := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Nat, 2 ^ s = S := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Nat, m * (pack (l.map Prod.fst) % (N : Int)).toNat % N = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Nat, m * (pack (l.map Prod.snd) % (N : Int)).toNat % N = V := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E : Nat, (pack (l.map fun _ => (1 : Int))).toNat = E := ⟨_, rfl⟩
  refine ⟨U, V, 2 ^ 66 * E + (N - o * (U + V) % N), E * (2 ^ 72 - 2 ^ 67), ?_, fun k => ?_⟩
  swap
  · simp only [scaled, table, force_eq]
    rw [hN, hm, ho, hU, hV, hE']
  intro x y F G hF hG h
  have hN0 : 0 < N := hN ▸ Nat.two_pow_pos _
  have hS0 : 0 < S := hS ▸ Nat.two_pow_pos _
  have hT : (2 : Int) ^ T = S * o := by
    rw [← hS, ← ho]; push_cast; rw [← pow_add]; congr 1; omega
  have hm' : m * (ρ + max (spread l) z * (S - 1)) ≤ 2 ^ 66 * S - 1 := by
    rw [← hm, hS]; exact Nat.div_mul_le_self _ _
  have sh : ∀ n : Nat, Nat.shiftRight n s = n / S := fun n => hS ▸ Nat.shiftRight_eq_div_pow n s
  simp only [passes, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.land_eq, sh]
  symm
  have hF' := Nat.div_add_mod F S
  have hG' := Nat.div_add_mod G S
  have eF : x = S * ((F / S : Nat) - o : Int) + (F % S : Nat) := by
    have : (F : Int) = S * (F / S : Nat) + (F % S : Nat) := by exact_mod_cast hF'.symm
    rw [mul_sub]; linarith
  have eG : y = S * ((G / S : Nat) - o : Int) + (G % S : Nat) := by
    have : (G : Int) = S * (G / S : Nat) + (G % S : Nat) := by exact_mod_cast hG'.symm
    rw [mul_sub]; linarith
  have red : ∀ (P : Int) (W : Nat), m * (P % (N : Int)).toNat % N = W → ∃ t : Int, (W : Int) = m * P + N * t := by
    intro P W hW
    have h0 : ((P % (N : Int)).toNat : Int) = P % N := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    refine ⟨-(m * (P / N)) - (m * (P % N)) / N, ?_⟩
    rw [← hW]; push_cast; rw [h0, Int.emod_def (m * (P % N))]
    have := Int.emod_def P N
    linear_combination (m : Int) * this
  obtain ⟨t₁, h₁⟩ := red _ _ hU
  obtain ⟨t₂, h₂⟩ := red _ _ hV
  have hE : (E : Int) = pack (l.map fun _ => 1) := hE' ▸ Int.toNat_of_nonneg (ones_nonneg l)
  refine mask_and (l.map fun w => m * (w.1 * ((F / S : Nat) - o : Int) + w.2 * ((G / S : Nat) - o : Int)) + 2 ^ 66)
    ?_ _ _ (t₁ * ((F / S : Nat) - o) + t₂ * ((G / S : Nat) - o) + 1 + (o * (U + V) / N : Nat)) ?_ ?_
  · intro d hd
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd
    have := field_lt (x := (F / S : Nat) - o) (z := (G / S : Nat) - o) (e₁ := (F % S : Nat)) (e₂ := (G % S : Nat)) hS0
      ⟨by omega, by exact_mod_cast Nat.mod_lt _ hS0⟩ ⟨by omega, by exact_mod_cast Nat.mod_lt _ hS0⟩
      ((le_spread hw).trans (le_max_left _ z)) (by rw [← eF, ← eG]; exact h w hw) hm'
    rw [abs_lt] at this
    omega
  · rw [List.map_map, Nat.cast_mul, hE, Nat.cast_sub (by norm_num)]; rfl
  · rw [pack_linear, List.length_map]
    have hK : ((N - o * (U + V) % N : Nat) : Int) = N - o * (U + V) + N * (o * (U + V) / N : Nat) := by
      have a := Nat.mod_lt (o * (U + V)) hN0
      have b : ((o * (U + V) : Nat) : Int) = N * (o * (U + V) / N : Nat) + (o * (U + V) % N : Nat) := by
        exact_mod_cast (Nat.div_add_mod _ _).symm
      rw [Nat.cast_sub a.le]
      push_cast at b ⊢
      linarith
    have hN' : (2 : Int) ^ (72 * l.length) = N := by exact_mod_cast hN
    rw [hN', Nat.cast_add, Nat.cast_add, Nat.cast_add, hK, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hE]
    push_cast
    linear_combination ((F / S : Int) - o) * h₁ + ((G / S : Int) - o) * h₂

theorem optional_table (b : Bool) (l : List (Int × Int)) (z ρ : Nat) {s T : Nat} (hs : s ≤ T) :
    ∃ U V K H, (b = true → Accepts l ρ T s U V K H) ∧ ∀ k : Nat → Nat → Nat → Nat → Code,
      optional b (table l) z ρ s (2 ^ (T - s)) k = k U V K H := by
  cases b
  · exact ⟨0, 0, 1, 1, by simp, fun _ => rfl⟩
  · obtain ⟨U, V, K, H, h, e⟩ := scaled_table l z ρ hs
    exact ⟨U, V, K, H, fun _ => h, e⟩

/-- `(F, G)` stands for the state or for its negative. -/
def Rep (T : Nat) (s : State) (F G : Nat) : Prop :=
  ((F : Int) = 2 ^ T + s.f ∧ (G : Int) = 2 ^ T + s.g) ∨ ((F : Int) = 2 ^ T - s.f ∧ (G : Int) = 2 ^ T - s.g)

/-- The code `c` does not declare the tree below `s` dead. -/
def Keeps (T : Nat) (c : Int → Code) (s : State) : Prop := ∀ F G, Rep T s F G → (c s.y).run F G = false

/-- The state meets the inequalities of the level. -/
def Level.Holds (lv : Level) (s : State) : Prop :=
  ∀ w ∈ lv.normals s.y, (w.1 * s.f + w.2 * s.g).natAbs ≤ lv.bound

private theorem through_le {l : List (Int × Int)} {ρ : Nat} {f g x z p q r s : Int}
    (h : ∀ w ∈ l, (w.1 * f + w.2 * g).natAbs ≤ ρ)
    (e : (p * x + q * z = f ∧ r * x + s * z = g) ∨ (p * x + q * z = -f ∧ r * x + s * z = -g)) :
    ∀ w ∈ through l p q r s, (w.1 * x + w.2 * z).natAbs ≤ ρ := by
  intro w hw
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
  have e' : (u.1 * p + u.2 * r) * x + (u.1 * q + u.2 * s) * z = u.1 * (p * x + q * z) + u.2 * (r * x + s * z) := by ring
  show ((u.1 * p + u.2 * r) * x + (u.1 * q + u.2 * s) * z).natAbs ≤ ρ
  rcases e with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [e', a, b]
  · exact h u hu
  · rw [show u.1 * -f + u.2 * -g = -(u.1 * f + u.2 * g) by ring, Int.natAbs_neg]; exact h u hu

/-- The order in which the three predecessors are tested and followed. -/
private noncomputable def shape (t₁ t₂ t₃ k₁ k₂ k₃ : Bool) : Bool :=
  let r₃ : Bool := @Bool.rec (fun _ => Bool) true k₃ t₃
  let r₂ : Bool := @Bool.rec (fun _ => Bool) r₃ (@Bool.rec (fun _ => Bool) false r₃ k₂) t₂
  @Bool.rec (fun _ => Bool) r₂ (@Bool.rec (fun _ => Bool) false r₂ k₁) t₁

private theorem shape_false {t₁ t₂ t₃ k₁ k₂ k₃ : Bool}
    (h : (t₁ = true ∧ k₁ = false) ∨ (t₂ = true ∧ k₂ = false) ∨ (t₃ = true ∧ k₃ = false)) :
    shape t₁ t₂ t₃ k₁ k₂ k₃ = false := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;> cases k₁ <;> cases k₂ <;> cases k₃ <;> first | rfl | simp at h

theorem keeps_node {T : Nat} {lv : Level} {next : Int → Code} {s : State} (hf : s.f % 2 = 1)
    (bf : |s.f| ≤ 2 ^ T) (bg : |s.g| ≤ 2 ^ T) (hl : lv.Holds s) (h : Keeps T next s) :
    Keeps T (node T lv next) (step lv.kind s) := by
  obtain ⟨⟨sa, ka, inc, off⟩, Q, ρ, sh⟩ := lv
  have hc := step_cases ⟨sa, ka, inc, off⟩ s hf
  intro F G hR
  dsimp only [Level.Holds] at hl hc hR ⊢
  generalize step ⟨sa, ka, inc, off⟩ s = t at hc hR ⊢
  obtain ⟨O, hO⟩ : ∃ O : Nat, 2 ^ T = O := ⟨_, rfl⟩
  have hO' : (2 : Int) ^ T = O := by exact_mod_cast hO
  unfold Keeps Rep at h
  unfold Rep at hR
  rw [abs_le] at bf bg
  rw [hO'] at h hR bf bg
  simp only [node, force_eq, forceZ_eq, hO]
  obtain ⟨U₁, V₁, K₁, H₁, a₁, r₁⟩ := scaled_table (through (Q (t.y - bit inc)) 1 0 0 2)
    (table (through (Q (t.y - bit inc)) 1 0 (-sign ka) 2)).Z ρ (min_le_right sh T)
  obtain ⟨U₂, V₂, K₂, H₂, a₂, r₂⟩ := optional_table (decide (t.y - bit inc < 0))
    (through (Q (t.y - bit inc)) 1 0 (-sign ka) 2) (table (through (Q (t.y - bit inc)) 1 0 0 2)).Z ρ (min_le_right sh T)
  obtain ⟨U₃, V₃, K₃, H₃, a₃, r₃⟩ := optional_table (decide (0 ≤ -t.y - bit off))
    (through (Q (-t.y - bit off)) (-sign sa) (2 * sign sa) 1 0) 0 ρ (min_le_right sh T)
  rw [r₁, r₂, r₃]
  cases hb : (decide (t.y - bit inc < 0) || decide (0 ≤ -t.y - bit off))
  · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
    show (next (t.y - bit inc)).run F (G + G - O) = false
    rcases hc with ⟨_, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩
    · rw [show t.y - bit inc = s.y by omega]; exact h _ _ (by omega)
    · omega
    · omega
  · unfold Accepts at a₁ a₂ a₃
    rw [hO'] at a₁ a₂ a₃
    have key : ∀ A B : Nat, (A : Int) = O + sign ka * (F - O) → (B : Int) = O + sign sa * (F - O) →
        shape (passes U₁ V₁ K₁ H₁ (min sh T) F G) (passes U₂ V₂ K₂ H₂ (min sh T) F G)
          (passes U₃ V₃ K₃ H₃ (min sh T) F G) ((next (t.y - bit inc)).run F (G + G - O))
          ((next (t.y - bit inc)).run F (G + G - A)) ((next (-t.y - bit off)).run (G + G - F) B) = false := by
      intro A B hA hB
      refine shape_false ?_
      rcases hc with ⟨_, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩
      · have ey : t.y - bit inc = s.y := by omega
        rw [ey] at a₁ ⊢
        exact .inl ⟨a₁ (F - O) (G - O) F G (by ring) (by ring) (through_le hl (by omega)), h _ _ (by omega)⟩
      · have ey : -t.y - bit off = s.y := by omega
        rw [ey] at a₃ ⊢
        refine .inr (.inr ⟨a₃ (by simpa using hy) (F - O) (G - O) F G (by ring) (by ring) (through_le hl ?_),
          h _ _ ?_⟩) <;> rcases sign_cases sa with e | e <;> rw [e] at hB e3 <;> (try rw [e]) <;> omega
      · have ey : t.y - bit inc = s.y := by omega
        rw [ey] at a₂ ⊢
        refine .inr (.inl ⟨a₂ (by simpa using hy) (F - O) (G - O) F G (by ring) (by ring) (through_le hl ?_),
          h _ _ ?_⟩) <;> rcases sign_cases ka with e | e <;> rw [e] at hA e3 <;> (try rw [e]) <;> omega
    have hF : F ≤ 2 * O := by
      rcases hc with ⟨_, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩ | ⟨_, hy, e1, e2, e3⟩ <;> omega
    have p : (F : Int) = O + sign true * (F - O) := by simp [sign]
    have m : ((2 * O - F : Nat) : Int) = O + sign false * (F - O) := by
      rw [show sign false = -1 from rfl]; omega
    cases ka <;> cases sa
    exacts [key _ _ m m, key _ _ m p, key _ _ p m, key _ _ p p]

/-- The levels of the list describe the steps `j - 1, j - 2, .., i` of the run. -/
inductive Fits (r : Rule) (s : State) : Nat → List Level → Nat → Prop
  | nil (j : Nat) : Fits r s j [] j
  | cons {j i : Nat} {lv : Level} {l : List Level} :
    lv.kind = r j → lv.Holds (run r s j) → Fits r s j l i → Fits r s (j + 1) (lv :: l) i

theorem keeps_codes {T : Nat} {r : Rule} {s : State} (hf : s.f % 2 = 1) (bf : |s.f| ≤ 2 ^ T) (bg : |s.g| ≤ 2 ^ T)
    {base : Int → Code} {j i : Nat} {l : List Level} (hl : Fits r s j l i) (h : Keeps T base (run r s i)) :
    Keeps T (codes T base l) (run r s j) := by
  induction hl with
  | nil j => exact h
  | @cons j i lv l hk hh _ ih =>
    have b := run_abs_le r s hf bf bg j
    have := keeps_node (run_odd r s hf j) b.1 b.2 hh (ih h)
    rw [hk] at this
    exact this

theorem keeps_never (T : Nat) (s : State) : Keeps T never s := fun _ _ _ => rfl

theorem keeps_part {T N : Nat} {c : Int → Code} {s : State} (h : Keeps T c s) :
    Keeps T (part T N (s.g.natAbs % N) c) s := by
  intro F G hR
  have hc := h F G hR
  have e : G - 2 ^ T + (2 ^ T - G) = s.g.natAbs := by
    have hO' : ((2 ^ T : Nat) : Int) = 2 ^ T := by push_cast; rfl
    unfold Rep at hR
    omega
  simp only [part, force_eq, Nat.add_eq, Nat.sub_eq, e, hc]
  rw [show Nat.beq (s.g.natAbs % N) (Nat.mod s.g.natAbs N) = true from Nat.beq_refl _]

theorem allDie_sound {T : Nat} {c : Int → Code} {s : State} (h : Keeps T c s) (bf : |s.f| ≤ 2 ^ T)
    (bg : |s.g| ≤ 2 ^ T) : ∀ l : List State, allDie T c l = true → s ∉ l ∧ ⟨s.y, -s.f, -s.g⟩ ∉ l
  | [], _ => by simp
  | t :: l, hx => by
    have e : allDie T c (t :: l) = @Bool.rec (fun _ => Bool) false (allDie T c l)
        ((c t.y).run (2 ^ T + t.f).toNat (2 ^ T + t.g).toNat) := by
      simp only [allDie, force_eq, forceZ_eq]
    rw [e] at hx
    rw [abs_le] at bf bg
    cases hr : (c t.y).run (2 ^ T + t.f).toNat (2 ^ T + t.g).toNat <;> rw [hr] at hx
    · exact absurd hx (by simp)
    · have ih := allDie_sound h (abs_le.2 bf) (abs_le.2 bg) l hx
      simp only [List.mem_cons, not_or]
      refine ⟨⟨?_, ih.1⟩, ?_, ih.2⟩ <;> rintro rfl
      · rw [h _ _ (.inl ⟨by omega, by omega⟩)] at hr; exact absurd hr (by simp)
      · dsimp only at hr
        rw [h _ _ (.inr ⟨by omega, by omega⟩)] at hr; exact absurd hr (by simp)

end Sweep

namespace Cert
open Sweep
variable {C : Cert}

private theorem cast_natAbs' (i : Int) : ((i.natAbs : ℕ) : ℝ) = |(i : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private theorem rescale {a : Int} {c T : Nat} {x : ℝ} (h : |(a : ℝ) * x| ≤ c) :
    |((a.natAbs * T / c : Nat) : ℝ) * x| ≤ T := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have e : ((a.natAbs * T / c : Nat) : ℝ) * c ≤ (a.natAbs : ℕ) * T := by exact_mod_cast Nat.div_mul_le_self _ _
  rw [cast_natAbs'] at e
  rw [abs_mul] at h ⊢
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  refine le_of_mul_le_mul_right ?_ hc'
  have := mul_le_mul_of_nonneg_right e (abs_nonneg x)
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) T)
  linarith

private theorem normals_le {k : Nat} {y : Int} {x z : ℝ} (h : (C.polyAt (C.phase k) y).Mem x z) :
    ∀ w ∈ C.normals k y, |(w.1 : ℝ) * x + w.2 * z| ≤ C.T := by
  intro w hw
  obtain ⟨u, hu, e⟩ := List.mem_filterMap.1 hw
  have := h u hu
  unfold Slab.Mem at this
  split_ifs at e with h1 h2 h3 <;> obtain rfl := Option.some.inj e
  · exact h1 ▸ this
  · rw [h2] at this
    simp only [Int.cast_natCast, Int.cast_zero, zero_mul, add_zero] at this ⊢
    exact rescale this
  · rw [h3] at this
    simp only [Int.cast_natCast, Int.cast_zero, zero_mul, zero_add] at this ⊢
    exact rescale this

section
variable (hC : C.Valid) {r : Rule} (hr : C.Describes r) {s : State} (hf : s.f % 2 = 1) {num den : Nat}
  (hA : 0 < C.A) (hn : 0 < num) (hd : 0 < den)
  (h0 : (C.polyAt (C.phase 0) s.y).Mem ((den : ℝ) / num * s.f) ((den : ℝ) / num * s.g))
include hC hr hf hA hn hd h0

theorem fits_levels : ∀ d n : Nat, d ≤ n → Fits r s n (C.levels num den n d) (n - d)
  | 0, n, _ => .nil n
  | d + 1, j + 1, h => by
    have e : C.levels num den (j + 1) (d + 1) = ⟨(C.phase (j % C.phases.length)).kind,
        C.normals (j % C.phases.length), C.T * (C.B ^ j * num) / (C.A ^ j * den),
        bits (C.T * (C.B ^ j * num) / (C.A ^ j * den)) - bits C.T - 20⟩ :: C.levels num den j d := by
      simp only [levels, force_eq, Nat.add_sub_cancel]
    rw [e, Nat.add_sub_add_right]
    refine .cons (by rw [phase_mod]; exact (hr j).symm) (fun w hw => ?_) (fits_levels d j (by omega))
    have hB : (0 : ℝ) < C.B := by exact_mod_cast (checkNumbers_sound hC.numbers).B
    have hA' : (0 : ℝ) < C.A := by exact_mod_cast hA
    have hn' : (0 : ℝ) < num := by exact_mod_cast hn
    have h1 := normals_le (k := j % C.phases.length) (by rw [phase_mod]; exact invariant hC hr s hf _ h0 j) w hw
    generalize run r s j = t at h1 ⊢
    show _ ≤ C.T * (C.B ^ j * num) / (C.A ^ j * den)
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have h2 : (((w.1 * t.f + w.2 * t.g).natAbs : ℕ) : ℝ) * (C.A ^ j * den) ≤ C.T * (C.B ^ j * num) := by
      rw [cast_natAbs']
      push_cast
      rw [show (w.1 : ℝ) * ((C.A / C.B) ^ j * (den / num) * t.f) + w.2 * ((C.A / C.B) ^ j * (den / num) * t.g) =
        (w.1 * t.f + w.2 * t.g) * (C.A ^ j * den / (C.B ^ j * num)) by rw [div_pow]; field_simp,
        abs_mul, abs_of_nonneg (a := (C.A : ℝ) ^ j * den / (C.B ^ j * num)) (by positivity), ← mul_div_assoc,
        div_le_iff₀ (by positivity)] at h1
      exact h1
    exact_mod_cast h2

/-- The search through the levels of a certificate keeps the states of a run. -/
theorem keeps_levels {T : Nat} (bf : |s.f| ≤ 2 ^ T) (bg : |s.g| ≤ 2 ^ T) {base : Int → Code} {n d : Nat} (h : d ≤ n)
    (hb : Keeps T base (run r s (n - d))) : Keeps T (codes T base (C.levels num den n d)) (run r s n) :=
  keeps_codes hf bf bg (fits_levels hC hr hf hA hn hd h0 d n h) hb

omit hA in
/-- An unfinished state is on the list of ends, up to sign. -/
theorem mem_ends {n k q : Nat} (hx : C.endsSmall num den n k = true) (h1 : (q : Int) ≤ |(run r s n).f|)
    (h2 : (run r s n).g ≠ 0) :
    run r s n ∈ C.ends k q ∨ ⟨(run r s n).y, -(run r s n).f, -(run r s n).g⟩ ∈ C.ends k q := by
  have hN := checkNumbers_sound hC.numbers
  simp only [endsSmall, Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨hA, x1⟩, x2⟩, x3⟩, x4⟩ := hx
  have hB : (0 : ℝ) < C.B := by exact_mod_cast hN.B
  have hn' : (0 : ℝ) < num := by exact_mod_cast hn
  have b1 := not_large hC hr s hf (by positivity) h0 (q := k) (q' := 1) x1
    (by apply le_of_eq; push_cast; rw [div_pow]; field_simp) (by apply le_of_eq; push_cast; rw [div_pow]; field_simp)
  have b2 := not_large hC hr s hf (by positivity) h0 (q := 1) (q' := k) x2
    (by apply le_of_eq; push_cast; rw [div_pow]; field_simp) (by apply le_of_eq; push_cast; rw [div_pow]; field_simp)
  have hodd := run_odd r s hf n
  have hin := invariant hC hr s hf _ h0 n
  generalize run r s n = t at *
  have g1 : 1 ≤ |t.g| := Int.one_le_abs h2
  have f1 : 1 ≤ |t.f| := Int.one_le_abs (by omega)
  have big : ∀ x : Int, 1 ≤ |x| → ((C.A ^ n * den : ℕ) : ℝ) ≤
      (C.B ^ n * num : ℕ) * |((C.A : ℝ) / C.B) ^ n * ((den : ℝ) / num) * x| := fun x hx => by
    have : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
    rw [abs_mul, abs_of_nonneg (by positivity), div_pow]
    push_cast
    rw [show (C.B : ℝ) ^ n * num * (C.A ^ n / C.B ^ n * (den / num) * |(x : ℝ)|) = C.A ^ n * den * |(x : ℝ)| by
      field_simp]
    exact le_mul_of_one_le_right (by positivity) this
  have hy : |t.y| ≤ C.D := by
    unfold polyAt at hin
    split_ifs at hin with y1 y2
    · rw [box_mem hN] at hin
      exact (tailExcludes_sound hN x3 _ hin.2 hin.1 (big _ g1) (big _ f1)).elim
    · rw [box_mem hN] at hin
      exact (tailExcludes_sound hN x4 _ hin.1 hin.2 (big _ f1) (big _ g1)).elim
    · rw [abs_le]; omega
  have key : ∀ f g : Int, 0 < f → f % 2 = 1 → q ≤ f → f < k → g ≠ 0 → -k < g → g < k → ⟨t.y, f, g⟩ ∈ C.ends k q := by
    intro f g a1 a2 a3 a4 a5 a6 a7
    rw [abs_le] at hy
    simp only [ends, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons, State.mk.injEq,
      List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(t.y + C.D).toNat, by omega, f.toNat, by omega, g.natAbs, by omega, by omega⟩
  have c1 := abs_lt.1 (b1.resolve_right (by omega))
  have c2 := abs_lt.1 (b2.resolve_left (by omega))
  rcases le_total 0 t.f with p | p
  · rw [abs_of_nonneg p] at h1
    exact .inl (key _ _ (by omega) hodd h1 c1.2 h2 c2.1 c2.2)
  · rw [abs_of_nonpos p] at h1
    exact .inr (key _ _ (by omega) (by omega) h1 (by omega) (by omega) (by omega) (by omega))

omit hA in
/-- STATUS: soundness of the backward search: if `endsSmall` holds and a search `c` that keeps the state after `n` steps
declares dead the trees below all states of `C.ends k q`, then `|f| < q` or `g = 0` after `n` steps. -/
theorem ends_sound {T n k q : Nat} (bf : |s.f| ≤ 2 ^ T) (bg : |s.g| ≤ 2 ^ T) (hx : C.endsSmall num den n k = true)
    {c : Int → Code} (hc : Keeps T c (run r s n)) (hy : allDie T c (C.ends k q) = true) :
    |(run r s n).f| < q ∨ (run r s n).g = 0 := by
  by_contra hcon
  rw [not_or, not_lt] at hcon
  have b := run_abs_le r s hf bf bg n
  have := allDie_sound hc b.1 b.2 _ hy
  exact (mem_ends hC hr hf hn hd h0 hx hcon.1 hcon.2).elim this.1 this.2

end
end Cert
end NistP.Inversion
