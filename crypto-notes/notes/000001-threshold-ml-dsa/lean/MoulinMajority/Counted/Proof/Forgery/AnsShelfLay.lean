import Moulin.Counted.Form
import MoulinMajority.Counted.Proof.Forgery.AnsLayEnd
import MoulinMajority.Counted.Proof.Forgery.AnsLayLive
import MoulinMajority.Counted.Proof.Forgery.AnsPrep
open Cost
noncomputable section
set_option synthInstance.maxSize 8000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Forgery.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy
open MoulinMajority.Counted.Programs.Ans (rest)
variable {a g b u v s : ℕ} {low : Bool}

abbrev held (ok : Code) : Code := .ite (.comp ok .fst) flag (.num 0)
abbrev lowS : Code := .ite (held (.comp .fst .snd)) (ap .low (ap .shr .snd (.num 1)) (.num 10240)) (callAt (.comp .fst .fst))
abbrev highS : Code := .ite (held (.comp .snd .snd)) (ap .shr .snd (.num 10241)) (callAt (.comp .snd .fst))
abbrev readS : Code := .comp (joinC lowS highS) (.pair .fst (.comp (.op .get) .snd))
abbrev audit : Code := ap .eq (.comp .fst rest) (.num 495020043142867338694195878546262814573)
abbrev startS : Code := .pair audit (.pair rest (.pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd))))
abbrev genS : Code := .comp (.comp readS prep.code) startS
instance {o} : Cost.Plain o prep.code 0 := prep.spec.1 o
theorem nz_held {ok : Code} {X : Ab'} {L : Lent} (h : Gt' L a g ok X (Ab'.nat 1 1) 3) :
    Nz L a g (held ok) (node X (Ab'.span 268435457 268435457)) 1 1 (fun _ => 30) (fun _ => 0) fun n => n :=
  (nz_ite (nz_side h) ((nz_flag (s := 0) (by decide)).from (nodes (.refl _) (span_in le_rfl))) nz_zero (by decide)).le le_rfl le_rfl
    fun n => ⟨by omega, le_rfl, by omega⟩
theorem nz_parts : Nz (lends low) a g (joinC lowS highS) (node (keysAb b u v) (Ab'.span 268435457 268435457)) 268435457 0
    (fun n => 2 * (b + u + v) + 321 + 6 * ((b + u + v) / 2 ^ 64) + 3 * min n 10241 + min n 268435456 + 2 * min (n - 10240) 268425217)
    (fun n => sponge (max b 2 + max u 2 + max v 2 + 27) 10240 n + sponge (max b 2 + max u 2 + max v 2 + 41) 268425216 (skip (n - 10240)))
    fun n => max 2 (n + 1) := by
  have x (k : ℕ) (hk : k < 2 ^ 20) := (nz_rest (L := lends low) (a := a) (g := g) (X := keysAb b u v) (w := 268435457) (s := 0) (by decide) hk).from
    (nodes (.refl _) (span_in (l := 268435457) le_rfl))
  have lo := nz_ite (nz_held (ok := .comp .fst .snd) (Gt'.le inferInstance (by decide)))
    ((nz_low (x 1 (by decide)) (k := 10240) (by decide) (by decide)).le (w' := 10240) (s' := 0) (by decide) (by decide) fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (nz_keep (c := .comp .fst .fst) (low := low) inferInstance (by decide)) (by decide)
  have hi := nz_ite (nz_held (ok := .comp .snd .snd) (Gt'.le inferInstance (by decide)))
    ((x 10241 (by decide)).le (w' := 268425216) (s' := 0) (by decide) (by decide) fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (nz_keep (c := .comp .snd .fst) (low := low) inferInstance (by decide)) (by decide)
  have sh : Sh' (lends low) a g highS (node (keysAb b u v) (Ab'.span 268435457 268435457)) (reg 268425216) :=
    by have := Gt'.sh (inferInstance : Gt' (lends low) a g highS (node (keysAb b u v) (Ab'.span 268435457 268435457)) _ _)
       exact this.into (reg_le (by decide))
  refine (nz_add lo (nz_shlLive hi sh (by decide) (k := 10240) (by decide)) (by decide) (by decide)).le (by decide) le_rfl fun n => ?_
  clear x lo hi sh
  simp +ground only []
  have e₁ : 5 + (max (b + 1) 3 + (max (u + 1) 3 + max (max v 1 + 1) 3 + 1) + 1) + 1 = max b 2 + max u 2 + max v 2 + 11 := by omega
  have e₂ : skip (n - 10240) ≤ n - 10240 := by unfold skip; split_ifs <;> omega
  rw [e₁]
  refine ⟨?_, by simp only [Nat.zero_add, Nat.add_assoc]; exact le_rfl, ?_⟩
  · generalize 268425217 = W; generalize 268435456 = W'; omega
  · clear e₂; generalize e : 10240 = V; generalize e' : 10241 = V'; unfold skip; split_ifs <;> omega
theorem Tot.trade {L : Lent} {c : Code} {A : Ab'} {w : ℕ} {f q e f' e' : ℕ → ℕ} (H : Tot L a g c A w s f q e)
    (h : ∀ n, f n + e n * a ≤ f' n + e' n * a) : Tot L a g c A w s f' q e' :=
  let ⟨F, N, h1, h2⟩ := H; ⟨F, N, h1, fun d n l => by have := h2 d n l; have := h n; omega⟩
theorem Tot.after {L : Lent} {c c' : Code} {A : Ab'} {t t' : Shape} {w m : ℕ} {f q e : ℕ → ℕ} (H : Tot L a g c A w s f q e)
    (h : Flows L a g c' t t' fun _ => m) (ht : A.Has t') {l : ℕ → ℕ} {s₀ s₁ s₂ u₀ u₁ r₀ r₁ r₂ r₃ c₂ p₀ p₁ ℓ : ℕ}
    (r : Row l 3 [s₀, s₁, s₂, u₀, u₁, r₀, r₁, r₂, r₃, 1, 1, c₂, p₀, p₁, 1, 0]) (k : ∀ n p, n ≤ w + 1 → n ≤ 1088 * p + 1 ∨ 2 ^ 28 ≤ 1088 * p →
      f n + m + 61 ≤ u₀ + u₁ * ℓ + p₀ * (p - 1) ∧ q n ≤ (if 2 < 3 ∧ 9 < p then 2 else 1) * (1 + (ℓ + c₂) / 1088) + 1 * (p - 1) ∧
      e n ≤ r₀ + r₁ * min ℓ r₂ + r₃ * a + p₁ * (p - 1)) :
    ∃ x ∈ lay L a g (.comp c c') t, ∀ d, x.pre + (x.back d).1 + 60 ≤ units l a g 3 ℓ (perms 3 d) := by
  obtain ⟨x, k1, k2⟩ := H.ends ht (2 ^ 28)
  obtain ⟨y, y1, -, y2⟩ := h.comp (c := c) ⟨x, k1, rfl, fun _ => le_rfl⟩
  refine ⟨y, y1, fun d => ?_⟩
  obtain ⟨n, n1, n2, n3⟩ := k2 d
  have pe : perms 3 d = (d.cut (2 ^ 28 + 1) + 1086) / 1088 := by rw [perms, if_neg (by decide), ← width_stream (j := 3) (by decide)]; rfl
  have := y2 d
  beta_reduce at this
  rw [pe, r.units, if_neg (Nat.not_lt_zero ℓ)]
  generalize (d.cut (2 ^ 28 + 1) + 1086) / 1088 = p at *
  obtain ⟨b1, b2, b3⟩ := k n p n1 n2
  replace b2 := Nat.mul_le_mul_left g b2; replace b3 := Nat.mul_le_mul_right a b3
  generalize (if 2 < 3 ∧ 9 < p then 2 else 1) = i at *; generalize (ℓ + c₂) / 1088 = K at *; generalize p - 1 = j at *
  have e1 : g * (i * (1 + K) + 1 * j) = i * (1 * g + 1 * g * K) + 1 * g * j := by ring
  have e2 : (r₀ + r₁ * min ℓ r₂ + r₃ * a + p₁ * j) * a = (r₀ + r₁ * min ℓ r₂ + r₃ * a) * a + p₁ * a * j := by ring
  rw [e1] at b2; rw [e2] at b3; rw [Nat.add_mul (p₀ + p₁ * a), Nat.add_mul p₀]
  omega
theorem flows_start {L : Lent} {N S : Val} {U U' T : Shape} : Flows L a g startS (.node (site 3 u v s) (.node (.table N U) (.node (.table S U') T)))
    (.node (.bits 1) (.node (site 3 u v s).right (.node (.table N U) (.table S U')))) fun _ => u + 165 + u / 2 ^ 60 := by
  have eq : Flows L a g (.op .eq) (.node (.cell u nought' nought') (.known (num 495020043142867338694195878546262814573))) (.bits 1)
      fun _ => u + 140 + u / 2 ^ 60 := laid_le fun d => by
    have : (Shape.cell u nought' nought').whole = u + 5 + u / 2 ^ 64 := by simp only [Shape.whole, Shape.reads, Shape.text, Need.cut, Need.fst, Need.snd, Val.size, Nat.size_zero]; omega
    have s : Nat.size 495020043142867338694195878546262814573 = 129 := by decide +kernel
    have : (Shape.known (num 495020043142867338694195878546262814573)).whole = 130 := by rw [Shape.whole, Circuit.reads_known, Shape.text, Val.size, s]
    change 0 + (u + Nat.size 495020043142867338694195878546262814573 + 1) / 2 ^ 64 + 1 + _ ≤ _
    dsimp only; split_ifs <;> dsimp only [Shape.left, Shape.right] <;> omega
  have r : Flows L a g rest (.node (site 3 u v s) (.node (.table N U) (.node (.table S U') T)))
      (.node (.cell u nought' nought') (.cell v nought' nought')) fun _ => 3 := flows_fst.comp flows_snd
  have z : Flows L a g .snd (.node (site 3 u v s) (.node (.table N U) (.node (.table S U') T))) _ _ := flows_snd
  exact ((((r.comp flows_fst).pair (flows_num _)).comp eq).pair (r.pair ((z.comp flows_fst).pair ((z.comp flows_snd).comp flows_fst)))).le
    fun _ => by omega
theorem lays_genS {l : ℕ → ℕ} {s₀ s₁ s₂ : ℕ} {N S : Val} {T : Shape} (hb : 1 ≤ b) (hb' : b ≤ 300)
    (r : Row l 3 [s₀, s₁, s₂, 5982, 10, 1127, 1, 25504, 6, 1, 1, 344, 4352, 1088, 1, 0]) :
    Lays l low b (.node (.table N (.bits b)) (.node (.table S (.bits (2 ^ 28 + 1))) T)) genS 3 := fun a ha g u v w => by
  obtain ⟨m, h1, h2⟩ := prep.spec.2.2 (lends low) a g b u v N S (Ab'.span 268435457 268435457) hb'
  have H := (tot_after h1 (tot_read (b := .fst) (c' := .snd) nz_parts inferInstance inferInstance (by simp only [siz, Val.size, Nat.size_zero]; omega))).trade
    (f' := fun n => 1400 + 10 * (u + v) - u - (u + v) / 128 + 3 * min n 10241 + min n 268435456 + 2 * min (n - 10240) 268425217)
    (e' := fun n => min (u + v) 25504 + 37 + min (max 2 (n + 1)) 268435458 + 6 * a) fun n => by
      have h3 := Nat.mul_le_mul_right a (show min (max (v - 23) 2) 513 + 7 + b + 2 * a + (b + 2 + (min u 193 + 2 + (min (max (v - 536) 1) 24801 + 2) + 1) + 1 +
        (3 + b / 2 ^ 64 + (0 + 3 + min u 193 / 2 ^ 64 + (1 + 3 + min (max (v - 536) 1) 24801 / 2 ^ 64) + 1) + 1) +
        min (max 2 (n + 1)) (268435457 + 1) + 1 + 2 * a) + 6 ≤ min (u + v) 25504 + 37 + min (max 2 (n + 1)) 268435458 + 6 * a by omega)
      rw [Nat.add_mul, Nat.add_mul (min (max (v - 23) 2) 513 + 7 + b + 2 * a)] at h3
      omega
  refine H.after flows_start ⟨trivial, span_bits le_rfl le_rfl le_rfl, trivial, ⟨trivial, string_has u, ?_⟩, trivial,
    ⟨_, rfl, reg_bits hb le_rfl⟩, table_has (by decide)⟩ r fun n p n1 n2 => ⟨?_, (sponge_two (m := u + v + 344) (by omega) (by omega) n2
      (by decide : 2 < 3)).trans ?_, ?_⟩
  · split_ifs; exacts [string_has v, ⟨v, by omega, le_rfl, rfl⟩]
  · omega
  · gcongr ?_ * (1 + ?_ / 1088) + _ <;> omega
  · omega
end MoulinMajority.Counted.Forgery.Ans
