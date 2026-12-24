import Cost.Proof.Range.ListPlan
import Cost.Proof.Range.SeedTop
/-! # Steps, codes, forgers and lifts in the claim with lists -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Seeds (More)
variable {P : Pool} {G : Setting} {B : Book G} {X : Full.Dealing G}

theorem size_weights {k : ℕ} (hk : k ≤ 16) (hΛ : G.Λ ≤ 2 ^ 13) {r} (φ : Full.Weights G (dealing G r k)) : (code (Seeds.matrix φ)).size ≤ 2 ^ 13 * 528301 + 1 := by
  have one (y : Fin k → Fq) : (code y).size ≤ 401 := (Nilas.size_fn (b := 24) fun _ => (Small.out _).trans (by decide +kernel)).trans (by omega)
  have m := Nilas.size_fn (f := Seeds.matrix φ) (b := 528300) fun b => by
    have a := Nilas.size_fn (f := (Seeds.matrix φ b).1) fun _ => one _; have a' := Nilas.size_fn (f := (Seeds.matrix φ b).2.1) fun _ => one _
    have a'' := Nilas.size_fn (f := (Seeds.matrix φ b).2.2) fun _ => one _
    change (code (Seeds.matrix φ b).1).size + ((code (Seeds.matrix φ b).2.1).size + (code (Seeds.matrix φ b).2.2).size + 1) + 1 ≤ _; omega
  exact m.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hΛ) _)
theorem steps_claim : Steps := fun P ok hL => by
  obtain ⟨⟨hr, _, hN, _, hn, hΛ, _⟩, _, hk, hs, _⟩ := ok
  have c := (Short.rows_small _ hr).2.2.2.1
  refine ⟨fun g h => ?_, by
    have := Nat.mul_le_mul (Nat.add_le_add_right hN 8) hΛ; have := Nat.mul_le_mul hN hΛ
    simp only [steps, toll]; omega, by have := Nat.mul_le_mul (Nat.add_le_add_right hN 2) hΛ; omega⟩
  have l := Nat.mul_le_mul hL (show 2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 6 * (2 ^ 20 * 9) by unfold toll; omega)
  have a {N Λ : ℕ} (e : P.N ≤ N) (e' : P.Λ ≤ Λ) : (P.N + 8) * P.Λ * (2 ^ 35 + 2 ^ 12 * g) ≤ (N + 8) * Λ * (2 ^ 35 + 2 ^ 12 * 2 ^ 20) ∧ P.N * P.Λ ≤ N * Λ :=
    ⟨Nat.mul_le_mul (Nat.mul_le_mul (by omega) e') (by omega), Nat.mul_le_mul e e'⟩
  have d {N : ℕ} (w : ℕ) (e : P.N ≤ N) : (P.N + 4) * (2 ^ 44 + 2 ^ 19 * g + 2 ^ 7 * toll g (w + 2 ^ 24) + 2 ^ 15 * w) ≤
      (N + 4) * (2 ^ 44 + 2 ^ 19 * 2 ^ 20 + 2 ^ 7 * toll (2 ^ 20) (w + 2 ^ 24) + 2 ^ 15 * w) :=
    Nat.mul_le_mul (by omega) (by
      have : toll g (w + 2 ^ 24) ≤ toll (2 ^ 20) (w + 2 ^ 24) := Nat.mul_le_mul_right _ h
      omega)
  refine ⟨?_, ?_, fun e e' => ?_, fun e => ?_, fun κ S i φ => ?_⟩
  · have := a hN hΛ; have := d (2 ^ 33) hN; simp only [steps, toll] at *; omega
  · have := a hN hΛ; have := d (2 ^ 33) hN; simp only [steps, toll] at *; omega
  · have := a e e'; have := d (2 ^ 30) e; simp only [steps, toll] at *; omega
  · have := Nat.mul_le_mul (Nat.mul_le_mul e hN) hΛ; simp only [cellBits]; omega
  · have := size_weights (G := (P.B.inner κ S).on) (r := P.r) hk hΛ φ
    have a : (code κ).size ≤ 513 := Nilas.size_nat (k := 512) (κ.isLt.trans_le (by norm_num : 256 ^ 64 ≤ 2 ^ 512))
    have b : (code i).size ≤ 8 := Nilas.size_nat (k := 7) (i.isLt.trans_le hN)
    have s : (code S).size ≤ P.N * (2 + 1) + 1 := Nilas.size_fn fun i => Small.out _
    change Nat.size 5 + 1 + ((code κ).size + ((code S).size + (Nat.size 3 + 1 + ((code i).size + (code (Seeds.matrix (X := dealing (P.B.inner κ S).on P.r P.k) φ)).size + 1) + 1) + 1) + 1) + 1 ≤ _
    rw [show Nat.size 5 = 3 by decide, show Nat.size 3 = 2 by decide]; omega

/-! ## Codes -/
instance : Faithful (Name B) := ⟨fun x y e => by
  cases x <;> cases y <;> first | exact congrArg _ (code_inj (pair.inj e).2) | exact absurd (num.inj (pair.inj e).1) (by simp)⟩
theorem pk_inj {k k' : PK} (e : code k = code k') : k = k' := by
  have := code_inj (α := Rho × Mat × Vec 6 (Fin 1024)) e
  cases k; cases k'; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl, rfl⟩ := this; rfl
theorem turn_inj {κ} (x y : Turn G X) (hx : Seeds.Neat (x.move κ)) (hy : Seeds.Neat (y.move κ)) (e : code x = code y) : x = y := by
  have t (x : Turn G X) : (code x).fst = num x.ctorIdx := by cases x <;> rfl
  have h := num.inj ((t x).symm.trans (e ▸ t y))
  cases x <;> cases y <;> first | (simp [Turn.ctorIdx] at h; done) | skip
  · obtain ⟨e₁, e₂⟩ := pair.inj (pair.inj e).2
    obtain rfl := code_inj (α := Party G) e₁; exact congrArg _ (ask_inj _ _ hx hy e₂)
  · exact congrArg _ (code_inj (α := Party G) (pair.inj e).2)
  · exact congrArg _ (code_inj (α := Party G) (pair.inj e).2)
  · obtain ⟨e₁, e₂⟩ := pair.inj (pair.inj e).2
    obtain rfl := code_inj (α := Party G) e₁
    exact congrArg _ (Seeds.matrix_inj (code_inj (α := Lot G → (Fin 17 → Full.Mask X) × (Fin 17 → Full.Mask X) × (Fin (5 * 256) → Full.Mask X)) e₂))
theorem move_inj : Set.InjOn (code (α := Hashed.Move B X)) {y | Neat y} := fun x hx y hy e => by
  have t (x : Hashed.Move B X) : (code x).fst = num x.ctorIdx := by cases x <;> rfl
  have h := num.inj ((t x).symm.trans (e ▸ t y))
  cases x <;> cases y <;> first | (simp [Hashed.Move.ctorIdx] at h; done) | skip
  · exact congrArg _ (code_inj (α := Bytes) (pair.inj e).2)
  · have := code_inj (α := Label G × (Fin 17 → Fq)) (pair.inj e).2; exact congrArg₂ _ (Prod.mk.inj this).1 (Prod.mk.inj this).2
  · have := code_inj (α := Label G × (Fin 17 → Fq)) (pair.inj e).2; exact congrArg₂ _ (Prod.mk.inj this).1 (Prod.mk.inj this).2
  · exact congrArg _ (code_inj (α := Name B) (pair.inj e).2)
  · exact congrArg _ (code_inj (α := Start B) (pair.inj e).2)
  · obtain ⟨e₁, e⟩ := pair.inj (pair.inj e).2; obtain ⟨e₂, e₃⟩ := pair.inj e
    obtain rfl := code_inj (α := Fin G.U) e₁; obtain rfl := code_inj (α := Finset (Fin G.N)) e₂; exact congrArg _ (turn_inj _ _ hx hy e₃)
  · obtain ⟨e₁, e⟩ := pair.inj (pair.inj e).2; obtain ⟨e₂, e₃⟩ := pair.inj e
    obtain rfl := code_inj (α := Fin G.U) e₁; obtain rfl := code_inj (α := Party G) e₂; exact congrArg _ (pk_inj e₃)
  · obtain ⟨e₁, e⟩ := pair.inj (pair.inj e).2; obtain ⟨e₂, e⟩ := pair.inj e; obtain ⟨e₃, e₄⟩ := pair.inj e
    obtain rfl := code_inj (α := Fin B.n) e₁; obtain rfl := code_inj (α := Members B ⊕ Bytes) e₂; exact congrArg₂ _ (pk_inj e₃) (code_inj (α := Bytes) e₄)
  · have := code_inj (α := Fin B.n × Bytes) (pair.inj e).2; exact congrArg₂ _ (Prod.mk.inj this).1 (Prod.mk.inj this).2
instance [Data X.Bits] [Faithful X.Bits] [Data G.Γ.Sig] [Faithful G.Γ.Sig] : ∀ x : Full.Move G X, Faithful x.Reply
  | .base (.hash _) => inferInstanceAs (Faithful Out) | .base (.commit ..) => inferInstanceAs (Faithful (Dig × Cover G))
  | .base (.ask _ _ x) => by cases x <;> exact ⟨fun _ _ e => code_inj e⟩
  | .base (.sign ..) => inferInstanceAs (Faithful (Option G.Γ.Sig)) | .draw .. => inferInstanceAs (Faithful (X.Bits × (Fin 17 → Fq)))
  | .points .. | .seeds .. | .scores .. => ⟨fun _ _ e => code_inj e⟩
instance {r k} : Faithful (dealing G r k).Bits := inferInstanceAs (Faithful Blocks)
instance : ∀ x : Hashed.Move P.B P.X, Faithful x.Reply
  | .hash _ => inferInstanceAs (Faithful Out) | .commit .. => inferInstanceAs (Faithful (Dig × Cover P.G)) | .draw .. => inferInstanceAs (Faithful (Blocks × (Fin 17 → Fq)))
  | .name _ => inferInstanceAs (Faithful Dig) | .open _ => inferInstanceAs (Faithful Unit) | .turn κ _ t => inferInstanceAs (Faithful (Option (t.move κ).Reply))
  | .vouch .. | .other .. | .sign .. => inferInstanceAs (Faithful (Option Sig))
instance : Faithful (More G) := ⟨fun x y e => by
  rcases x with x | ⟨a, b⟩ <;> rcases y with y | ⟨c, d⟩
  · exact congrArg _ (code_inj (α := Side G) e)
  · cases x <;> exact absurd (num.inj (pair.inj e).1) (by simp)
  · cases y <;> exact absurd (num.inj (pair.inj e).1) (by simp)
  · have := code_inj (α := Label G × (Fin 17 → Fq)) (pair.inj e).2; exact congrArg₂ _ (Prod.mk.inj this).1 (Prod.mk.inj this).2⟩
instance : Faithful (Most P) := ⟨fun x y e => by
  have t (z : More P.inner.G) : ∃ j < 4, ∃ v, code z = pair (num j) v := by rcases z with (_ | _ | _) | _ <;> exact ⟨_, by simp, _, rfl⟩
  have no (z : More P.inner.G) {j v} (h : 4 ≤ j) : code z ≠ pair (num j) v := fun e => by
    obtain ⟨i, l, _, e'⟩ := t z; have := num.inj (pair.inj (e'.symm.trans e)).1; omega
  cases x <;> cases y <;> first
    | exact congrArg _ (code_inj (α := More P.inner.G) e) | exact absurd e (no _ (j := 4) le_rfl) | exact absurd e.symm (no _ (j := 4) le_rfl)
    | exact absurd e (no _ (j := 5) (by decide)) | exact absurd e.symm (no _ (j := 5) (by decide)) | exact absurd e (no _ (j := 6) (by decide)) | exact absurd e.symm (no _ (j := 6) (by decide))
    | (have h : (_ : ℕ) = _ := num.inj (pair.inj e).1; simp at h; done) | exact congrArg _ (code_inj (α := Name P.B) (pair.inj e).2)
    | (have := code_inj (α := Bool × Fin (2 ^ (512 - P.N))) (pair.inj e).2; exact congrArg₂ _ (Prod.mk.inj this).1 (Prod.mk.inj this).2)⟩
instance : ∀ z : More G, Faithful z.Ans := fun z => by rcases z with (_ | _ | _) | _ <;> exact ⟨fun _ _ e => code_inj e⟩
instance : ∀ z : Most P, Faithful z.Ans
  | .more z => inferInstanceAs (Faithful z.Ans) | .name _ => inferInstanceAs (Faithful Dig) | .first _ => inferInstanceAs (Faithful (Fin _)) | .pad .. => inferInstanceAs (Faithful (Bits P.G))
instance : ∀ z : Most P, Countable z.Ans := fun | .more z => inferInstanceAs (Countable z.Ans) | .name _ | .first _ | .pad .. => inferInstance
instance : ∀ z : Most P, Nonempty z.Ans := fun | .more z => inferInstanceAs (Nonempty z.Ans) | .name _ | .first _ | .pad .. => inferInstance
theorem forgery_inj : Injective (code (α := Hashed.Forgery P.B)) := fun f f' e => by
  obtain ⟨e₁, e⟩ := pair.inj e; obtain ⟨e₂, e⟩ := pair.inj e; obtain ⟨e₃, e⟩ := pair.inj e; obtain ⟨e₄, e⟩ := pair.inj e; obtain ⟨e₅, e⟩ := pair.inj e; obtain ⟨e₆, e₇⟩ := pair.inj e
  have a₁ := code_inj (α := Members P.B) e₁; have a₂ := code_inj (α := Bytes) e₂; have a₃ := pk_inj e₃
  have a₄ := DFunLike.coe_injective (code_inj (α := Fin P.G.D → Party P.G) e₄); have a₅ := code_inj (α := Fin P.G.D → Sig) e₅
  have a₆ := code_inj (α := Bytes) e₆; have a₇ := code_inj (α := List Sig) e₇
  cases f; cases f'; subst a₁ a₂ a₃ a₄ a₅ a₆ a₇; rfl
theorem given_size (i : (Rho × Mat) × (Fin P.B.n → P.G.Γ.PK)) : (code i).size ≤ roomy P := by
  have := size_seed i.1; have : (code (α := Fin P.size → Instance) i.2).size ≤ P.size * (2 ^ 18 + 1) + 1 := Nilas.size_fn fun i => size_instance _
  have : 1 * 2 ≤ (P.N + 1) * (P.Λ + 2) := Nat.mul_le_mul (by omega) (by omega)
  change (code i.1).size + (code (α := Fin P.size → Instance) i.2).size + 1 ≤ ((P.N + 1) * (P.Λ + 2) + 2 * P.size + 1) * 2 ^ 18; omega
theorem plain_fits [h : Sound P] : ∀ (x : Bytes ⊕ Most P) (r : Plain P x), (code r).size ≤ 2 ^ 21
  | .inl _, r => (out_size r).le.trans (by decide) | .inr (.more (.side (.cm ..))), r | .inr (.name _), r => (Nilas.dig_size r).trans (by decide)
  | .inr (.more (.side (.pad ..))), r => (cover_size (F := P.form) r).trans (by decide) | .inr (.more (.draw ..)), r => (Seeds.size_blocks r).trans (by decide)
  | .inr (.more (.side (.g ..))), r => by
    have := Nilas.dig_size r.1; have := cover_size (F := P.form) r.2; change (code r.1).size + (code r.2).size + 1 ≤ _; omega
  | .inr (.first _), r => (Nilas.size_nat (k := 512) (r.isLt.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le ..)))).trans (by decide)
  | .inr (.pad ..), r => (Nilas.size_fn (f := r) (b := 2) fun i => Nilas.size_nat (k := 1) (ZMod.val_lt (r i))).trans (by
    have : P.N ≤ 128 := h.out.1.2.2.1
    change P.N * 3 + 1 ≤ 2 ^ 21; omega)
theorem codes_claim : Codes := fun P ok => by
  have : Sound P := ⟨ok⟩
  refine ⟨move_inj, fun _ => Faithful.inj, forgery_inj, Faithful.inj, ?_, given_size, plain_fits⟩
  rintro ((x | x) | x) <;> exact fun _ _ e => code_inj e
theorem forgers_claim : Forgers := fun P B => (euf_sorted P.L B).trans (congrArg _ (funext fun pk => congrArg (fun f => aside Most.law ((B pk).via f))
  (funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl)))
theorem lifts_claim : Lifts := fun P Q' I' α' R' _ _ _ _ _ M A more o m ok g T j q d h i hg hi hA hM => Seeds.lifts_at hg hi hA hM.1 hM.2
end Cost.Range.Lists
