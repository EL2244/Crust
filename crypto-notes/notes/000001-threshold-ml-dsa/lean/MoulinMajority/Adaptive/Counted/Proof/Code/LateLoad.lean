-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.LateLoad`.
import MoulinMajority.Adaptive.Counted.Proof.Code.LateAsk
import MoulinMajority.Adaptive.Counted.Proof.Code.LatePure
open Common Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}
variable {t : Task G} {i : Party G} {o : OutputShares}

theorem narrowed (hn : n ≤ 6) {x : Vec n Fq} (h : Ev E v x (table fq) c m) :
    Ev E v x vecQ (.comp (narrowQ n hn).code c) (m + 2 ^ 19 + 1) := h.comp ((narrowQ n hn).spec E x)
theorem halves_made : Made (2 ^ 10) fun c => ∀ E (x : ℕ → Fp) w,
    _root_.Cost.both cellsP any (x, ()) w →
    Ev E w (both x) (_root_.Cost.both cellsP cellsP) c (2 ^ 22) := by
  apply Exists.intro
  refine ⟨fun E x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · unfold both
      exact ev_pair (tight Tab.out) (tight Tab.out)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem nought_made : Made (2 ^ 10) fun c => ∀ E w, Ev E w (0 : Pair) (ints 72) c (2 ^ 20) :=
  ⟨_, fun E w => Ev.le (ev_pair (x := fun _ : Fin (5 * 256) => (0 : ℤ)) (y := fun _ : Fin (6 * 256) => (0 : ℤ)) (wider Tab.out) (wider Tab.out))
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem shown_made : Made (2 ^ 14) fun c => ∀ E (r : Row) (A : Mat) (y : Vals) (τ : ℕ) (x : ℕ → Fp) w,
    _root_.Cost.both row (_root_.Cost.both matrix (_root_.Cost.both vals (_root_.Cost.both (sized 7) (_root_.Cost.both vecP any)))) (r, A, y, τ, x, ()) w →
    Ev E w (fun k => (y (1536 * τ + k)).2 + Common.image A (residue r (both x) 0) k : Vec 6 Fq) vecQ c (2 ^ 34) := by
  apply Exists.intro
  refine ⟨fun E r A y τ x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    apply Ev.le
    · apply evHave (calls (halves_made.spec E x)); intro _
      apply evHave (nought_made.spec E w); intro _
      apply evHave (calls (residue_made.spec E r (both x) 0)); intro g
      have g1 : Ev E w (Common.image A (residue r (both x) 0)) (vec 6) _ _ := Ev.want
      apply narrowed (n := 6) le_rfl
      apply g1.keep; intro u p
      generalize Common.image A (residue r (both x) 0) = s at p
      have : Has _ s u := ⟨p⟩
      exact tight Tab.out
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem batch_made : Made (2 ^ 15) fun c => ∀ E (r : Row) (A : Mat) (y : Vals) (f : ℕ → Option (ℕ → Fp)), (∀ τ, 32 ≤ τ → f τ = none) → ∀ w,
    _root_.Cost.both row (_root_.Cost.both matrix (_root_.Cost.both vals (_root_.Cost.both (table (maybe vecP)) any))) (r, A, y, f, ()) w →
    Ev E w (fun τ => (f τ).map fun x => (fun k => (y (1536 * τ + k)).2 + Common.image A (residue r (both x) 0) k : Vec 6 Fq)) (table (maybe vecQ)) c (2 ^ 40) := by
  apply Exists.intro
  refine ⟨fun E r A y f e w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; dsimp only at h0 h1 h2 h3
    apply Ev.le
    · apply ev_table (N := 32) (n := 32) Ev.want
      · intro τ _
        have g0 : Ev E (pair w τ.w) τ.a (sized 7) .snd 1 := ev_snd (Sub.out _ _ τ.ok)
        apply Ev.caseOption (o := f τ.a) (r := vecP)
          (fun s => s.map fun x => (fun k => (y (1536 * τ.a + k)).2 + Common.image A (residue r (both x) 0) k : Vec 6 Fq)) Ev.want evNone
        intro z
        have g1 := g0.inRound (s := z.w)
        exact (calls (shown_made.spec E r A y τ.a z.a)).tag 1 fun _ u => ⟨rfl, u⟩
      · intro τ l; rw [e τ l]; rfl
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem firsts_made : Made (2 ^ 10) fun c => ∀ E (x : Vals) w,
    _root_.Cost.both vals any (x, ()) w →
    Ev E w (fun k => (x k).1) vecP c (2 ^ 30) := by
  apply Exists.intro
  refine ⟨fun E x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · have e : ∀ i, long ≤ i → x i = 0 := h.1.2
      exact (ev_table_fits (r := fp) (N := long) (n := long) (hk := ⟨show wd long ≤ 24 by decide +kernel⟩) (ev_upto (by decide))
        (fun _ _ => Ev.want) fun j l => by rw [e j l]; exact Blank.out (x := (0 : Fp))).as fun _ u => ⟨u.1, u.2.trans (by decide +kernel)⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem masked_made : Made (2 ^ 12) fun c => ∀ E (o : OutputShares) w,
    _root_.Cost.both keep any (o, ()) w →
    Ev E w (cut (2816, 0) (o .key - o .keyMask)) vals c (2 ^ 28) := by
  apply Exists.intro
  refine ⟨fun E o  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · exact ev_valsTo 2816 (fun _ => ev_cell) fun _ l => cut_zero l (Nat.zero_le _)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem ev_pool {key : KeyInfo} {A : Mat} {x : ℕ → Fp} {f : ℕ → Option (Vec 6 Fq)} {c₁ c₂ c₃ c₄ : Code} {m₁ m₂ m₃ m₄ : ℕ}
    (h₁ : Ev E v key record c₁ m₁) (h₂ : Ev E v A matrix c₂ m₂) (h₃ : Ev E v x vecP c₃ m₃) (h₄ : Ev E v f (table (maybe vecQ)) c₄ m₄)
    (e : ∀ τ, 32 ≤ τ → f τ = none) :
    Ev E v (⟨key, A, x, f⟩ : ReadyBatch) pool (.pair c₁ (.pair c₂ (.pair c₃ (.pair c₄ (.num 0))))) (m₁ + m₂ + m₃ + m₄ + 5) :=
  ((h₁.two (h₂.two (h₃.two (h₄.two evEnd)))).as (by
    rintro _ ⟨_, _, rfl, g₁, _, _, rfl, g₂, _, _, rfl, g₃, _, _, rfl, g₄, rfl⟩
    exact ⟨_, _, _, _, rfl, g₁, g₂, g₃, g₄, e⟩)).le (by omega)
theorem loading_made (k : Kit G) : Made (2 ^ 20) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Fp)), t.Ok → (∀ τ, 32 ≤ τ → told τ = none) → ∀ w,
    _root_.Cost.both seen (_root_.Cost.both keep (_root_.Cost.both record (_root_.Cost.both vals (_root_.Cost.both (table (maybe vecP)) any)))) (see t i, o, key, word, told, ()) w →
    PlaysLate β E t o w (openMaskedKey t i key word told) pool c (412 * 2 ^ 38 + 768 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o key word told ht e w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    simp only [openMaskedKey, rounded, zero_add]
    apply Plays.le
    · apply playThen
      · apply playHave (ev_counts 2816 0); intro _
        apply playHave (calls (masked_made.spec E o)); intro _
        exact playOn ((spread_made k).spec E β π t i o (2816, 0) (fun o => o .key - o .keyMask) 0 .other ht fun _ _ => rfl)
      intro d
      apply playAsk (ask_matrix (ev_rho Ev.want)); intro z
      apply playOnce (got_matrix z key.rho); intro A _
      exact Plays.done (ev_pool Ev.want Ev.want (calls (firsts_made.spec E d.a.1)) (calls (batch_made.spec E t.row _ word told e))
        fun τ l => by rw [e τ l]; rfl)
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Late
