import QuantumEngine.HistoryReading
/-! Any program followed by a classical replay: the log is true and the flags are kept. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical Matrix
variable {W X Y Pt Val T : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] [Fintype T]
/-- m ⊗ 1. -/
def lft (m : Matrix W W ℂ) : Matrix (W × T) (W × T) ℂ := Matrix.of fun a a' => if a.2 = a'.2 then m a.1 a'.1 else 0
theorem lft_uni {m : Matrix W W ℂ} (h : UniM m) : UniM (lft (T := T) m) := by
  have a : (lft (T := T) m)ᴴ * lft m = 1 := by
    ext ⟨w, t⟩ ⟨w', t'⟩
    have := congrFun (congrFun h.1 w) w'
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at this
    by_cases c : t = t'
    · subst c; simpa [lft, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, apply_ite] using this
    · simp [lft, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, c, Ne.symm c]
  have b : lft (T := T) m * (lft m)ᴴ = 1 := mul_eq_one_comm.1 a
  exact ⟨by convert a, by convert b⟩
theorem qm_lft {Z V : Type} (ad : W → Z) (n : V → Matrix W W ℂ) (f : Z → V) :
    qm (fun a : W × T => ad a.1) (fun v => lft (n v)) f = lft (qm ad n f) := by
  ext a a'; simp only [qm, lft, Matrix.of_apply]; split_ifs <;> rfl
/-- The vector c on the graph of τ. -/
def gr (c : W → ℂ) (τ : W → T) (a : W × T) : ℂ := if a.2 = τ a.1 then c a.1 else 0
theorem lft_gr (m : Matrix W W ℂ) (c : W → ℂ) (t : T) : (lft m).mulVec (gr c fun _ => t) = gr (m.mulVec c) fun _ => t := by
  funext a; by_cases e : a.2 = t <;> simp [lft, gr, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, e]
theorem pm_gr (ρ : W × T → T) (c : W → ℂ) (τ : W → T) :
    (pm fun a => (a.1, ρ a)).mulVec (gr c τ) = gr c fun w => ρ (w, τ w) := by
  funext a; simp [pm, gr, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Prod.ext_iff, ite_and]
theorem pm_ne {σ : W → W} {w w' : W} (h : pm σ w w' ≠ 0) : w = σ w' := by by_contra c; exact h (if_neg c)
/-- Answers to m coin and m name queries. -/
abbrev Tape (Y Val : Type) (m : ℕ) := (Fin m → Option Val) × (Fin m → Option Y)
def wr {α : Type} [DecidableEq α] {m : ℕ} (s : ℕ) (v : Option α) (f : Fin m → Option α) : Fin m → Option α :=
  fun i => if i = s then Equiv.swap none v (f i) else f i
def cutT {α : Type} {m : ℕ} (s : ℕ) (f : Fin m → Option α) : Fin m → Option α := fun i => if i < s then f i else none
theorem wr_inj {α : Type} [DecidableEq α] {m : ℕ} (s : ℕ) (v : Option α) : Function.Injective (wr (m := m) s v) :=
  Function.LeftInverse.injective (g := wr s v) fun f => funext fun i => by unfold wr; split_ifs <;> simp
theorem cut_wr {α : Type} [DecidableEq α] {m s s' : ℕ} (h : s ≤ s') (v : Option α) (f : Fin m → Option α) :
    cutT s (wr s' v f) = cutT s f := funext fun i => by
  unfold cutT wr; split_ifs <;> first | rfl | omega
/-- A classical algorithm: the addresses of step s read W and the answers so far. -/
structure Replay (W X Y Pt Val : Type) where
  m : ℕ
  ca : ℕ → W → Tape Y Val m → Pt
  na : ℕ → W → Tape Y Val m → X
namespace Replay
variable (R : Replay W X Y Pt Val) (𝒯 : Two W X Y Pt Val)
def cad (s : ℕ) (a : W × Tape Y Val R.m) : Pt := R.ca s a.1 (cutT s a.2.1, cutT s a.2.2)
def nad (s : ℕ) (a : W × Tape Y Val R.m) : X := R.na s a.1 (cutT (s + 1) a.2.1, cutT s a.2.2)
abbrev σc (s : ℕ) (v : Val) (a : W × Tape Y Val R.m) : W × Tape Y Val R.m := (a.1, wr s (some v) a.2.1, a.2.2)
abbrev σn (s : ℕ) (y : Option Y) (a : W × Tape Y Val R.m) : W × Tape Y Val R.m := (a.1, a.2.1, wr s y a.2.2)
theorem cad_c {s s' : ℕ} (h : s ≤ s') (v a) : R.cad s (R.σc s' v a) = R.cad s a := by simp only [cad, cut_wr h]
theorem cad_n {s s' : ℕ} (h : s ≤ s') (v a) : R.cad s (R.σn s' v a) = R.cad s a := by simp only [cad, cut_wr h]
theorem nad_c {s s' : ℕ} (h : s < s') (v a) : R.nad s (R.σc s' v a) = R.nad s a := by simp only [nad, cut_wr (s := s + 1) h]
theorem nad_n {s s' : ℕ} (h : s ≤ s') (v a) : R.nad s (R.σn s' v a) = R.nad s a := by simp only [nad, cut_wr h]
/-- Run 𝒯, then R. -/
def after : Two (W × Tape Y Val R.m) X Y Pt Val where
  q := 𝒯.q + R.m
  v t := if t ≤ 𝒯.q then lft (𝒯.v t) else pm fun a => (a.1, a.2)
  asks t a := if t < 𝒯.q then 𝒯.asks t a.1 else {R.cad (t - 𝒯.q) a}
  o t g := if t < 𝒯.q then lft (𝒯.o t g) else qm (R.cad (t - 𝒯.q)) (fun v => pm (R.σc (t - 𝒯.q) v)) g
  loc t g z y a a' h := by
    split_ifs at h ⊢
    · exact congrArg (fun m => lft (fun _ _ => m) a a') (𝒯.loc t g z y _ _ h)
    · exact qm_loc _ _ g z y a a' h
  nad t := if t < 𝒯.q then fun a => 𝒯.nad t a.1 else R.nad (t - 𝒯.q)
  n t := if t < 𝒯.q then fun y => lft (𝒯.n t y) else fun y => pm (R.σn (t - 𝒯.q) y)
  uv t := by split_ifs; exacts [lft_uni (𝒯.uv t), pm_uni Function.injective_id]
  uo t g := by
    split_ifs
    exacts [lft_uni (𝒯.uo t g), qm_uni _ (fun v => Function.injective_id.prodMap ((wr_inj _ _).prodMap Function.injective_id))
      (R.cad_c le_rfl) g]
  un t D := by
    split_ifs
    exacts [by rw [qm_lft]; exact lft_uni (𝒯.un t D), qm_uni _ (fun v => Function.injective_id.prodMap
      (Function.injective_id.prodMap (wr_inj _ _))) (R.nad_n le_rfl) D]
  i := gr 𝒯.i fun _ => (fun _ => none, fun _ => none)
  unit := by rw [Fintype.sum_prod_type, ← 𝒯.unit]; simp [gr, apply_ite]
/-- The tape after s steps. -/
def tape (D : DB X Y) (g : Pt → Val) (w : W) : ℕ → Tape Y Val R.m
  | 0 => (fun _ => none, fun _ => none)
  | s + 1 => (R.σn s (D (R.nad s (R.σc s (g (R.cad s (w, tape D g w s))) (w, tape D g w s))))
      (R.σc s (g (R.cad s (w, tape D g w s))) (w, tape D g w s))).2
theorem vec_eq (D : DB X Y) (g : Pt → Val) (s : ℕ) :
    (R.after 𝒯).vec D g (𝒯.q + s) = gr (𝒯.vec D g 𝒯.q) fun w => R.tape D g w s := by
  have a : ∀ t ≤ 𝒯.q, (R.after 𝒯).vec D g t = gr (𝒯.vec D g t) fun _ => (fun _ => none, fun _ => none) := fun t ht => by
    induction t with
    | zero => simp only [Two.vec, after, if_pos ht, lft_gr]
    | succ t ih =>
      rw [Two.vec, ih (by omega)]
      simp only [after, if_pos ht, if_pos (show t < 𝒯.q from ht), qm_lft, lft_gr, Two.vec]
  induction s with
  | zero => exact a _ le_rfl
  | succ s ih =>
    rw [← Nat.add_assoc, Two.vec, ih]
    simp only [after, if_neg (show ¬ 𝒯.q + s + 1 ≤ 𝒯.q by omega), if_neg (show ¬ 𝒯.q + s < 𝒯.q by omega), Nat.add_sub_cancel_left,
      qm_pm _ (R.cad_c le_rfl), qm_pm _ (R.nad_n le_rfl), pm_gr]
    rfl
theorem tape_spec (D : DB X Y) (g : Pt → Val) (w : W) (s : ℕ) (i : Fin R.m) :
    (R.tape D g w s).1 i = (if i < s then some (g (R.cad i (w, R.tape D g w s))) else none) ∧
    (R.tape D g w s).2 i = if i < s then D (R.nad i (w, R.tape D g w s)) else none := by
  induction s with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih =>
    rw [tape]
    generalize R.tape D g w s = τ at *
    by_cases c : i.1 < s + 1
    · rw [if_pos c, if_pos c]
      erw [R.cad_n (Nat.lt_succ_iff.1 c) _ (R.σc s _ (w, τ)), R.nad_n (Nat.lt_succ_iff.1 c) _ (R.σc s _ (w, τ)),
        R.cad_c (Nat.lt_succ_iff.1 c)]
      by_cases e : i.1 = s
      · subst e; simp [wr, ih.1, ih.2]
      · have l : i.1 < s := by omega
        rw [R.nad_c l]; simp [wr, e, ih.1, ih.2, l]
    · simp [wr, c, ih.1, ih.2, show i.1 ≠ s by omega, show ¬ i.1 < s by omega]
/-- The final tape, and the log of the replay. -/
def run (H : X → Y) (g : Pt → Val) (w : W) : Tape Y Val R.m := R.tape (fun x => some (H x)) g w R.m
def log (a : W × Tape Y Val R.m) : DB X Y := fun x => if h : ∃ s : Fin R.m, R.nad s a = x then a.2.2 h.choose else none
theorem real_eq (H : X → Y) (g : Pt → Val) : (R.after 𝒯).real H g = gr (𝒯.real H g) (R.run H g) := R.vec_eq 𝒯 _ g _
theorem run_spec (H : X → Y) (g : Pt → Val) (w : W) (i : Fin R.m) :
    (R.run H g w).1 i = some (g (R.cad i (w, R.run H g w))) ∧ (R.run H g w).2 i = some (H (R.nad i (w, R.run H g w))) := by
  simpa only [if_pos i.2, run] using R.tape_spec (fun x => some (H x)) g w R.m i
theorem log_run (H : X → Y) (g : Pt → Val) (w : W) (x : X) :
    R.log (w, R.run H g w) x = if ∃ s : Fin R.m, R.nad s (w, R.run H g w) = x then some (H x) else none := by
  unfold log; split_ifs with h
  exacts [(R.run_spec H g w _).2.trans (by rw [h.choose_spec]), rfl]
theorem supp {H g a} (h : (R.after 𝒯).real H g a ≠ 0) : a.2 = R.run H g a.1 ∧ 𝒯.real H g a.1 ≠ 0 := by
  rw [real_eq, gr] at h; split_ifs at h with c; exacts [⟨c, h⟩, absurd rfl h]
theorem true' : (R.after 𝒯).True' R.log := fun H g ⟨w, τ⟩ h x y e => by
  obtain rfl : τ = R.run H g w := (R.supp 𝒯 h).1
  rw [log_run] at e; split_ifs at e; exact Option.some.inj e
theorem log_len (a) : (univ.filter fun x => R.log a x ≠ none).card ≤ R.m :=
  (card_le_card (t := univ.image fun s : Fin R.m => R.nad s a) fun x hx => by
    by_contra c; exact (mem_filter.1 hx).2 (dif_neg fun ⟨s, e⟩ => c (mem_image.2 ⟨s, mem_univ _, e⟩))).trans
    (card_image_le.trans (by simp))
theorem pr_eq (p : W × Tape Y Val R.m → (Pt → Val) → Prop) : (R.after 𝒯).Pr p = (∑ H : X → Y, ∑ g, ∑ w,
    if p (w, R.run H g w) g then ‖𝒯.real H g w‖ ^ 2 else 0) / (Fintype.card (X → Y) * Fintype.card (Pt → Val)) := by
  simp only [Two.Pr, real_eq]
  congr 1
  refine sum_congr rfl fun H _ => sum_congr rfl fun g _ => (Fintype.sum_prod_type _).trans (sum_congr rfl fun w _ => ?_)
  rw [sum_eq_single (R.run H g w) (fun τ _ ne => by simp [gr, ne]) (by simp)]
  simp [gr]
variable {𝒯} {d : ℕ} (f : 𝒯.Fl d)
theorem lft_ne {m : Matrix W W ℂ} {a a' : W × T} (h : lft m a a' ≠ 0) : m a.1 a'.1 ≠ 0 := fun z => h (by simp [lft, z])
/-- The flags of 𝒯, then set flags. -/
def fl : (R.after 𝒯).Fl d where
  cl t a := if t < 𝒯.q then f.cl t a.1 else some {R.cad (t - 𝒯.q) a}
  ko i t h _ g a a' ne := by
    simp only [after] at ne
    split_ifs at ne ⊢ with c e e
    exacts [f.ko i t h e g _ _ (lft_ne ne), by rw [qm_pm _ (R.cad_c le_rfl)] at ne; rw [pm_ne ne], by omega,
      by rw [qm_pm _ (R.cad_c le_rfl)] at ne; rw [pm_ne ne, R.cad_c (by omega)]]
  kn i t h _ D a a' ne := by
    simp only [after] at ne
    split_ifs at ne ⊢ with c e e
    exacts [by rw [qm_lft] at ne; exact f.kn i t h e D _ _ (lft_ne ne),
      by rw [qm_pm _ (R.nad_n le_rfl)] at ne; rw [pm_ne ne], by omega,
      by rw [qm_pm _ (R.nad_n le_rfl)] at ne; rw [pm_ne ne, R.cad_n (by omega)]]
  kv i t h _ a a' ne := by
    simp only [after] at ne
    split_ifs at ne ⊢ with c e e
    exacts [f.kv i t h e _ _ (lft_ne ne), by rw [pm_ne ne], by omega, by rw [pm_ne ne]]
  unset H g a n := le_trans (card_le_card fun t ht => by
    have := (mem_filter.1 ht).2
    split_ifs at this with c
    exact mem_filter.2 ⟨mem_range.2 c, this⟩) (f.unset H g a.1 (R.supp 𝒯 n).2)
variable {f} in
theorem bud {𝒵 : Finset Pt} {q qc Q : ℕ} (B : f.Bud 𝒵 q qc Q) : (R.fl f).Bud 𝒵 q (qc + R.m) (Q + R.m) where
  use z hz t a s e := by
    simp only [fl, after] at e ⊢
    split_ifs at e ⊢
    exacts [B.use z hz t _ s e, by rw [Option.some.inj e]]
  wd := by
    obtain ⟨wd, w1, w2, w3⟩ := B.wd
    refine ⟨fun t => if t < 𝒯.q then wd t else 1, fun t a => ?_, ?_, fun H g a n => le_trans ?_ (w3 H g a.1 (R.supp 𝒯 n).2)⟩
    · simp only [after]; split_ifs
      exacts [w1 _ _, (card_le_card inter_subset_right).trans (card_singleton _).le]
    · rw [show (R.after 𝒯).q = 𝒯.q + R.m from rfl, sum_range_add, sum_congr rfl fun t ht => if_pos (mem_range.1 ht)]
      simpa using w2
    · have s : ∀ t ∈ (range (R.after 𝒯).q).filter fun t => (R.fl f).cl t a = none, t < 𝒯.q ∧ f.cl t a.1 = none := fun t ht => by
        have := (mem_filter.1 ht).2
        simp only [fl] at this
        split_ifs at this with c
        exact ⟨c, this⟩
      rw [sum_congr rfl fun t ht => if_pos (s t ht).1]
      exact sum_le_sum_of_subset fun t ht => mem_filter.2 ⟨mem_range.2 (s t ht).1, (s t ht).2⟩
  few H g a n := by
    refine le_trans (card_le_card fun z hz => ?_) ((card_union_le _ ((range R.m).image fun s => R.cad s a)).trans
      (add_le_add (B.few H g a.1 (R.supp 𝒯 n).2) (card_image_le.trans (card_range _).le)))
    obtain ⟨z1, t, ht, s, e, k⟩ := (@mem_filter _ _ (_) _ _).1 hz
    simp only [fl, after] at e ht
    split_ifs at e with c
    · exact mem_union_left _ ((@mem_filter _ _ (_) _ _).2 ⟨z1, t, c, s, e, k⟩)
    · obtain rfl := Option.some.inj e
      exact mem_union_right _ (mem_image.2 ⟨t - 𝒯.q, mem_range.2 (by omega), (mem_singleton.1 k).symm⟩)
end Replay
/-- The program that does nothing; R.after (idle x) is the classical program R. -/
def idle (x : X) : Two Unit X Y Pt Val :=
  ⟨0, fun _ => pm fun w => w, fun _ _ => ∅, fun _ _ => pm fun w => w, fun _ _ _ _ _ _ _ => rfl, fun _ _ => x,
    fun _ _ => pm fun w => w, fun _ => pm_uni Function.injective_id, fun _ _ => pm_uni Function.injective_id,
    fun _ D => qm_uni _ (σ := fun _ w => w) (fun _ => Function.injective_id) (fun _ _ => rfl) D, fun _ => 1, by simp⟩
theorem idle_pr (x : X) (R : Replay Unit X Y Pt Val) (p : Unit × Tape Y Val R.m → (Pt → Val) → Prop) :
    (R.after (idle x)).Pr p = (∑ H : X → Y, ∑ g, if p ((), R.run H g ()) g then 1 else 0)
      / (Fintype.card (X → Y) * Fintype.card (Pt → Val)) := by
  rw [Replay.pr_eq]; simp only [Fintype.sum_unique]; simp [Two.real, Two.vec, idle, pm, Matrix.mulVec, dotProduct]

end QueryEngine
