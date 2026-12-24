import Common.Hops.Statement.Layers
import Cost.Proof.Sim
import Cost.Proof.Table
import Quantum.Proof.BaseServe
open Common
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost
open Classical Common Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {I Q α β γ I' Q' α' I'' Q'' α'' Z Z₀ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {V₀ : Z₀ → Type} {δ δ' : ℝ≥0∞} {E : Library}

def Port.join' (J : Port (Q ⊕ Z₀) (Two R V₀)) (J' : Port (Q' ⊕ Z) (Two R' V)) : Port (Q' ⊕ Z₀ ⊕ Z) (Two R' (Two V₀ V)) where
  call | .inl x => J'.call (.inl x) | .inr (.inl z) => J.call (.inr z) | .inr (.inr z) => J'.call (.inr z)
  reply | .inl x => J'.reply (.inl x) | .inr (.inl z) => J.reply (.inr z) | .inr (.inr z) => J'.reply (.inr z)
  fee | .inl x => J'.fee (.inl x) | .inr (.inl z) => J.fee (.inr z) | .inr (.inr z) => J'.fee (.inr z)
theorem alike_right' {p p' : Prog (Q ⊕ Z) (Two R V) β} (h : Alike p p') :
    Alike (right (V₀ := V₀) p) (right p') := by
  induction h with
  | ret a => exact .refl _
  | @ask x _ _ _ ih => cases x <;> exact .ask _ ih
  | map q f _ ih => exact .map q f ih
  | sure b k => exact .sure b _
  | split q f k => exact .split q f _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
theorem Covers.lower' {p p' : Prog (Q ⊕ Z) (Two R V) β} (h : Covers p p') : Covers (Common.right (V₀ := V₀) p) (Common.right p') := by
  induction h with
  | ret a => exact .refl _
  | @ask x _ _ _ ih => cases x <;> exact .ask _ ih
  | left b _ ih => exact .left b ih
  | right _ ih => exact .right ih
theorem Sim.lower' (J : Port (Q ⊕ Z₀) (Two R V₀)) {J' : Port (Q' ⊕ Z) (Two R' V)} {P : β → γ → ℕ → Prop} {p} {m : Run γ}
    (h : Sim δ J' P p m) : Sim δ (J.join' J') P (Common.right p) m := by
  induction h with
  | ret h => exact .ret h
  | @ask _ x _ _ _ hc _ ih => cases x <;> exact .ask hc ih
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_right' h.1, h.2.lower'⟩ h' ih

structure Cert' (E : Library) (δ : ℝ≥0∞) (M : Reduction) (o : Q → Bool) (L : Layer I R α I' R' α')
    (U : Port Q R) (J : Port (Q' ⊕ L.Z) (Two R' L.V)) (S : ℕ → Rep L.σ) (rI : Rep I) (rα : Rep α) (rI' : Rep I')
    (rα' : Rep α') (start : ℕ) (out : α → ℕ) (next : α' → ℕ) : Prop where
  first : ∀ i w, rI' i w → Sim δ J (fun y (z : Val × ℕ) g => rI y.1 z.1.fst ∧ ∃ k, S k y.2 z.1.snd ∧ z.2 + g + k ≤ start)
    (L.first i) (run E M.first w)
  ans : ∀ x v s t k, o x → U.call x (.inl v) → S k s t → Sim 0 J
    (fun y (z : Val × ℕ) g => U.reply x y.1 z.1 ∧ y.2 = s ∧ z.2 + g ≤ U.fee x) (L.host x s) (run E M.ans (pair v t))
  host : ∀ x v s t k, ¬ o x → U.call x (.inl v) → S k s t → Sim δ J (fun y (z : Val × ℕ) g => U.reply x y.1 z.1.fst ∧
    ∃ k', S k' y.2 z.1.snd ∧ z.2 + g + k' ≤ U.fee x + k) (L.host x s) (run E M.host (pair v t))
  last : ∀ a w s t k, rα a w → S k s t → Sim δ J (fun b (z : Val × ℕ) g => rα' b z.1 ∧ z.2 + g + next b ≤ out a + k)
    (L.last a s) (run E M.last (pair w t))
structure Fits' (E : Library) (J : Port (Q ⊕ Z) (Two R V)) (U : Port Q R) (o : Q → Bool) (mark : Code) (m : ℕ) : Prop where
  below : ∀ x u, J.call (.inl x) u → ∃ v, u = .inl v ∧ U.call x u ∧ U.fee x + m + 6 ≤ J.fee (.inl x) ∧
    (∀ r w, U.reply x r w → J.reply (.inl x) r w) ∧ ∃ j ≤ m, run E mark v = pure (code (o x), j)
  own : ∀ z u, J.call (.inr z) u → ∃ y, u = .inr y
def handler' (M : Reduction) (mark : Code) : Code := .ite (.comp mark .fst) (.pair M.ans .snd) M.host
abbrev prep' : Code := .pair (.pair .fst (.comp .fst .snd)) (.comp .snd .snd)
abbrev tidy' : Code := .pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)
def Reduction.comp' (M M' : Reduction) (mark a : Code) : Reduction where
  first := .comp tidy' (.comp (.serve M.first (handler' M' mark)) M'.first)
  ans := a
  host := .comp tidy' (.comp (.serve M.host (handler' M' mark)) prep')
  last := .comp M'.last (.comp (.serve M.last (handler' M' mark)) prep')
variable {M M' : Reduction} {mark : Code} {m : ℕ} {o : Q → Bool} {o' : Q' → Bool}
  {L' : Layer I' R' α' I'' R'' α''} {U' : Port Q' R'} {J' : Port (Q'' ⊕ L'.Z) (Two R'' L'.V)} {S' : ℕ → Rep L'.σ}
  {rI' : Rep I'} {rα' : Rep α'} {rI'' : Rep I''} {rα'' : Rep α''} {start' : ℕ} {out' : α' → ℕ} {next : α'' → ℕ}
theorem Cert'.hosts (C : Cert' E δ M' o' L' U' J' S' rI' rα' rI'' rα'' start' out' next) {J : Port (Q' ⊕ Z₀) (Two R' V₀)}
    (F : Fits' E J U' o' mark m) : Hosts E δ J (J.join' J') S' (L'.inner V₀) (handler' M' mark) where
  call
    | .inr z, v, s, t, k, hc, hS => by obtain ⟨y, h⟩ := F.own z _ hc; cases h
    | .inl x, v, s, t, k, hc, hS => by
      obtain ⟨_, ⟨⟩, h1, h2, h3, j, hj, h4⟩ := F.below x _ hc
      simp only [handler', run]
      change Sim _ _ _ _ (Prog.bind (Prog.bind (run E mark v) _) _)
      rw [h4]
      change Sim _ _ _ _ (Prog.bind (if code (o' x) = num 0 then _ else _) _)
      cases hx : o' x
      · rw [if_pos (show code false = num 0 from rfl)]
        refine ((C.host x v s t k (by simp [hx]) h1 hS).lower' J).right _ ?_
        rintro y z g ⟨h5, k', h6, h7⟩
        exact ⟨h3 _ _ h5, k', h6, by simp only; omega⟩
      · rw [if_neg (by simp [code])]
        refine (((Sim.port (J₂ := J') zero_le (fun _ _ h => ⟨h, rfl, fun _ _ => id⟩) (C.ans x v s t k hx h1 hS)).lower' J).right' _).right _ ?_
        rintro y _ g ⟨z, ⟨h5, h6, h7⟩, rfl⟩
        exact ⟨h3 _ _ h5, k, h6 ▸ hS, by simp only; omega⟩
  pass
    | .inl x, z, s, hc => by obtain ⟨_, h, -⟩ := F.below x _ hc; cases h
    | .inr z, y, s, hc => .ask hc fun r w hr => .ret ⟨hr, rfl, by simp [Port.join']⟩
def twice' {σ σ' : Type} (S : ℕ → Rep σ) (S' : ℕ → Rep σ') (k : ℕ) : Rep (σ × σ') :=
  fun s w => ∃ a b, a + b = k ∧ S a s.1 w.fst ∧ S' b s.2 w.snd
theorem Cert'.comp {L : Layer I R α I' R' α'} {U : Port Q R} {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Rep L.σ}
    {rI : Rep I} {rα : Rep α} {start : ℕ} {out : α → ℕ} (C : Cert' E δ M o L U J S rI rα rI' rα' start out out')
    (C' : Cert' E δ M' o' L' U' J' S' rI' rα' rI'' rα'' start' out' next) (F : Fits' E J U' o' mark m) {a : Code}
    (ans : ∀ x v s t k, o x → U.call x (.inl v) → twice' S S' k s t → Sim 0 (J.join' J') (fun y (z : Val × ℕ) g =>
      U.reply x y.1 z.1 ∧ y.2 = s ∧ z.2 + g ≤ U.fee x + 21) ((L.comp L').host x s) (run E a (pair v t))) :
    Cert' E δ (M.comp' M' mark a) o (L.comp L') { U with fee := fun x => U.fee x + 21 } (J.join' J') (twice' S S') rI rα rI'' rα'' (start + start' + 12)
      (fun a => out a + 12) next where
  first i w hw := by
    simp only [Reduction.comp', run]
    refine Sim.right (P := fun y (z : Val × ℕ) g => rI y.1 z.1.fst.fst ∧ ∃ a b, S a y.2.1 z.1.fst.snd ∧ S' b y.2.2 z.1.snd ∧
      z.2 + g + a + b ≤ start + start' + 2) (((C'.first i w hw).lower' J).bind ?_) _ ?_
    · rintro y z g ⟨h1, k, h2, h3⟩
      rw [← run, run_serve]
      refine (((Sim.serve (C'.hosts F) (C.first y.1 _ h1) y.2 _ k 0 h2).maps _ _).right _ ?_)
      rintro _ _ g' ⟨a, u, ⟨g₁, k', ⟨h4, k₁, h5, h6⟩, h7, h8⟩, rfl, rfl⟩
      exact ⟨h4, k₁, k', h5, h7, by simp only; omega⟩
    · rintro y z g ⟨h1, a, b, h2, h3, h4⟩
      exact ⟨h1, a + b, ⟨a, b, rfl, h2, h3⟩, by simp only; omega⟩
  ans := ans
  host x v s t k hx hc := by
    rintro ⟨a, b, rfl, h1, h2⟩
    change Sim _ _ _ _ (Prog.bind (Prog.bind (run E (.serve M.host _) (pair (pair v t.fst) t.snd)) _) _)
    rw [run_serve]
    refine (((Sim.serve (C'.hosts F) (C.host x v s.1 _ a hx hc h1) s.2 _ b 0 h2).maps _ _).right' _).right _ ?_
    rintro _ _ g ⟨_, ⟨y, u, ⟨g₁, k', ⟨h3, k₁, h4, h5⟩, h6, h7⟩, rfl, rfl⟩, rfl⟩
    exact ⟨h3, k₁ + k', ⟨k₁, k', rfl, h4, h6⟩, by simp only; omega⟩
  last x w s t k hw := by
    rintro ⟨a, b, rfl, h1, h2⟩
    change Sim _ _ _ _ (Prog.bind (Prog.bind (run E (.serve M.last _) (pair (pair w t.fst) t.snd)) _) _)
    rw [run_serve]
    refine (((Sim.serve (C'.hosts F) (C.last x w s.1 _ a hw h1) s.2 _ b 0 h2).right' _).right' _).bind ?_
    rintro y _ g ⟨_, ⟨u, ⟨g₁, k', ⟨h3, h4⟩, h5, h6⟩, rfl⟩, rfl⟩
    refine ((C'.last y.1 _ y.2 _ k' h3 h5).lower' J).right _ ?_
    rintro c z g' ⟨h7, h8⟩
    exact ⟨h7, by simp only; omega⟩
variable [Data Q'] [∀ x, Data (R' x)] [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α]
  [Data I'] [Data α'] [Nonempty α']
def Port.top (R : Q → Type) [∀ x, Data (R x)] (b : ℕ) (fee : Q → ℕ) : Port Q R :=
  ⟨fun x u => u = .inl (code x), fun x => sized b, fee⟩
end Cost
