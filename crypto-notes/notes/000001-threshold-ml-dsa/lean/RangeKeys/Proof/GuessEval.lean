import RangeKeys.Proof.GuessBase
import Common.Hops.Proof.Eval
/-! # The reduction's code under the two hosts -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β γ : Type} (g : Cells G) (a : Rho × Mat)

abbrev LowCall (G : Setting) := ToSigner G ⊕ Own G
abbrev LowAns (G : Setting) : LowCall G → Type := Two ShortLived.Move.Reply Own.Ans
def evL (y : LowCall G) (T : Vecs G) : PMF (LowAns G y × Vecs G) := lawWith (cells g) (routed y) T
def evR : (y : LowCall G) → Signs G × Vecs G → PMF (LowAns G y × Signs G × Vecs G) := Common.under (cells g) (signing a)
def gH (x : Bytes) : Out := g (.inl x)
/-- The fixed answers. -/
def gl : (y : LowCall G) → LowAns G y
  | .inl (.hash x) => gH g x
  | .inl (.key ..) | .inl (.open ..) | .inl (.answer _) => none
  | .inr z => g (.inr z)
def vecDraw (e : Label G) (T : Vecs G) : PMF (Pair × Vecs G) :=
  (T e).elim ((lotLaw e.2.2).map fun x => (x, update T e (some x))) fun x => .pure (x, T)
theorem cells_other {z : Cell G} (h : ¬ isVec z) (T) : cells g z T = .pure (g z, T) := by rw [cells, keep_other h]; rfl
theorem cells_vec (e : Label G) (T) : cells g (.inr (.vec e)) T = vecDraw e T := by
  rw [cells, keepVecs, vecDraw]; cases T e <;> rfl
theorem cells_onH (p : P α) (T) : lawWith (cells g) (onH p) T = (fixed (gH g) p).map (·, T) := by
  induction p with
  | ret x => exact (PMF.pure_map (·, T) x).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show (cells g (.inl x) T).bind _ = _
    rw [cells_other g (z := .inl x) id, PMF.pure_bind]; exact ih _
theorem evL_own (z : Own G) (T) : evL g (.inr z) T = cells g (.inr z) T := lawWith_call ..
theorem evR_own (z : Own G) (st T) : evR g a (.inr z) (st, T) = (cells g (.inr z) T).map fun r => (r.1, st, r.2) := by
  simp only [evR, Common.under, signing, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem evR_signer (m : ToSigner G) (st T) :
    evR g a (.inl m) (st, T) = (fixed (gH g) (late a m st)).map fun r => (r.1, r.2, T) := by
  simp only [evR, Common.under, signing, cells_onH, PMF.map_comp]; rfl
/-- Calls of `H` and of the own oracles, and of short vectors at labels in `N` alone. -/
def Calm (N : Label G → Prop) : LowCall G → Prop
  | .inl (.hash _) => True | .inl _ => False | .inr (.vec e) => N e | .inr _ => True
abbrev Still : LowCall G → Prop := Calm fun _ => False
theorem calm_cases {N : Label G → Prop} {y : LowCall G} (h : Calm N y) : Still y ∨ ∃ e, N e ∧ y = .inr (.vec e) := by
  rcases y with m | z
  · cases m <;> first | exact .inl trivial | exact h.elim
  · cases z <;> first | exact .inl trivial | exact .inr ⟨_, h, rfl⟩
theorem evL_still {y : LowCall G} (h : Still y) (T) : evL g y T = .pure (gl g y, T) := by
  rcases y with m | z
  · cases m <;> first | exact h.elim | exact (lawWith_call ..).trans (cells_other g (z := .inl _) id T)
  · rw [evL_own]; cases z <;> first | exact h.elim | exact cells_other g id T
theorem evR_still {y : LowCall G} (h : Still y) (σ) : evR g a y σ = .pure (gl g y, σ) := by
  obtain ⟨st, T⟩ := σ
  rcases y with m | z
  · cases m <;> first | exact h.elim | (rw [evR_signer]; exact PMF.pure_map ..)
  · rw [evR_own]; cases z <;> first | exact h.elim | (rw [cells_other g id T]; exact PMF.pure_map ..)
theorem law_still {σ : Type} {h : (y : LowCall G) → σ → PMF (LowAns G y × σ)} (e : ∀ y s, Still y → h y s = .pure (gl g y, s))
    {p : Lower G α} (hp : Only Still p) (s : σ) : lawWith h p s = (fixed (gl g) p).map (·, s) := by
  induction p with
  | ret x => exact (PMF.pure_map (·, s) x).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b (hp b))).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    show (h y s).bind _ = _
    rw [e y s hp.1, PMF.pure_bind]; exact ih _ (hp.2 _)

theorem coupled_seq {σ τ : Type} {R₁ : α × σ → β × τ → Prop} {α' β' : Type} {R₂ : α' → β' → Prop} {p : PMF (α × σ)} {p'}
    {f : α × σ → PMF α'} {f' : β × τ → PMF β'} (c : Coupled R₁ 1 0 p p') (c₂ : ∀ x y, R₁ x y → Coupled R₂ 1 0 (f x) (f' y)) :
    Coupled R₂ 1 0 (p.bind f) (p'.bind f') := by simpa using c.bind c₂
theorem coupled_same {α' β' : Type} {R₂ : α' → β' → Prop} (p : PMF α) {f : α → PMF α'} {f' : α → PMF β'}
    (c : ∀ x, Coupled R₂ 1 0 (f x) (f' x)) : Coupled R₂ 1 0 (p.bind f) (p.bind f') := by
  simpa using (Coupled.refl p).bind (f := f) (f' := f') fun x y e => e ▸ c x
theorem coupled_weaken {R₁ R₂ : α → β → Prop} {p p'} (c : Coupled R₁ 1 0 p p') (h : ∀ x y, R₁ x y → R₂ x y) :
    Coupled R₂ 1 0 p p' := c.mono h le_rfl le_rfl
theorem coupled_support {R₁ : α → β → Prop} {P : α → Prop} {p p'} (c : Coupled R₁ 1 0 p p') (h : ∀ x ∈ p.support, P x) :
    Coupled (fun x y => R₁ x y ∧ P x) 1 0 p p' := fun F F' h1 hF => by
  rw [mean_congr p (g' := fun x => if P x then F x else 0) fun x hx => (if_pos (h x hx)).symm]
  refine c _ _ (fun x => ?_) fun x y r => ?_
  · split; exacts [h1 x, zero_le]
  · split; exacts [hF x y ⟨r, ‹_›⟩, zero_le]

/-- The tables agree on `N`, and have not changed outside it. -/
def Tracks (N : Label G → Prop) (T T' U U' : Vecs G) : Prop :=
  (∀ e, N e → U e = U' e) ∧ ∀ e, ¬ N e → U e = T e ∧ U' e = T' e
/-- One piece of code that reads short vectors in `N` alone runs alike under both hosts. -/
theorem same_code {N : Label G → Prop} {p : Lower G α} (hp : Only (Calm N) p) (st) {T T' U U' : Vecs G}
    (h : Tracks N T T' U U') : Coupled (fun r r' => r.1 = r'.1 ∧ r'.2.1 = st ∧ Tracks N T T' r.2 r'.2.2) 1 0
      (lawWith (evL g) p U) (lawWith (evR g a) p (st, U')) := by
  induction p generalizing U U' with
  | ret x => exact Coupled.pure ⟨rfl, rfl, h⟩
  | draw l k ih => exact coupled_same l fun b => ih b (hp b) h
  | ask y k ih =>
    show Coupled _ _ _ ((evL g y U).bind _) ((evR g a y (st, U')).bind _)
    rcases calm_cases hp.1 with s | ⟨e, n, rfl⟩
    · rw [evL_still g s, evR_still g a s, PMF.pure_bind, PMF.pure_bind]; exact ih _ (hp.2 _) h
    · rw [evL_own, evR_own, cells_vec, cells_vec, vecDraw, vecDraw, ← h.1 e n]
      cases U e with
      | some x => simp only [Option.elim, PMF.pure_map, PMF.pure_bind]; exact ih _ (hp.2 _) h
      | none =>
        simp only [Option.elim, PMF.map_comp, PMF.bind_map]
        refine coupled_same _ fun x => ih x (hp.2 _) ⟨fun e' n' => ?_, fun e' n' => ?_⟩
        · by_cases c : e' = e
          · subst c; simp
          · simp [c, h.1 e' n']
        · have c : e' ≠ e := fun c => n' (c ▸ n)
          simpa [c] using h.2 e' n'

/-! ## Needs that draw nothing and change nothing -/
variable (E : Fin G.f ↪ Party G)
/-- A step with its needs met by the reduction. -/
def run (τ : Option (Fin G.U)) (p : Step G α) (u : Shown G) : Lower G (α × Shown G) :=
  p.serve (fun y u => simulated E a.2 τ y u) u
/-- The answer of `G`. -/
def valG (u : Shown G) (e : Label G) (op : Op) : Dig × Cover G := match (u e).filter (·.1 = op) with
  | some y => ((g (.inr (.sealed e))).1, y.2)
  | none => (g (.inr (.cm e op)), g (.inr (.pad e (g (.inr (.cm e op))))))
def val (u : Shown G) : (y : Need G) → y.Ans
  | .hash x => gH g x
  | .commit e op => valG g u e op
  | .test e op => if e.2.1 ∈ G.C ∨ (u e).map (·.1) = some op then some (valG g u e op) else none
  | .sealed e => g (.inr (.sealed e))
  | .points e => through E 0 (g (.inr (.points e)))
  | .spare .. => 0 | .openings .. => 0 | .response .. => 0
def Quiet : Need G → Prop | .spare .. | .openings .. | .response .. => False | _ => True
variable {σ : Type} {h : (y : LowCall G) → σ → PMF (LowAns G y × σ)} (e : ∀ y s, Still y → h y s = .pure (gl g y, s))
include e
theorem law_own {z : Own G} (hz : Still (.inr z)) (f : z.Ans × Shown G → Lower G β) (u s) :
    lawWith h (own z u >>= f) s = lawWith h (f (g (.inr z), u)) s := by
  show (h (.inr z) s).bind _ = _
  rw [e _ s hz, PMF.pure_bind]; rfl
theorem law_answerG (l : Label G) (op : Op) (u s) : lawWith h (answerG l op u) s = .pure ((valG g u l op, u), s) := by
  show lawWith h ((match (u l).filter (fun y : Op × Cover G => y.1 = op) with
    | some (y : Op × Cover G) => (fun o : Dig × Cover G => (o.1, y.2)) <$> own (.sealed l)
    | none => (do let d : Dig ← own (.cm l op); pure (d, ← own (.pad l d)) : Sim G _)) u) s = _
  unfold valG
  cases (u l).filter (fun y : Op × Cover G => y.1 = op) with
  | some y => exact law_own g e (z := .sealed l) trivial (fun r => pure ((r.1.1, y.2), r.2)) u s
  | none =>
    exact (law_own g e (z := .cm l op) trivial (fun r => own (.pad l r.1) r.2 >>= fun r' => pure ((r.1, r'.1), r'.2)) u s).trans
      (law_own g e (z := .pad l _) trivial (fun r' => pure ((g (.inr (.cm l op)), r'.1), r'.2)) u s)
theorem law_quiet (τ) {y : Need G} (hy : Quiet y) (u s) :
    lawWith h (simulated E a.2 τ y u) s = .pure ((val g E u y, u), s) := by
  cases y with
  | hash x => show (h (.inl (.hash x)) s).bind _ = _; rw [e (.inl (.hash x)) s trivial, PMF.pure_bind]; rfl
  | commit l op => exact law_answerG g e l op u s
  | test l op =>
    show lawWith h ((if l.2.1 ∈ G.C ∨ (u l).map (·.1) = some op then some <$> answerG l op else pure none : Sim G _) u) s = _
    simp only [val]
    split
    · show lawWith h (answerG l op u >>= _) s = _
      rw [lawWith_seq, law_answerG g e, PMF.pure_bind]; rfl
    · rfl
  | sealed l => exact law_own g e (z := .sealed l) trivial _ u s
  | points l =>
    show lawWith h (own (.points l) u >>= _) s = _
    exact law_own g e (z := .points l) trivial _ u s
  | spare | openings | response => exact hy.elim
theorem law_run (τ) {p : Step G α} (hp : Only Quiet p) (nd : NoDraw p) (f : α × Shown G → Lower G β) (u s) :
    lawWith h (run a E τ p u >>= f) s = lawWith h (f (eval (val g E u) p, u)) s := by
  induction p with
  | ret x => rfl
  | draw => exact nd.elim
  | ask y k ih =>
    show lawWith h ((simulated E a.2 τ y u >>= fun r => run a E τ (k r.1) r.2) >>= f) s = _
    rw [LawfulMonad.bind_assoc, lawWith_seq, law_quiet g a E e τ hp.1, PMF.pure_bind]
    exact ih _ (hp.2 _) (nd _)
end RangeKeys
