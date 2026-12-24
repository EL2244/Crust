import Gyre.Records.Late.Proof.Steps
import Gyre.Late.Proof.Tables
import Gyre.Engine.Proof.Carry
import Common.Tools.Mean
/-! # Under one record the two games run alike -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset Function Prog
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid leaves_mono leaves_via)
open Gyre.Late (both join fixedly one_le_two two_le_one)
open scoped ENNReal

section Generic
variable {Q X σ σ' τ α β γ : Type} {R : Q → Type} {Y : X → Type}
theorem twin_symm {P : β → γ → Prop} {t : Prog Q R β} {t' : Prog Q R γ} (h : Twin P t t') : Twin (fun b a => P a b) t' t := by
  induction h with
  | ret h => exact .ret h
  | ask _ ih => exact .ask ih
theorem leaves_seq {P : β → Prop} {P' : γ → Prop} {c : Prog Q R β} {f : β → Prog Q R γ} (hc : Leaves P c) (h : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact h a hc
  | draw l k ih => exact fun b => ih b (hc b)
  | ask x k ih => exact fun r => ih r (hc r)
theorem leaves_serve {I : σ → Prop} {h : (x : X) → σ → Prog Q R (Y x × σ)} (hI : ∀ x s, I s → Leaves (fun y => I y.2) (h x s))
    (c : Prog X Y α) {s : σ} (hs : I s) : Leaves (fun y => I y.2) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_seq (hI x s hs) fun a ha => ih a.1 ha
theorem alike (k : (x : Q) → τ → PMF (R x × τ)) {h : (x : X) → σ → Prog Q R (Y x × σ)} {h' : (x : X) → σ' → Prog Q R (Y x × σ')}
    {Rel : σ → σ' → Prop} {Good : σ → Prop} {φ : (α × σ) × τ → ℝ≥0∞} {φ' : (α × σ') × τ → ℝ≥0∞}
    (back : ∀ x s, Leaves (fun y => Good y.2 → Good s) (h x s))
    (step : ∀ x s s', Good s → Rel s s' → Twin (fun y y' => Good y.2 → y.1 = y'.1 ∧ Rel y.2 y'.2) (h x s) (h' x s'))
    (zero : ∀ a s t, ¬ Good s → φ ((a, s), t) = 0) (last : ∀ a s s' t, Rel s s' → φ ((a, s), t) ≤ φ' ((a, s'), t))
    (𝒜 : Prog X Y α) {s s'} (hs : Rel s s') (t : τ) : mean (lawWith k (𝒜.serve h s) t) φ ≤ mean (lawWith k (𝒜.serve h' s') t) φ' := by
  have nil (𝒜 : Prog X Y α) s t (hg : ¬ Good s) : mean (lawWith k (𝒜.serve h s) t) φ ≤ 0 := by
    refine mean_le _ fun r hr => (zero r.1.1 r.1.2 r.2 ?_).le
    exact lawWith_leaves (leaves_serve (I := fun s => ¬ Good s) (fun x s hs => leaves_mono (fun y (a : Good y.2 → Good s) (b : Good y.2) => hs (a b)) (back x s)) 𝒜 hg) t r hr
  induction 𝒜 generalizing s s' t with
  | ret a => exact (mean_pure _ _).le.trans ((last a s s' t hs).trans (Eq.ge (mean_pure _ _)))
  | draw l c ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun b _ => ih b hs t).trans (mean_bind _ _ _).ge)
  | ask x c ih =>
    by_cases hg : Good s
    · refine (mean_lawWith_seq _ _ (h x s) (fun r => (c r.1).serve h r.2) t).le.trans
        (le_trans ?_ (mean_lawWith_seq _ _ (h' x s') (fun r => (c r.1).serve h' r.2) t).ge)
      refine (step x s s' hg hs).mean_le _ (fun a b T hab => ?_) t
      by_cases ha : Good a.2
      · obtain ⟨e, hr⟩ := hab ha
        simpa only [e] using ih a.1 hr T
      · exact (nil _ _ _ ha).trans zero_le
    · exact (nil _ _ _ hg).trans zero_le
theorem fixedly_via {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (k : (x : Q) → τ → PMF (R x × τ)) (c : Prog (Q ⊕ Z) (Two R V) α) (t : τ)
    (f : (x : Q ⊕ Z) → Prog Q R (Two R V x)) (h₁ : ∀ a, f (.inl a) = call a) (h₂ : ∀ y, f (.inr y) = pure (g y)) :
    lawWith (fixedly g k) c t = lawWith k (c.via f) t := by
  rw [lawWith_via]; congr 1
  funext x t
  rcases x with x | z
  · rw [h₁, lawWith_call]; rfl
  · rw [h₂]; rfl
theorem cast_law {A B : Type} (h : A = B) {l : PMF A} {l' : PMF B} (hl : HEq l l') : l.map (cast h) = l' := by
  subst h; rw [eq_of_heq hl]; exact PMF.map_id _
end Generic

variable {p : Setup} {κ : Kinds p} (ρ : Record κ) (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem route_type (z : In κ) : Two Ask.Reply In.Out (route ρ F Γ H E z) = z.Out := by
  cases z with
  | challenge a => simp only [route]; cases routeG ρ a <;> rfl
  | pad k sid d u i l => simp only [route]; cases routeP ρ F Γ H E k sid d u i l <;> rfl
  | _ => rfl
/-- The sign that a routed pad carries. -/
def signed : (z : In κ) → z.Out → z.Out
  | .pad k sid d u i l, v => (routeP ρ F Γ H E k sid d u i l).elim v fun y => y.2 * (v : Fq)
  | _, v => v
def back (z : In κ) (v : Two Ask.Reply In.Out (route ρ F Γ H E z)) : z.Out := signed ρ F Γ H E z (cast (route_type ρ F Γ H E z) v)
theorem route_sign {k sid d u i l y} (h : routeP ρ F Γ H E k sid d u i l = some y) : y.2 = 1 ∨ y.2 = -1 := by
  unfold routeP at h
  split at h
  · rename_i e
    obtain ⟨j, x, -, W, -, rest, V, G, v, a, -, -, -, -, -, -, -, -, -, -, -, -, e'⟩ := e.choose_spec
    rw [← Option.some.inj h, e']
    dsimp only
    split
    exacts [.inl rfl, .inr rfl]
  · cases h
theorem signed_law (z : In κ) : z.law.map (signed ρ F Γ H E z) = z.law := by
  cases z with
  | pad k sid d u i l =>
    rcases h : routeP ρ F Γ H E k sid d u i l with _ | y
    · have : signed ρ F Γ H E (.pad k sid d u i l) = id := funext fun v => by simp only [signed, h]; rfl
      rw [this]; exact PMF.map_id _
    · rcases route_sign ρ F Γ H E h with e | e
      · have : signed ρ F Γ H E (.pad k sid d u i l) = id := funext fun v => by simp only [signed, h, Option.elim, e, one_mul]; rfl
        rw [this]; exact PMF.map_id _
      · have : signed ρ F Γ H E (.pad k sid d u i l) = Equiv.neg Fq := funext fun v => by simp only [signed, h, Option.elim, e, neg_one_mul]; rfl
        rw [this]; exact unif_map_equiv _
  | _ => exact PMF.map_id _
theorem back_law (z : In κ) : (both Ask.law In.law (route ρ F Γ H E z)).map (back ρ F Γ H E z) = z.law := by
  have : (both Ask.law In.law (route ρ F Γ H E z)).map (cast (route_type ρ F Γ H E z)) = z.law := by
    refine cast_law (route_type ρ F Γ H E z) ?_
    cases z with
    | challenge a => simp only [route]; cases routeG ρ a <;> rfl
    | pad k sid d u i l => simp only [route]; cases routeP ρ F Γ H E k sid d u i l <;> rfl
    | _ => rfl
  rw [← signed_law ρ F Γ H E z, ← this, PMF.map_comp]; rfl
theorem back_table (g g') : (fun z => back ρ F Γ H E z (join g g' (route ρ F Γ H E z))) = table ρ F Γ H E (g, g') := by
  funext z
  have c (v : z.Out) (h : HEq (join g g' (route ρ F Γ H E z)) v) : back ρ F Γ H E z (join g g' (route ρ F Γ H E z)) = signed ρ F Γ H E z v :=
    congrArg _ (eq_of_heq ((cast_heq _ _).trans h))
  cases z with
  | challenge a =>
    refine c (table ρ F Γ H E (g, g') (.challenge a)) ?_
    simp only [route, table]; cases routeG ρ a <;> rfl
  | pad k sid d u i l =>
    rcases h : routeP ρ F Γ H E k sid d u i l with _ | y
    · rw [c (g' _) (by simp only [route]; rw [h]; rfl)]; simp only [signed, table, h]; rfl
    · rw [c (g (.inr y.1)) (by simp only [route]; rw [h]; rfl)]; simp only [signed, table, h]; rfl
  | _ => rfl
instance (z : In κ) : Countable z.Out := by cases z <;> infer_instance
instance (z : Ask p) : Countable z.Reply := by cases z <;> infer_instance

variable {Q σ σ' τ : Type} {R : Q → Type} (k : (x : Q) → τ → PMF (R x × τ)) (t : τ) (ω : Draws κ)
  (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ') (𝒜 : Adversary κ)
theorem lawL (T) (s) : lawWith (fixedly T k) (𝒜.serve (answer F Γ H E hook ω) s) t = lawWith k (𝒜.serve (hostL F Γ H E T hook ω) s) t := by
  unfold hostL
  rw [← via_serve]; exact fixedly_via _ _ _ _ _ (fun _ => rfl) fun _ => rfl
theorem lawE (g g') (s s') (φ : ((_ × State κ) × Reshare.State p × σ') × τ → ℝ≥0∞) :
    (mean (lawWith (fixedly g' (under (fixedly g k) (Reshare.answer Γ H E hook' ω.1))) (𝒜.serve (translate ρ F Γ H E ω.2) s) (s', t))
      fun r => φ ((r.1, r.2.1), r.2.2)) =
    mean (lawWith k (𝒜.serve (hostE F Γ H E ρ (g, g') hook' ω) (s, s')) t) fun r => φ (((r.1.1, r.1.2.1), r.1.2.2), r.2) := by
  let hh : (x : Reshare.Move p ⊕ In κ) → Reshare.State p × σ' → Prog Q R (Two (fun _ => List Fq) In.Out x × Reshare.State p × σ') := fun
    | .inl mv, t => (Reshare.answer Γ H E hook' ω.1 mv t).via fun | .inl a => call a | .inr y => pure (g y)
    | .inr y, t => pure (g' y, t)
  have e : fixedly g' (under (fixedly g k) (Reshare.answer Γ H E hook' ω.1)) = under k hh := by
    funext x u
    rcases x with x | z
    · exact congrArg (PMF.map _) (fixedly_via g k (Reshare.answer Γ H E hook' ω.1 x u.1) u.2 _ (fun _ => rfl) fun _ => rfl)
    · exact (PMF.pure_map (fun r : (_ × Reshare.State p × σ') × τ => (r.1.1, r.1.2, r.2)) ((g' z, u.1), u.2)).symm
  rw [e, ← mean_lawWith_serve k hh _ s' t φ, serve_serve_pair, mean_lawWith_map]; rfl

/-- The two runs, with their private oracles. -/
def runL (z : σ) := lawWith k (aside In.law (𝒜.serve (answer F Γ H E hook ω) (.empty, z))) t
def runE (z' : σ') := lawWith k (aside Ask.law ((aside In.law (𝒜.serve (translate ρ F Γ H E ω.2) .empty)).serve
  (Reshare.answer Γ H E hook' ω.1) (⟨[], [], [], [], []⟩, z'))) t
theorem inv_empty (ν) : Inv (κ := κ) ν .empty := by constructor <;> simp [State.empty, State.member]
theorem kept_empty (T : (x : In κ) → x.Out) (ν) : Kept F T ν (.empty : State κ) :=
  ⟨by simp [State.empty], by simp [State.empty], fun _ => inv_empty ν⟩
theorem bound_suffix {l l' : List (Entry κ)} (h : l <:+ l') (b : Bound l') : Bound l := fun a b' d x y => b a b' d (h.subset x) (h.subset y)
theorem rel_empty (ω) : Rel Γ H E ρ ω .empty ⟨[], [], [], [], []⟩ := by constructor <;> simp [State.empty]
theorem blank_blank (s : State κ) : s.blank.blank = s.blank := by
  have e (x : Proc κ) : x.blank.blank = x.blank := by
    simp only [Proc.blank]; congr 1; funext i; split <;> rfl
  simp [State.blank, Function.comp_def, e]
theorem under_blank (s : State κ) : Under ρ s.blank ↔ Under ρ s := by
  have e (x : Proc κ) : x.blank.blank = x.blank := by
    simp only [Proc.blank]; congr 1; funext i; split <;> rfl
  unfold Under
  rw [blank_blank]
  refine and_congr Iff.rfl (and_congr ⟨fun h n x hx => ?_, fun h n x hx => ?_⟩ Iff.rfl)
  · have := h n x.blank (by simp [State.blank, hx]); rwa [e] at this
  · simp only [State.blank, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [e]; exact h n y hy
variable (hK : Keeps) (hR : Routes) (hS : Step) (G : Γ.Good) (hp : p.N ≤ 2 ^ 20) (hF : ∀ a, NoDraw (F.code a)) (sane : Sane ω.2 ρ)
  {Z : State κ → σ → σ' → Prop} (fit : Fitting Γ H E ρ ω hook hook' Z) {z : σ} {z' : σ'} (hz : Z .empty z z')
include hK hR hS G hp hF sane fit hz
theorem mirror_le (I : Reshare.State p → Prop) (hI : ∀ mv s, I s.1 → Leaves (fun y => I y.2.1) (Reshare.answer Γ H E hook' ω.1 mv s))
    (I₀ : I ⟨[], [], [], [], []⟩) (φ φ') (zero : ∀ a s z t, ¬ Under ρ s → φ ((a, s, z), t) = 0)
    (last : ∀ a s s' z z' t, (Under ρ s → Inv ω.2 s) → Rel Γ H E ρ ω.1 s s' → I s' → φ ((a, s, z), t) ≤ φ' (((a, s.blank), s', z'), t)) :
    mean (runL F Γ H E k t ω hook 𝒜 z) φ ≤ mean (runE ρ F Γ H E k t ω hook' 𝒜 z') φ' := by
  refine one_le_two Ask.law In.law _ (back ρ F Γ H E) (hR p κ F Γ G H E _ ρ hp sane) (back_law ρ F Γ H E) k t _ _ _ _ φ φ' fun g g' => ?_
  rw [back_table, lawL, lawE]
  obtain ⟨k₁, k₂, -⟩ := hK p κ F Γ G H E Q σ R hF
  refine alike k (Good := fun s => Under ρ s.1) (Rel := fun s s' => Kept F (table ρ F Γ H E (g, g')) ω.2 s.1 ∧
    s'.1 = s.1.blank ∧ Rel Γ H E ρ ω.1 s.1 s'.2.1 ∧ Z s.1 s.2 s'.2.2 ∧ I s'.2.1) (fun x s => k₂ _ hook ω x s ρ) ?_
    (fun a s t h => zero a s.1 s.2 t h) ?_ 𝒜 ⟨kept_empty F _ _, rfl, rel_empty .., hz, I₀⟩ t
  · rintro x ⟨s, z⟩ ⟨u, s', z'⟩ hu ⟨a, rfl, c, d, e⟩
    have b : Inv ω.2 s := a.2.2 (bound_suffix hu.1 sane.2.2.1)
    have l : Leaves (fun y => I y.2.2.1) (hostE F Γ H E ρ (g, g') hook' ω x (s.blank, s', z')) :=
      leaves_seq (leaves_serve (I := fun s : Reshare.State p × σ' => I s.1) (fun x s hs => by
        rcases x with mv | y
        exacts [leaves_via _ (hI mv s hs), hs]) _ e) fun _ h => h
    refine twin_symm ((twin_symm ((hS p κ F Γ G H E Q σ σ' R ρ (g, g') ω hook hook' Z x s s' z z' hp hF sane fit b hu c d).with_leaves
      (k₁ _ hook ω x (s, z) sane.1 a) fun y y' h h' => And.intro h h')).with_leaves l ?_)
    rintro y' y hi ⟨⟨h₁, -⟩, h⟩ hu
    obtain ⟨e₁, e₂, e₃, e₄⟩ := h (.inl hu)
    exact ⟨e₁, h₁, e₂, e₃, e₄, hi⟩
  · rintro a ⟨s, z⟩ ⟨u, s', z'⟩ t ⟨b, rfl, c, -, e⟩
    exact last a s s' z z' t (fun hu => b.2.2 (bound_suffix hu.1 sane.2.2.1)) c e
theorem mirror_ge (φ φ') (zero : ∀ a u s' t, ¬ Under ρ u → φ' (((a, u), s'), t) = 0)
    (last : ∀ a s s' z t, φ' (((a, s.blank), s'), t) ≤ φ ((a, s, z), t)) :
    mean (runE ρ F Γ H E k t ω hook' 𝒜 z') φ' ≤ mean (runL F Γ H E k t ω hook 𝒜 z) φ := by
  refine two_le_one Ask.law In.law _ (back ρ F Γ H E) (hR p κ F Γ G H E _ ρ hp sane) (back_law ρ F Γ H E) k t _ _ _ _ φ φ' fun g g' => ?_
  rw [back_table, lawL, lawE]
  obtain ⟨k₁, -, -⟩ := hK p κ F Γ G H E Q σ R hF
  obtain ⟨-, -, k₃⟩ := hK p κ F Γ G H E Q σ' R hF
  refine alike k (Good := fun s => Under ρ s.1) (Rel := fun s' s => Kept F (table ρ F Γ H E (g, g')) ω.2 s.1 ∧
    s'.1 = s.1.blank ∧ Rel Γ H E ρ ω.1 s.1 s'.2.1 ∧ Z s.1 s.2 s'.2.2) (fun x s => k₃ ρ _ hook' ω x s) ?_
    (fun a s t h => zero a s.1 s.2 t h) ?_ 𝒜 ⟨kept_empty F _ _, rfl, rel_empty .., hz⟩ t
  · rintro x ⟨u, s', z'⟩ ⟨s, z⟩ hu ⟨a, rfl, c, d⟩
    have b : Inv ω.2 s := a.2.2 (bound_suffix ((under_blank ρ s).1 hu).1 sane.2.2.1)
    refine twin_symm ((hS p κ F Γ G H E Q σ σ' R ρ (g, g') ω hook hook' Z x s s' z z' hp hF sane fit b ((under_blank ρ s).1 hu) c d).with_leaves
      (k₁ _ hook ω x (s, z) sane.1 a) ?_)
    rintro y y' ⟨h₁, -⟩ h hu
    obtain ⟨e₁, e₂, e₃, e₄⟩ := h (.inr hu)
    exact ⟨e₁.symm, h₁, e₂, e₃, e₄⟩
  · rintro a ⟨u, s'⟩ ⟨s, z⟩ t ⟨-, rfl, -⟩
    exact last a s s' z t
end Gyre.Records.Late
