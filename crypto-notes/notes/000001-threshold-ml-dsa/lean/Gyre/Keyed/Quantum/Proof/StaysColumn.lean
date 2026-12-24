import Gyre.Keyed.Quantum.Statement.Stays
import Gyre.Keyed.Quantum.Proof.Pass
import Gyre.Keyed.Quantum.Proof.SplitTools
/-! # Pads as columns: the same law, and five values for a query -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {G α β τ : Type} {RG : G → Type}

/-- The calls below pass, and private calls go through `f`. -/
def beneath {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (f : (z : Z) → Prog Z' V' (V z)) : (y : G ⊕ Z) → Prog (G ⊕ Z') (Two RG V') (Two RG V y)
  | .inl y => call (R := Two RG V') (.inl y) | .inr z => (f z).via fun w => call (R := Two RG V') (.inr w)
theorem drawing_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (f : (z : Z) → Prog Z' V' (V z)) (h : (x : G) → τ → PMF (RG x × τ))
    (c : Prog (G ⊕ Z) (Two RG V) α) (t : τ) : (c.serve (Late.drawing h) t).via f = (c.via (beneath f)).serve (Late.drawing h) t := by
  have one {γ : Type} (u : Prog Z' V' γ) (t : τ) : (u.via fun w => call (R := Two RG V') (.inr w)).serve (Late.drawing h) t = (·, t) <$> u := by
    induction u with
    | ret => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  induction c using Prog.induction_do generalizing t with
  | hp a => rfl
  | hs γ l k ih => exact congrArg (Prog.draw l) (funext fun a => ih a t)
  | hc x k ih =>
    simp only [serve_seq, serve_call, via_bind, via_call, ih]
    rcases x with x | z
    · rfl
    · simp only [Late.drawing, beneath, one, via_map, via_call, bind_map_left]
def scalars : Route (Both.Out (p := p) (π := π)) (Both.Out (p := p) (π := π)) fun _ : Column p × Fin (2 ^ 25) => Fq
  | .inr (.pad k sid d u i l) => ⟨.inr ((k, sid, d, u.1, i, l), u.2), id⟩ | y => ⟨.inl y, id⟩
def columns : Route (Wide.Out (p := p) (π := π)) (Both.Out (p := p) (π := π)) fun _ : Column p => Long := fun y => ⟨y, id⟩
theorem scalars_inj : Injective fun y : Both p π => (scalars y).1 := by
  rintro (a | a) (b | b) e
  · simp_all [scalars]
  · cases b <;> simp_all [scalars]
  · cases a <;> simp_all [scalars]
  · cases a <;> cases b <;> simp_all [scalars, Prod.ext_iff]
theorem gathered_via (W : Column p → Long) (c : Prog (G ⊕ Both p π) (Two RG Both.Out) α) (s) (hs : ∀ w ∈ s, w.2 = W w.1) :
    (Prod.fst <$> c.serve cached s).via (beneath (columns.read W)) = c.via (beneath (scalars.read fun a => W a.1 a.2)) := by
  induction c using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs γ l k ih => exact congrArg (Prog.draw l) (funext fun a => ih a s hs)
  | hc x k ih =>
    rw [serve_seq, serve_call, _root_.map_bind, via_bind, via_bind, via_call]
    rcases x with x | x | x
    · exact congrArg (Prog.ask _) (funext fun a => ih a s hs)
    · exact congrArg (Prog.ask _) (funext fun a => ih a s hs)
    cases x
    case pad k' sid d u i l =>
      simp only [cached]
      generalize e : Option.filter _ s = o
      rcases o with _ | w
      · exact ih (W (k', sid, d, u.1, i, l) u.2) (some (_, W (k', sid, d, u.1, i, l))) fun w hw => by cases hw; rfl
      · obtain ⟨h₁, h₂⟩ := Option.filter_eq_some_iff.1 e
        refine (ih (w.2 u.2) s hs).trans ?_
        rw [hs w h₁, of_decide_eq_true h₂]; rfl
    all_goals exact congrArg (Prog.ask _) (funext fun a => ih a s hs)
def wide (ν : (z : Both p π) → PMF z.Out) : (z : Both p π ⊕ Column p) → PMF (Wide.Out z) | .inl y => ν y | .inr _ => unif Long
theorem gathered_same {I Q I' γ : Type} {R : Q → Type} (ν : (z : Both p π) → PMF z.Out) (hν : ∀ k sid d u i l, ν (.inr (.pad k sid d u i l)) = unif Fq)
    {σ : Type} (first : Prog (G ⊕ Both p π) (Two RG Both.Out) (I × σ)) (host : (x : Q) → σ → Prog (G ⊕ Both p π) (Two RG Both.Out) (R x × σ))
    (last : I' → σ → Prog (G ⊕ Both p π) (Two RG Both.Out) γ) (A : I → Prog Q R I') :
    Quantum.Same (aside ν (first >>= fun y => (A y.1).serve host y.2 >>= fun r => last r.1 r.2))
      (aside (wide ν) (gathered first >>= fun y =>
        (A y.1).serve (fun x s => gathered (host x s)) y.2 >>= fun r => gathered (last r.1 r.2))) := fun τ h t => by
  refine ext_mean fun φ => ?_
  rw [Late.aside_lazy, Late.aside_lazy, split_off ν ν scalars scalars_inj (by
      rintro (a | a)
      · exact PMF.map_id _
      · cases a
        case pad => exact (PMF.map_id _).trans (hν ..).symm
        all_goals exact PMF.map_id _),
    split_off _ ν columns (fun _ _ e => e) (by rintro (a | a) <;> exact PMF.map_id _)]
  refine Eq.trans (by convert (mean_unif_congr (Equiv.curry (Column p) (Fin (2 ^ 25)) Fq).symm _).symm) (congrArg _ (funext fun W => ?_))
  have g {δ : Type} (c : Prog (G ⊕ Both p π) (Two RG Both.Out) δ) := gathered_via W c none (by simp)
  rw [drawing_via, drawing_via]
  simp only [via_bind, via_serve, gathered, g]
  rfl

/-! ## Five values for a query -/
abbrev own {Z : Type} : G ⊕ Z → Bool := Sum.elim (fun _ => false) fun _ => true
/-- Under the routes `f` and from each kept column, the program makes no draw and at most `n` private calls. -/
def Few (f : (y : Late.In (kinds p π) ⊕ Side p π) → Prog (G ⊕ Both p π) (Two RG Both.Out) (Two Late.In.Out Side.Out y)) (c : Tabs p π α) (n : ℕ) : Prop :=
  ∀ s, Law.Plain own ((c.via f).serve cached s) n
section Few
variable {f : (y : Late.In (kinds p π) ⊕ Side p π) → Prog (G ⊕ Both p π) (Two RG Both.Out) (Two Late.In.Out Side.Out y)}
  (hs : ∀ y, f (.inr y) = call (R := Two RG Both.Out) (.inr (.inl y)))
  (hl : ∀ y, f (.inl y) = call (R := Two RG Both.Out) (.inr (.inr y)) ∨
    ∃ sid d u i l, ∃ _ : y = .pad none sid d u i l, ∀ u, f (.inl (.pad none sid d u i l)) = pure (0 : Fq))
theorem Few.bind {c : Tabs p π α} {k : α → Tabs p π β} {m n j} (h : Few f c m) (hk : ∀ a, Few f (k a) n) (l : m + n ≤ j := by omega) :
    Few f (c >>= k) j := fun s => by rw [via_bind, serve_seq]; exact Late.Chain.plain_bind (h s) (fun r => hk r.1 r.2) l
theorem Few.pure (a : α) (n) : Few f (pure a) n := fun _ => trivial
theorem Few.mono {c : Tabs p π α} {m n} (h : Few f c m) (l : m ≤ n := by omega) : Few f c n := fun s => (h s).mono l
theorem Few.map {c : Tabs p π α} {n} (h : Few f c n) (g : α → β) : Few f (g <$> c) n := h.bind (n := 0) fun _ => .pure _ _
theorem Few.ite {c : Prop} [Decidable c] {a b : Tabs p π α} {n} (h : Few f a n) (h' : Few f b n) : Few f (if c then a else b) n := by split <;> assumption
include hs in
theorem few_side (y) : Few f (side y) 1 := fun s => by rw [side, via_call, hs]; exact ⟨rfl, one_pos, fun _ => trivial⟩
include hl in
theorem few_late (y) (hy : ∀ k sid d u i l, y ≠ .pad k sid d u i l) : Few f (late y) 1 := fun s => by
  rw [late, via_call, (hl y).resolve_right fun ⟨_, _, _, _, _, e, _⟩ => hy _ _ _ _ _ _ e]
  cases y <;> first | exact ⟨rfl, one_pos, fun _ => trivial⟩ | exact (hy _ _ _ _ _ _ rfl).elim
include hl in
theorem few_column (k sid d b i l) : Few f (column k sid d b i l) 1 := by
  by_cases z : ∃ u, f (.inl (.pad k sid d u i l)) ≠ call (R := Two RG Both.Out) (.inr (.inr (.pad k sid d u i l)))
  · obtain ⟨u, hu⟩ := z
    obtain ⟨_, _, _, _, _, e, h⟩ := (hl _).resolve_left hu
    cases e
    intro s
    simp only [column, late, via_each, via_call, h, each_pure]; trivial
  simp only [not_exists, not_not] at z
  have all (n) (F : Fin n → Tabs p π Fq) (hF : ∀ c, ∃ w, (F c).via f = (call (R := Two RG Both.Out) (.inr (.inr (.pad k sid d (b, w) i l))) :
      Prog _ (Two RG Both.Out) Fq)) (s : Option (Column p × Long)) :
      Law.Plain own (((each n F).via f).serve cached s) (if ∃ w ∈ s, w.1 = (k, sid, d, b, i, l) then 0 else 1) := by
    induction n generalizing s with
    | zero => trivial
    | succ n ih =>
      obtain ⟨w₀, e₀⟩ := hF 0
      have tail (a : Fq) (s m) (h : Law.Plain own (((each n fun c => F c.succ).via f).serve cached s) m) : Law.Plain own
          (((each n fun c => F c.succ).via f).serve cached s >>= fun r => ((pure (Fin.cons a r.1) : Tabs p π (Fin (n + 1) → Fq)).via f).serve cached r.2) m :=
        Late.Chain.plain_bind (n := 0) h (fun _ => trivial) le_rfl
      rw [each_succ, via_bind, serve_seq, e₀]
      erw [serve_call]
      simp only [via_bind, serve_seq, cached]
      generalize e : Option.filter _ s = o
      rcases o with _ | w
      · rw [if_neg fun ⟨w, hw, h⟩ => by cases hw; simp [h] at e]
        refine ⟨rfl, one_pos, fun v => ?_⟩
        have := ih _ (fun c => hF c.succ) (some ((k, sid, d, b, i, l), v))
        rw [if_pos ⟨_, rfl, rfl⟩] at this
        exact tail _ _ _ this
      · exact tail _ _ _ (ih _ (fun c => hF c.succ) s)
  exact fun s => (all _ _ (fun c => ⟨c, (via_call ..).trans (z _)⟩) s).mono (by split <;> omega)
include hs hl in
theorem few_pub (x : In p π) : Few f (pub x) 1 := by
  cases x
  case pad => simp only [pub]; split; exacts [few_column hl _ _ _ _ _ _, few_side hs _]
  case hash | kappa | coin | stream => exact few_late hl _ (by simp)
  all_goals exact few_side hs _
include hs hl in
theorem few_look (z ν all inlaid) (m : Mem p π) (x : In p π) : Few f (look z ν all inlaid m x) 5 := by
  have s := few_side hs
  have b := few_pub hs hl
  cases x
  case mask => exact .ite (s _).mono (b _).mono
  case kappa | half | tagKey | stream => exact .ite ((s _).bind fun _ => .ite ((s _).map _) (b _)) (b _).mono
  case tag => exact .ite ((s _).bind fun _ => (s _).bind (j := 2) fun _ => .ite (s _) (b _)) (b _).mono
  case pad =>
    simp only [look]; split
    · exact (s _).bind fun _ => (s _).bind (j := 4) fun _ => (s _).bind (j := 3) fun _ => (s _).bind (j := 2) fun _ => .ite (few_column hl _ _ _ _ _ _) (b _)
    · exact (b _).mono
  case nonce => exact .pure _ _
  case coin d => exact (b (.coin d)).mono
  case hash d => exact (b (.hash d)).mono
end Few
end Gyre.Keyed.Typed.Lifted
