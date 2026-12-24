import Gyre.Records.Quantum.Statement.Stays
import Gyre.Keyed.Quantum.Proof.StaysJoin
import Gyre.Records.Quantum.Proof.StaysBundle
/-! # Pads as columns: the same law, and five values for a query -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay beneath drawing_via Route)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {G α β τ : Type} {RG : G → Type}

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
  have count (y : Both p π ⊕ Column p) : Countable (Wide.Out y) := by
    rcases y with ((y | y | y) | y) | y
    · cases y <;> infer_instance
    · cases y <;> infer_instance
    · infer_instance
    · cases y <;> infer_instance
    · infer_instance
  have down {δ : Type} (g : (y : Both p π ⊕ Column p) → Wide.Out y) (c : Prog (Both p π ⊕ Column p) Wide.Out δ) :
      fixed g c = fixed (fun y => g (.inl y)) (c.via (columns.read fun a => g (.inr a))) := by
    induction c with
    | ret => rfl
    | draw l k ih => exact congrArg l.bind (funext ih)
    | ask y k ih => rcases y with y | y <;> exact ih _
  refine ext_mean fun φ => ?_
  rw [Gyre.Late.aside_lazy, Gyre.Late.aside_lazy, bundle_off ν ν scalars scalars_inj (by
      rintro (a | a)
      · exact PMF.map_id _
      · cases a
        case pad => exact (PMF.map_id _).trans (hν ..).symm
        all_goals exact PMF.map_id _),
    show wide ν = Gyre.Late.both ν fun _ => unif Long from funext fun y => by rcases y with _ | _ <;> rfl]
  refine lazy_of_fixed _ (fun g => ?_) φ
  rw [down, down g (serve ..), via_via]
  have s : (fun y : Both p π => ((scalars y).2 <$> fromColumn (scalars y).1).via (columns.read fun a => g (.inr a))) =
      scalars.read fun a => g (.inr a.1) a.2 := by
    funext y
    rcases y with y | y
    · rfl
    · cases y
      case pad => exact (via_map ..).trans (congrArg _ ((via_map ..).trans (congrArg _ (via_call ..))))
      all_goals rfl
  have u {δ : Type} (c : Prog (G ⊕ Both p π) (Two RG Both.Out) δ) := gathered_via (fun a => g (.inr a)) c none (by simp)
  rw [s, drawing_via, drawing_via]
  simp only [via_bind, via_serve, gathered, u]

/-! ## Five values for a query -/
/-- Under the routes `f` and from each kept column, the program makes no draw and at most `n` private calls. -/
def Few (f : (y : Late.In (kinds p π) ⊕ Side p π) → Prog (G ⊕ Both p π) (Two RG Both.Out) (Two Late.In.Out Side.Out y)) (c : Tabs p π α) (n : ℕ) : Prop :=
  ∀ s, Law.Plain Keyed.Typed.Lifted.own ((c.via f).serve cached s) n
section Few
variable {f : (y : Late.In (kinds p π) ⊕ Side p π) → Prog (G ⊕ Both p π) (Two RG Both.Out) (Two Late.In.Out Side.Out y)}
  (hs : ∀ y, f (.inr y) = call (R := Two RG Both.Out) (.inr (.inl y)))
  (hl : ∀ y, f (.inl y) = call (R := Two RG Both.Out) (.inr (.inr y)) ∨
    ∃ sid d u i l, ∃ _ : y = .pad none sid d u i l, ∀ u, f (.inl (.pad none sid d u i l)) = pure (0 : Fq))
theorem Few.bind {c : Tabs p π α} {k : α → Tabs p π β} {m n j} (h : Few f c m) (hk : ∀ a, Few f (k a) n) (l : m + n ≤ j := by omega) :
    Few f (c >>= k) j := fun s => by rw [via_bind, serve_seq]; exact Gyre.Late.Chain.plain_bind (h s) (fun r => hk r.1 r.2) l
theorem Few.pure (a : α) (n) : Few f (pure a) n := fun _ => trivial
theorem Few.mono {c : Tabs p π α} {m n} (h : Few f c m) (l : m ≤ n := by omega) : Few f c n := fun s => (h s).mono l
theorem Few.map {c : Tabs p π α} {n} (h : Few f c n) (g : α → β) : Few f (g <$> c) n := h.bind (n := 0) fun _ => .pure _ _
theorem Few.ite {c : Prop} [Decidable c] {a b : Tabs p π α} {n} (h : Few f a n) (h' : Few f b n) : Few f (if c then a else b) n := by split <;> assumption
theorem Few.dite {c : Prop} [Decidable c] {a : c → Tabs p π α} {b : ¬ c → Tabs p π α} {n} (h : ∀ u, Few f (a u) n) (h' : ∀ u, Few f (b u) n) :
    Few f (dite c a b) n := by split; exacts [h _, h' _]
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
      Law.Plain Keyed.Typed.Lifted.own (((each n F).via f).serve cached s) (if ∃ w ∈ s, w.1 = (k, sid, d, b, i, l) then 0 else 1) := by
    induction n generalizing s with
    | zero => trivial
    | succ n ih =>
      obtain ⟨w₀, e₀⟩ := hF 0
      have tail (a : Fq) (s m) (h : Law.Plain Keyed.Typed.Lifted.own (((each n fun c => F c.succ).via f).serve cached s) m) : Law.Plain Keyed.Typed.Lifted.own
          (((each n fun c => F c.succ).via f).serve cached s >>= fun r => ((pure (Fin.cons a r.1) : Tabs p π (Fin (n + 1) → Fq)).via f).serve cached r.2) m :=
        Gyre.Late.Chain.plain_bind (n := 0) h (fun _ => trivial) le_rfl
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
theorem few_look (z ν honest all inlaid) (m : Mem p π) (x : In p π) : Few f (look z ν honest all inlaid m x) 5 := by
  have s := few_side hs
  have d (a) : Few f (drawn a) 1 := (s _).map _
  have b := few_pub hs hl
  cases x
  case mask => exact .ite (s _).mono (b _).mono
  case give => exact .ite ((s _).map _).mono (b _).mono
  case kappa | half | tagKey | stream => exact .ite ((d _).bind fun _ => .ite ((s _).map _) (b _)) (b _).mono
  case tag => exact .ite ((d _).bind fun _ => (s _).bind (j := 2) fun _ => .ite (s _) (b _)) (b _).mono
  case pad =>
    exact .dite (fun _ => (d _).bind fun _ => (s _).bind (j := 4) fun _ => (d _).bind (j := 3) fun _ => (s _).bind (j := 2) fun _ =>
      .ite (few_column hl _ _ _ _ _ _) (b _)) fun _ => (b _).mono
  case nonce => exact .pure _ _
  case coin d => exact (b (.coin d)).mono
  case hash d => exact (b (.hash d)).mono
end Few
end Gyre.Records.Typed.Lifted
